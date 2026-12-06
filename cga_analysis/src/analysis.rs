use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_data_structures::graph::StartNode;
use rustc_hir::{CoroutineDesugaring, CoroutineKind};
use rustc_log::tracing::*;
use rustc_middle::mir::Operand;
use rustc_middle::mir::{self, Body, CastKind, Location, Rvalue, Terminator, TerminatorKind, visit::Visitor as _};
use rustc_middle::mono::MonoItem;
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, EarlyBinder, ExistentialTraitRef, Instance, InstanceKind, ShimKind, Ty, TyCtxt, TyKind};
use rustc_span::{DUMMY_SP, Span, span_bug};
use rustc_type_ir::CoroutineArgs;

use crate::monomorphize::MonoItemCollectionStrategy;
use crate::{Arrow, ArrowTarget, Callgraph};

/// Map denoting which trait methods have been called and
/// which &dyn objects for those traits have been constructed.
type DynTraitMap<'tcx> = FxHashMap<ExistentialTraitRef<'tcx>, DynTraitMapEntry<'tcx>>;

/// Entry in the [DynTraitMap] for a single [ExistentialTraitRef].
#[derive(Default, Debug)]
struct DynTraitMapEntry<'tcx> {
    /// Which types `T` have been cast to a `&dyn Trait` where `impl Trait for T`.
    pub from_tys: FxHashSet<Ty<'tcx>>,

    /// Which methods on the trait have been called and where.
    pub method_calls: FxHashSet<(Instance<'tcx>, Span)>,
}

/// Context used for the entire analysis.
struct AnalysisState<'tcx> {
    /// Type context.
    tcx: TyCtxt<'tcx>,

    /// The callgraph currently being constructed.
    callgraph: Callgraph<'tcx>,

    /// Keep track of which `dyn Trait` objects (denoted by [ExistentialTraitRef]) are created from which [Ty].
    ///
    /// Enables when encountering a vcall for a [ExistentialTraitRef] to determine which [Ty]'s have actually been instantiated.
    /// This limits the amount of applicable [Ty]'s to generate an [Arrow] for,
    /// both concrete `trait A` and instantiated generic traits `trait A<T>`.
    ///
    /// TODO dyn objects from static and const.
    dyn_trait_map: DynTraitMap<'tcx>,
}

/// A node in the MIR analysis.
///
/// The MIR is being visited using the Visitor pattern.
/// Roots and edges (and implicitly nodes) in the callgraph
/// are being registered during this analysis.
///
/// Edges are captured as [Arrow], and can be
/// * entrypoints
/// * explicit functions calls
/// * implicit possible function calls
/// * implicit panics like asserts and those found in async
///
/// For each call-like structure, the callee [Instance] and its [Body] are resolved to a Node,
/// and analysis proceeds recursively on the MIR of that [Body] using the [mir::visit::Visitor].
struct AnalysisNode<'a, 'tcx> {
    /// The [Instance] currently being analysed.
    instance: Instance<'tcx>,

    /// The [Body] belonging to that [Instance].
    body: &'a Body<'tcx>,

    /// A reference to the global [AnalysisState].
    state: &'a mut AnalysisState<'tcx>,
}

/// Extract the Callgraph from what should be considered 'root' items in the current crate.
///
/// These include:
/// * entrypoints like fn main() when this crate is a binary
/// * extern "C" fn's or those that are no_mangle
///
/// Walks over the MIR tree from these root nodes and collects any function calls and assertions.
///
/// Can only be run once 'collect_and_partition_mono_items' pass has run.
pub fn extract_from_roots<'tcx>(tcx: TyCtxt<'tcx>) -> Callgraph<'tcx> {
    let roots_lazy = collect_roots(tcx, crate::monomorphize::MonoItemCollectionStrategy::Lazy);

    let mut state = AnalysisState {
        tcx,
        callgraph: Callgraph::new(),
        dyn_trait_map: DynTraitMap::default(),
    };

    for instance in roots_lazy.iter().cloned() {
        if state.callgraph.register_root(instance, state.tcx) {
            state.analyse_instance(instance, DUMMY_SP);
        }
    }

    let roots_no_static = collect_roots(tcx, crate::monomorphize::MonoItemCollectionStrategy::NoConstOrStatic);

    let before = state.callgraph.edges().count();
    let callgraph = state.callgraph.prune_for_roots(roots_no_static.into_iter(), tcx);
    let after = callgraph.edges().count();
    warn!("{before} -> {after}");
    callgraph
}

fn collect_roots<'tcx>(tcx: TyCtxt<'tcx>, mode: MonoItemCollectionStrategy) -> Vec<Instance<'tcx>> {
    crate::monomorphize::collect_roots(tcx, mode)
        .into_iter()
        .filter_map(|mono| match mono {
            MonoItem::Static(def_id) => Some(Instance::mono(tcx, def_id)),
            MonoItem::Fn(instance) => Some(instance),
            _ => None,
        })
        .collect()
}

impl<'a, 'tcx> mir::visit::Visitor<'tcx> for AnalysisNode<'a, 'tcx> {
    fn visit_terminator(&mut self, terminator: &Terminator<'tcx>, location: Location) {
        let source = terminator.source_info;
        let span = source.span;
        let tcx = self.state.tcx;

        // Assert that can result in a panic.
        if let TerminatorKind::Assert { .. } = terminator.kind {
            self.register_arrow(Arrow::for_location(ArrowTarget::BuiltinMirAssert, self.body, source));
        }

        // Call-like terminators.
        if let Some(instance) = match &terminator.kind {
            TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => {
                self.resolve_fn_operand_opt(func, span)
            }
            TerminatorKind::Drop { place, .. } => Some(Instance::resolve_drop_glue(tcx, place.ty(self.body, tcx).ty)),
            _ => None,
        } {
            self.register_arrow(Arrow::for_location(ArrowTarget::Called(instance), self.body, source));
        }

        self.super_terminator(terminator, location);
    }

    fn visit_rvalue(&mut self, rvalue: &Rvalue<'tcx>, location: Location) {
        // We are only interested in rvalue's when a fn is cast to a fnptr.
        // Reasoning what happens to this ptr value is out of scope and hence we assume
        // it will be used (derefenced & called) at some later point.
        match rvalue {
            Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _), operand, _)
                if let span = operand.span(self.body)
                    && let Some(instance) = self.resolve_fn_operand_opt(operand, span) =>
            {
                let arrow = Arrow::for_location(
                    ArrowTarget::FnPtrCast(instance),
                    &self.body,
                    *self.body.source_info(location),
                );
                self.register_arrow(arrow);
            }
            Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize, _), operand, to_ty)
                if let TyKind::Dynamic(ext_to_ty, _) = to_ty.peel_refs().kind()
                    && let Some(to_ty) = ext_to_ty.principal() =>
            {
                let self_ty = operand.ty(self.body, self.state.tcx).peel_refs();
                let trait_ref = self.state.tcx.instantiate_bound_regions_with_erased(to_ty);

                let entry = self.state.dyn_trait_map.entry(trait_ref).or_default();

                let is_newly_added = entry.from_tys.insert(self_ty);
                if is_newly_added {
                    // When adding a cast for an already referenced trait, need to add the arrows from the existing method calls.
                    for (method, span) in entry.method_calls.clone().into_iter() {
                        self.state.analyze_virtual_method_call(self_ty, method, span);
                    }
                }
            }
            _ => (),
        }
        self.super_rvalue(rvalue, location);
    }
}

impl<'a, 'tcx> AnalysisNode<'a, 'tcx> {
    /// On callgraph edge when we have an arrow from our [`Instance`] to something else.
    ///
    /// Do not call this for root nodes, as we should not have an [`Instance`] yet.
    ///
    /// Will recurse the analysis if the [`Arrow`] is a call-like operation.
    fn register_arrow(&mut self, arrow: Arrow<'tcx>) {
        // Do not register empty Drop shims (emitted by dyn calls, Call, TailCall and Drop).
        if let Some(instance) = arrow.opt_instance()
            && let InstanceKind::Shim(ShimKind::DropGlue(_, None)) = instance.def
        {
            return;
        }

        self.state.callgraph.register_edge(self.instance, arrow);

        match arrow.target {
            // Dead ends with no further arrows.
            ArrowTarget::BuiltinMirAssert | ArrowTarget::AsyncPanic => (),
            // In any other case we should have fully monomorphized the function.
            ArrowTarget::Called(callee_instance)
            | ArrowTarget::VTableCalled(callee_instance)
            | ArrowTarget::FnPtrCast(callee_instance) => {
                self.state.analyse_instance(callee_instance, arrow.span);
            }
            ArrowTarget::Entrypoint(..) => {
                span_bug!(
                    arrow.span,
                    "Entrypoint is a root node of the graph, and cannot be logically generated mid-analysis"
                );
            }
        }
    }

    /// Assuming an [Operand] is a function item, resolve it into a monomorphized [Instance].
    ///
    /// The function item may be a constant, or a local holding one (e.g. without MIR optimizations).
    ///
    /// This is relevant in a Call terminator, or when casting a fn to a ptr.
    fn resolve_fn_operand_opt(&self, operand: &Operand<'tcx>, span: Span) -> Option<Instance<'tcx>> {
        if let ty::FnDef(callee, args) = *operand.ty(self.body, self.state.tcx).kind()
            && let Some(args) = args.no_bound_vars()
        {
            Some(Instance::expect_resolve(
                self.state.tcx,
                crate::ty_env(),
                callee,
                args,
                span,
            ))
        } else {
            None
        }
    }
}

impl<'tcx> AnalysisState<'tcx> {
    /// When a MIR Call (or call-like operation like casting as a fnptr) is performed, visit the [Instance].
    ///
    /// Visiting involves fetching the `body` associated with the instance,
    /// and checking if it requires special consideration as an async block.
    /// Finally a new [AnalysisNode] is created, and the [mir::visit::Visitor] is called using the preorder.
    fn analyse_instance(&mut self, mut instance: Instance<'tcx>, span: Span) {
        if !self.callgraph.visit(instance) {
            return;
        }

        if let InstanceKind::Virtual(..) = instance.def {
            self.analyse_virtual(instance, span);
            return;
        }

        let owner = instance.def_id();

        if let Some(intrinsic) = self.tcx.intrinsic(owner) {
            // If the intrinsic will be overwritten in codegen, we should not explore the shim MIR further.
            if intrinsic.must_be_overridden
                || self
                    .tcx
                    .sess
                    .replaced_rustc_intrinsics
                    .contains(crate::intrinsic_symbol(&intrinsic.name))
            {
                return;
            }
            // Switch the Instance from InstanceKind::Intrinsic to InstanceKind::Item.
            instance = ty::Instance::new_raw(owner, instance.args);
        }

        if !self.tcx.is_mir_available(owner) {
            // Ignore if MIR is not available for the current process.
            // Possibly other process for dependency crate will generate the callgraph for this call,
            // which will be merged later.
            return;
        }

        let body = self.tcx.instance_mir(instance.def);
        let Ok(body) = instance.try_instantiate_mir_and_normalize_erasing_regions(
            self.tcx,
            crate::ty_env(),
            EarlyBinder::bind(self.tcx, body.clone()),
        ) else {
            warn!("Failed to normalize MIR body of {instance:?}, skipping");
            return;
        };

        let mut this: AnalysisNode<'_, 'tcx> = AnalysisNode {
            instance,
            body: &body,
            state: self,
        };

        if let Some(CoroutineKind::Desugared(CoroutineDesugaring::Async, _)) = this.body.coroutine_kind() {
            // TODO this implementation block is fragile.
            debug!("visiting (async coroutine) {instance:#?} {:#?}", this.body);

            // Visit all BB's associated with Unresumed discriminators.
            // Do not visit "Returned" and "Panicked" discriminator bb's, instead emit a ArrowKind::AsyncPanic
            // BB0 is the switch statement

            let switch_bb = &this.body[this.body.basic_blocks.start_node()];
            let TerminatorKind::SwitchInt { targets, .. } = &switch_bb.terminator.kind else {
                span_bug!(
                    this.body.span,
                    "Expected async coroutine with a switch for the discriminator in the first basic block"
                );
            };

            for (value, bb) in targets.iter() {
                const RETURNED: u128 = <CoroutineArgs<TyCtxt<'_>> as ty::CoroutineArgsExt>::RETURNED as u128;
                const POISONED: u128 = <CoroutineArgs<TyCtxt<'_>> as ty::CoroutineArgsExt>::POISONED as u128;

                match value {
                    RETURNED => {
                        let data = &this.body[bb];
                        let source_info = data.terminator.source_info;

                        this.register_arrow(Arrow::for_location(ArrowTarget::AsyncPanic, &this.body, source_info));
                    }
                    POISONED => {} // Ignore
                    _ => {
                        for (bb, data) in mir::traversal::Preorder::new(&this.body, bb) {
                            this.visit_basic_block_data(bb, data);
                        }
                    }
                }
            }

            // TODO coroutine drop?
        } else {
            // TODO instead of directly traversing the MIR, try to const_eval any calls to eliminate unreachable SwitchInt branches.
            debug!("visiting (normal preorder) {instance:#?}");
            for (bb, data) in mir::traversal::preorder(&this.body) {
                this.visit_basic_block_data(bb, data);
            }
        }
    }

    /// When a MIR Call (or call-like operation like casting as a fnptr) to a virtual dyn object method is performed,
    /// also analyze all possible method calls to the concrete types that previously (and in the future) are cast
    /// to the associated &dyn Trait.
    fn analyse_virtual(&mut self, instance: Instance<'tcx>, span: Span) {
        if !matches!(instance.def, InstanceKind::Virtual(..)) {
            span_bug!(span, "Visiting a non-virtual {instance:?}");
        };

        let dyn_self_ty = instance.args.type_at(0);

        let ty::Dynamic(dyn_self_ty_kind, _) = dyn_self_ty.kind() else {
            warn!("Expected dyn as first argument to Virtual call, but got {dyn_self_ty:?}");
            return;
        };

        let Some(trait_ty) = dyn_self_ty_kind.principal() else {
            warn!("Expected non-auto trait for {dyn_self_ty_kind:?}, but it has no principal");
            return;
        };

        let trait_ref_existential = self.tcx.instantiate_bound_regions_with_erased(trait_ty);

        // Note(or_default): construct the map even though we have not yet constructed a dyn_object.
        // It is possible we first see a method call (from perhaps a Place in an Option).
        let map_entry = self.dyn_trait_map.entry(trait_ref_existential).or_default();

        // Register the vtable method call so that if we have a new type for which a dyn object is constructed,
        // we can reference this method call as well.
        map_entry.method_calls.insert((instance, span));

        for self_ty in map_entry.from_tys.clone().into_iter() {
            self.analyze_virtual_method_call(self_ty, instance, span);
        }
    }

    /// Analyze a MIR Call to a virtual dyn object, but assume that we have a specific `Self` type instead
    /// of the generic `&dyn Trait` from which the original `instance` Call is constructed.
    ///
    /// Requires that `self_ty` is an actual implementing type for the `Trait` in `instance`.
    ///
    /// The `span` passed should be associated to the Virtual call in `instance`.
    fn analyze_virtual_method_call(&mut self, self_ty: Ty<'tcx>, instance: Instance<'tcx>, span: Span) {
        if !matches!(instance.def, InstanceKind::Virtual(..)) {
            span_bug!(span, "Visiting a non-virtual {instance:?}");
        };

        let trait_args = self
            .tcx
            .mk_args_from_iter(std::iter::once(self_ty.into()).chain(instance.args.iter().skip(1)));

        match Instance::try_resolve(self.tcx, crate::ty_env(), instance.def_id(), trait_args) {
            Ok(Some(method)) => {
                // Add a 'fake' use to each of the VTable entries.
                self.callgraph.register_edge(
                    instance,
                    Arrow {
                        target: ArrowTarget::VTableCalled(method),
                        hir_id: None,
                        span,
                    },
                );
                self.analyse_instance(method, span);
            }
            Ok(None) => {
                warn!("Failed to resolve dyn vtable call {instance:#?} for {self_ty:#?} with {trait_args:#?}");
            }
            Err(err) => err.raise_fatal(),
        }
    }
}
