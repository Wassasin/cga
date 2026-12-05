use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_log::tracing::*;
use rustc_middle::ty::{ExistentialTraitRef, Instance, TraitRef, Ty, TyCtxt};

pub(crate) type DynTraitMap<'tcx> = FxHashMap<ExistentialTraitRef<'tcx>, FxHashSet<Ty<'tcx>>>;

pub(crate) fn dyn_object_call_to_impl_methods<'tcx>(
    virtual_instance: Instance<'tcx>,
    dyn_trait_map: &DynTraitMap<'tcx>,
    tcx: TyCtxt<'tcx>,
) -> Vec<Instance<'tcx>> {
    let trait_def_id = tcx.parent(virtual_instance.def_id());
    let trait_ref = TraitRef::from_assoc(tcx, trait_def_id, virtual_instance.args);
    let trait_ref_existential = ExistentialTraitRef::erase_self_ty(tcx, trait_ref);

    let Some(impl_tys) = dyn_trait_map.get(&trait_ref_existential) else {
        warn!("No impls found for {virtual_instance:#?}");
        return Vec::new();
    };

    warn!(
        "vcall resolution {virtual_instance:?}\n{trait_ref_existential:?}\n{:#?}\n{impl_tys:?}",
        dyn_trait_map
    );

    impl_tys
        .iter()
        .filter_map(|impl_ty: &Ty<'tcx>| {
            let self_ty: Ty<'tcx> = *impl_ty;
            let trait_args =
                tcx.mk_args_from_iter(std::iter::once(self_ty.into()).chain(virtual_instance.args.iter().skip(1)));

            match Instance::try_resolve(tcx, crate::ty_env(), virtual_instance.def_id(), trait_args) {
                Ok(Some(instance)) => Some(instance),
                Ok(None) => {
                    warn!(
                        "Failed to resolve dyn vtable call {virtual_instance:#?} for {impl_ty:#?} with {trait_args:#?}"
                    );
                    None
                }
                Err(err) => err.raise_fatal(),
            }
        })
        .collect()
}
