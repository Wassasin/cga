use indexmap::{
    IndexSet,
    map::{Entry, IndexMap},
};
use rustc_middle::ty::{Instance, TyCtxt};

use crate::{Arrow, ArrowTarget};

mod data;

pub mod bigraph;

/// The callgraph as used in the analysis step.
#[derive(Clone, Debug)]
pub struct Callgraph<'tcx> {
    roots: IndexSet<Arrow<'tcx>>,
    edges: IndexMap<Instance<'tcx>, IndexSet<Arrow<'tcx>>>,
}

impl<'tcx> Callgraph<'tcx> {
    pub fn new() -> Self {
        Self {
            roots: IndexSet::default(),
            edges: IndexMap::default(),
        }
    }

    /// Returns `false` if the root is not local, and hence was not registered.
    pub fn register_root(&mut self, instance: Instance<'tcx>, tcx: TyCtxt<'tcx>) -> bool {
        let Some(arrow) = instance_to_root(instance, tcx) else {
            return false;
        };

        self.roots.insert(arrow);
        true
    }

    pub fn register_edge(&mut self, from: Instance<'tcx>, to: Arrow<'tcx>) {
        self.edges.entry(from).or_default().insert(to);
    }

    /// Insert a node into the callgraph if it did not exist already.
    ///
    /// Does not touch the edges if the node did exist previously.
    ///
    /// Returns `true` if the node was not yet visited (and we just inserted it).
    pub fn visit(&mut self, instance: Instance<'tcx>) -> bool {
        let entry = self.edges.entry(instance);
        let was_vacant = matches!(entry, Entry::<_, _>::Vacant(..));
        entry.or_default();
        was_vacant
    }

    /// Quickly iterates over all edges.
    pub fn edges(&self) -> impl Iterator<Item = (Option<&Instance<'tcx>>, &Arrow<'tcx>)> {
        self.roots.iter().map(|arrow| (None, arrow)).chain(
            self.edges
                .iter()
                .flat_map(|(from, tos)| tos.iter().map(move |to| (Some(from), to))),
        )
    }

    /// Cut all edges that do not match the predicate.
    pub fn cut_edges(&mut self, f: impl Fn(&Arrow<'tcx>) -> bool) {
        for (_, tos) in self.edges.iter_mut() {
            tos.retain(|arrow| !f(arrow));
        }
    }

    /// Compute the set of reachable instances.
    fn reachable_instances(&self) -> IndexSet<Instance<'tcx>> {
        let mut todo: IndexSet<_> = self
            .roots
            .iter()
            .filter_map(|root| root.opt_instance())
            .cloned()
            .collect();

        let mut visited = IndexSet::new();

        loop {
            let Some(instance_from) = todo.pop() else {
                break;
            };

            if !visited.insert(instance_from) {
                continue;
            }

            if let Some(edges) = self.edges.get(&instance_from) {
                for edge in edges {
                    if let Some(instance_to) = edge.opt_instance()
                        && !visited.contains(instance_to)
                    {
                        todo.insert(*instance_to);
                    }
                }
            }
        }

        visited
    }

    /// Prune all nodes except those reachable from the supplied list of roots.
    pub fn prune_for_roots(mut self, roots: impl Iterator<Item = Instance<'tcx>>, tcx: TyCtxt<'tcx>) -> Self {
        self.roots = roots
            .filter_map(|root| instance_to_root(root, tcx).filter(|root| self.roots.contains(root)))
            .collect();

        let reachable = self.reachable_instances();
        self.edges.retain(|from, _| reachable.contains(from));

        self
    }
}

/// Helper function to construct an [Arrow] from an [Instance], but only if it is a local node.
fn instance_to_root<'tcx>(instance: Instance<'tcx>, tcx: TyCtxt<'tcx>) -> Option<Arrow<'tcx>> {
    // Only collect local root nodes.
    // This excludes tcx.lang_items().start_fn(), which is never local.
    let Some(root_node) = instance.def_id().as_local() else {
        return None;
    };

    let hir_id = tcx.local_def_id_to_hir_id(root_node);
    let span = tcx.hir_span(hir_id);

    Some(Arrow {
        target: ArrowTarget::Entrypoint(instance),
        span,
        hir_id: Some(hir_id),
    })
}
