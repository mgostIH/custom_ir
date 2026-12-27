//! Bidirectional indexes over the plan's complete (including hidden sites)
//! accounting ledger. PC keys include architectural context, not just an RVA.
use std::collections::BTreeMap;

use ir_analysis::CanonicalBody;
use ir_core::{
    ast::{Operand, ValueId},
    provenance::{Address, Site},
    verified::DefSite,
};

use super::{DecompNode, NodeId, NodeKind, PlanDisposition};

#[derive(Debug, Default, PartialEq, Eq)]
pub struct NodeOrigins {
    pub sites: Vec<Site>,
    pub values: Vec<ValueId>,
    pub pcs: Vec<Address>,
}

#[derive(Debug)]
pub(super) struct Accounting {
    pub(super) statement: NodeId,
    pub(super) disposition: PlanDisposition,
    pub(super) nodes: Vec<NodeId>,
}

#[derive(Debug)]
pub struct ProvenanceMap {
    pub(super) origins: Vec<NodeOrigins>,
    pub(super) sites: BTreeMap<Site, Accounting>,
    pub(super) values: BTreeMap<ValueId, Vec<NodeId>>,
    pub(super) pcs: BTreeMap<Address, Vec<NodeId>>,
}

impl ProvenanceMap {
    pub fn origins(&self, node: NodeId) -> Option<&NodeOrigins> {
        self.origins.get(node.0)
    }
    pub fn disposition(&self, site: Site) -> Option<PlanDisposition> {
        self.sites.get(&site).map(|row| row.disposition)
    }
    /// Unique semantic owner, distinct from all its presentation uses.
    pub fn statement(&self, site: Site) -> Option<NodeId> {
        self.sites.get(&site).map(|row| row.statement)
    }
    pub fn for_site(&self, site: Site) -> &[NodeId] {
        self.sites.get(&site).map_or(&[], |row| &row.nodes)
    }
    pub fn for_value(&self, value: ValueId) -> &[NodeId] {
        self.values.get(&value).map_or(&[], Vec::as_slice)
    }
    pub fn for_pc(&self, pc: Address) -> &[NodeId] {
        self.pcs.get(&pc).map_or(&[], Vec::as_slice)
    }

    pub(super) fn build(
        owner: &CanonicalBody,
        nodes: &[DecompNode],
        disposition: impl Fn(Site) -> PlanDisposition,
    ) -> Self {
        let body = owner.function();
        let mut origins: Vec<_> = (0..nodes.len()).map(|_| NodeOrigins::default()).collect();
        let mut sites = BTreeMap::new();
        for (i, node) in nodes.iter().enumerate() {
            let Some(site) = node.site() else { continue };
            sites.insert(
                site,
                Accounting {
                    statement: NodeId(i),
                    disposition: disposition(site),
                    nodes: Vec::new(),
                },
            );
            origins[i].sites.push(site);
            origins[node.parent.expect("site in block").0]
                .sites
                .push(site);
        }
        // A block starts with all its own sites. Visiting the same adjacency
        // from blocks and statements also carries cross-block folds to both.
        let mut folded_into = BTreeMap::<Site, Vec<Site>>::new();
        for (&site, row) in &sites {
            match row.disposition {
                PlanDisposition::FoldedInto(target) => {
                    folded_into.entry(target).or_default().push(site);
                }
                PlanDisposition::InlineGuard { trap_block } => {
                    // The trap term folds into this guard, but snapshot writes
                    // and callbacks have their own (non-folded) ledger rows.
                    for index in 0..body.blocks[trap_block.0 as usize].insts.len() {
                        let source = Site::Inst(trap_block, index);
                        if !matches!(sites[&source].disposition, PlanDisposition::Elided(_)) {
                            folded_into.entry(site).or_default().push(source);
                        }
                    }
                }
                PlanDisposition::Printed
                | PlanDisposition::Elided(_)
                | PlanDisposition::Summarized(_)
                | PlanDisposition::PreservedFallback => {}
            }
        }
        let mut values = BTreeMap::<_, Vec<_>>::new();
        let mut pcs = BTreeMap::<_, Vec<_>>::new();
        let mut visited = vec![usize::MAX; nodes.len()];
        for (i, (node, origin)) in nodes.iter().zip(&mut origins).enumerate() {
            let id = NodeId(i);
            match node.kind {
                NodeKind::Function { .. } => origin.values.extend(body.params.iter().map(|p| p.id)),
                NodeKind::Block { block, .. } => origin
                    .values
                    .extend(body.blocks[block.0 as usize].params.iter().map(|p| p.id)),
                NodeKind::Statement { .. }
                | NodeKind::Transfer { .. }
                | NodeKind::Loop { .. }
                | NodeKind::Labels { .. } => {}
            }
            let mut cursor = 0;
            while let Some(&site) = origin.sites.get(cursor) {
                cursor += 1;
                let row = sites.get_mut(&site).expect("ledger covers all sites");
                let marker = &mut visited[row.statement.0];
                if *marker == i {
                    continue;
                }
                *marker = i;
                row.nodes.push(id);
                if let Some(folds) = folded_into.get(&site) {
                    origin.sites.extend_from_slice(folds);
                }
                if let Some(bundle) = owner.lookup_provenance(site) {
                    origin.pcs.extend(bundle.iter().map(|src| src.address));
                }
                let use_operand = |arg: &Operand| {
                    if let Operand::Value(value) = arg {
                        origin.values.push(*value);
                        // FoldedInto records only the first use. Follow every
                        // additional SSA consumer through the same worklist.
                        if let Some(DefSite::InstResult { block, inst }) =
                            owner.verified().value_def(*value).map(|def| def.site)
                            && matches!(
                                sites[&Site::Inst(block, inst)].disposition,
                                PlanDisposition::FoldedInto(_)
                            )
                        {
                            origin.sites.push(Site::Inst(block, inst));
                        }
                    }
                };
                match site {
                    Site::Inst(block, index) => {
                        let inst = &body.blocks[block.0 as usize].insts[index];
                        inst.args.iter().for_each(use_operand);
                        origin.values.extend(inst.results.iter().map(|p| p.id));
                    }
                    Site::Term(block) => body.blocks[block.0 as usize]
                        .term
                        .visit_operands(use_operand),
                }
            }
            origin.sites.sort_unstable();
            origin.sites.dedup();
            origin.values.sort_unstable();
            origin.values.dedup();
            origin.pcs.sort_unstable();
            origin.pcs.dedup();
            for &value in &origin.values {
                values.entry(value).or_default().push(id);
            }
            for &pc in &origin.pcs {
                pcs.entry(pc).or_default().push(id);
            }
        }
        Self {
            origins,
            sites,
            values,
            pcs,
        }
    }
}
