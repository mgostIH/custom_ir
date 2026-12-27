//! Bidirectional indexes over the plan's complete (including hidden sites)
//! accounting ledger. PC keys include architectural context, not just an RVA.
use std::collections::BTreeMap;

use ir_core::{
    ast::{Operand, ValueId},
    provenance::{Address, Site},
};

use super::{DecompNode, NodeId, NodeKind, PlanDisposition, plan::PseudoPlan};

#[derive(Debug, Default)]
pub struct NodeOrigins {
    pub sites: Vec<Site>,
    pub values: Vec<ValueId>,
    pub pcs: Vec<Address>,
}

#[derive(Debug)]
struct Accounting {
    statement: NodeId,
    disposition: PlanDisposition,
    nodes: Vec<NodeId>,
}

#[derive(Debug)]
pub struct ProvenanceMap {
    origins: Vec<NodeOrigins>,
    sites: BTreeMap<Site, Accounting>,
    values: BTreeMap<ValueId, Vec<NodeId>>,
    pcs: BTreeMap<Address, Vec<NodeId>>,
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

    pub(super) fn build(plan: &PseudoPlan<'_>, nodes: &[DecompNode]) -> Self {
        let mut origins: Vec<_> = (0..nodes.len()).map(|_| NodeOrigins::default()).collect();
        let mut sites = BTreeMap::new();
        for (i, node) in nodes.iter().enumerate() {
            let Some(site) = node.site() else { continue };
            let disposition = match site {
                Site::Inst(b, j) => plan.statements[b.0 as usize][j].disposition,
                Site::Term(b) => plan.terms[b.0 as usize],
            };
            sites.insert(
                site,
                Accounting {
                    statement: NodeId(i),
                    disposition,
                    nodes: Vec::new(),
                },
            );
            origins[i].sites.push(site);
            origins[node.parent.expect("site in block").0]
                .sites
                .push(site);
        }
        // FoldedInto names only the first witness. Include other consumers of
        // that SSA result as well as folds not represented by data operands
        // (e.g. an inline trap or a call's register preparation).
        for (&site, row) in &sites {
            if let PlanDisposition::FoldedInto(target) = row.disposition {
                origins[sites[&target].statement.0].sites.push(site);
            }
        }
        let mut values = BTreeMap::<_, Vec<_>>::new();
        let mut pcs = BTreeMap::<_, Vec<_>>::new();
        let mut visited = vec![usize::MAX; nodes.len()];
        for (i, (node, origin)) in nodes.iter().zip(&mut origins).enumerate() {
            let id = NodeId(i);
            match node.kind {
                NodeKind::Function { .. } => {
                    origin.values.extend(plan.body.params.iter().map(|p| p.id))
                }
                NodeKind::Block { block, .. } => origin.values.extend(
                    plan.body.blocks[block.0 as usize]
                        .params
                        .iter()
                        .map(|p| p.id),
                ),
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
                if let Some(bundle) = plan
                    .annotations
                    .provenance
                    .and_then(|table| table.get(&site))
                {
                    origin.pcs.extend(bundle.iter().map(|src| src.address));
                }
                let use_operand = |arg: &Operand| {
                    if let Operand::Value(value) = arg {
                        origin.values.push(*value);
                        if let Some(def) = plan.values.def(arg)
                            && matches!(
                                sites[&def.site].disposition,
                                PlanDisposition::FoldedInto(_)
                            )
                        {
                            origin.sites.push(def.site);
                        }
                    }
                };
                match site {
                    Site::Inst(block, index) => {
                        let inst = plan.statements[block.0 as usize][index].inst;
                        inst.args.iter().for_each(use_operand);
                        origin.values.extend(inst.results.iter().map(|p| p.id));
                    }
                    Site::Term(block) => plan.body.blocks[block.0 as usize]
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
