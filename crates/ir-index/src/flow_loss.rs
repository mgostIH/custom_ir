//! Named frontiers for inspection; positional fields on the V26 wire.
use crate::{Completeness, FunctionSummary, IndirectRecord, Pc, SiteKind};
use ir_analysis::codeptr::flow::{At, Base, Blocker};
use serde::{Deserialize, Serialize};

/// Retain the first frontiers in deterministic inventory order.
pub(crate) const MAX_PER_FUNCTION: usize = 1024;

// Declare the inspection schema and compact row in one place. The archive
// carries no nested JSON text and the query path never reparses a frontier.
macro_rules! frontier {
    ($( $(#[$attr:meta])* $field:ident: $ty:ty, )*) => {
        #[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
        #[serde(deny_unknown_fields)]
        pub struct FlowLoss { $( $(#[$attr])* pub $field: $ty, )* }

        pub(super) fn serialize<S: serde::Serializer>(losses: &[FlowLoss], s: S) -> Result<S::Ok, S::Error> {
            s.collect_seq(losses.iter().map(|l| ($(&l.$field,)*)))
        }

        pub(super) fn deserialize<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Vec<FlowLoss>, D::Error> {
            use serde::de::{Error, SeqAccess, Visitor};
            struct Losses;
            impl<'de> Visitor<'de> for Losses {
                type Value = Vec<FlowLoss>;
                fn expecting(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { out.write_str("bounded flow frontiers") }
                fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                    let mut losses = Vec::new();
                    while let Some(($($field,)*)) = seq.next_element()? {
                        if losses.len() == MAX_PER_FUNCTION { return Err(A::Error::custom("too many flow frontiers")); }
                        losses.push(FlowLoss { $($field,)* });
                    }
                    Ok(losses)
                }
            }
            d.deserialize_seq(Losses)
        }
    }
}

frontier! {
    source: Option<Pc>,
    block: Option<u32>,
    kind: SiteKind,
    blocker: Blocker,
    owner: Pc,
    at_block: Option<u32>,
    instruction: Option<usize>,
    receiver: Option<String>,
    field: Option<i64>,
    publications: usize,
    coordinate: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    callee: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    store: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stack_interval: Option<(i64, i64)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    budget: Option<String>,
}

/// Require an unambiguous one-to-one subsequence of the open inventory.
/// Source-only folded sites have no block; their PC remains part of the key.
pub(super) fn valid_inventory(row: &FunctionSummary) -> bool {
    if row.flow_losses.is_empty() { return true; }
    if row.flow_losses.len() > MAX_PER_FUNCTION { return false; }
    let mut keys = std::collections::BTreeMap::new();
    for (index, loss) in row.flow_losses.iter().enumerate() {
        if !loss.valid(row) || keys.insert((loss.source, loss.block, loss.kind), index).is_some() { return false; }
    }
    let mut next = 0;
    for site in row.indirect_sites.iter().flatten() {
        if let Some(&index) = keys.get(&(site.source, site.block, site.kind)) {
            if index != next || site.completeness != Completeness::Open { return false; }
            next += 1;
        }
    }
    next == row.flow_losses.len()
}

impl FlowLoss {
    pub(crate) fn new(row: &IndirectRecord, owner: Pc, blocker: Blocker) -> Self {
        Self { source: row.source, block: row.block, kind: row.kind, owner, blocker,
            callee: None, store: None, stack_interval: None, budget: None,
            at_block: row.block, instruction: None, receiver: None, field: None, publications: 0, coordinate: row.location }
    }

    pub(crate) fn limited(row: &IndirectRecord, owner: Pc, tag: &str) -> Self {
        let mut loss = Self::new(row, owner, Blocker::BudgetExhausted);
        loss.budget = Some(tag.to_owned());
        loss
    }

    pub(crate) fn point(&mut self, at: At, base: Option<Base>) {
        self.at_block = Some(at.block.0);
        self.instruction = (at.index != usize::MAX).then_some(at.index);
        self.receiver = base.map(|base| match base {
            Base::Entry(r) => format!("entry:r{}", r.0),
            Base::Result(b, r) => format!("result:bb{}:r{}", b.0, r.0),
            Base::Load(p) => format!("load:bb{}:{}", p.block.0, p.index),
            Base::Static(cell) => format!("static:{cell:#x}"),
        });
    }

    fn valid(&self, row: &FunctionSummary) -> bool {
        (self.blocker == Blocker::BudgetExhausted) == self.budget.is_some()
            && self.budget.as_deref().is_none_or(|tag| matches!(tag,
                "work" | "image_work" | "join_work" | "blocks_limit" | "member_tables" | "providers" | "indexed_stores"
                | "call_depth" | "field_depth" | "forwarding_depth" | "operand_depth" | "slice_fuel"
                | "parameter_queue" | "register_queue" | "stack_search" | "edge_cap" | "target_edge_cap"
                | "writer_cap" | "site_writers_cap" | "leaf_cap"))
            && (self.instruction.is_none() || self.at_block.is_some())
            && (self.owner != row.entry || self.within(row))
            && self.stack_interval.is_none_or(|(lo, hi)| lo < hi)
    }

    pub(super) fn within(&self, owner: &FunctionSummary) -> bool {
        self.at_block.is_none_or(|b| b < owner.blocks) && self.instruction.is_none_or(|i| i < owner.ops as usize)
    }

    fn matches(&self, row: &IndirectRecord) -> bool {
        (self.source, self.block, self.kind) == (row.source, row.block, row.kind)
    }

    pub fn for_site<'a>(row: &IndirectRecord, losses: &'a [Self]) -> Option<&'a Self> {
        losses.iter().find(|loss| loss.matches(row))
    }
}
