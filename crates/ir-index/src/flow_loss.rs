//! Optional per-site derivations in the existing V20 diagnostic stream.
use crate::{IndirectRecord, Pc, SiteKind};
use ir_analysis::codeptr::flow::{At, Base, Blocker};
use serde::{Deserialize, Serialize};

pub(crate) const PREFIX: &str = "value-flow-open ";
/// Retain the first frontiers in deterministic inventory order.
pub(crate) const MAX_PER_FUNCTION: usize = 1024;

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FlowLoss {
    pub source: Option<Pc>,
    pub block: Option<u32>,
    pub kind: SiteKind,
    pub blocker: Blocker,
    pub owner: Pc,
    pub at_block: Option<u32>,
    pub instruction: Option<usize>,
    pub receiver: Option<String>,
    pub field: Option<i64>,
    pub publications: usize,
    pub coordinate: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub callee: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub store: Option<Pc>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stack_interval: Option<(i64, i64)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub budget: Option<String>,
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

    pub(crate) fn encode(&self) -> String {
        debug_assert_eq!(self.blocker == Blocker::BudgetExhausted, self.budget.is_some());
        format!("{PREFIX}{}", serde_json::to_string(self).expect("bounded scalar fields"))
    }

    pub(crate) fn parse(line: &str) -> Option<Self> {
        serde_json::from_str(line.strip_prefix(PREFIX)?).ok()
    }

    pub fn for_site(row: &IndirectRecord, diagnostics: &[String]) -> Option<Self> {
        diagnostics.iter().filter_map(|line| Self::parse(line))
            .find(|loss| (loss.source, loss.block, loss.kind) == (row.source, row.block, row.kind))
    }
}
