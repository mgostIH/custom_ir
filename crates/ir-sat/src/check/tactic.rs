//! Search has no solver handle and cannot construct induction::CheckedClaim.
//! Even a recurrence recovered by value analysis is only a source of hypotheses.
use std::{cell::RefCell, collections::{BTreeMap, BTreeSet, HashMap}};

use ir_analysis::stride::Induction;
use ir_core::ast::{Binary, BlockId, Function, Op, Operand, RegId, Term, ValueId, Width};

use super::{Atom, Cmp, Rhs, Scope, constant_bits};

/// One request's deterministic proof trace. Never consulted when deciding a goal.
#[derive(Default)]
pub struct Synthesis(RefCell<Vec<Step>>);

impl Synthesis {
    pub fn take(&self) -> Vec<Step> { self.0.take() }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GoalKind {
    Reach,
    Assert,
    Bounds,
}

impl GoalKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Reach => "reach",
            Self::Assert => "assert",
            Self::Bounds => "bounds",
        }
    }
}

impl std::fmt::Display for GoalKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TacticKind {
    EntryReplay,
    Houdini,
    GoalRecurrence,
}

impl TacticKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::EntryReplay => "entry_replay",
            Self::Houdini => "houdini",
            Self::GoalRecurrence => "goal_recurrence",
        }
    }
}

impl std::fmt::Display for TacticKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TacticOutcome {
    Unknown,
    CheckedProjection,
    InductiveModel,
    Witnessed,
    NotReproduced,
    Proved,
}

impl TacticOutcome {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Unknown => "unknown",
            Self::CheckedProjection => "checked_projection",
            Self::InductiveModel => "inductive_model",
            Self::Witnessed => "witnessed",
            Self::NotReproduced => "not_reproduced",
            Self::Proved => "proved",
        }
    }
}

impl std::fmt::Display for TacticOutcome {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct Step {
    pub at: BlockId,
    pub goal: GoalKind,
    pub operands: usize,
    pub tactic: TacticKind,
    pub budget: (usize, u64),
    pub cost: (usize, u64),
    pub outcome: TacticOutcome,
    pub contributed: bool,
    pub invariants: Vec<String>,
}

#[derive(Clone, Copy)]
pub(super) enum Kind<'a> {
    Reach,
    Assert(&'a [Vec<Atom<'a>>]),
    Bounds,
}

#[derive(Clone, Copy)]
pub(super) struct Goal<'a> {
    pub at: BlockId,
    pub outputs: &'a [&'a Operand],
    pub kind: Kind<'a>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Tactic { Replay, Houdini, Recurrence }

/// Capture the allowance before solving: a backend can charge the last
/// term past the tick limit, after which `remaining()` saturates at zero.
#[derive(Clone, Copy)]
pub(super) struct Start {
    pub work: (usize, u64),
    allowance: (usize, u64),
}

impl Start {
    pub(super) fn snapshot(scope: &Scope<'_, '_>) -> Self {
        let limits = scope.limits();
        let (calls, ticks) = scope.budget.map_or((usize::MAX, u64::MAX), |b| b.remaining());
        Self {
            work: scope.budget.map_or((0, 0), |b| b.work()),
            allowance: (calls.min(limits.max_calls), ticks.min(limits.max_ticks)),
        }
    }
}

impl Goal<'_> {
    pub(super) fn record(self, scope: &Scope<'_, '_>, tactic: Tactic, before: Start,
        outcome: TacticOutcome, contributed: bool, invariants: Vec<String>) {
        let Some(trace) = scope.synthesis else { return };
        let (calls, ticks) = scope.budget.map_or((0, 0), |b| b.work());
        trace.0.borrow_mut().push(Step {
            at: self.at, operands: self.outputs.len(),
            goal: match self.kind { Kind::Reach => GoalKind::Reach, Kind::Assert(_) => GoalKind::Assert, Kind::Bounds => GoalKind::Bounds },
            tactic: match tactic { Tactic::Replay => TacticKind::EntryReplay, Tactic::Houdini => TacticKind::Houdini, Tactic::Recurrence => TacticKind::GoalRecurrence },
            budget: before.allowance, cost: (calls - before.work.0, ticks - before.work.1), outcome, contributed, invariants,
        });
    }
}

/// Constants inherit the width of the corresponding lane, never the host width.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Word { Value(ValueId), Literal(u64) }

impl From<&Operand> for Word {
    fn from(op: &Operand) -> Self {
        match op { Operand::Imm(bits) => Self::Literal(bits.low_u64()), Operand::Value(id) => Self::Value(*id) }
    }
}

impl std::fmt::Display for Word {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self { Self::Literal(n) => write!(f, "{n:#x}"), Self::Value(id) => write!(f, "%{}", id.0) }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Premise {
    Preserve(RegId, ValueId),
    Compare(ValueId, Cmp, Word),
    Scale(ValueId, ValueId),
    Aligned(ValueId, Word, u64, u64),
    Affine { p: ValueId, base: Word, offset: u64, stride: i64, i: ValueId, first: Word },
    Product { n: Word, q: ValueId, d: Word, r: ValueId },
    Span { p: ValueId, base: Word, stride: i64, i: ValueId, limit: Word },
}

/// Follow definitions through block arguments and include controlling predicates.
/// This is relevance, not feasibility: every incoming edge is still verified.
fn demand(f: &Function, goal: Goal<'_>) -> BTreeSet<ValueId> {
    let mut defs: HashMap<ValueId, Vec<ValueId>> = HashMap::new();
    let mut work = Vec::new();
    let id = |op: &Operand| match op { Operand::Value(v) => Some(*v), Operand::Imm(_) => None };
    work.extend(goal.outputs.iter().filter_map(|op| id(op)));
    for block in &f.blocks {
        if let Term::BranchIf { cond, .. } = &block.term { work.extend(id(cond)); }
        for inst in &block.insts {
            for result in &inst.results {
                defs.entry(result.id).or_default().extend(inst.args.iter().filter_map(id));
            }
        }
        for edge in block.term.edges() {
            for (p, arg) in f.blocks[edge.block.0 as usize].params.iter().zip(&edge.args) {
                if let Some(v) = id(arg) { defs.entry(p.id).or_default().push(v); }
            }
        }
    }
    let mut needed = BTreeSet::new();
    while let Some(v) = work.pop() {
        if needed.insert(v) && let Some(inputs) = defs.get(&v) { work.extend(inputs); }
    }
    needed
}

pub(super) struct Search<'a> {
    needed: BTreeSet<ValueId>,
    widths: &'a HashMap<ValueId, Width>,
    recurrences: &'a [Induction],
    function: &'a Function,
    facts: &'a ir_analysis::value::ValueAnalysis,
    kind: Kind<'a>,
}

impl<'a> Search<'a> {
    pub(super) fn new(scope: &'a Scope<'_, '_>, goal: Goal<'a>, widths: &'a HashMap<ValueId, Width>, recurrences: &'a [Induction]) -> Self {
        let function = scope.function();
        Self { needed: demand(function, goal), function, facts: scope.facts(), widths, recurrences, kind: goal.kind }
    }

    /// Structural interning is local to this subject and cut. The verifier uses
    /// the same dense slot on every segment, including after a premise is dropped.
    pub(super) fn propose(&self, cut: BlockId, max: usize) -> BTreeSet<Premise> {
        let f = self.function;
        let header = cut.0 as usize;
        let params = &f.blocks[header].params;
        let mut pool = BTreeSet::new();
        let mut work = max.saturating_mul(16);
        macro_rules! propose {
            ($p:expr) => {{
                if work == 0 || pool.len() >= max { return pool; }
                work -= 1;
                pool.insert($p);
            }};
        }
        // Each goal atom is a separate proposal, even under disjunction. Never
        // assume an arm holds: a failed initiation or step discards it.
        if let Kind::Assert(clauses) = self.kind {
            for (left, cmp, rhs) in clauses.iter().flatten() {
                let Operand::Value(id) = **left else { continue };
                if !params.iter().any(|p| p.id == id) { continue; }
                let right = match rhs {
                    Rhs::Value(op) => Word::from(*op),
                    Rhs::Constant(n) => Word::Literal(constant_bits(n, self.widths[&id]).low_u64()),
                };
                propose!(Premise::Compare(id, *cmp, right));
            }
        }
        let mut limits = BTreeMap::<ValueId, BTreeSet<Word>>::new();
        let mut differences = BTreeMap::new();
        let mut initial = BTreeMap::new();
        let mut updates = Vec::new();
        for (src, block) in f.blocks.iter().enumerate() {
            for inst in &block.insts {
                if let Op::ReadReg(r, _) = inst.op && self.needed.contains(&inst.results[0].id) {
                    propose!(Premise::Preserve(r, inst.results[0].id));
                }
                if let Op::Binary(Binary::Shl) = inst.op
                    && let [Operand::Imm(one), Operand::Value(k)] = inst.args.as_slice()
                    && one.low_u64() == 1 && one.width() == self.widths[k]
                    && self.needed.contains(&inst.results[0].id) {
                    propose!(Premise::Scale(inst.results[0].id, *k));
                }
                if let Op::Binary(b) = inst.op && b.is_comparison() {
                    for (left, right) in [(0, 1), (1, 0)] {
                        if let Operand::Value(a) = inst.args[left] {
                            limits.entry(a).or_default().insert(Word::from(&inst.args[right]));
                        }
                    }
                }
                if let Op::Binary(Binary::Sub) = inst.op && let Operand::Value(a) = inst.args[0] {
                    differences.insert(inst.results[0].id, (a, Word::from(&inst.args[1])));
                }
            }
            for edge in block.term.edges().filter(|e| e.block == cut) {
                let recurrent = self.facts.dominates(header, src);
                for (p, op) in params.iter().zip(&edge.args) {
                    if !self.needed.contains(&p.id) { continue; }
                    if !recurrent {
                        let base = Word::from(op);
                        initial.insert(p.id, base);
                        propose!(Premise::Compare(p.id, Cmp::Eq, base));
                    } else if let Operand::Value(next) = op {
                        updates.push((p.id, *next));
                        // Narrowing on the backedge (including a lifted zero-extension).
                        if let Some((_, hi)) = self.facts.operand(BlockId(src as u32), op).and_then(|v| v.unsigned())
                            && hi < u64::MAX >> (64 - p.width.bits()) {
                            propose!(Premise::Compare(p.id, Cmp::Ule, Word::Literal(hi)));
                        }
                    }
                }
            }
        }
        for p in params.iter().filter(|p| self.needed.contains(&p.id)) {
            for &bound in limits.get(&p.id).into_iter().flatten() {
                if let Word::Value(n) = bound && self.widths[&n] == p.width {
                    for cmp in [Cmp::Ule, Cmp::Ult] {
                        propose!(Premise::Compare(p.id, cmp, Word::Value(n)));
                        propose!(Premise::Compare(n, cmp, Word::Value(p.id)));
                    }
                }
            }
        }
        let lanes = || self.recurrences.iter().filter(|r| r.header == cut && self.needed.contains(&r.variable));
        for p in lanes() {
            let base = Word::from(&p.initial);
            let low = p.step.unsigned_abs().trailing_zeros();
            if low > 0 && low < 64 {
                propose!(Premise::Aligned(p.variable, base, p.offset as u64, (1u64 << low) - 1));
            }
            for counter in lanes().filter(|i| i.variable != p.variable && i.step == 1 && self.widths[&p.variable] == self.widths[&i.variable]) {
                let i = counter.variable;
                let first = Word::from(&counter.initial);
                let offset = p.offset.wrapping_sub(p.step.wrapping_mul(counter.offset)) as u64;
                propose!(Premise::Affine { p: p.variable, base, offset, stride: p.step, i, first });
                if p.step > 0 && offset == 0 && first == Word::Literal(0) {
                    for &limit in limits.get(&i).into_iter().flatten() {
                        propose!(Premise::Span { p: p.variable, base, stride: p.step, i, limit });
                    }
                }
            }
        }
        // r' = r - d, q' = q + 1. No division, positivity or progress assumption.
        for (r, next) in updates {
            let Some(&(old, d)) = differences.get(&next) else { continue };
            let Some(&n) = initial.get(&r) else { continue };
            if old != r { continue; }
            for q in lanes().filter(|q| q.step == 1 && self.widths[&q.variable] == self.widths[&r]) {
                if initial.get(&q.variable) == Some(&Word::Literal(0)) {
                    propose!(Premise::Product { n, q: q.variable, d, r });
                }
            }
        }
        pool
    }
}
