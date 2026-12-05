//! Houdini synthesis of conjunctive loop invariants: generic candidate clauses over
//! the values at each cut point, pruned by concrete runs, then by the inductive
//! checker until the conjunction is inductive.
//!
//! Concrete runs of the binary in the IR interpreter record the states at each cut
//! point. A clause false in any recorded state is discarded without a solver call.
//! The survivors are checked as one conjunction with the user's annotations: every
//! initiation or consecution failure comes with a concretely replayed arrival state,
//! and the clauses false there are dropped. Each round drops at least one clause or
//! tries another measure, within a round budget. A user clause, measure or split is
//! never changed: when the arrival falsifies only user clauses, the failure is the
//! verdict. At cut points without a user measure, a measure is then sought among cut
//! values (and their complements) that fall between consecutive recorded visits,
//! widened to the common measure width. Every proof is the inductive checker's of the
//! returned annotations: synthesis only proposes.

use std::{cell::Cell, collections::{BTreeMap, BTreeSet}};

use ir_core::ast::{Bits, Function};

use super::{Plan, concrete_args, prove, successors};
use crate::frontier::{back_edge, rpo_ranks};
use crate::spec::{
    Case, Contract, CutState, CutValue, ExactLimits, LoopAnnotation, Measure, Obligation, Predicate, StepReplay,
    Verdict,
    native::{cut_trace, sample_cases},
};

/// Bounds of one synthesis.
#[derive(Clone, Copy, Debug)]
pub struct HoudiniOptions {
    /// Concrete runs from sampled entry states.
    pub runs: usize,
    /// Cut point visits recorded per run.
    pub max_visits: usize,
    /// Interpreter blocks per run.
    pub block_budget: u64,
    pub seed: u64,
    /// Inductive checks (each drops clauses or tries a measure); 0 is refused.
    pub max_rounds: usize,
    /// Candidate clauses kept per cut point after the concrete runs (simplest first).
    pub max_clauses: usize,
}

/// Candidate clauses evaluated per cut point, per kept clause allowed.
const GENERATION_WORK: usize = 4096;

impl Default for HoudiniOptions {
    fn default() -> Self {
        Self { runs: 48, max_visits: 256, block_budget: 1 << 16, seed: 0x5eed_cafe, max_rounds: 64, max_clauses: 1024 }
    }
}

#[derive(Clone, Debug, Default)]
pub struct HoudiniStats {
    /// Cut point states the concrete runs recorded.
    pub cut_states: usize,
    /// Candidate clauses evaluated, true in every run (up to
    /// [`HoudiniOptions::max_clauses`]), and true but past that limit (not kept).
    pub generated: usize,
    pub after_runs: usize,
    pub truncated: usize,
    /// Cut points whose candidate generation stopped at its work bound.
    pub capped_cuts: usize,
    /// Clauses dropped by checker witnesses, and kept in the result.
    pub dropped: usize,
    pub kept: usize,
    /// Inductive checks run, and measures tried.
    pub rounds: usize,
    pub measures: usize,
}

/// The outcome: the last check's verdict, the annotations it checked (the user's plus
/// the synthesized clauses and measure) and the kept clauses per cut point, readable:
/// `r4` is a register at the cut point, `p0` its block's first parameter, `r4@entry`
/// the entry value.
#[derive(Debug)]
pub struct Synthesis {
    pub verdict: Verdict,
    pub loops: Vec<LoopAnnotation>,
    pub clauses: BTreeMap<usize, Vec<String>>,
    pub stats: HoudiniStats,
}

/// A candidate clause over the indices of a cut point's values.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Clause {
    Const(usize, u64),
    Nonzero(usize),
    Power(usize),
    Equal(usize, usize),
    /// `a == |b|` (`b` signed).
    Abs(usize, usize),
    /// `a == b + c` for a constant `c`.
    Offset(usize, usize, u64),
    AtMost(usize, u64),
    AtLeast(usize, u64),
    /// `a <= b` or `a < b`, signed or unsigned.
    Order { a: usize, b: usize, strict: bool, signed: bool },
    /// `a == b << ctz(c)`.
    Shifted(usize, usize, usize),
    Sum(usize, usize, usize),
    Xor(usize, usize, usize),
}

/// One value at a cut point: where it comes from, its width, and whether it is part
/// of the state (registers and parameters) or an entry value.
#[derive(Clone, Copy)]
struct Value {
    source: CutValue,
    width: u16,
    state: bool,
}

fn mask(width: u16) -> u64 {
    if width >= 64 { u64::MAX } else { (1u64 << width) - 1 }
}

fn signed(v: u64, width: u16) -> i64 {
    let shift = 64 - u32::from(width);
    ((v << shift) as i64) >> shift
}

impl Clause {
    fn holds(self, v: &[u64], values: &[Value]) -> bool {
        let m = |i: usize| mask(values[i].width);
        match self {
            Clause::Const(a, c) => v[a] == c,
            Clause::Nonzero(a) => v[a] != 0,
            Clause::Power(a) => v[a] != 0 && v[a] & (v[a] - 1) == 0,
            Clause::Equal(a, b) => v[a] == v[b],
            Clause::Abs(a, b) => v[a] == signed(v[b], values[b].width).unsigned_abs() & m(a),
            Clause::Offset(a, b, c) => v[a] == v[b].wrapping_add(c) & m(a),
            Clause::AtMost(a, c) => v[a] <= c,
            Clause::AtLeast(a, c) => v[a] >= c,
            Clause::Order { a, b, strict, signed: false } => if strict { v[a] < v[b] } else { v[a] <= v[b] },
            Clause::Order { a, b, strict, signed: true } => {
                let (x, y) = (signed(v[a], values[a].width), signed(v[b], values[b].width));
                if strict { x < y } else { x <= y }
            }
            Clause::Shifted(a, b, c) => {
                // `ctz 0` is the width, and a shift by the width or more yields zero.
                let k = v[c].trailing_zeros();
                if k < u32::from(values[a].width) { v[a] == (v[b] << k) & m(a) } else { v[a] == 0 }
            }
            Clause::Sum(a, b, c) => v[a] == v[b].wrapping_add(v[c]) & m(a),
            Clause::Xor(a, b, c) => v[a] == v[b] ^ v[c],
        }
    }

    fn operands(self) -> Vec<usize> {
        match self {
            Clause::Const(a, _) | Clause::Nonzero(a) | Clause::Power(a) | Clause::AtMost(a, _) | Clause::AtLeast(a, _) => {
                vec![a]
            }
            Clause::Equal(a, b) | Clause::Abs(a, b) | Clause::Offset(a, b, _) | Clause::Order { a, b, .. } => vec![a, b],
            Clause::Shifted(a, b, c) | Clause::Sum(a, b, c) | Clause::Xor(a, b, c) => vec![a, b, c],
        }
    }

    /// The clause over value names (`r4`, `p0` for a block parameter, `r4@entry`).
    fn describe(self, values: &[Value]) -> String {
        let name = |i: usize| match values[i].source {
            CutValue::Register(reg) => format!("r{}", reg.0),
            CutValue::Param(index) => format!("p{index}"),
            CutValue::Entry(reg) => format!("r{}@entry", reg.0),
            CutValue::Memory(word) => format!("[{:#x}]", word.address),
            CutValue::EntryMemory(word) => format!("[{:#x}]@entry", word.address),
        };
        let w = |i: usize| values[i].width;
        match self {
            Clause::Const(a, c) => format!("{} == {c:#x}", name(a)),
            Clause::Nonzero(a) => format!("{} != 0", name(a)),
            Clause::Power(a) => format!("{} is a power of two", name(a)),
            Clause::Equal(a, b) => format!("{} == {}", name(a), name(b)),
            Clause::Abs(a, b) => format!("{} == |{}|", name(a), name(b)),
            Clause::Offset(a, b, c) => {
                let negative = signed(c, w(a));
                if negative < 0 { format!("{} == {} - {:#x}", name(a), name(b), negative.unsigned_abs()) } else { format!("{} == {} + {c:#x}", name(a), name(b)) }
            }
            Clause::AtMost(a, c) => format!("{} <=u {c:#x}", name(a)),
            Clause::AtLeast(a, c) => format!("{} >=u {c:#x}", name(a)),
            Clause::Order { a, b, strict, signed } => {
                format!("{} {}{} {}", name(a), if strict { "<" } else { "<=" }, if signed { "s" } else { "u" }, name(b))
            }
            Clause::Shifted(a, b, c) => format!("{} == {} << ctz({})", name(a), name(b), name(c)),
            Clause::Sum(a, b, c) => format!("{} == {} + {}", name(a), name(b), name(c)),
            Clause::Xor(a, b, c) => format!("{} == {} ^ {}", name(a), name(b), name(c)),
        }
    }

    /// IR lines computing this clause's `bv1` into `%c{n}` from parameters `%v{i}`.
    fn ir(self, n: usize, values: &[Value]) -> String {
        let w = |i: usize| values[i].width;
        let out = format!("%c{n}");
        match self {
            Clause::Const(a, c) => format!("    {out}: bv1 = eq %v{a}, {c}:bv{}\n", w(a)),
            Clause::Nonzero(a) => format!("    {out}: bv1 = ne %v{a}, 0:bv{}\n", w(a)),
            Clause::Power(a) => format!(
                "    %t{n}a: bv{0} = sub %v{a}, 1:bv{0}\n    %t{n}b: bv{0} = and %v{a}, %t{n}a\n    %t{n}c: bv1 = eq %t{n}b, 0:bv{0}\n\
                 \x20   %t{n}d: bv1 = ne %v{a}, 0:bv{0}\n    {out}: bv1 = and %t{n}c, %t{n}d\n",
                w(a)
            ),
            Clause::Equal(a, b) => format!("    {out}: bv1 = eq %v{a}, %v{b}\n"),
            Clause::Abs(a, b) => format!(
                "    %t{n}a: bv{0} = neg %v{b}\n    %t{n}b: bv1 = slt %v{b}, 0:bv{0}\n    %t{n}c: bv{0} = select %t{n}b, %t{n}a, %v{b}\n\
                 \x20   {out}: bv1 = eq %v{a}, %t{n}c\n",
                w(a)
            ),
            Clause::Offset(a, b, c) => {
                format!("    %t{n}a: bv{0} = add %v{b}, {c}:bv{0}\n    {out}: bv1 = eq %v{a}, %t{n}a\n", w(a))
            }
            Clause::AtMost(a, c) => format!("    {out}: bv1 = ule %v{a}, {c}:bv{}\n", w(a)),
            Clause::AtLeast(a, c) => format!("    {out}: bv1 = ule {c}:bv{}, %v{a}\n", w(a)),
            Clause::Order { a, b, strict, signed } => {
                let op = match (strict, signed) {
                    (false, false) => "ule",
                    (true, false) => "ult",
                    (false, true) => "sle",
                    (true, true) => "slt",
                };
                format!("    {out}: bv1 = {op} %v{a}, %v{b}\n")
            }
            Clause::Shifted(a, b, c) => format!(
                "    %t{n}a: bv{0} = ctz %v{c}\n    %t{n}b: bv{0} = shl %v{b}, %t{n}a\n    {out}: bv1 = eq %v{a}, %t{n}b\n",
                w(a)
            ),
            Clause::Sum(a, b, c) => format!("    %t{n}a: bv{} = add %v{b}, %v{c}\n    {out}: bv1 = eq %v{a}, %t{n}a\n", w(a)),
            Clause::Xor(a, b, c) => format!("    %t{n}a: bv{} = xor %v{b}, %v{c}\n    {out}: bv1 = eq %v{a}, %t{n}a\n", w(a)),
        }
    }
}

/// The values at cut point `header` (64 bits or narrower): the registers defined on
/// every path there and the block's parameters, then the contract's entry registers.
fn values_at(binary: &Function, contract: &Contract, plan: &Plan<'_>, header: usize) -> Vec<Value> {
    let mut out = Vec::new();
    for &reg in &plan.defined[header] {
        if let Some(width) = plan.widths.get(&reg) {
            out.push(Value { source: CutValue::Register(reg), width: width.bits(), state: true });
        }
    }
    for (index, param) in binary.blocks[header].params.iter().enumerate() {
        out.push(Value { source: CutValue::Param(index), width: param.width.bits(), state: true });
    }
    for (&reg, init) in &contract.registers {
        out.push(Value { source: CutValue::Entry(reg), width: init.width().bits(), state: false });
    }
    out.retain(|v| v.width <= 64);
    out
}

/// Candidates true in every recorded state at the cut point, simplest kinds first: at
/// most `max` of them are kept (the rest counted as truncated), and at most
/// `max * GENERATION_WORK` candidate evaluations and redundancy scans are spent (the
/// cut point is then counted as capped and generation stops).
fn candidates(values: &[Value], states: &[Vec<u64>], max: usize, stats: &mut HoudiniStats) -> Vec<Clause> {
    let Some(first) = states.first() else { return Vec::new() };
    let mut out = Vec::new();
    let (generated, truncated, spent, capped) = (Cell::new(0usize), Cell::new(0usize), Cell::new(0usize), Cell::new(false));
    let work = max.saturating_mul(GENERATION_WORK);
    // Every evaluation over the recorded states costs one unit; none runs past the cap.
    let charge = || {
        if spent.get() >= work {
            capped.set(true);
            return false;
        }
        spent.set(spent.get() + 1);
        true
    };
    let keep = |clause: Clause, out: &mut Vec<Clause>| {
        if !charge() {
            return;
        }
        generated.set(generated.get() + 1);
        if states.iter().all(|v| clause.holds(v, values)) {
            if out.len() < max { out.push(clause) } else { truncated.set(truncated.get() + 1) }
        }
    };
    // `Some(all states agree)`, or `None` once the cap is reached.
    let agree = |a: usize, b: usize| charge().then(|| states.iter().all(|v| v[a] == v[b]));
    let exhausted = || spent.get() >= work;
    let n = values.len();
    // Same-width peers, so that no loop below walks values it skips uncharged.
    let mut widths: BTreeMap<_, Vec<usize>> = BTreeMap::new();
    for (i, value) in values.iter().enumerate() {
        widths.entry(value.width).or_default().push(i);
    }
    let peers = |a: usize| widths[&values[a].width].iter().copied().filter(move |&b| b != a);
    let state: Vec<usize> = (0..n).filter(|&i| values[i].state).collect();
    for &a in &state {
        keep(Clause::Const(a, first[a]), &mut out);
        keep(Clause::Nonzero(a), &mut out);
        keep(Clause::Power(a), &mut out);
        let (lo, hi) = states.iter().fold((u64::MAX, 0), |(lo, hi), v| (lo.min(v[a]), hi.max(v[a])));
        if hi < mask(values[a].width) {
            keep(Clause::AtMost(a, hi), &mut out);
        }
        if lo > 1 {
            keep(Clause::AtLeast(a, lo), &mut out);
        }
    }
    'pairs: for &a in &state {
        for b in peers(a) {
            // Equal values imply every order and offset clause between them.
            let Some(equal) = agree(a, b) else { break 'pairs };
            if equal {
                keep(Clause::Equal(a, b), &mut out);
                continue;
            }
            keep(Clause::Abs(a, b), &mut out);
            let c = first[a].wrapping_sub(first[b]) & mask(values[a].width);
            keep(Clause::Offset(a, b, c), &mut out);
            for (strict, signed) in [(false, false), (true, false), (false, true), (true, true)] {
                keep(Clause::Order { a, b, strict, signed }, &mut out);
                if !values[b].state {
                    keep(Clause::Order { a: b, b: a, strict, signed }, &mut out);
                }
            }
            if exhausted() {
                break 'pairs;
            }
        }
    }
    if !exhausted() {
        let power = |c: usize| states.iter().all(|v| v[c] != 0 && v[c] & (v[c] - 1) == 0);
        let mut powers: BTreeMap<_, Vec<usize>> = BTreeMap::new();
        for &c in state.iter().filter(|&&c| power(c)) {
            powers.entry(values[c].width).or_default().push(c);
        }
        // Sums and xors over a constant or of two distinct equal values restate other clauses.
        let constant: Vec<bool> = (0..n).map(|i| states.iter().all(|v| v[i] == first[i])).collect();
        'triples: for &a in &state {
            for b in peers(a) {
                if !charge() {
                    break 'triples;
                }
                for &c in powers.get(&values[a].width).into_iter().flatten().filter(|&&c| c != a) {
                    keep(Clause::Shifted(a, b, c), &mut out);
                    if exhausted() {
                        break 'triples;
                    }
                }
                if constant[a] || constant[b] {
                    continue;
                }
                for c in peers(a).filter(|&c| c >= b) {
                    if !charge() {
                        break 'triples;
                    }
                    if constant[c] || (c != b && states.iter().all(|v| v[b] == v[c])) {
                        continue;
                    }
                    keep(Clause::Sum(a, b, c), &mut out);
                    if c != b {
                        keep(Clause::Xor(a, b, c), &mut out);
                    }
                }
            }
        }
    }
    stats.generated += generated.get();
    stats.truncated += truncated.get();
    stats.capped_cuts += usize::from(capped.get() || exhausted());
    out
}

/// The clauses as one IR predicate over the values they use.
fn predicate(header: usize, clauses: &[Clause], values: &[Value]) -> Result<Predicate, String> {
    let used: BTreeSet<usize> = clauses.iter().flat_map(|c| c.operands()).collect();
    let params: Vec<String> = used.iter().map(|&i| format!("%v{i}: bv{}", values[i].width)).collect();
    let mut text = format!("fn @houdini_bb{header}({}) -> bv1 {{\n  entry:\n    %all0: bv1 = eq 0:bv1, 0:bv1\n", params.join(", "));
    for (n, clause) in clauses.iter().enumerate() {
        text.push_str(&clause.ir(n, values));
        text.push_str(&format!("    %all{}: bv1 = and %all{n}, %c{n}\n", n + 1));
    }
    text.push_str(&format!("    ret %all{}\n}}\n", clauses.len()));
    let function = ir_core::text::parse(&text)?;
    Ok(Predicate { function, args: used.iter().map(|&i| values[i].source).collect() })
}

/// The values of `values` at a cut state reached from `inputs`.
fn concrete(contract: &Contract, header: usize, inputs: &Case, cut: &CutState, values: &[Value]) -> Result<Vec<u64>, String> {
    let sources: Vec<CutValue> = values.iter().map(|v| v.source).collect();
    Ok(concrete_args(contract, header, inputs, cut, &sources)?.iter().map(Bits::low_u64).collect())
}

/// Loop headers: targets of back edges in reverse post-order.
fn loop_headers(binary: &Function) -> Vec<usize> {
    let rank = rpo_ranks(binary);
    let mut headers = BTreeSet::new();
    for (from, block) in binary.blocks.iter().enumerate() {
        for to in successors(block) {
            if rank[from] != usize::MAX && back_edge(&rank, from, to) {
                headers.insert(to);
            }
        }
    }
    headers.into_iter().collect()
}

fn always_true() -> Result<Predicate, String> {
    Ok(Predicate { function: ir_core::text::parse("fn @true() -> bv1 {\n  entry:\n    ret 1:bv1\n}")?, args: Vec::new() })
}

/// Synthesizes clauses at the contract's annotated cut points (hybrid: the user's
/// invariants, measures and splits stay), or, without annotations, at the binary's
/// loop headers (automatic), and checks the result inductively.
pub(crate) fn synthesize(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
    options: HoudiniOptions,
) -> Result<Synthesis, String> {
    if options.max_rounds == 0 {
        return Err("Houdini round budget is zero".into());
    }
    let mut stats = HoudiniStats::default();
    let mut base = contract.clone();
    if base.loops.is_empty() {
        for header in loop_headers(binary) {
            base.loops.push(LoopAnnotation { header, invariant: always_true()?, extra: Vec::new(), variant: None, split: None });
        }
        if base.loops.is_empty() {
            return Err("the binary has no loop to synthesize an invariant for".into());
        }
    }
    let plan = Plan::new(binary, &base)?;
    let headers: Vec<usize> = plan.loops.keys().copied().collect();
    let values: BTreeMap<usize, Vec<Value>> = headers.iter().map(|&h| (h, values_at(binary, &base, &plan, h))).collect();
    // Concrete runs: the states at each cut point, and each run's visit sequence.
    let mut states: BTreeMap<usize, Vec<Vec<u64>>> = BTreeMap::new();
    let mut runs: Vec<Vec<(usize, Vec<u64>)>> = Vec::new();
    for case in sample_cases(&base, options.seed, options.runs) {
        let trace = cut_trace(binary, &base, &case, &plan.cuts, options.max_visits, options.block_budget)?;
        let mut run = Vec::with_capacity(trace.len());
        for cut in &trace {
            let v = concrete(&base, cut.header, &case, cut, &values[&cut.header])?;
            states.entry(cut.header).or_default().push(v.clone());
            run.push((cut.header, v));
        }
        stats.cut_states += trace.len();
        runs.push(run);
    }
    let mut clauses: BTreeMap<usize, Vec<Clause>> = BTreeMap::new();
    for &header in &headers {
        let found = candidates(&values[&header], states.get(&header).map_or(&[][..], Vec::as_slice), options.max_clauses, &mut stats);
        stats.after_runs += found.len();
        clauses.insert(header, found);
    }
    let annotate = |clauses: &BTreeMap<usize, Vec<Clause>>, measures: &BTreeMap<usize, Measure>| -> Result<Contract, String> {
        let mut out = base.clone();
        for annotation in &mut out.loops {
            let header = annotation.header;
            annotation.extra.push(predicate(header, &clauses[&header], &values[&header])?);
            if let Some(measure) = measures.get(&header) {
                annotation.variant = Some(measure.clone());
            }
        }
        Ok(out)
    };
    // Measures are synthesized only at cut points without a user measure, unsigned at
    // the user's measure width (all measures share width and order), else at 64 bits.
    let open: Vec<usize> = base.loops.iter().filter(|a| a.variant.is_none()).map(|a| a.header).collect();
    let width = match base.loops.iter().find_map(|a| a.variant.as_ref()) {
        Some(user) if user.signed => None,
        Some(user) => user.function.returns.first().map(|w| w.bits()),
        None => Some(64),
    };
    let mut measures: BTreeMap<usize, Measure> = BTreeMap::new();
    let mut measure_queue: BTreeMap<usize, Vec<Measure>> = BTreeMap::new();
    loop {
        stats.rounds += 1;
        let checked = annotate(&clauses, &measures)?;
        let verdict = prove(binary, spec, &checked, limits)?;
        let finish = |verdict: Verdict, stats: &mut HoudiniStats, clauses: &BTreeMap<usize, Vec<Clause>>| {
            stats.kept = clauses.values().map(Vec::len).sum();
            let text = clauses.iter().map(|(&h, cs)| {
                let lines = cs.iter().map(|c| c.describe(&values[&h])).collect();
                (h, lines)
            }).collect();
            Synthesis { verdict, loops: checked.loops.clone(), clauses: text, stats: std::mem::take(stats) }
        };
        if stats.rounds >= options.max_rounds {
            return Ok(finish(verdict, &mut stats, &clauses));
        }
        match &verdict {
            Verdict::InvariantFailed(failure) if matches!(failure.obligation, Obligation::Initiation | Obligation::Consecution) => {
                let StepReplay::Arrived { header, state, .. } = &failure.replay else {
                    return Ok(finish(verdict, &mut stats, &clauses));
                };
                let Some(list) = clauses.get_mut(header) else { return Ok(finish(verdict, &mut stats, &clauses)) };
                let arrived = concrete(&base, *header, &failure.inputs, state, &values[header])?;
                let before = list.len();
                list.retain(|c| c.holds(&arrived, &values[header]));
                if list.len() == before {
                    // Only user clauses fail there.
                    return Ok(finish(verdict, &mut stats, &clauses));
                }
                stats.dropped += before - list.len();
            }
            Verdict::InvariantFailed(failure) if failure.obligation == Obligation::Termination && !measures.is_empty() => {
                // Try the next measure at either end of the failing step (a user
                // measure is never replaced).
                let from = failure.from.as_ref().map(|cut| cut.header);
                let to = match &failure.replay {
                    StepReplay::Arrived { header, .. } => Some(*header),
                    StepReplay::Exited { .. }
                    | StepReplay::Failed(_)
                    | StepReplay::SpecFailed { .. }
                    | StepReplay::UncutCycle { .. }
                    | StepReplay::Start { .. } => None,
                };
                let next = [from, to].into_iter().flatten().filter(|h| open.contains(h)).find_map(|h| {
                    let queue = measure_queue.get_mut(&h).filter(|q| !q.is_empty())?;
                    Some((h, queue.remove(0)))
                });
                let Some((header, measure)) = next else { return Ok(finish(verdict, &mut stats, &clauses)) };
                stats.measures += 1;
                measures.insert(header, measure);
            }
            Verdict::ProvedPartial { .. } if !open.is_empty() && measures.is_empty() && width.is_some() => {
                // A measure for each open cut point: the first value (or complement)
                // that falls between consecutive recorded visits; a constant at a cut
                // point no run reached (the checker refutes it if a step can arrive).
                let width = width.unwrap_or(64);
                measure_queue = measure_candidates(&open, &values, &runs, width)?;
                for &header in &open {
                    let first = measure_queue.get_mut(&header).filter(|q| !q.is_empty()).map(|q| q.remove(0));
                    let measure = match first {
                        Some(measure) => measure,
                        None if !states.contains_key(&header) => constant_measure(width)?,
                        None => return Ok(finish(verdict, &mut stats, &clauses)),
                    };
                    stats.measures += 1;
                    measures.insert(header, measure);
                }
            }
            Verdict::InvariantFailed(_)
            | Verdict::ProvedPartial { .. }
            | Verdict::ProvedEquivalent { .. }
            | Verdict::Counterexample(_)
            | Verdict::DifferentialPassed { .. } => return Ok(finish(verdict, &mut stats, &clauses)),
        }
    }
}

fn constant_measure(width: u16) -> Result<Measure, String> {
    let text = format!("fn @measure() -> bv{width} {{\n  entry:\n    ret 0:bv{width}\n}}");
    Ok(Measure { function: ir_core::text::parse(&text)?, args: Vec::new(), signed: false })
}

/// Per cut point, measures `v` or `!v` over one value at most `width` bits wide
/// (zero-extended to `width`), ordered by value, that strictly fall (unsigned) between
/// consecutive visits of the same cut point in every run.
fn measure_candidates(
    headers: &[usize],
    values: &BTreeMap<usize, Vec<Value>>,
    runs: &[Vec<(usize, Vec<u64>)>],
    width: u16,
) -> Result<BTreeMap<usize, Vec<Measure>>, String> {
    let mut out = BTreeMap::new();
    let falls = |header: usize, index: usize, invert: bool, width: u16| {
        let m = mask(width);
        let at = |h: usize, v: &[u64]| -> Option<u64> {
            let i = if h == header { Some(index) } else { None }?;
            Some(if invert { !v[i] & m } else { v[i] })
        };
        runs.iter().all(|run| {
            run.windows(2).all(|pair| match (at(pair[0].0, &pair[0].1), at(pair[1].0, &pair[1].1)) {
                (Some(before), Some(after)) => after < before,
                _ => true,
            })
        })
    };
    for &header in headers {
        let mut list = Vec::new();
        for (index, value) in values[&header].iter().enumerate().filter(|(_, v)| v.state && v.width <= width) {
            for invert in [false, true] {
                if !falls(header, index, invert, value.width) {
                    continue;
                }
                let n = value.width;
                let flipped = if invert { format!("%n: bv{n} = not %x") } else { format!("%n: bv{n} = or %x, 0:bv{n}") };
                let widened = if n == width { format!("%m: bv{n} = or %n, 0:bv{n}") } else { format!("%m: bv{width} = zext[bv{width}] %n") };
                let text = format!("fn @measure(%x: bv{n}) -> bv{width} {{\n  entry:\n    {flipped}\n    {widened}\n    ret %m\n}}");
                list.push(Measure { function: ir_core::text::parse(&text)?, args: vec![value.source], signed: false });
            }
        }
        out.insert(header, list);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use ir_core::ast::{RegId, Width};

    use super::*;

    /// Concrete pruning (`holds`) and the checked predicate (`ir`) agree for every
    /// clause kind at the boundary values of a narrow width, including `ctz 0` shifts
    /// and the absolute value of the most negative value.
    #[test]
    fn concrete_and_symbolic_clauses_agree_at_boundaries() -> Result<(), String> {
        let values: Vec<Value> = (0..3).map(|i| Value { source: CutValue::Register(RegId(i)), width: 8, state: true }).collect();
        let samples = [0u64, 1, 2, 3, 0x7f, 0x80, 0x81, 0xfe, 0xff];
        let mut kinds = vec![
            Clause::Const(0, 0x80), Clause::Nonzero(0), Clause::Power(0), Clause::Equal(0, 1), Clause::Abs(0, 1),
            Clause::Offset(0, 1, 0xff), Clause::AtMost(0, 0x7f), Clause::AtLeast(0, 2), Clause::Shifted(0, 1, 2),
            Clause::Sum(0, 1, 2), Clause::Xor(0, 1, 2),
        ];
        for (strict, signed) in [(false, false), (true, false), (false, true), (true, true)] {
            kinds.push(Clause::Order { a: 0, b: 1, strict, signed });
        }
        for clause in kinds {
            let checked = predicate(0, &[clause], &values)?;
            let mut triples = Vec::new();
            for &x in &samples {
                for &y in &samples {
                    triples.extend(samples.iter().map(|&z| [x, y, z]));
                }
            }
            for v in triples {
                let args: Vec<Bits> = checked.args.iter().map(|arg| match arg {
                    CutValue::Register(reg) => Bits::from_u64(Width::B8, v[usize::from(reg.0)]),
                    other @ (CutValue::Param(_) | CutValue::Entry(_) | CutValue::Memory(_) | CutValue::EntryMemory(_)) => {
                        panic!("unexpected argument {other:?}")
                    }
                }).collect();
                let symbolic = super::super::evaluate(&checked.function, &args)?[0].low_u64() == 1;
                assert_eq!(clause.holds(&v, &values), symbolic, "{clause:?} at {v:x?}");
            }
        }
        Ok(())
    }
}
