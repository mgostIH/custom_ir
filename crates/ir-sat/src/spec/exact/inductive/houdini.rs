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
    native::{CutTraceEnd, cut_trace, sample_cases},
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
    /// Concrete runs that stopped at the cut visit limit or interpreter block limit.
    pub visit_limited_runs: usize,
    pub block_limited_runs: usize,
    /// Candidate clauses evaluated, true in every run (up to
    /// [`HoudiniOptions::max_clauses`]), and eligible but past that limit (not kept),
    /// in generation or in restoration.
    pub generated: usize,
    pub after_runs: usize,
    pub truncated: usize,
    /// Cut points whose candidate generation or clause restoration stopped at its
    /// work bound (each counted once).
    pub capped_cuts: usize,
    /// Clauses dropped by checker witnesses, restored as the weaker clauses a dropped
    /// constant implied, and kept in the result.
    pub dropped: usize,
    pub restored: usize,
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
    /// `a - b <=u c` (wrapping difference) for a constant `c` up to [`MAX_DIFFERENCE`].
    DiffAtMost(usize, usize, u64),
    /// `a <=u b + c` (wrapping sum) for a constant `c` up to [`MAX_DIFFERENCE`].
    AtMostPlus(usize, usize, u64),
    /// `a == b << ctz(c)`.
    Shifted(usize, usize, usize),
    /// `a >> ctz(c) == b` (logical): the shift lost none of `b`'s bits.
    Unshifted(usize, usize, usize),
    Sum(usize, usize, usize),
    Xor(usize, usize, usize),
    Affine { a: usize, i: usize, stride: u64, offset: u64 },
    Product { n: usize, q: usize, d: usize, r: usize },
}

/// The largest constant of a difference-bound clause: a small slack between two
/// values (an unrolled step, a rounded counter), not an arbitrary range.
const MAX_DIFFERENCE: u64 = 4096;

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
            Clause::DiffAtMost(a, b, c) => v[a].wrapping_sub(v[b]) & m(a) <= c,
            Clause::AtMostPlus(a, b, c) => v[a] <= v[b].wrapping_add(c) & m(a),
            Clause::Shifted(a, b, c) => {
                // `ctz 0` is the width, and a shift by the width or more yields zero.
                let k = v[c].trailing_zeros();
                if k < u32::from(values[a].width) { v[a] == (v[b] << k) & m(a) } else { v[a] == 0 }
            }
            Clause::Unshifted(a, b, c) => {
                let k = v[c].trailing_zeros();
                if k < u32::from(values[a].width) { v[a] >> k == v[b] } else { v[b] == 0 }
            }
            Clause::Sum(a, b, c) => v[a] == v[b].wrapping_add(v[c]) & m(a),
            Clause::Xor(a, b, c) => v[a] == v[b] ^ v[c],
            Clause::Affine { a, i, stride, offset } => v[a] == v[i].wrapping_mul(stride).wrapping_add(offset) & m(a),
            Clause::Product { n, q, d, r } => v[n] == v[q].wrapping_mul(v[d]).wrapping_add(v[r]) & m(n),
        }
    }

    fn operands(self) -> Vec<usize> {
        match self {
            Clause::Const(a, _) | Clause::Nonzero(a) | Clause::Power(a) | Clause::AtMost(a, _) | Clause::AtLeast(a, _) => {
                vec![a]
            }
            Clause::Equal(a, b) | Clause::Abs(a, b) | Clause::Offset(a, b, _) | Clause::Order { a, b, .. }
            | Clause::DiffAtMost(a, b, _) | Clause::AtMostPlus(a, b, _) => vec![a, b],
            Clause::Shifted(a, b, c) | Clause::Unshifted(a, b, c) | Clause::Sum(a, b, c) | Clause::Xor(a, b, c) => vec![a, b, c],
            Clause::Affine { a, i, .. } => vec![a, i],
            Clause::Product { n, q, d, r } => vec![n, q, d, r],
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
            Clause::DiffAtMost(a, b, c) => format!("{} - {} <=u {c:#x}", name(a), name(b)),
            Clause::AtMostPlus(a, b, c) => format!("{} <=u {} + {c:#x}", name(a), name(b)),
            Clause::Shifted(a, b, c) => format!("{} == {} << ctz({})", name(a), name(b), name(c)),
            Clause::Unshifted(a, b, c) => format!("{} >> ctz({}) == {}", name(a), name(c), name(b)),
            Clause::Sum(a, b, c) => format!("{} == {} + {}", name(a), name(b), name(c)),
            Clause::Xor(a, b, c) => format!("{} == {} ^ {}", name(a), name(b), name(c)),
            Clause::Affine { a, i, stride, offset } => format!("{} == {stride} * {} + {offset:#x} (mod word)", name(a), name(i)),
            Clause::Product { n, q, d, r } => format!("{} == {} * {} + {} (mod word)", name(n), name(q), name(d), name(r)),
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
            Clause::DiffAtMost(a, b, c) => {
                format!("    %t{n}a: bv{0} = sub %v{a}, %v{b}\n    {out}: bv1 = ule %t{n}a, {c}:bv{0}\n", w(a))
            }
            Clause::AtMostPlus(a, b, c) => {
                format!("    %t{n}a: bv{0} = add %v{b}, {c}:bv{0}\n    {out}: bv1 = ule %v{a}, %t{n}a\n", w(a))
            }
            Clause::Shifted(a, b, c) => format!(
                "    %t{n}a: bv{0} = ctz %v{c}\n    %t{n}b: bv{0} = shl %v{b}, %t{n}a\n    {out}: bv1 = eq %v{a}, %t{n}b\n",
                w(a)
            ),
            Clause::Unshifted(a, b, c) => format!(
                "    %t{n}a: bv{0} = ctz %v{c}\n    %t{n}b: bv{0} = lshr %v{a}, %t{n}a\n    {out}: bv1 = eq %t{n}b, %v{b}\n",
                w(a)
            ),
            Clause::Sum(a, b, c) => format!("    %t{n}a: bv{} = add %v{b}, %v{c}\n    {out}: bv1 = eq %v{a}, %t{n}a\n", w(a)),
            Clause::Xor(a, b, c) => format!("    %t{n}a: bv{} = xor %v{b}, %v{c}\n    {out}: bv1 = eq %v{a}, %t{n}a\n", w(a)),
            Clause::Affine { a, i, stride, offset } => format!(
                "    %t{n}a: bv{0} = mul %v{i}, {stride}:bv{0}\n    %t{n}b: bv{0} = add %t{n}a, {offset}:bv{0}\n    {out}: bv1 = eq %v{a}, %t{n}b\n", w(a)),
            Clause::Product { n: total, q, d, r } => format!(
                "    %t{n}a: bv{0} = mul %v{q}, %v{d}\n    %t{n}b: bv{0} = add %t{n}a, %v{r}\n    {out}: bv1 = eq %v{total}, %t{n}b\n", w(total)),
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
/// cut point is then counted as capped and generation stops). A state value constant
/// in every run gets only `a == c`: the unary clauses and comparisons with other
/// constant state values it implies come back only if the checker drops it
/// ([`weakenings`]).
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
    let constant: Vec<bool> = (0..n).map(|i| states.iter().all(|v| v[i] == first[i])).collect();
    // Both state values constant: their `Const` clauses imply every pair clause.
    let fixed = |a: usize, b: usize| constant[a] && constant[b] && values[a].state && values[b].state;
    for &a in &state {
        keep(Clause::Const(a, first[a]), &mut out);
        if constant[a] {
            continue;
        }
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
            if fixed(a, b) {
                continue;
            }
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
            // Small difference bounds: the largest wrapping difference `a - b`, and
            // the largest excess of `a` over `b`, in the recorded states.
            let m = mask(values[a].width);
            let Some((spread, excess)) = charge().then(|| states.iter().fold((0, 0), |(spread, excess): (u64, u64), v| {
                (spread.max(v[a].wrapping_sub(v[b]) & m), excess.max(v[a].saturating_sub(v[b])))
            })) else { break 'pairs };
            if spread <= MAX_DIFFERENCE {
                keep(Clause::DiffAtMost(a, b, spread), &mut out);
            }
            if (1..=MAX_DIFFERENCE).contains(&excess) {
                keep(Clause::AtMostPlus(a, b, excess), &mut out);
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
        'triples: for &a in &state {
            for b in peers(a) {
                if !charge() {
                    break 'triples;
                }
                for &c in powers.get(&values[a].width).into_iter().flatten().filter(|&&c| c != a) {
                    // Kept even over three constants: restoration does not rebuild shifts.
                    keep(Clause::Shifted(a, b, c), &mut out);
                    keep(Clause::Unshifted(a, b, c), &mut out);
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

/// The unary clauses a dropped `a == first[a]` implied (where `a` had that value in
/// every run) that the value satisfies.
fn unary_weakenings(a: usize, first: &[u64], values: &[Value]) -> Vec<Clause> {
    let c = first[a];
    let mut out = vec![Clause::Nonzero(a), Clause::Power(a)];
    if c < mask(values[a].width) {
        out.push(Clause::AtMost(a, c));
    }
    if c > 1 {
        out.push(Clause::AtLeast(a, c));
    }
    out.retain(|clause| clause.holds(first, values));
    out
}

/// The pair clauses candidate generation skips for two state values constant in every
/// run (their `Const` clauses imply them), in both directions, that the recorded values
/// `first` satisfy.
fn pair_weakenings(a: usize, b: usize, first: &[u64], values: &[Value]) -> Vec<Clause> {
    let mut out = Vec::new();
    for (x, y) in [(a, b), (b, a)] {
        if first[x] == first[y] {
            out.push(Clause::Equal(x, y));
            continue;
        }
        let m = mask(values[x].width);
        out.push(Clause::Abs(x, y));
        out.push(Clause::Offset(x, y, first[x].wrapping_sub(first[y]) & m));
        for (strict, signed) in [(false, false), (true, false), (false, true), (true, true)] {
            out.push(Clause::Order { a: x, b: y, strict, signed });
        }
        let (spread, excess) = (first[x].wrapping_sub(first[y]) & m, first[x].saturating_sub(first[y]));
        if spread <= MAX_DIFFERENCE {
            out.push(Clause::DiffAtMost(x, y, spread));
        }
        if (1..=MAX_DIFFERENCE).contains(&excess) {
            out.push(Clause::AtMostPlus(x, y, excess));
        }
    }
    out.retain(|clause| clause.holds(first, values));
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

/// Enumerate recurrences from a pair of successive visits. All proposals
/// must hold at every recorded visit; only the checker admits them.
fn separator(
    values: &[Value], states: &[Vec<u64>], (x, y): (&[u64], &[u64]),
    eligible: impl Fn(Clause) -> bool, stats: &mut HoudiniStats,
) -> Option<Clause> {
    let mut remaining = GENERATION_WORK;
    let mut separates = |c: Clause| {
        remaining = remaining.checked_sub(1)?;
        stats.generated += 1;
        Some(eligible(c) && states.iter().all(|v| c.holds(v, values)))
    };
    for (i, counter) in values.iter().enumerate().filter(|(_, v)| v.state).take(32) {
        let m = mask(counter.width);
        if y[i].wrapping_sub(x[i]) & m != 1 { continue; }
        let peers = || values.iter().enumerate().filter(|(j, v)| *j != i && v.width == counter.width).take(32);
        for (a, lane) in peers() {
            if !lane.state || x[a] == y[a] { continue; }
            let stride = y[a].wrapping_sub(x[a]) & m;
            let offset = x[a].wrapping_sub(stride.wrapping_mul(x[i])) & m;
            let linear = Clause::Affine { a, i, stride, offset };
            if separates(linear)? { return Some(linear); }
            for (d, _) in peers().filter(|(d, _)| x[*d] == y[*d] && x[*d] == x[a].wrapping_sub(y[a]) & m) {
                for (n, _) in peers().filter(|(n, _)| *n != d && x[*n] == y[*n]) {
                    let product = Clause::Product { n, q: i, d, r: a };
                    if separates(product)? { return Some(product); }
                }
            }
        }
    }
    None
}

/// Successive visits to one cut within one run; other cuts can intervene.
fn transitions(run: &[(usize, Vec<u64>)], header: usize) -> impl Iterator<Item = (&[u64], &[u64])> {
    let mut previous = None;
    run.iter().filter_map(move |(h, state)| {
        if *h != header { return None; }
        let after = state.as_slice();
        previous.replace(after).map(|before| (before, after))
    })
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
        match trace.end {
            CutTraceEnd::VisitLimit => stats.visit_limited_runs += 1,
            CutTraceEnd::BlockLimit => stats.block_limited_runs += 1,
            CutTraceEnd::Finished => {}
        }
        let mut run = Vec::with_capacity(trace.visits.len());
        for cut in &trace.visits {
            let v = concrete(&base, cut.header, &case, cut, &values[&cut.header])?;
            states.entry(cut.header).or_default().push(v.clone());
            run.push((cut.header, v));
        }
        stats.cut_states += trace.visits.len();
        runs.push(run);
    }
    let mut clauses: BTreeMap<usize, Vec<Clause>> = BTreeMap::new();
    // Cut points counted in `capped_cuts` once, by generation or by restoration.
    let mut capped_headers = BTreeSet::new();
    for &header in &headers {
        let before = stats.capped_cuts;
        let found = candidates(&values[&header], states.get(&header).map_or(&[][..], Vec::as_slice), options.max_clauses, &mut stats);
        if stats.capped_cuts != before {
            capped_headers.insert(header);
        }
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
    // Per cut point, the clauses checker witnesses dropped (never restored), and the
    // work restoration may still spend over the whole synthesis.
    let mut ever_dropped: BTreeMap<usize, BTreeSet<Clause>> = BTreeMap::new();
    let mut restore_work = options.max_clauses.saturating_mul(GENERATION_WORK);
    // Per cut point and width, the state values constant in every recorded state.
    let constant_values: BTreeMap<usize, BTreeMap<u16, Vec<usize>>> = headers.iter().map(|&h| {
        let recorded = states.get(&h).map_or(&[][..], Vec::as_slice);
        let mut by_width: BTreeMap<u16, Vec<usize>> = BTreeMap::new();
        if let Some(first) = recorded.first() {
            for (i, value) in values[&h].iter().enumerate() {
                if value.state && recorded.iter().all(|v| v[i] == first[i]) {
                    by_width.entry(value.width).or_default().push(i);
                }
            }
        }
        (h, by_width)
    }).collect();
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
                let gone = ever_dropped.entry(*header).or_default();
                let mut lost = Vec::new();
                list.retain(|clause| {
                    let holds = clause.holds(&arrived, &values[header]);
                    if !holds {
                        gone.insert(*clause);
                        if let Clause::Const(a, _) = *clause {
                            lost.push(a);
                        }
                    }
                    holds
                });
                if list.len() == before {
                    // Only user clauses fail there.
                    return Ok(finish(verdict, &mut stats, &clauses));
                }
                stats.dropped += before - list.len();
                // Constants were generated alone (only where runs recorded states): the
                // unary clauses each implied, and the comparisons with other constant
                // state values, come back where the arrival satisfies them and no
                // witness dropped them before, within the clause limit and a work bound.
                if let Some(first) = states.get(header).and_then(|s| s.first()) {
                    let vals = &values[header];
                    let constants = &constant_values[header];
                    let mut present: BTreeSet<Clause> = list.iter().copied().collect();
                    let mut capped = false;
                    'restore: for &a in &lost {
                        // Same-width peers only: every peer visited yields an `Offset` (or
                        // `Equal`) clause the recorded values satisfy, so each is charged.
                        let peers = constants.get(&vals[a].width).map_or(&[][..], Vec::as_slice);
                        let pairs = peers.iter().filter(|&&b| b != a).flat_map(|&b| pair_weakenings(a, b, first, vals));
                        for clause in unary_weakenings(a, first, vals).into_iter().chain(pairs) {
                            let Some(left) = restore_work.checked_sub(1) else {
                                capped = true;
                                break 'restore;
                            };
                            restore_work = left;
                            if !clause.holds(&arrived, vals) || gone.contains(&clause) || present.contains(&clause) {
                                continue;
                            }
                            if list.len() < options.max_clauses {
                                list.push(clause);
                                present.insert(clause);
                                stats.restored += 1;
                            } else {
                                stats.truncated += 1;
                            }
                        }
                    }
                    if capped && capped_headers.insert(*header) {
                        stats.capped_cuts += 1;
                    }
                }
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
            Verdict::InvariantFailed(failure) if failure.obligation == Obligation::Postcondition => {
                let Some(from) = &failure.from else { return Ok(finish(verdict, &mut stats, &clauses)) };
                let h = from.header;
                let transition = runs.iter().flat_map(|run| transitions(run, h)).find(|(x, y)| x != y);
                let Some(pair) = transition.filter(|_| clauses[&h].len() < options.max_clauses) else {
                    return Ok(finish(verdict, &mut stats, &clauses));
                };
                let failed = concrete(&base, h, &failure.inputs, from, &values[&h])?;
                let dropped = ever_dropped.entry(h).or_default();
                let Some(extra) = separator(&values[&h], &states[&h], pair,
                    |c| !dropped.contains(&c) && !c.holds(&failed, &values[&h]), &mut stats) else {
                    return Ok(finish(verdict, &mut stats, &clauses));
                };
                clauses.get_mut(&h).expect("annotated cut").push(extra);
                stats.after_runs += 1;
                // Install mutually supporting premises in the same round.
                // A cut between visits to h belongs to its cycle. Infer its
                // own lanes and offset, not the indices at the failing cut.
                if headers.len() == 1 { continue; }
                let mut peers = BTreeSet::new();
                for run in &runs {
                    if let Some(first) = run.iter().position(|v| v.0 == h)
                        && let Some(last) = run.iter().rposition(|v| v.0 == h)
                    {
                        peers.extend(run[first..last].iter().map(|v| v.0).filter(|&k| k != h));
                    }
                }
                for k in peers {
                    let list = clauses.get_mut(&k).expect("recorded cut");
                    if list.len() >= options.max_clauses { continue; }
                    let Some(pair) = runs.iter().flat_map(|run| transitions(run, k)).find(|(x, y)| x != y) else { continue };
                    let dropped = ever_dropped.entry(k).or_default();
                    let supports = |c| {
                        let same = matches!((extra, c),
                            (Clause::Affine { stride, i, .. }, Clause::Affine { stride: s, i: j, .. })
                                if stride == s && values[&h][i].width == values[&k][j].width)
                            || matches!((extra, c), (Clause::Product { q, .. }, Clause::Product { q: j, .. })
                                if values[&h][q].width == values[&k][j].width);
                        same && !dropped.contains(&c) && !list.contains(&c)
                    };
                    if let Some(support) = separator(&values[&k], &states[&k], pair, supports, &mut stats) {
                        list.push(support);
                        stats.after_runs += 1;
                    }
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
        let at = |v: &[u64]| if invert { !v[index] & m } else { v[index] };
        runs.iter().all(|run| transitions(run, header).all(|(before, after)| at(after) < at(before)))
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
            Clause::Unshifted(0, 1, 2),
            Clause::Sum(0, 1, 2), Clause::Xor(0, 1, 2), Clause::DiffAtMost(0, 1, 3), Clause::DiffAtMost(0, 1, 0xfe),
            Clause::AtMostPlus(0, 1, 2), Clause::AtMostPlus(0, 1, 0x80),
            Clause::Affine { a: 0, i: 1, stride: 253, offset: 7 },
            Clause::Product { n: 0, q: 1, d: 2, r: 0 },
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

    fn registers(n: usize, width: u16) -> Vec<Value> {
        (0..n).map(|i| Value { source: CutValue::Register(RegId(i as u16)), width, state: true }).collect()
    }

    /// A value constant in every run gets `a == c` alone: no unary clause and no
    /// comparison with another constant, which its `Const` clauses imply. Comparisons
    /// with a varying value stay.
    #[test]
    fn a_constant_value_gets_only_its_equality() {
        let values = registers(3, 8);
        let states = vec![vec![5, 1, 7], vec![5, 3, 7], vec![5, 6, 7]];
        let found = candidates(&values, &states, 1024, &mut HoudiniStats::default());
        for constant in [0, 2] {
            let implied: Vec<&Clause> = found.iter().filter(|clause| {
                let ops = clause.operands();
                ops.contains(&constant) && !matches!(clause, Clause::Const(..)) && ops.iter().all(|&o| o != 1)
            }).collect();
            assert!(implied.is_empty(), "clauses implied by r{constant}'s constant: {implied:?}");
            assert!(found.contains(&Clause::Const(constant, states[0][constant])));
        }
        // Comparisons with the varying r1 stay.
        assert!(found.contains(&Clause::AtMost(1, 6)) && found.contains(&Clause::Order { a: 1, b: 2, strict: true, signed: false }));
    }

    /// A dropped constant gives back the unary clauses it implied, and the comparisons
    /// with any other constant state value (dropped or not), exactly those the recorded
    /// values satisfy.
    #[test]
    fn a_dropped_constant_gives_back_what_it_implied() {
        let values = registers(3, 8);
        let first = [5, 0, 7];
        let unary = unary_weakenings(0, &first, &values);
        assert_eq!(unary, [Clause::Nonzero(0), Clause::AtMost(0, 5), Clause::AtLeast(0, 5)]);
        let pairs = pair_weakenings(0, 2, &first, &values);
        for clause in [
            Clause::Offset(0, 2, 0xfe), Clause::Offset(2, 0, 2), Clause::Order { a: 0, b: 2, strict: true, signed: true },
            Clause::DiffAtMost(2, 0, 2), Clause::AtMostPlus(2, 0, 2),
        ] {
            assert!(pairs.contains(&clause), "missing {clause:?} in {pairs:?}");
        }
        assert!(!pairs.contains(&Clause::Order { a: 2, b: 0, strict: false, signed: false }));
        assert!(pairs.iter().all(|clause| clause.holds(&first, &values) && !clause.operands().contains(&1)));
    }

    /// Shift triples over constant values stay within the work bound: 1,500 values
    /// all sampled as 1 (every one a power of two) do not cost a cubic scan.
    #[test]
    fn constant_shift_triples_stay_within_the_work_bound() {
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let values = registers(1500, 32);
            let states = vec![vec![1; 1500], vec![1; 1500]];
            let mut stats = HoudiniStats::default();
            let _ = candidates(&values, &states, 1500, &mut stats);
            let _ = tx.send(stats);
        });
        let stats = rx.recv_timeout(std::time::Duration::from_secs(60)).expect("generation ran past its work bound");
        assert_eq!(stats.capped_cuts, 1);
    }

    /// Generation stops at its work bound even when most candidates are skipped as
    /// restatements (equal values): the skips are charged, so 3,000 equal values do
    /// not cost a cubic scan.
    #[test]
    fn candidate_generation_stays_within_its_work_bound() {
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let values = registers(3000, 32);
            let states = vec![vec![3; 3000], vec![6; 3000]];
            let mut stats = HoudiniStats::default();
            let found = candidates(&values, &states, 4096, &mut stats);
            let _ = tx.send((found.len(), stats));
        });
        let (kept, stats) = rx.recv_timeout(std::time::Duration::from_secs(60)).expect("generation ran past its work bound");
        assert_eq!(stats.capped_cuts, 1);
        assert!(stats.generated <= 4096 * GENERATION_WORK && kept <= 4096);
    }

    /// A counter and its value rounded down to a multiple of four differ by at most
    /// three: the runs yield `r0 - r1 <=u 3` and `r0 <=u r1 + 3`, and no bound in
    /// the other direction (the wrapping difference `r1 - r0` is not small).
    #[test]
    fn difference_bounds_come_from_the_largest_recorded_slack() {
        let values = registers(2, 32);
        let states: Vec<Vec<u64>> = (0..20u64).map(|i| vec![i + 100, (i + 100) & !3]).collect();
        let found = candidates(&values, &states, 1024, &mut HoudiniStats::default());
        assert!(found.contains(&Clause::DiffAtMost(0, 1, 3)) && found.contains(&Clause::AtMostPlus(0, 1, 3)), "{found:?}");
        assert!(!found.iter().any(|c| matches!(c, Clause::DiffAtMost(1, 0, _))), "{found:?}");
        assert!(found.iter().all(|clause| states.iter().all(|v| clause.holds(v, &values))));
    }
}
