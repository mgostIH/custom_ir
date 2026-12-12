//! Partial-correctness queries over arbitrary loop iterations. Each path from
//! entry or a cut to the next cut is encoded once. Unspecified memory replies,
//! calls, and faults are overapproximated; SAT here never publishes a witness.
use std::collections::{BTreeMap, BTreeSet, HashMap};

use ir_analysis::stride;
use ir_core::ast::{BlockId, Function, Op, Operand, RegId, Term as Exit, ValueId, Width};
use sat_smt::{Config, Solver, Term, Terms};

use super::{Budget, Scope, Unknown};
use crate::{
    path::query::{Answer, Queries, QueryBudget},
    word,
};

#[derive(Debug)]
pub struct LoopProof {
    pub invariants: Vec<String>,
    /// A finite unsigned ranking on all recurrent paths of a single-cut CFG.
    /// Does not imply that a suspended callee returns or that a load succeeds.
    pub increasing: Option<ValueId>,
    pub calls: usize,
    pub(super) site_unreachable: bool,
}

#[derive(Clone, Default)]
struct State {
    values: HashMap<ValueId, Term>,
    registers: HashMap<RegId, Term>,
}

impl State {
    fn value(&mut self, t: &mut Terms, widths: &HashMap<ValueId, Width>, id: ValueId) -> Term {
        *self
            .values
            .entry(id)
            .or_insert_with(|| t.declare_bv("cut_value", widths[&id].bits().into()))
    }
    fn operand(&mut self, t: &mut Terms, widths: &HashMap<ValueId, Width>, op: &Operand) -> Term {
        match op {
            Operand::Imm(bits) => word::constant(t, bits),
            Operand::Value(id) => self.value(t, widths, *id),
        }
    }
}

#[derive(Debug)]
enum Candidate {
    Bound(ValueId, u64, bool),
    Order(ValueId, ValueId, bool),
    Affine {
        pointer: ValueId,
        base: Operand,
        offset: i64,
        stride: i64,
        index: ValueId,
    },
}

impl Candidate {
    fn test(&self, t: &mut Terms, state: &mut State, widths: &HashMap<ValueId, Width>) -> Term {
        match *self {
            Self::Bound(id, bound, upper) => {
                let a = state.value(t, widths, id);
                let b = t.bv_u64(bound, widths[&id].bits().into());
                if upper { t.bvule(a, b) } else { t.bvule(b, a) }
            }
            Self::Order(a, b, inclusive) => {
                let a = state.value(t, widths, a);
                let b = state.value(t, widths, b);
                if inclusive { t.bvule(a, b) } else { t.bvult(a, b) }
            }
            Self::Affine {
                pointer,
                ref base,
                offset,
                stride,
                index,
            } => {
                let width = widths[&index].bits().into();
                let index = state.value(t, widths, index);
                let ptr = state.value(t, widths, pointer);
                let init = state.operand(t, widths, base);
                let offset = t.bv_u64(offset as u64, width);
                let stride = t.bv_u64(stride as u64, width);
                let scaled = t.bvmul(index, stride);
                let start = t.bvadd(init, offset);
                let expected = t.bvadd(start, scaled);
                t.eq(ptr, expected)
            }
        }
    }
    fn describe(&self) -> String {
        match self {
            Self::Bound(id, n, upper) => {
                format!("%{} {} {n:#x}", id.0, if *upper { "<=u" } else { ">=u" })
            }
            Self::Order(a, b, inclusive) => {
                format!("%{} {} %{}", a.0, if *inclusive { "<=u" } else { "<u" }, b.0)
            }
            Self::Affine {
                pointer,
                base,
                offset,
                stride,
                index,
            } => {
                let base = match base {
                    Operand::Value(id) => format!("%{}", id.0),
                    Operand::Imm(b) => b.to_string(),
                };
                format!(
                    "%{} == {base} {offset:+} + {stride}*%{} (mod word)",
                    pointer.0, index.0
                )
            }
        }
    }
}

fn cutpoints(f: &Function) -> BTreeSet<BlockId> {
    fn dfs(f: &Function, id: BlockId, seen: &mut [u8], cuts: &mut BTreeSet<BlockId>) {
        let i = id.0 as usize;
        match seen[i] {
            1 => {
                cuts.insert(id);
                return;
            }
            2 => return,
            _ => {}
        }
        seen[i] = 1;
        for edge in f.blocks[i].term.edges() {
            dfs(f, edge.block, seen, cuts);
        }
        seen[i] = 2;
    }
    let mut cuts = BTreeSet::new();
    dfs(f, BlockId(0), &mut vec![0; f.blocks.len()], &mut cuts);
    cuts
}

struct Segment {
    /// Precondition refers to the current surviving clauses at this source.
    source: Option<BlockId>,
    guard: Term,
    end: BlockId,
    post: Vec<Term>,
    ranks: Vec<Term>,
}

struct Observation {
    guard: Term,
    words: Vec<Term>,
}

struct InductiveProjection<'a> {
    query: Queries<'a>,
    observations: Vec<Observation>,
    invariants: Vec<String>,
    ranking: Option<(BlockId, Term, Vec<Segment>)>,
}

type Stopped = (Unknown, usize);

pub(crate) struct ScalarProjection<'a> {
    pub query: Queries<'a>,
    pub guard: Term,
    pub word: Term,
}

/// A guarded scalar over all certified cut-to-observation paths. Its models
/// overapproximate executions and must not be used as concrete witnesses.
pub(crate) fn project_scalar<'a>(
    scope: &Scope<'a, '_>, at: BlockId, target: &Operand, width: Width,
) -> Result<Result<ScalarProjection<'a>, Stopped>, String> {
    let InductiveProjection { mut query, observations, .. } = match build(scope, at, &[target], false)? {
        Ok(projection) => projection,
        Err(stopped) => return Ok(Err(stopped)),
    };
    let t = query.terms();
    let (guard, word) = if let [only] = observations.as_slice() {
        (only.guard, only.words[0])
    } else {
        let word = t.declare_bv("cut_observation", width.bits().into());
        let guard = observations.into_iter().fold(t.ff(), |union, obs| {
            let same = t.eq(word, obs.words[0]);
            let arm = t.and2(obs.guard, same);
            t.or2(union, arm)
        });
        (guard, word)
    };
    if t.len() > scope.limits().max_gates {
        return Ok(Err((Unknown::Budget(Budget::Gates), query.calls())));
    }
    Ok(Ok(ScalarProjection { query, guard, word }))
}

pub(super) fn prove(
    scope: &Scope<'_, '_>,
    at: BlockId,
    outputs: &[&Operand],
    bad: &impl Fn(&mut Terms, &[Term]) -> Option<Term>,
) -> Result<Result<LoopProof, Unknown>, String> {
    let InductiveProjection { mut query, observations, invariants, ranking } = match build(scope, at, outputs, true)? {
        Ok(projection) => projection,
        Err((why, _)) => return Ok(Err(why)),
    };
    let mut site_unreachable = true;
    for obs in observations {
        let goal = bad(query.terms(), &obs.words).map_or(obs.guard, |g| query.terms().and2(obs.guard, g));
        match query.solve(&[goal])? {
            Answer::Unsat => {
                site_unreachable &= goal == obs.guard || query.terms().bool_value(obs.guard) == Some(false);
            }
            Answer::Unknown(why) => return Ok(Err(why)),
            Answer::Sat(_) => return Ok(Err(Unknown::Incomplete(
                "inductive overapproximation admits the observation; no replayed counterexample".into(),
            ))),
        }
    }
    let mut increasing = None;
    if let Some((cut, init, back)) = ranking {
        'rank: for (i, p) in scope.function().blocks[cut.0 as usize].params.iter().enumerate() {
            for s in &back {
                let not = query.terms().not(s.ranks[i]);
                if !matches!(query.solve(&[init, s.guard, not])?, Answer::Unsat) {
                    continue 'rank;
                }
            }
            increasing = Some(p.id);
            break;
        }
    }
    Ok(Ok(LoopProof { invariants, increasing, calls: query.calls(), site_unreachable }))
}

fn build<'a>(
    scope: &Scope<'a, '_>, at: BlockId, outputs: &[&Operand], proof: bool,
) -> Result<Result<InductiveProjection<'a>, Stopped>, String> {
    let stopped = |why| Ok(Err((why, 0)));
    let limits = scope.limits();
    let f = scope.function();
    if f.blocks.len() > limits.max_blocks.min(256) {
        return stopped(Unknown::Budget(Budget::Blocks));
    }
    if f.blocks
        .iter()
        .map(|b| b.insts.len() + b.params.len() + 1)
        .sum::<usize>()
        > limits.max_ops
    {
        return stopped(Unknown::Budget(Budget::Ops));
    }
    let cuts = cutpoints(f);
    let rank_cut = cuts.first().copied().filter(|_| proof && cuts.len() == 1);
    let widths: HashMap<_, _> = f
        .params
        .iter()
        .chain(f.blocks.iter().flat_map(|b| {
            b.params
                .iter()
                .chain(b.insts.iter().flat_map(|i| &i.results))
        }))
        .map(|b| (b.id, b.width))
        .collect();
    if widths.values().any(|w| w.bits() > 64) {
        return stopped(Unknown::Unsupported);
    }
    let recurrences = stride::inductions(f, scope.facts())?;
    let imms: BTreeSet<_> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|i| matches!(i.op, Op::Binary(b) if b.is_comparison()))
        .flat_map(|i| &i.args)
        .filter_map(|op| match op {
            Operand::Imm(b) => Some((b.width(), b.low_u64())),
            _ => None,
        })
        .collect();
    let mut candidates = BTreeMap::new();
    for &cut in &cuts {
        let params = &f.blocks[cut.0 as usize].params;
        let mut list = Vec::new();
        for a in params.iter().filter(|p| p.width.bits() > 1) {
            let max = u64::MAX >> (64 - a.width.bits());
            let mut thresholds: BTreeSet<_> = imms
                .iter()
                .filter(|(w, _)| *w == a.width)
                .flat_map(|(_, n)| [n.saturating_sub(1), *n, n.saturating_add(1).min(max)])
                .collect();
            if let Some((lo, hi)) = scope
                .facts()
                .operand(cut, &Operand::Value(a.id))
                .and_then(|v| v.unsigned())
            {
                thresholds.extend([lo, hi]);
            }
            for k in thresholds {
                if k != max {
                    list.push(Candidate::Bound(a.id, k, true));
                }
                if k != 0 {
                    list.push(Candidate::Bound(a.id, k, false));
                }
            }
            for b in params.iter().filter(|b| b.width == a.width && b.id != a.id) {
                list.push(Candidate::Order(a.id, b.id, false));
                list.push(Candidate::Order(a.id, b.id, true));
            }
            for p in recurrences
                .iter()
                .filter(|p| p.header == cut && p.variable != a.id && widths[&p.variable] == a.width)
            {
                list.push(Candidate::Affine {
                    pointer: p.variable,
                    base: p.initial.clone(),
                    offset: p.offset,
                    stride: p.step,
                    index: a.id,
                });
            }
            if list.len() > limits.max_ops {
                return stopped(Unknown::Budget(Budget::Ops));
            }
        }
        candidates.insert(cut, list);
    }
    let solver = Solver::with_config(Config {
        gate_limit: limits.max_gates as u64,
        ..Config::default()
    });
    let mut q = Queries::from_budget(solver, QueryBudget::new(limits.max_calls, limits.max_ticks).with_shared(scope.budget));
    let t = q.terms();
    let mut start = BTreeMap::new();
    let mut segments = Vec::new();
    let mut observations = Vec::new();
    let mut steps = 0usize;
    for source in std::iter::once(None).chain(cuts.iter().copied().map(Some)) {
        let mut initial = State::default();
        let mut rank_start = Vec::new();
        if let Some(id) = source {
            start.insert(
                id,
                candidates[&id]
                    .iter()
                    .map(|c| c.test(t, &mut initial, &widths))
                    .collect::<Vec<_>>(),
            );
            if Some(id) == rank_cut {
                rank_start.extend(
                    f.blocks[id.0 as usize]
                        .params
                        .iter()
                        .map(|p| initial.value(t, &widths, p.id)),
                );
            }
        }
        let first = source.unwrap_or(BlockId(0));
        if source.is_none() && cuts.contains(&first) {
            segments.push(Segment {
                source,
                guard: t.tt(),
                end: first,
                post: candidates[&first]
                    .iter()
                    .map(|c| c.test(t, &mut initial, &widths))
                    .collect(),
                ranks: vec![],
            });
            continue;
        }
        let mut pending = vec![(first, t.tt(), initial)];
        while let Some((id, guard, mut state)) = pending.pop() {
            let block = &f.blocks[id.0 as usize];
            steps = steps.saturating_add(block.insts.len() + 1);
            if steps > limits.max_ops.saturating_mul(8) {
                return stopped(Unknown::Budget(Budget::Ops));
            }
            if t.len() > limits.max_gates {
                return stopped(Unknown::Budget(Budget::Gates));
            }
            for inst in &block.insts {
                let args: Vec<_> = inst
                    .args
                    .iter()
                    .map(|op| state.operand(t, &widths, op))
                    .collect();
                let values = match inst.op {
                    Op::ReadReg(r, w) => vec![
                        *state
                            .registers
                            .entry(r)
                            .or_insert_with(|| t.declare_bv("register", w.bits().into())),
                    ],
                    Op::WriteReg(r, _) => {
                        state.registers.insert(r, args[0]);
                        vec![]
                    }
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select |
                    Op::Extract{..} | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) |
                    Op::LaneMap{..} | Op::ByteSelect => match word::lower(t, &inst.op, &args) {
                        Ok(words) => words,
                        Err(_) => return stopped(Unknown::Unsupported),
                    },
                    // Any value, run by no executor: no replay could check a verdict through it.
                    Op::Havoc(_) => return stopped(Unknown::Unsupported),
                    Op::Fp(_) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Trap(_) |
                    Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {
                        if matches!(
                            inst.op,
                            Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_)
                        ) {
                            state.registers.clear();
                        }
                        inst.results
                            .iter()
                            .map(|p| t.declare_bv("opaque", p.width.bits().into()))
                            .collect()
                    }
                };
                state
                    .values
                    .extend(inst.results.iter().zip(values).map(|(p, v)| (p.id, v)));
            }
            if id == at {
                let words: Vec<_> = outputs
                    .iter()
                    .map(|op| state.operand(t, &widths, op))
                    .collect();
                observations.push((source, Observation { guard, words }));
            }
            let condition = if let Exit::BranchIf { cond, .. } = &block.term {
                let x = state.operand(t, &widths, cond);
                Some(word::is_set(t, x))
            } else {
                None
            };
            if matches!(block.term, Exit::Call { .. }) {
                state.registers.clear();
            }
            for (i, e) in block.term.edges().enumerate() {
                let path = if let Some(c) = condition {
                    let chosen = if i == 0 { c } else { t.not(c) };
                    t.and2(guard, chosen)
                } else {
                    guard
                };
                if t.bool_value(path) == Some(false) {
                    continue;
                }
                let vals: Vec<_> = e
                    .args
                    .iter()
                    .map(|op| state.operand(t, &widths, op))
                    .collect();
                let mut next = state.clone();
                next.values.extend(
                    f.blocks[e.block.0 as usize]
                        .params
                        .iter()
                        .zip(&vals)
                        .map(|(p, &v)| (p.id, v)),
                );
                if let Some(cs) = candidates.get(&e.block) {
                    let post = cs.iter().map(|c| c.test(t, &mut next, &widths)).collect();
                    let ranks = if source == rank_cut && Some(e.block) == source {
                        rank_start
                            .iter()
                            .zip(vals)
                            .map(|(&a, b)| t.bvult(a, b))
                            .collect()
                    } else {
                        vec![]
                    };
                    segments.push(Segment {
                        source,
                        guard: path,
                        end: e.block,
                        post,
                        ranks,
                    });
                } else {
                    pending.push((e.block, path, next));
                }
            }
        }
    }
    if t.len() > limits.max_gates {
        return stopped(Unknown::Budget(Budget::Gates));
    }
    let mut active: BTreeMap<_, _> = candidates
        .iter()
        .map(|(&id, cs)| (id, vec![true; cs.len()]))
        .collect();
    let pre = |t: &mut Terms, source: Option<BlockId>, active: &BTreeMap<BlockId, Vec<bool>>| {
        let Some(id) = source else { return t.tt() };
        start[&id]
            .iter()
            .zip(&active[&id])
            .filter_map(|(&term, &keep)| keep.then_some(term))
            .fold(t.tt(), |acc, v| t.and2(acc, v))
    };
    // Greatest inductive subset. Each SAT countermodel eliminates all violated
    // candidates at its destination; shrinking a source reopens its obligations.
    loop {
        let mut removed = false;
        for seg in &segments {
            let init = pre(q.terms(), seg.source, &active);
            let enabled = active.get_mut(&seg.end).expect("cut");
            let terms: Vec<_> = seg
                .post
                .iter()
                .zip(&*enabled)
                .filter_map(|(&x, &on)| on.then_some(x))
                .collect();
            let all = q.terms().and(&terms);
            let fail = q.terms().not(all);
            if q.terms().bool_value(fail) == Some(false) {
                continue;
            }
            match q.solve(&[init, seg.guard, fail])? {
                Answer::Unsat => {}
                Answer::Unknown(why) => return Ok(Err((why, q.calls()))),
                Answer::Sat(m) => {
                    let mut changed = false;
                    for (keep, &test) in enabled.iter_mut().zip(&seg.post) {
                        if *keep && !q.holds(&m, test) {
                            *keep = false;
                            changed = true;
                        }
                    }
                    if !changed {
                        return Err("Houdini model did not violate its obligation".into());
                    }
                    removed = true;
                }
            }
        }
        if !removed {
            break;
        }
    }
    let observations = observations.into_iter().map(|(source, mut obs)| {
        let t = q.terms();
        let init = pre(t, source, &active);
        obs.guard = t.and2(init, obs.guard);
        obs
    }).collect();
    let invariants = if proof {
        candidates
            .iter()
            .flat_map(|(id, cs)| {
                cs.iter()
                    .zip(&active[id])
                    .filter(|(_, on)| **on)
                    .map(move |(c, _)| format!("bb{}: {}", id.0, c.describe()))
            })
            .collect()
    } else {
        vec![]
    };
    let ranking = rank_cut.and_then(|cut| {
        let back: Vec<_> = segments.into_iter().filter(|s| s.source == Some(cut)).collect();
        (!back.is_empty()).then(|| (cut, pre(q.terms(), Some(cut), &active), back))
    });
    Ok(Ok(InductiveProjection { query: q, observations, invariants, ranking }))
}
