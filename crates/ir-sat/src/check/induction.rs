//! Partial-correctness queries over arbitrary loop iterations. Each path from
//! entry or a cut to the next cut is encoded once. Unspecified memory replies,
//! calls, and faults are overapproximated; SAT here never publishes a witness.
use std::collections::{BTreeMap, BTreeSet, HashMap};

use ir_analysis::stride;
use ir_core::ast::{Access, Binary, BlockId, Endian, Function, Op, Operand, RegId, Term as Exit, ValueId, Width};
use sat_smt::{Config, Solver, Term, Terms};

use super::{Budget, Cmp, Scope, TacticOutcome, Unknown, Witness, entry_witness, replay, tactic::{Goal, Kind, Premise, Search, Start, Tactic, Word}};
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
    ram: Option<Term>,
}

impl State {
    // Cutpoints forget the entire array. Within a segment, byte stores and
    // call effects share one array, including symbolic aliasing. A byte that
    // might come from immutable storage is never forwarded from RAM.
    fn access(&mut self, t: &mut Terms, scope: &Scope<'_, '_>, access: Access, args: &[Term]) -> Vec<Term> {
        let n = u32::from(access.width.bits()) / 8;
        let pad = 64 - t.width(args[0]);
        let addr = t.zext(args[0],pad);
        let ram = self.ram.get_or_insert_with(||t.declare_array("cut_ram",64,8));
        let mut word = None;
        for i in (0..n).rev() {
            let offset = if access.endian == Endian::Little { i } else { n - i - 1 };
            let delta = t.bv_u64(u64::from(offset),64);
            let p = t.bvadd(addr,delta);
            if let Some(&v) = args.get(1) {
                // Immutable bytes are overlaid on reads, so a hidden store
                // never affects the value at such an address.
                let byte = t.extract(v,i*8+7,i*8);
                *ram = t.store(*ram,p,byte);
            } else {
                let mut byte = t.select(*ram,p);
                for &(base,bytes) in scope.readonly().ranges() {
                    if let Some(at) = t.bv_value(p) {
                        if let Some(&v) = at.low_u64().checked_sub(base).and_then(|d|bytes.get(d as usize)) {
                            byte = t.bv_u64(u64::from(v),8);
                            break;
                        }
                    } else {
                        let start = t.bv_u64(base,64);
                        let len = t.bv_u64(bytes.len() as u64,64);
                        let d = t.bvsub(p,start);
                        let hit = t.bvult(d,len);
                        let rom = t.declare_bv("cut_immutable",8);
                        byte = t.ite(hit,rom,byte);
                    }
                }
                word = Some(word.map_or(byte,|hi|t.concat(hi,byte)));
            }
        }
        word.into_iter().collect()
    }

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

impl Premise {
    fn test(self, t: &mut Terms, s: &mut State, widths: &HashMap<ValueId, Width>, shifts: &HashMap<Term, (Term, u64)>) -> Term {
        let word = |t: &mut Terms, s: &mut State, op, lane| match op {
            Word::Value(v) => s.value(t, widths, v),
            Word::Literal(n) => t.bv_u64(n, widths[&lane].bits().into()),
        };
        match self {
            Self::Preserve(r, v) => {
                let a = s.value(t, widths, v);
                let b = *s.registers.entry(r).or_insert_with(|| t.declare_bv("register", widths[&v].bits().into()));
                t.eq(a, b)
            }
            Self::Compare(id, cmp, op) => {
                let a = s.value(t, widths, id);
                let b = word(t, s, op, id);
                cmp.holds(t, a, b)
            }
            Self::Scale(d, k) => {
                let one = t.bv_u64(1, widths[&d].bits().into());
                let d = s.value(t, widths, d);
                let k = s.value(t, widths, k);
                let power = t.bvshl(one, k);
                t.eq(d, power)
            }
            Self::Aligned(id, base, offset, mask) => {
                let w = widths[&id].bits().into();
                let a = s.value(t, widths, id);
                let base = word(t, s, base, id);
                let delta = t.bvsub(a, base);
                let bits = t.bv_u64(mask, w);
                let residue = t.bvand(delta, bits);
                let expected = t.bv_u64(offset & mask, w);
                t.eq(residue, expected)
            }
            Self::Affine { p, base, offset, stride, i, first } => {
                let w = widths[&p].bits().into();
                let a = s.value(t, widths, p);
                let b = word(t, s, base, p);
                let counter = s.value(t, widths, i);
                // Normalize actual constant updates, not inferred strides. In the
                // word ring, (a+x) = b+o+k*(i+y-first) iff a = b+(o+k*y-x)+k*(i-first).
                // Equal increments then share the precondition's exact terms.
                let (a, x) = shifts.get(&a).copied().unwrap_or((a, 0));
                let (counter, y) = shifts.get(&counter).copied().unwrap_or((counter, 0));
                let offset = offset.wrapping_add((stride as u64).wrapping_mul(y)).wrapping_sub(x);
                let delta = if first == Word::Literal(0) { counter } else {
                    let init = word(t, s, first, i);
                    t.bvsub(counter, init)
                };
                let magnitude = t.bv_u64(stride.unsigned_abs(), w);
                let scaled = t.bvmul(delta, magnitude);
                let offset = t.bv_u64(offset, w);
                let start = t.bvadd(b, offset);
                let distance = if stride < 0 { t.bvsub(start, a) } else { t.bvsub(a, start) };
                t.eq(distance, scaled)
            }
            Self::Product { n, q, d, r } => {
                let n = word(t, s, n, r);
                let d = word(t, s, d, r);
                let q = s.value(t, widths, q);
                let r = s.value(t, widths, r);
                let product = t.bvmul(q, d);
                let sum = t.bvadd(product, r);
                t.eq(n, sum)
            }
            Self::Span { p, base, stride, i, limit } => {
                // In addition to modular affine equality, independently require a
                // non-wrapping exclusive end whenever the loop guard is true.
                let w = widths[&p].bits();
                let ptr = s.value(t, widths, p);
                let base = word(t, s, base, p);
                let n = word(t, s, limit, i);
                let i = s.value(t, widths, i);
                let step = t.bv_u64(stride as u64, w.into());
                let max = t.bv_u64((u64::MAX >> (64 - w)) / stride as u64, w.into());
                let fits = t.bvule(n, max);
                let length = t.bvmul(n, step);
                let end = t.bvadd(base, length);
                let lo = t.bvule(base, ptr);
                let hi = t.bvult(ptr, end);
                let range = t.and(&[fits, lo, hi]);
                let inactive = t.bvule(n, i);
                t.or2(inactive, range)
            }
        }
    }

    fn describe(self) -> String {
        match self {
            Self::Preserve(r, v) => format!("reg{} == %{}", r.0, v.0),
            Self::Compare(v, cmp, op) => {
                let sign = match cmp {
                    Cmp::Ult | Cmp::Ule | Cmp::Ugt | Cmp::Uge => "u",
                    Cmp::Eq | Cmp::Ne | Cmp::Slt | Cmp::Sle | Cmp::Sgt | Cmp::Sge => "",
                };
                format!("%{} {}{sign} {op}", v.0, cmp.symbol())
            }
            Self::Scale(d, k) => format!("%{} == 1 << %{} (mod word)", d.0, k.0),
            Self::Aligned(v, base, offset, mask) => format!("(%{} - {base}) & {mask:#x} == {:#x}", v.0, offset & mask),
            Self::Affine { p, base, offset, stride, i, first: Word::Literal(0) } =>
                format!("%{} == {base} {:+} + {stride}*%{} (mod word)", p.0, offset as i64, i.0),
            Self::Affine { p, base, offset, stride, i, first } =>
                format!("%{} == {base} {:+} + {stride}*(%{} - {first}) (mod word)", p.0, offset as i64, i.0),
            Self::Product { n, q, d, r } => format!("{n} == %{} * {d} + %{} (mod word)", q.0, r.0),
            Self::Span { p, base, stride, i, limit } =>
                format!("%{} <u {limit} => %{} in [{base}, {base} + {stride}*{limit}) without wrap", i.0, p.0),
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
    params: Vec<Term>,
    entry: Vec<(RegId, Term)>,
}

/// A checked overapproximation, not a witness or an assertion verdict. The
/// constructor is private to this verifier. The very same solver and terms that
/// discharged every entry and cut edge accompany the guarded observations;
/// neither a printed premise nor an index into a different search can be reused.
struct CheckedClaim<'a> {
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
    let goal = Goal { at, outputs: &[target], kind: Kind::Bounds };
    let tactic = if scope.synthesis.is_some() { Tactic::Recurrence } else { Tactic::Houdini };
    let before = Start::snapshot(scope);
    let CheckedClaim { mut query, observations, invariants, .. } = match build(scope, goal, tactic, None)? {
        Ok(projection) => projection,
        Err(stopped) => {
            goal.record(scope, tactic, before, TacticOutcome::Unknown, false, vec![]);
            return Ok(Err(stopped));
        }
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
        goal.record(scope, tactic, before, TacticOutcome::Unknown, false, vec![]);
        return Ok(Err((Unknown::Budget(Budget::Gates), query.calls())));
    }
    goal.record(scope, tactic, before, TacticOutcome::CheckedProjection, true, invariants);
    Ok(Ok(ScalarProjection { query, guard, word }))
}

pub(super) enum Decision {
    Proved(LoopProof),
    Witnessed(Witness),
    Unknown(Unknown),
}

pub(super) fn prove(
    scope: &Scope<'_, '_>,
    goal: Goal<'_>,
    point: replay::Point,
    bad: &impl Fn(&mut Terms, &[Term]) -> Option<Term>,
) -> Result<Decision, String> {
    let limits = scope.limits();
    let local = crate::path::SolverBudget::new(limits.max_calls, limits.max_ticks);
    let budget = scope.budget.unwrap_or(&local);
    let scope = &scope.with_solver_budget(budget);
    let mut remaining = *scope;
    let outputs = goal.outputs;
    let before_inst = match point.site() {
        ir_core::provenance::Site::Inst(_, i) => Some(i),
        ir_core::provenance::Site::Term(_) => None,
    };
    let initial_calls = budget.work().0;
    let mut tactic = Tactic::Houdini;
    'refine: loop {
        let before = Start::snapshot(&remaining);
        let mut claim = match build(&remaining, goal, tactic, before_inst)? {
            Ok(projection) => projection,
            Err((why, _)) => {
                goal.record(scope, tactic, before, TacticOutcome::Unknown, false, vec![]);
                return Ok(Decision::Unknown(why));
            }
        };
        let mut site_unreachable = true;
        let query = &mut claim.query;
        for obs in &claim.observations {
            let fail = bad(query.terms(), &obs.words).map_or(obs.guard, |g| query.terms().and2(obs.guard, g));
            match query.solve(&[fail])? {
                Answer::Unsat => {
                    site_unreachable &= fail == obs.guard || query.terms().bool_value(obs.guard) == Some(false);
                }
                Answer::Unknown(why) => {
                    goal.record(scope, tactic, before, TacticOutcome::Unknown, false, vec![]);
                    return Ok(Decision::Unknown(why));
                }
                Answer::Sat(model) => {
                    if scope.synthesis.is_some() {
                        goal.record(scope, tactic, before, TacticOutcome::InductiveModel, false, vec![]);
                        let replay_start = Start::snapshot(&remaining);
                        let inputs = entry_witness(query, &model, &obs.entry, &[], &BTreeMap::new(), &obs.params, &[])?;
                        let witness = replay::from_cut_model(scope, point, outputs, inputs, |values| {
                            let mut t = Terms::new();
                            let words: Vec<_> = values.iter().map(|b| word::constant(&mut t, b)).collect();
                            bad(&mut t, &words).is_none_or(|x| t.bool_value(x) == Some(true))
                        });
                        if let Some(w) = witness {
                            goal.record(scope, Tactic::Replay, replay_start, TacticOutcome::Witnessed, true, vec![]);
                            return Ok(Decision::Witnessed(w));
                        }
                        goal.record(scope, Tactic::Replay, replay_start, TacticOutcome::NotReproduced, false, vec![]);
                        if tactic == Tactic::Houdini {
                            // Restart from entry, not from assumptions or clauses
                            // of the failed attempt. Charge both encodings.
                            let (calls, ticks) = budget.work();
                            let (solver, _) = claim.query.into_parts();
                            remaining.limits.max_gates = limits.max_gates.saturating_sub(solver.stats().gates as usize);
                            remaining.limits.max_calls = limits.max_calls.saturating_sub(calls - before.work.0);
                            remaining.limits.max_ticks = limits.max_ticks.saturating_sub(ticks - before.work.1);
                            tactic = Tactic::Recurrence;
                            continue 'refine;
                        }
                    }
                    return Ok(Decision::Unknown(Unknown::Incomplete(
                        "inductive overapproximation admits the observation; no replayed counterexample".into(),
                    )));
                }
            }
        }
        let increasing = ranking(scope, query, claim.ranking)?;
        let calls = budget.work().0 - initial_calls;
        goal.record(scope, tactic, before, TacticOutcome::Proved, true, vec![]);
        return Ok(Decision::Proved(LoopProof { invariants: claim.invariants, increasing, calls, site_unreachable }));
    }
}

fn ranking(scope: &Scope<'_, '_>, query: &mut Queries<'_>, ranking: Option<(BlockId, Term, Vec<Segment>)>) -> Result<Option<ValueId>, String> {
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
    Ok(increasing)
}

/// An SSA read denotes an entry input only if no predecessor or earlier
/// instruction can have assigned the register. Intersect at joins, including
/// backedges, before collecting hints. This does not constrain the proof.
fn entry_reads(f: &Function) -> Vec<(RegId, ValueId)> {
    let registers: BTreeSet<_> = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|inst| {
        if let Op::ReadReg(r, _) = inst.op { Some(r) } else { None }
    }).collect();
    if registers.is_empty() { return Vec::new(); }
    let transfer = |id: usize, live: &mut BTreeSet<RegId>, mut reads: Option<&mut Vec<(RegId, ValueId)>>| {
        let block = &f.blocks[id];
        for inst in &block.insts {
            if let Op::ReadReg(r, _) = inst.op && let Some(out) = &mut reads && live.contains(&r) {
                out.push((r, inst.results[0].id));
            } else if let Op::WriteReg(r, _) = inst.op {
                live.remove(&r);
            } else if matches!(inst.op, Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_)) {
                live.clear();
                break;
            }
        }
        if matches!(block.term, Exit::Call { .. }) { live.clear(); }
    };
    let mut incoming = vec![None; f.blocks.len()];
    incoming[0] = Some(registers);
    let mut pending = vec![0];
    while let Some(id) = pending.pop() {
        let mut live = incoming[id].as_ref().expect("reachable block").clone();
        transfer(id, &mut live, None);
        for edge in f.blocks[id].term.edges() {
            let next = edge.block.0 as usize;
            if let Some(previous) = &mut incoming[next] {
                let old = previous.len();
                previous.retain(|r| live.contains(r));
                if previous.len() == old { continue; }
            } else {
                incoming[next] = Some(live.clone());
            }
            pending.push(next);
        }
    }
    let mut reads = Vec::new();
    // entry_witness keeps the last assignment; prefer the entry SSA read.
    for (id, live) in incoming.into_iter().enumerate().rev() {
        if let Some(mut live) = live {
            transfer(id, &mut live, Some(&mut reads));
        }
    }
    reads
}

fn build<'a>(
    scope: &Scope<'a, '_>, goal: Goal<'_>, tactic: Tactic, before_inst: Option<usize>,
) -> Result<Result<CheckedClaim<'a>, Stopped>, String> {
    let Goal { at, outputs, kind } = goal;
    let proof = !matches!(kind, Kind::Bounds);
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
    let replay_inputs = proof && scope.synthesis.is_some();
    let reads = if replay_inputs { entry_reads(f) } else { Vec::new() };
    let search = (tactic == Tactic::Recurrence).then(|| Search::new(scope, goal, &widths, &recurrences));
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
                    list.push(Premise::Compare(a.id, Cmp::Ule, Word::Literal(k)));
                }
                if k != 0 {
                    list.push(Premise::Compare(a.id, Cmp::Uge, Word::Literal(k)));
                }
            }
            for b in params.iter().filter(|b| b.width == a.width && b.id != a.id) {
                list.push(Premise::Compare(a.id, Cmp::Ult, Word::Value(b.id)));
                list.push(Premise::Compare(a.id, Cmp::Ule, Word::Value(b.id)));
            }
            for p in recurrences
                .iter()
                .filter(|p| p.header == cut && p.variable != a.id && widths[&p.variable] == a.width)
            {
                list.push(Premise::Affine {
                    p: p.variable,
                    base: Word::from(&p.initial),
                    offset: p.offset as u64,
                    stride: p.step,
                    i: a.id,
                    first: Word::Literal(0),
                });
            }
            if list.len() > limits.max_ops {
                return stopped(Unknown::Budget(Budget::Ops));
            }
        }
        if let Some(search) = &search {
            let room = limits.max_ops.saturating_sub(list.len());
            let mut extra = search.propose(cut, limits.max_ops);
            for existing in &list { extra.remove(existing); }
            list.extend(extra.into_iter().take(room));
        }
        candidates.insert(cut, list);
    }
    let solver = Solver::with_config(Config {
        gate_limit: limits.max_gates as u64,
        ..Config::default()
    });
    let mut q = Queries::from_budget(solver, QueryBudget::new(limits.max_calls, limits.max_ticks).with_shared(scope.budget));
    let (t, budget) = q.path_parts();
    let mut start = BTreeMap::new();
    let mut segments = Vec::new();
    let mut observations = Vec::new();
    let mut steps = 0usize;
    let mut shifts = HashMap::new();
    for source in std::iter::once(None).chain(cuts.iter().copied().map(Some)) {
        let mut initial = State::default();
        let mut rank_start = Vec::new();
        if let Some(id) = source {
            start.insert(
                id,
                candidates[&id]
                    .iter()
                    .map(|c| c.test(t, &mut initial, &widths, &shifts))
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
                    .map(|c| c.test(t, &mut initial, &widths, &shifts))
                    .collect(),
                ranks: vec![],
            });
            continue;
        }
        let mut pending = vec![(first, t.tt(), initial)];
        while let Some((id, mut guard, mut state)) = pending.pop() {
            let block = &f.blocks[id.0 as usize];
            steps = steps.saturating_add(block.insts.len() + 1);
            if steps > limits.max_ops.saturating_mul(8) {
                return stopped(Unknown::Budget(Budget::Ops));
            }
            if t.len() > limits.max_gates {
                return stopped(Unknown::Budget(Budget::Gates));
            }
            let mut observe = |t: &mut Terms, state: &mut State| {
                let words = outputs.iter().map(|op| state.operand(t, &widths, op)).collect();
                let params = if replay_inputs {
                    f.params.iter().map(|p| state.value(t, &widths, p.id)).collect()
                } else { Vec::new() };
                let entry = reads.iter().filter_map(|&(r, v)| state.values.get(&v).map(|&word| (r, word))).collect();
                observations.push((source, Observation { guard, words, params, entry }));
            };
            let mut observed = false;
            for (index, inst) in block.insts.iter().enumerate() {
                if id == at && before_inst == Some(index) {
                    observe(t, &mut state);
                    observed = true;
                }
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
                    // A suffix after a pre-effect observation is not executed
                    // by its replay. Still cover every possible successor.
                    Op::ReadMem(access) | Op::WriteMem(access) if scope.calls.is_some() && t.width(args[0]) <= 64 => {
                        state.access(t,scope,access,&args)
                    }
                    Op::Observe(_) => return stopped(Unknown::Unsupported),
                    Op::Havoc(_) if !observed => return stopped(Unknown::Unsupported),
                    Op::Havoc(_) | Op::Fp(_) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Trap(_) |
                    Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {
                        if matches!(
                            inst.op,
                            Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_)
                        ) {
                            state.registers.clear();
                        }
                        if matches!(inst.op, Op::WriteMem(_) | Op::ReadInput(..) | Op::DeviceWrite(..) | Op::DeviceRead(..) | Op::Barrier(_) | Op::Trap(_)) {
                            state.ram = None;
                        }
                        inst.results
                            .iter()
                            .map(|p| t.declare_bv("opaque", p.width.bits().into()))
                            .collect()
                    }
                };
                if let (Op::Binary(op @ (Binary::Add | Binary::Sub)), [_, Operand::Imm(k)]) = (&inst.op, inst.args.as_slice()) {
                    let n = k.low_u64();
                    let by = if *op == Binary::Add { n } else { n.wrapping_neg() };
                    shifts.insert(values[0], (args[0], by));
                }
                state
                    .values
                    .extend(inst.results.iter().zip(values).map(|(p, v)| (p.id, v)));
            }
            if id == at && before_inst.is_none() { observe(t, &mut state); }
            let condition = if let Exit::BranchIf { cond, .. } = &block.term {
                let x = state.operand(t, &widths, cond);
                Some(word::is_set(t, x))
            } else {
                None
            };
            if matches!(block.term, Exit::Call { .. }) {
                if let Some(plan) = scope.calls.filter(|plan| plan.site(id).is_some()) {
                    // Each segment starts with a fresh bank and RAM. Neither a
                    // discharge nor any write is inherited across a cut.
                    for (r, width) in plan.registers() {
                        state.registers.entry(r).or_insert_with(|| t.declare_bv("cut_register",width.bits().into()));
                    }
                    let mut application = crate::receipt::PathState {
                        path: guard, regs: state.registers.drain().collect(),
                        ram: state.ram.unwrap_or_else(|| t.declare_array("cut_ram",64,8)),
                        reads: Vec::new(), losses: Vec::new(), inputs: Vec::new(),
                    };
                    if let Err(e) = plan.lower(id,t,budget,scope.readonly(),&mut application) {
                        return stopped(if matches!(e,crate::receipt::Refusal::Budget(_)) {
                            Unknown::Budget(Budget::Ticks)
                        } else { Unknown::Unsupported });
                    }
                    guard = application.path;
                    state.registers.extend(application.regs);
                    state.ram = Some(application.ram);
                } else {
                    state.registers.clear();
                    state.ram = None;
                }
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
                    let post = cs.iter().map(|c| c.test(t, &mut next, &widths, &shifts)).collect();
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
                    let mut eval = m.evaluator(q.terms());
                    let mut changed = false;
                    for (keep, &test) in enabled.iter_mut().zip(&seg.post) {
                        if *keep && !eval.eval_bool(test).unwrap_or(false) {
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
    let invariants = if proof || search.is_some() {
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
    Ok(Ok(CheckedClaim { query: q, observations, invariants, ranking }))
}
