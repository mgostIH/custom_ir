//! Paired acyclic segments over the RAM executor. Cut states are not terminal
//! states: a proof covers every path to either an exit or the next paired cut.
use std::collections::HashSet;

use super::*;
use crate::compare::{Contract, Divergence, Observe, Proof, Verdict, first_difference};

mod align;
mod predicates;

use align::{ScheduleCtx, align_entries, hard_induction_error, is_solver_limit, merge_summary};
use predicates::{Pred, apply_subst, candidates, find_root, union_cut};

pub(crate) fn header(f: &Function) -> Result<Option<usize>, ()> {
    let ranks = rpo_ranks(f);
    let mut cut = None;
    for (from, block) in f.blocks.iter().enumerate() {
        if ranks[from] == f.blocks.len() { continue; }
        for edge in block.term.edges() {
            let to = edge.block.0 as usize;
            if back_edge(&ranks, from, to) && cut.replace(to).is_some_and(|prior| prior != to) { return Err(()); }
        }
    }
    Ok(cut)
}

/// Joint entry bank for both shared-property and direct comparison.
pub fn register_widths(fs: [&Function; 2]) -> Result<BTreeMap<RegId, Width>, String> {
    let mut bank = BTreeMap::new();
    for f in fs { registers(f, &mut bank).map_err(|e| format!("contract: {e}"))?; }
    Ok(bank)
}

fn engine<'a>(fs: [&Function; 2], c: &'a Contract<'a>, limits: RamLimits) -> Result<Engine<'a>, String> {
    let mut bank = register_widths(fs)?;
    plan_registers(fs,c.calls,c.sides.each_ref().map(|side|receipt::RamHost::Comparison(c,side)),&mut bank)?;
    for (&id, &width) in &c.entry_widths {
        if bank.insert(id, width).is_some_and(|w| w != width) {
            return Err(format!("contract: reg{} disagrees with ABI width", id.0));
        }
    }
    if let Some(id) = c.registers.iter().find(|id| !bank.contains_key(id)) {
        return Err(format!("contract: reg{} has no declared width", id.0));
    }
    if let Some(stack) = c.private_stack
        && (!bank.contains_key(&stack.sp) || !stack.alignment.is_power_of_two() || c.entry_stack_residue >= stack.alignment)
    {
        return Err("contract: expected a declared SP, power-of-two alignment, and residue < alignment".into());
    }
    let config = Config { tick_limit: Some(limits.max_ticks), gate_limit: limits.max_gates, ..Config::default() };
    let mut e = Engine::new_with_residue(Solver::with_config(config), fs[0], &bank, c.private_stack, c.entry_stack_residue)?;
    // Visibility only: even an arbitrary computed address can alias a frame slot.
    e.deps = None;
    e.canonical_48 = c.canonical_48;
    for (&id, &bits) in &c.zero_extend {
        let Some(&word) = e.initial.get(&id) else { return Err(format!("contract: unknown reg{}", id.0)); };
        let width = e.s.width(word);
        if bits == 0 || u32::from(bits) >= width {
            return Err(format!("contract: zero-extension source must be narrower than reg{} ({width} bits)", id.0));
        }
        let high = e.s.extract(word, width - 1, bits.into());
        let zero = e.s.bv_zero(width - u32::from(bits));
        let extended = e.s.eq(high, zero);
        e.domain = e.s.and2(e.domain, extended);
    }
    if let Some((lo, _, sp)) = e.window {
        let s = &mut e.s;
        let sp = low(s, sp, 64);
        let last = s.bv_u64(u64::MAX - 7, 64);
        let room = s.bvuge(last, sp);
        e.domain = s.and2(e.domain, room);
        let seven = s.bv_u64(7, 64);
        let top = s.bvadd(sp, seven);
        if c.canonical_48 || c.canonical_stack {
            let canonical = canonical_interval(s, lo, top);
            e.domain = s.and2(e.domain, canonical);
        }
        // Reserve the entire disjointness scan before building any span
        // constraints. A truncated conjunction would weaken the stack contract.
        if c.sides.iter().map(Side::span_count).sum::<usize>() > SEGMENT_WORK {
            return Err("stack disjointness work budget exhausted".into());
        }
        for (start, end) in c.sides.iter().flat_map(Side::ranges) {
            let start = s.bv_u64(start, 64);
            let end = s.bv_u64(end, 64);
            let below = s.bvult(top, start);
            let above = s.bvult(end, lo);
            let outside = s.or2(below, above);
            e.domain = s.and2(e.domain, outside);
            if s.over_limit() { return Err("solver term budget exhausted".into()); }
        }
        if solve(s, &[e.domain])?.is_none() { return Err("contract: empty stack domain".into()); }
    }
    Ok(e)
}

fn solve(s: &mut Solver, assumptions: &[Term]) -> Result<Option<Model>, String> {
    if s.over_limit() { return Err("solver term budget exhausted".into()); }
    match s.check_sat_assuming(assumptions) {
        SolveResult::Unsat(_) => Ok(None),
        SolveResult::Sat(m) => Ok(Some(m)),
        SolveResult::Unknown(reason) => Err(format!("solver inconclusive: {reason}")),
    }
}

impl<'a> Engine<'a> {
    fn run_one(
        &mut self,
        f: &Function,
        c: &'a Contract<'a>,
        limits: RamLimits,
        cut: Option<(usize, usize)>,
        start: Option<State>,
        side_index: usize,
    ) -> Result<Summary, String> {
        let mut out = self.segment(f, limits, cut, start, Some(&c.sides[side_index]), c.calls[side_index])?;
        out.registers = self.initial.keys().zip(&out.registers)
            .filter_map(|(id, &t)| c.registers.contains(id).then_some(t)).collect();
        if c.observe != Observe::Ram { out.memory = self.memory; }
        if c.observe == Observe::Return {
            let hidden = self.s.bv_zero(64);
            for (present, event) in &mut out.events {
                let notified = unequal(&mut self.s, event.notification, hidden);
                *present = self.s.and2(*present, notified);
                event.tag = event.notification;
                event.values.clear();
                event.ram = self.memory;
            }
        }
        Ok(out)
    }

    fn pair(
        &mut self,
        fs: [&Function; 2],
        c: &'a Contract<'a>,
        limits: RamLimits,
        cuts: Option<[(usize, usize); 2]>,
        starts: [Option<State>; 2],
    ) -> Result<[Summary; 2], String> {
        let [a, b] = starts;
        Ok([
            self.run_one(fs[0], c, limits, cuts.map(|h| h[0]), a, 0)?,
            self.run_one(fs[1], c, limits, cuts.map(|h| h[1]), b, 1)?,
        ])
    }

    fn require_domain(&mut self, extra: &[Term]) -> Result<(), String> {
        if !self.canonical_48 { return Ok(()); }
        let mut conj = Vec::with_capacity(1 + extra.len());
        conj.push(self.domain);
        conj.extend_from_slice(extra);
        if solve(&mut self.s, &conj)?.is_none() {
            return Err("contract: no joint canonical execution".into());
        }
        Ok(())
    }

    fn violation(&mut self, [l, r]: &[Summary; 2], c: &Contract) -> Term {
        let s = &mut self.s;
        let different = engine_difference(s, l, r, self.window);
        let mut bad = vec![s.and2(l.covered, different), l.clipped, r.clipped];
        for side in [l, r] {
            let cut = side.cut.as_ref().map_or_else(|| s.ff(), |x| x.path);
            let covered = s.or2(side.covered, cut);
            bad.push(s.not(covered));
        }
        bad.push(s.xor(l.covered, r.covered));
        if let (Some(a), Some(b)) = (&l.cut, &r.cut) {
            // Even when requests are hidden, the next response ordinal must align.
            if a.events.len() != b.events.len() { bad.push(a.path); }
            for (i, (x, y)) in a.events.iter().zip(&b.events).enumerate() {
                let event = if c.observe == Observe::Return {
                    unequal(s, x.notification, y.notification)
                } else {
                    let tag = unequal(s, x.tag, y.tag);
                    let args = x.values_differ(s, y);
                    let ram = visible_difference(s, x.ram, y.ram, self.window, &format!("cut_ram{i}"));
                    s.or(&[tag, args, ram])
                };
                bad.push(s.and2(a.path, event));
            }
        }
        s.or(&bad)
    }
}

// The comparison host supplies flat byte RAM and non-mutating input reads.
// Do not license fault-free loads or assume any register values. Only take
// a finite expansion: a widened loop still needs the ordinary path bound.
fn expand(f: &Function, sp: Option<RegId>, limits: RamLimits) -> Result<Option<Function>, String> {
    use ir_passes::specialize::{Budget, Closed};
    if matches!(header(f), Ok(None)) { return Ok(None); }
    let mut budget = Budget::default();
    budget.max_blocks = budget.max_blocks.min(limits.max_states);
    budget.max_visits_per_block = budget.max_visits_per_block.min(limits.max_blocks);
    let residual = ir_passes::specialize(ir_passes::SpecializationInput { function: f, source: &Default::default(), bindings: &BTreeMap::new(), image: &ir_passes::ReadOnlyImage::new(&[])?, budget, calls: Some((Closed { stack_pointer: sp, ..Closed::default() }, &mut |_, _| None)) }, &ir_passes::ObservationContract::canonical(ir_passes::MemoryContract::PreciseFaults, ir_passes::HostBus::GenericBus))?;
    Ok((!residual.stats.budget_hit && matches!(header(&residual.function), Ok(None))).then_some(residual.function))
}

pub(crate) fn complete(fs: [&Function; 2], c: &Contract, limits: RamLimits, loops: bool) -> Result<Verdict, String> {
    let mut e = engine(fs, c, limits)?;
    // Keep the original joint entry bank and replay both original functions,
    // even if specialization removes a register read or a branch.
    let sp = c.private_stack.map(|p| p.sp).filter(|r| e.s.width(e.initial[r]) == 64);
    // Specialization would renumber the original call sites and break ownership.
    let expanded = if loops && c.calls.iter().all(Option::is_none) { [expand(fs[0], sp, limits)?, expand(fs[1], sp, limits)?] } else { [None, None] };
    let bodies = std::array::from_fn(|i| expanded[i].as_ref().unwrap_or(fs[i]));
    let sides = e.pair(bodies, c, limits, None, [None, None])?;
    let [l, r] = &sides;
    let bad = e.violation(&sides, c);
    let Some(mut model) = solve(&mut e.s, &[e.domain, bad])? else {
        e.require_domain(&[l.covered, r.covered])?;
        let proof = if expanded.iter().any(Option::is_some) {
            Proof::Specialized { residual_blocks: expanded.each_ref().map(|f| f.as_ref().map(|f| f.blocks.len())) }
        } else { Proof::Complete };
        return Ok(Verdict::Equivalent(proof));
    };
    if [l.covered, r.covered].iter().any(|&t| model.eval_bool(&e.s, t) != Some(true)) {
        // A clipped path is not a counterexample. Look for an actual mismatch on
        // the paths both sides finished, never infer equivalence from this query.
        model = solve(&mut e.s, &[e.domain, bad, l.covered, r.covered])?
            .ok_or("block or state budget exhausted")?;
    }
    let (replay, faults) = e.witness(&model, fs, c.calls, limits, Some(c))?;
    Ok(match first_difference(c, &replay, &faults) {
        Some(first) => Verdict::Divergent(Box::new(Divergence { first, faults, replay })),
        None => Verdict::Unknown { kind: "replay", reason: "no observed difference in concrete executions".into() },
    })
}

fn fresh(s: &mut Terms, seed: &State, side: usize, memory: Term) -> State {
    let mut new = |name: String, term| {
        let width = s.width(term);
        s.declare_bv(&format!("cut{side}_{name}"), width)
    };
    let mut keys: Vec<_> = seed.values.keys().copied().collect();
    keys.sort_unstable();
    let values = keys.into_iter().map(|id| (id, new(format!("v{}", id.0), seed.values[&id]))).collect();
    let registers = seed.registers.iter().map(|(&id, &t)| (id, new(format!("r{}", id.0), t))).collect();
    State { path: s.tt(), registers, values, memory, sp_branched: false, events: Vec::new(), frame: None, draws: 0 }
}

struct StepCache {
    domain: Term,
    bad: Term,
    again: Term,
    pre: [State; 2],
    post: Option<[State; 2]>,
}

struct AlignFailure {
    reason: String,
    /// Lets fallback-local uncoupled step-construction errors fall through to
    /// phased schedules while keeping the original diagnostic string intact.
    allow_phased: bool,
}

impl AlignFailure {
    fn from_reason(reason: String) -> Self {
        Self { reason, allow_phased: false }
    }

    fn phased_eligible(reason: String) -> Self {
        Self { reason, allow_phased: true }
    }
}

struct ScheduleFailure {
    reason: String,
    used_ticks: u64,
    used_gates: u64,
    allow_phased: bool,
}

fn induct_schedule(
    fs: [&Function; 2],
    headers: [usize; 2],
    strides: [usize; 2],
    c: &Contract,
    limits: RamLimits,
) -> Result<Proof, ScheduleFailure> {
    let mut e = engine(fs, c, limits).map_err(|reason| ScheduleFailure {
        reason,
        used_ticks: 0,
        used_gates: 0,
        allow_phased: false,
    })?;
    let charge = |e: &Engine<'_>, err: AlignFailure| {
        // Match `sat-smt`'s per-query tick unit (`cdcl_ticks + 4 * gates`).
        let stats = e.s.stats();
        let used_ticks = stats.cdcl_ticks.saturating_add(stats.gates.saturating_mul(4));
        ScheduleFailure {
            reason: err.reason,
            used_ticks,
            used_gates: stats.gates,
            allow_phased: err.allow_phased,
        }
    };
    let cuts = [(headers[0], 1), (headers[1], 1)];
    let entry = e.pair(fs, c, limits, Some(cuts), [None, None])
        .map_err(|why| charge(&e, AlignFailure::from_reason(why)))?;
    let ctx = ScheduleCtx { fs, headers, strides, contract: c, limits };
    let alignments = align_entries(&mut e, &ctx, entry)
        .map_err(|why| charge(&e, AlignFailure::from_reason(why)))?;
    let mut last_err = None;
    for (base_domain, aligned) in alignments {
        e.domain = base_domain;
        e.responses.reset_cut();
        match induct_aligned(&mut e, &ctx, base_domain, aligned) {
            Ok(proof) => return Ok(proof),
            Err(err) => {
                if hard_induction_error(&err.reason) && !err.allow_phased {
                    return Err(charge(&e, err));
                }
                last_err = Some(err);
            }
        }
    }
    Err(charge(
        &e,
        last_err.unwrap_or_else(|| AlignFailure::from_reason("entry segments did not align".into())),
    ))
}

fn induct_aligned<'a>(
    e: &mut Engine<'a>,
    ctx: &ScheduleCtx<'a>,
    base_domain: Term,
    aligned: [Summary; 2],
) -> Result<Proof, AlignFailure> {
    let ScheduleCtx { fs, headers, strides, contract: c, limits } = *ctx;
    let sample = match aligned.each_ref().map(|x| x.cut.as_ref()) {
        [Some(a), Some(b)] => {
            let cut_both = e.s.and2(a.path, b.path);
            solve(&mut e.s, &[base_domain, cut_both]).map_err(AlignFailure::from_reason)?
        }
        _ => None,
    };
    let Some(sample) = sample else {
        e.require_domain(&[aligned[0].covered, aligned[1].covered]).map_err(AlignFailure::from_reason)?;
        return Ok(Proof::Complete);
    };
    let [Some(a), Some(b)] = aligned.each_ref().map(|x| x.cut.as_ref()) else {
        return Err(AlignFailure::from_reason("missing paired cut".into()));
    };
    let entry_domain = e.s.and2(base_domain, a.path);
    let entry_domain = e.s.and2(entry_domain, b.path);
    // At a cut we need public equality, not identical spill slots. One arbitrary
    // array plus arbitrary right-hand frame bytes represents every such pair.
    // Re-establish the same relation at each backedge, including aliasing stores.
    let hide = e.window.filter(|&(_, size, _)| size <= 256 && size != 0
        && fs.into_iter().chain(c.calls.into_iter().flatten().flat_map(RamPlan::functions))
            .any(|f| f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op, Op::WriteMem(_)))));
    let coupled = if a.memory == b.memory {
        true
    } else if hide.is_some() || strides != [1, 1] {
        let diff = visible_difference(&mut e.s, a.memory, b.memory, hide, "entry_ram");
        solve(&mut e.s, &[entry_domain, diff]).map_err(AlignFailure::from_reason)?.is_none()
    } else {
        false
    };
    let memory = if coupled {
        let s = &mut e.s;
        let shared = s.declare_array("cut_memory", 64, 8);
        let mut right = shared;
        if let Some((lo, size, _)) = hide {
            reserve_byte_stores(s, size).map_err(AlignFailure::from_reason)?;
            for i in 0..size {
                let offset = s.bv_u64(i, 64);
                let address = s.bvadd(lo, offset);
                let byte = s.declare_bv(&format!("frame{i}"), 8);
                right = s.store(right, address, byte);
            }
        }
        [shared, right]
    } else {
        // Distinct entry images may instead be preserved in full.
        [a.memory, b.memory]
    };
    let seeds = [a.clone(), b.clone()];
    let mut facts = candidates(&e.s, [a, b], (strides != [1, 1]).then_some(&sample));
    // Prove every candidate predicate on all aligned entry-cut executions first.
    facts.retain(|p| p.fails(&mut e.s, &seeds).is_some());
    let mut base_proved = false;
    for _ in 0..64 {
        let base_fails: Vec<(usize, Term)> = facts.iter().enumerate()
            .filter_map(|(i, p)| p.fails(&mut e.s, &seeds).map(|t| (i, t)))
            .collect();
        debug_assert_eq!(base_fails.len(), facts.len());
        let any_fail = e.s.or(&base_fails.iter().map(|&(_, t)| t).collect::<Vec<_>>());
        let Some(model) = solve(&mut e.s, &[entry_domain, any_fail]).map_err(AlignFailure::from_reason)? else {
            base_proved = true;
            break;
        };
        let before = facts.len();
        let fail_map: HashMap<usize, Term> = base_fails.into_iter().collect();
        let mut idx = 0usize;
        facts.retain(|_| {
            let keep = fail_map.get(&idx).is_some_and(|&f| model.eval_bool(&e.s, f) == Some(false));
            idx += 1;
            keep
        });
        if facts.len() == before {
            return Err(AlignFailure::from_reason("entry candidate refinement stalled".into()));
        }
    }
    if !base_proved {
        return Err(AlignFailure::from_reason("entry candidate refinement budget exhausted".into()));
    }

    let pre = [fresh(&mut e.s, a, 0, memory[0]), fresh(&mut e.s, b, 1, memory[1])];
    let mut cut_terms = HashSet::new();
    for state in &pre {
        cut_terms.extend(state.registers.values().copied());
        cut_terms.extend(state.values.values().copied());
    }
    let step_cuts = [(headers[0], strides[0]), (headers[1], strides[1])];
    let mut prev_subst: Option<Vec<(Term, Term)>> = None;
    let mut pair_runs = 0usize;
    let mut uncoupled = false;
    let mut uncoupled_iters = 0usize;
    let mut cached: Option<StepCache> = None;
    // Houdini with sound equality coupling: surviving same-width `Eq`/`Const`
    // predicates share one canonical `Term` across both sides so GF(2)-linear
    // recurrences cancel directly, while every equality stays in `fails` and
    // broken equalities are dropped and uncoupled on the next iteration.
    // For 1:1 schedules, once 16 coupled rebuilds are exhausted, fall back to
    // one uncoupled step run with up to 32 Houdini rounds (pre-81B semantics).
    for _ in 0..64 {
        let mut parent = HashMap::<Term, Term>::new();
        let mut residual = Vec::<Pred>::new();
        let mut subst = Vec::<(Term, Term)>::new();
        if uncoupled {
            residual.clone_from(&facts);
        } else {
            for &pred in &facts {
                if let Some((ta, tb)) = pred.coupling_pair(&e.s, &pre) {
                    if !union_cut(&mut parent, &cut_terms, ta, tb) {
                        residual.push(pred);
                    }
                } else {
                    residual.push(pred);
                }
            }
            subst = cut_terms.iter().copied()
                .filter_map(|t| {
                    let r = find_root(&mut parent, t);
                    (r != t).then_some((t, r))
                })
                .collect();
            subst.sort_unstable();
        }
        if !uncoupled && prev_subst.as_ref() != Some(&subst) && pair_runs >= 16 {
            if strides == [1, 1] {
                uncoupled = true;
                parent.clear();
                residual.clone_from(&facts);
                subst.clear();
            } else {
                return Err(AlignFailure::from_reason("induction coupling budget exhausted".into()));
            }
        }
        if uncoupled {
            uncoupled_iters += 1;
            if uncoupled_iters > 32 {
                return Err(AlignFailure::from_reason("induction refinement budget exhausted".into()));
            }
        }
        if prev_subst.as_ref() != Some(&subst) {
            if !uncoupled {
                pair_runs += 1;
            }
            let pre_coupled = [apply_subst(&pre[0], &mut parent), apply_subst(&pre[1], &mut parent)];
            // Reset domain and cut responses before each step build so earlier
            // dropped equalities cannot constrain a wider later step domain.
            e.domain = base_domain;
            e.responses.reset_cut();
            let mut step = match e.pair(fs, c, limits, Some(step_cuts), pre_coupled.clone().map(Some)) {
                Ok(step) => step,
                // Check `e.s.over_limit()` too: `ram.rs` reports term-store overflow
                // as "segment work budget" or "term or host snapshot budget".
                Err(why) if uncoupled && !e.s.over_limit() && !is_solver_limit(&why) => {
                    return Err(AlignFailure::phased_eligible(why));
                }
                Err(why) => return Err(AlignFailure::from_reason(why)),
            };
            if strides != [1, 1] {
                let two = if strides[0] == 2 { 0 } else { 1 };
                let one = 1 - two;
                if let Some(base_cut) = step[two].cut.clone()
                    && !is_false(&e.s, step[one].covered)
                {
                    let adv_path = e.s.and2(base_cut.path, step[one].covered);
                    if !is_false(&e.s, adv_path)
                        && solve(&mut e.s, &[e.domain, a.path, b.path, adv_path])
                            .map_err(AlignFailure::from_reason)?.is_some()
                    {
                        // A bottom-tested 1-step loop exits on the last 0..=1 iterations
                        // while the top-tested 2-step side stops at its header; finish
                        // those exiting tail paths on the same step response tape.
                        let not_exit = e.s.not(step[one].covered);
                        let stay_path = e.s.and2(base_cut.path, not_exit);
                        step[two].cut = (!is_false(&e.s, stay_path)).then(|| {
                            let mut stay = base_cut.clone();
                            stay.path = stay_path;
                            stay
                        });
                        let mut adv = base_cut;
                        adv.path = adv_path;
                        let stepped = e.run_one(fs[two], c, limits, Some((headers[two], 2)), Some(adv), two)
                            .map_err(AlignFailure::from_reason)?;
                        merge_summary(&mut e.s, &mut step[two], stepped).map_err(AlignFailure::from_reason)?;
                    }
                }
            }
            let step_domain = e.s.and2(e.domain, a.path);
            let step_domain = e.s.and2(step_domain, b.path);
            let mut bad = e.violation(&step, c);
            let mut again = e.s.ff();
            let post_cuts = if let [Some(l), Some(r)] = step.each_ref().map(|x| x.cut.as_ref()) {
                again = e.s.and2(l.path, r.path);
                let changed = if coupled {
                    visible_difference(&mut e.s, l.memory, r.memory, hide, "next_ram")
                } else {
                    let left = visible_difference(&mut e.s, a.memory, l.memory, None, "next_left");
                    let right = visible_difference(&mut e.s, b.memory, r.memory, None, "next_right");
                    e.s.or2(left, right)
                };
                let lost = e.s.and2(again, changed);
                bad = e.s.or2(bad, lost);
                Some([l.clone(), r.clone()])
            } else {
                None
            };
            prev_subst = Some(subst);
            cached = Some(StepCache { domain: step_domain, bad, again, pre: pre_coupled, post: post_cuts });
            if let Some(StepCache { post: Some(post), .. }) = &cached {
                let before = facts.len();
                facts.retain(|p| p.holds(&mut e.s, post).is_some());
                if facts.len() != before {
                    continue;
                }
            }
        }
        let StepCache { domain: step_domain, bad, again, pre: pre_coupled, post: post_cuts } =
            cached.as_ref().expect("step built");
        let hyp_terms: Vec<Term> = residual.iter()
            .filter_map(|p| p.holds(&mut e.s, pre_coupled))
            .collect();
        let hypothesis = e.s.and(&hyp_terms);
        let fail_terms: Vec<(usize, Term)> = if let Some(post) = post_cuts {
            let before = facts.len();
            let mut out = Vec::with_capacity(before);
            let mut missing = false;
            for (i, p) in facts.iter().enumerate() {
                if let Some(t) = p.fails(&mut e.s, post) {
                    out.push((i, t));
                } else {
                    missing = true;
                }
            }
            if missing {
                let valid: HashSet<usize> = out.iter().map(|&(i, _)| i).collect();
                let mut idx = 0usize;
                facts.retain(|_| {
                    let keep = valid.contains(&idx);
                    idx += 1;
                    keep
                });
                debug_assert!(facts.len() < before);
                continue;
            }
            debug_assert_eq!(out.len(), facts.len());
            out
        } else {
            Vec::new()
        };
        let fails = e.s.or(&fail_terms.iter().map(|&(_, t)| t).collect::<Vec<_>>());
        let Some(model) = solve(&mut e.s, &[*step_domain, hypothesis, *again, fails])
            .map_err(AlignFailure::from_reason)?
        else {
            // The entry segment may satisfy its premises while the single abstract step
            // (or the retained cut invariant together with it) admits no execution.
            // Note: lockstep and phased lockstep induction verify single-step
            // satisfiability only, not termination or multi-iteration canonical-trace
            // existence from entry.
            if solve(&mut e.s, &[*step_domain, hypothesis]).map_err(AlignFailure::from_reason)?.is_none() {
                return Err(AlignFailure::from_reason("contract: empty paired step domain".into()));
            }
            if solve(&mut e.s, &[*step_domain, hypothesis, *bad]).map_err(AlignFailure::from_reason)?.is_none() {
                let proof = if strides == [1, 1] {
                    Proof::Lockstep { headers, equalities: facts.len() }
                } else {
                    Proof::PhasedLockstep { headers, strides, equalities: facts.len() }
                };
                return Ok(proof);
            }
            return Err(AlignFailure::from_reason("paired cut, memory or exit relation not inductive".into()));
        };
        let before = facts.len();
        let fail_map: HashMap<usize, Term> = fail_terms.into_iter().collect();
        let mut idx = 0usize;
        facts.retain(|_| {
            let keep = fail_map.get(&idx).is_some_and(|&f| model.eval_bool(&e.s, f) == Some(false));
            idx += 1;
            keep
        });
        if facts.len() == before {
            return Err(AlignFailure::from_reason("induction refinement stalled".into()));
        }
    }
    Err(AlignFailure::from_reason("induction refinement budget exhausted".into()))
}

/// Try `[(1, 1), (2, 1), (1, 2)]`. `sat-smt` enforces `max_ticks`
/// (`cdcl_ticks + 4 * gates`) per `check_sat` call and `max_gates` over each
/// solver's lifetime; this loop debits each failed schedule's cumulative
/// `cdcl_ticks + 4 * gates` and `gates` from the budget passed to later
/// schedules (so ticks are not a hard aggregate cap across queries within one
/// schedule).
pub(crate) fn induct_phased(
    fs: [&Function; 2],
    headers: [usize; 2],
    c: &Contract,
    limits: RamLimits,
) -> Result<Proof, String> {
    let mut remaining = limits;
    let mut first_err: Option<String> = None;
    let mut extra_errs = Vec::new();
    for strides in [[1, 1], [2, 1], [1, 2]] {
        match induct_schedule(fs, headers, strides, c, remaining) {
            Ok(proof) => return Ok(proof),
            Err(ScheduleFailure { reason, used_ticks, used_gates, allow_phased }) => {
                remaining.max_ticks = remaining.max_ticks.saturating_sub(used_ticks);
                remaining.max_gates = remaining.max_gates.saturating_sub(used_gates);
                if strides == [1, 1] && hard_induction_error(&reason) && !allow_phased {
                    return Err(reason);
                }
                if is_solver_limit(&reason) {
                    return Err(match first_err {
                        Some(first) => format!("{first} ({}:{}: {reason})", strides[0], strides[1]),
                        None => reason,
                    });
                }
                if first_err.is_none() {
                    first_err = Some(reason);
                } else {
                    extra_errs.push(format!("{}:{}: {reason}", strides[0], strides[1]));
                }
                if (limits.max_ticks > 0 && remaining.max_ticks == 0)
                    || (limits.max_gates > 0 && remaining.max_gates == 0)
                {
                    break;
                }
            }
        }
    }
    let base = first_err.expect("at least one schedule");
    if extra_errs.is_empty() {
        Err(base)
    } else {
        Err(format!("{base} ({})", extra_errs.join("; ")))
    }
}
