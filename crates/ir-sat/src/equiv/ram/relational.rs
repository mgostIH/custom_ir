//! Paired acyclic segments over the RAM executor. Cut states are not terminal
//! states: a proof covers every path to either an exit or the next paired cut.
use super::*;
use crate::compare::{Contract, Divergence, Observe, Proof, Verdict, first_difference};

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

fn engine(fs: [&Function; 2], c: &Contract, limits: RamLimits) -> Result<Engine, String> {
    let mut bank = register_widths(fs)?;
    for (&id, &width) in &c.entry_widths {
        if bank.insert(id, width).is_some_and(|w| w != width) {
            return Err(format!("contract: reg{} disagrees with ABI width", id.0));
        }
    }
    if let Some(id) = c.registers.iter().find(|id| !bank.contains_key(id)) {
        return Err(format!("contract: reg{} has no declared width", id.0));
    }
    if let Some(stack) = c.private_stack && (!bank.contains_key(&stack.sp) || !stack.alignment.is_power_of_two()) {
        return Err("contract: expected a declared SP and power-of-two alignment".into());
    }
    let config = Config { tick_limit: Some(limits.max_ticks), gate_limit: limits.max_gates, ..Config::default() };
    let contract = RamContract { private_stack: c.private_stack, calls: None };
    let mut e = Engine::new(Solver::with_config(config), fs[0], &bank, &contract)?;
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
        if c.canonical_48 {
            let canonical = canonical_interval(s, lo, top);
            e.domain = s.and2(e.domain, canonical);
        }
        for (start, end) in c.sides.iter().flat_map(Side::ranges) {
            let start = s.bv_u64(start, 64);
            let end = s.bv_u64(end, 64);
            let below = s.bvult(top, start);
            let above = s.bvult(end, lo);
            let outside = s.or2(below, above);
            e.domain = s.and2(e.domain, outside);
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

impl Engine {
    fn pair(&mut self, fs: [&Function; 2], c: &Contract, limits: RamLimits, cuts: Option<[usize; 2]>,
        starts: [Option<State>; 2]) -> Result<[Summary; 2], String> {
        let left = (!c.sides[0].image.0.is_empty()).then(|| self.s.declare_array("left_image", 64, 8));
        let right = if c.sides[1].image == c.sides[0].image { left } else {
            (!c.sides[1].image.0.is_empty()).then(|| self.s.declare_array("right_image", 64, 8))
        };
        let mut run = |i: usize, start| {
            let view = (&c.sides[i], [left, right][i]);
            let mut out = self.segment(fs[i], limits, cuts.map(|h| h[i]), start, Some(view))?;
            out.registers = self.initial.keys().zip(&out.registers)
                .filter_map(|(id, &t)| c.registers.contains(id).then_some(t)).collect();
            if c.observe != Observe::Ram { out.memory = self.memory; }
            if c.observe == Observe::Return { out.events.clear(); }
            Ok::<_, String>(out)
        };
        let [a, b] = starts;
        Ok([run(0, a)?, run(1, b)?])
    }

    fn no_abstract_image(&mut self) -> Option<Term> {
        if self.abstract_image_hits.is_empty() {
            return None;
        }
        let any = self.s.or(&self.abstract_image_hits);
        Some(self.s.not(any))
    }

    fn require_domain(
        &mut self, fs: [&Function; 2], c: &Contract, limits: RamLimits, extra: &[Term], stop_at: Option<[usize; 2]>,
    ) -> Result<(), String> {
        if !self.canonical_48 { return Ok(()); }
        let mut conj = Vec::with_capacity(2 + extra.len());
        conj.push(self.domain);
        conj.extend_from_slice(extra);
        if let Some(concrete_only) = self.no_abstract_image() {
            conj.push(concrete_only);
            if solve(&mut self.s, &conj)?.is_some() {
                return Ok(());
            }
            conj.pop();
            let Some(model) = solve(&mut self.s, &conj)? else {
                return Err("contract: no joint canonical execution".into());
            };
            // Confirm that an abstract-image SAT witness stays inside the
            // canonical domain under actual loader bytes.
            self.witness_until(&model, fs, &BTreeMap::new(), limits, Some(c), stop_at)
                .map_err(|_| "contract: cannot confirm concrete canonical execution across large immutable image".to_string())?;
            return Ok(());
        }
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
            if c.observe != Observe::Return {
                for (i, (x, y)) in a.events.iter().zip(&b.events).enumerate() {
                    let tag = unequal(s, x.tag, y.tag);
                    let args = x.values_differ(s, y);
                    let ram = visible_difference(s, x.ram, y.ram, self.window, &format!("cut_ram{i}"));
                    let event = s.or(&[tag, args, ram]);
                    bad.push(s.and2(a.path, event));
                }
            }
        }
        s.or(&bad)
    }
}

// The comparison host supplies flat byte RAM and non-mutating input reads.
// Do not license fault-free loads or assume any register values. Only take
// a finite expansion: a widened loop still needs the ordinary path bound.
fn expand(f: &Function, sp: Option<RegId>, limits: RamLimits) -> Result<Option<Function>, String> {
    use ir_passes::specialize::{Budget, Closed, specialize_closed};
    if matches!(header(f), Ok(None)) { return Ok(None); }
    let mut budget = Budget::default();
    budget.max_blocks = budget.max_blocks.min(limits.max_states);
    budget.max_visits_per_block = budget.max_visits_per_block.min(limits.max_blocks);
    let residual = specialize_closed(f, &Default::default(), &BTreeMap::new(), &ir_passes::ReadOnlyImage::new(&[])?,
        budget, Closed { stack_pointer: sp, ..Closed::default() }, &mut |_, _| None)?;
    Ok((!residual.stats.budget_hit && matches!(header(&residual.function), Ok(None))).then_some(residual.function))
}

pub(crate) fn complete(fs: [&Function; 2], c: &Contract, limits: RamLimits, loops: bool) -> Result<Verdict, String> {
    let mut e = engine(fs, c, limits)?;
    // Keep the original joint entry bank and replay both original functions,
    // even if specialization removes a register read or a branch.
    let sp = c.private_stack.map(|p| p.sp).filter(|r| e.s.width(e.initial[r]) == 64);
    let expanded = if loops { [expand(fs[0], sp, limits)?, expand(fs[1], sp, limits)?] } else { [None, None] };
    let bodies = std::array::from_fn(|i| expanded[i].as_ref().unwrap_or(fs[i]));
    let sides = e.pair(bodies, c, limits, None, [None, None])?;
    let [l, r] = &sides;
    let bad = e.violation(&sides, c);
    let Some(mut model) = solve(&mut e.s, &[e.domain, bad])? else {
        e.require_domain(fs, c, limits, &[l.covered, r.covered], None)?;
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
    let (replay, faults) = e.witness(&model, fs, &BTreeMap::new(), limits, Some(c))?;
    Ok(match first_difference(c, &replay, &faults) {
        Some(first) => Verdict::Divergent(Box::new(Divergence { first, faults, replay })),
        None => Verdict::Unknown { kind: "replay", reason: "no observed difference in concrete executions".into() },
    })
}

/// One candidate equality, true by construction on entry (identical terms).
/// The two terms below are its hypothesis and its negated postcondition.
struct Candidate { hypothesis: Term, fails: Term }

fn fresh(s: &mut Terms, seed: &State, side: usize, memory: Term) -> State {
    let mut new = |name: String, term| {
        let width = s.width(term);
        s.declare_bv(&format!("cut{side}_{name}"), width)
    };
    let mut keys: Vec<_> = seed.values.keys().copied().collect();
    keys.sort_unstable();
    let values = keys.into_iter().map(|id| (id, new(format!("v{}", id.0), seed.values[&id]))).collect();
    let registers = seed.registers.iter().map(|(&id, &t)| (id, new(format!("r{}", id.0), t))).collect();
    State { path: s.tt(), registers, values, memory, sp_branched: false, events: Vec::new() }
}

fn candidates(s: &mut Terms, seeds: [&State; 2], pre: &[State; 2], post: [&State; 2]) -> Vec<Candidate> {
    let mut groups = HashMap::<Term, Vec<(Term, Term)>>::new();
    let mut out = Vec::new();
    // Try both loop constants and cross-side (including renamed) state cells.
    // Capping each class only weakens the proposed invariant.
    let mut add = |base: Term, before: Term, after: Term| {
        let group = groups.entry(base).or_default();
        for &(x, y) in group.iter().take(16).chain(std::iter::once(&(base, base))) {
            out.push(Candidate { hypothesis: s.eq(x, before), fails: unequal(s, y, after) });
        }
        group.push((before, after));
    };
    for i in 0..2 {
        let (a, b, d) = (seeds[i], &pre[i], post[i]);
        for (&id, &t) in &b.registers { add(a.registers[&id], t, d.registers[&id]); }
        let mut keys: Vec<_> = b.values.keys().copied().collect();
        keys.sort_unstable();
        for id in keys {
            if let Some(&v) = d.values.get(&id) { add(a.values[&id], b.values[&id], v); }
        }
    }
    out
}

pub(crate) fn induct(fs: [&Function; 2], headers: [usize; 2], c: &Contract, limits: RamLimits) -> Result<usize, String> {
    let mut e = engine(fs, c, limits)?;
    let entry = e.pair(fs, c, limits, Some(headers), [None, None])?;
    e.require_domain(fs, c, limits, &[], Some(headers))?;
    let bad = e.violation(&entry, c);
    if solve(&mut e.s, &[e.domain, bad])?.is_some() { return Err("entry segments did not align".into()); }
    let [Some(a), Some(b)] = entry.each_ref().map(|x| x.cut.as_ref()) else { return Err("missing paired cut".into()); };
    let domain = e.s.and2(e.domain, a.path);
    let domain = e.s.and2(domain, b.path);
    // At a cut we need public equality, not identical spill slots. One arbitrary
    // array plus arbitrary right-hand frame bytes represents every such pair.
    // Re-establish the same relation at each backedge, including aliasing stores.
    let hide = e.window.filter(|&(_, size, _)| size <= 256 && size != 0
        && fs.iter().any(|f| f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op, Op::WriteMem(_)))));
    let coupled = if a.memory == b.memory { true } else if hide.is_some() {
        let diff = visible_difference(&mut e.s, a.memory, b.memory, hide, "entry_ram");
        solve(&mut e.s, &[domain, diff])?.is_none()
    } else { false };
    let memory = if coupled {
        let s = &mut e.s;
        let shared = s.declare_array("cut_memory", 64, 8);
        let mut right = shared;
        if let Some((lo, size, _)) = hide {
            reserve_byte_stores(s, size)?;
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
    let pre = [fresh(&mut e.s, a, 0, memory[0]), fresh(&mut e.s, b, 1, memory[1])];
    e.induction_step = true;
    e.reads.clear();
    e.host_registers.clear();
    let step = e.pair(fs, c, limits, Some(headers), pre.clone().map(Some))?;
    let no_abstract_step = if e.canonical_48 { e.no_abstract_image() } else { None };
    let domain = e.s.and2(domain, e.domain);
    let mut bad = e.violation(&step, c);
    let s = &mut e.s;
    let mut facts = Vec::new();
    let mut again = s.ff();
    if let [Some(l), Some(r)] = step.each_ref().map(|x| x.cut.as_ref()) {
        again = s.and2(l.path, r.path);
        let changed = if coupled {
            visible_difference(s, l.memory, r.memory, hide, "next_ram")
        } else {
            let left = visible_difference(s, a.memory, l.memory, None, "next_left");
            let right = visible_difference(s, b.memory, r.memory, None, "next_right");
            s.or2(left, right)
        };
        let lost = s.and2(again, changed);
        bad = s.or2(bad, lost);
        facts = candidates(s, [a, b], &pre, [l, r]);
    }
    // Houdini: a failed candidate is not a program difference. Keep only a
    // conjunction whose simultaneous preservation is UNSAT to refute.
    for _ in 0..32 {
        let hypothesis = s.and(&facts.iter().map(|f| f.hypothesis).collect::<Vec<_>>());
        let fails = s.or(&facts.iter().map(|f| f.fails).collect::<Vec<_>>());
        let Some(model) = solve(s, &[domain, hypothesis, again, fails])? else {
            // The entry segment may satisfy its premises while the single abstract step
            // (or the retained cut equalities together with it) admits no execution.
            // Note: lockstep induction verifies single-step satisfiability only, not
            // termination or multi-iteration canonical-trace existence from entry.
            if solve(s, &[domain, hypothesis])?.is_none() {
                return Err("contract: empty paired step domain".into());
            }
            if let Some(concrete_only) = no_abstract_step
                && solve(s, &[domain, hypothesis, concrete_only])?.is_none()
            {
                return Err("contract: cannot confirm concrete canonical step across large immutable image".into());
            }
            if solve(s, &[domain, hypothesis, bad])?.is_none() { return Ok(facts.len()); }
            return Err("paired cut, memory or exit relation not inductive".into());
        };
        facts.retain(|f| model.eval_bool(s, f.fails) == Some(false));
    }
    Err("induction refinement budget exhausted".into())
}
