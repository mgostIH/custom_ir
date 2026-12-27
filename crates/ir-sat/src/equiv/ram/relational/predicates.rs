//! Cut predicate candidates, union-find equality coupling, and parity-peel guards.
use std::collections::HashSet;

use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) enum Slot {
    Register(usize, RegId),
    Value(usize, ValueId),
}

impl Slot {
    fn side(self) -> usize {
        match self {
            Self::Register(side, _) | Self::Value(side, _) => side,
        }
    }

    fn get(self, states: &[State; 2]) -> Option<Term> {
        match self {
            Self::Register(side, id) => states[side].registers.get(&id).copied(),
            Self::Value(side, id) => states[side].values.get(&id).copied(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) enum Pred {
    Eq(Slot, Slot),
    Const(Slot, Term),
    Parity(Slot, u64),
    Offset(Slot, Slot, i64),
    NonZero(Slot),
    GeTwo(Slot),
    DiffParity(Distance, u64),
    DiffGeTwo(Distance),
    /// A zero offset is equality of remaining distances.
    DiffOffset(Distance, Distance, i64),
    /// The low bit of the scalar entry distance is fixed across all steps.
    DiffPhase(Distance, Distance, Term),
}

/// Cancel a common base in a small modular sum before bit-blasting. In
/// particular (p + offset + k) - p is independent of every bit of p.
fn without(s: &mut Terms, sum: Term, base: Term, depth: u8) -> Option<Term> {
    if depth == 0 || !matches!(s.kind(sum), sat_smt::Kind::BvAdd) { return None; }
    let &[x, y] = s.args(sum) else { return None };
    if x == base { return Some(y); }
    if y == base { return Some(x); }
    if let Some(rest) = without(s, x, base, depth - 1) { return Some(s.bvadd(rest, y)); }
    let rest = without(s, y, base, depth - 1)?;
    Some(s.bvadd(x, rest))
}

impl Distance {
    fn terms(self, s: &Terms, states: &[State; 2]) -> Option<(Term, Term)> {
        let values = &states[self.side].values;
        let (end, cur) = (*values.get(&self.end)?, *values.get(&self.cur)?);
        (s.sort(end).is_bv() && s.sort(cur).is_bv()
            && s.width(end) == s.width(cur) && (2..=64).contains(&s.width(end))).then_some((end, cur))
    }

    fn compared(self, other: Self, s: &mut Terms, states: &[State; 2]) -> Option<(Term, Term)> {
        let (end, cur) = self.terms(s, states)?;
        let (peer_end, peer_cur) = other.terms(s, states)?;
        if s.width(end) != s.width(peer_end) { return None; }
        // Cancel only *identical* terms, including those shared by checked
        // equality coupling. This is modular subtraction, not pointer order.
        Some(if let Some(x) = without(s, end, cur, 3)
            && let Some(y) = without(s, peer_end, peer_cur, 3)
        {
            (x, y)
        } else if cur == peer_cur {
            (end, peer_end)
        } else {
            (s.bvsub(end, cur), s.bvsub(peer_end, peer_cur))
        })
    }
}

fn eval_offset_rhs(s: &mut Terms, base: Term, offset: i64, width: u32) -> Term {
    if offset > 0 {
        let delta = s.bv_u64(offset as u64, width);
        s.bvadd(base, delta)
    } else {
        let delta = s.bv_u64((-offset) as u64, width);
        s.bvsub(base, delta)
    }
}

impl Pred {
    pub(super) fn holds(self, s: &mut Terms, states: &[State; 2]) -> Option<Term> {
        Some(match self {
            Self::Eq(a, b) => {
                let (ta, tb) = widen(s, a.get(states)?, b.get(states)?);
                s.eq(ta, tb)
            }
            Self::Const(a, seed) => {
                let (ta, tb) = widen(s, a.get(states)?, seed);
                s.eq(ta, tb)
            }
            Self::Parity(a, p) => {
                let bit = s.extract(a.get(states)?, 0, 0);
                let want = s.bv_u64(p, 1);
                s.eq(bit, want)
            }
            Self::Offset(a, b, off) => {
                let (ta, tb) = (a.get(states)?, b.get(states)?);
                let w = s.width(ta);
                if w != s.width(tb) { return None; }
                let rhs = eval_offset_rhs(s, tb, off, w);
                s.eq(ta, rhs)
            }
            Self::NonZero(a) => {
                let ta = a.get(states)?;
                let zero = s.bv_zero(s.width(ta));
                let eq = s.eq(ta, zero);
                s.not(eq)
            }
            Self::GeTwo(a) => {
                let ta = a.get(states)?;
                let two = s.bv_u64(2, s.width(ta));
                s.bvuge(ta, two)
            }
            Self::DiffParity(d, parity) => {
                let (end, cur) = d.terms(s, states)?;
                let remaining = without(s, end, cur, 3).unwrap_or_else(|| s.bvsub(end, cur));
                parity_match(s, remaining, parity)
            }
            Self::DiffGeTwo(d) => {
                let (end, cur) = d.terms(s, states)?;
                if let Some(distance) = without(s, end, cur, 3) {
                    let two = s.bv_u64(2, s.width(distance));
                    return Some(s.bvuge(distance, two));
                }
                // Unsigned (end - cur) >= 2 iff end is neither cur nor cur+1,
                // including when either addition wraps.
                let one = s.bv_u64(1, s.width(cur));
                let next = s.bvadd(cur, one);
                let nonzero = unequal(s, end, cur);
                let not_one = unequal(s, end, next);
                s.and2(nonzero, not_one)
            }
            Self::DiffOffset(a, b, offset) => {
                let (x, y) = a.compared(b, s, states)?;
                let rhs = eval_offset_rhs(s, y, offset, s.width(x));
                s.eq(x, rhs)
            }
            Self::DiffPhase(a, b, bit) => {
                let (x, y) = a.compared(b, s, states)?;
                let odd = is_set(s, bit);
                let same = s.eq(x, y);
                let one = s.bv_u64(1, s.width(y));
                let next = s.bvadd(y, one);
                let extra = s.eq(x, next);
                s.ite(odd, extra, same)
            }
        })
    }

    pub(super) fn fails(self, s: &mut Terms, states: &[State; 2]) -> Option<Term> {
        let h = self.holds(s, states)?;
        Some(s.not(h))
    }

    pub(super) fn coupling_pair(self, s: &Terms, pre: &[State; 2]) -> Option<(Term, Term)> {
        let (a, b) = match self {
            Self::Eq(x, y) => (x.get(pre)?, y.get(pre)?),
            Self::Const(x, seed) => (x.get(pre)?, seed),
            Self::Parity(..) | Self::Offset(..) | Self::NonZero(..) | Self::GeTwo(..)
            | Self::DiffParity(..) | Self::DiffGeTwo(..) | Self::DiffOffset(..) | Self::DiffPhase(..) => return None,
        };
        (s.sort(a).is_bv() && s.sort(b).is_bv() && s.width(a) == s.width(b)).then_some((a, b))
    }
}

pub(super) fn find_root(parent: &mut HashMap<Term, Term>, mut x: Term) -> Term {
    let mut root = x;
    while let Some(&p) = parent.get(&root) {
        if p == root { break; }
        root = p;
    }
    while let Some(&p) = parent.get(&x) {
        if p == root { break; }
        parent.insert(x, root);
        x = p;
    }
    root
}

/// Union two terms in the substitution graph. Non-cut terms remain roots and
/// are never merged with one another so entry constraints remain untouched.
pub(super) fn union_cut(parent: &mut HashMap<Term, Term>, cut_terms: &HashSet<Term>, a: Term, b: Term) -> bool {
    let ra = find_root(parent, a);
    let rb = find_root(parent, b);
    if ra == rb { return true; }
    match (cut_terms.contains(&ra), cut_terms.contains(&rb)) {
        (false, false) => false,
        (false, true) => { parent.insert(rb, ra); true }
        (true, false) => { parent.insert(ra, rb); true }
        (true, true) => {
            if ra <= rb { parent.insert(rb, ra); } else { parent.insert(ra, rb); }
            true
        }
    }
}

pub(super) fn apply_subst(state: &State, parent: &mut HashMap<Term, Term>) -> State {
    let registers = state.registers.iter().map(|(&id, &t)| (id, find_root(parent, t))).collect();
    let values = state.values.iter().map(|(&id, &t)| (id, find_root(parent, t))).collect();
    State {
        path: state.path,
        frame: state.frame.clone(),
        draws: state.draws,
        values,
        registers,
        memory: state.memory,
        events: state.events.clone(),
        sp_branched: state.sp_branched,
    }
}

fn collect_slots(states: &[State; 2]) -> Vec<(Slot, Term)> {
    let mut out = Vec::new();
    for (side, state) in states.iter().enumerate() {
        for (&id, &t) in &state.registers {
            out.push((Slot::Register(side, id), t));
        }
        let mut keys: Vec<_> = state.values.keys().copied().collect();
        keys.sort_unstable();
        for id in keys {
            out.push((Slot::Value(side, id), state.values[&id]));
        }
    }
    out
}

/// Return the current pass's candidates and whether a further pass can
/// strengthen them. No sample-derived predicate enters the core proof.
pub(super) fn candidates(
    s: &mut Terms, seeds: &[State; 2], sample: &Model, ctx: &ScheduleCtx<'_>,
) -> (Vec<Pred>, bool) {
    let pointers = ctx.pointers;
    let mut slots = collect_slots(seeds);
    let mut groups = HashMap::<Term, Vec<Slot>>::new();
    let mut seen = HashSet::<Pred>::new();
    let mut out = Vec::new();
    let mut push = |p: Pred| {
        if seen.insert(p) { out.push(p); }
    };
    // The advancing cursors should agree with each other, not stay equal
    // to the entry base. The scalar end is related by phase, so the step
    // need not also expand it as a sum of the original inputs.
    let by_distance = pointers.map(|Pair { scalar, unrolled }| [
        Slot::Value(scalar.side, scalar.cur),
        Slot::Value(unrolled.side, unrolled.cur),
        Slot::Value(scalar.side, scalar.end),
    ]);
    // Exact entry-term equality groups (loop constants and cross-side cells).
    for &(slot, base) in &slots {
        if by_distance.is_some_and(|iv| iv.contains(&slot)) { continue; }
        let group = groups.entry(base).or_default();
        for &x in group.iter().take(16) {
            push(Pred::Eq(x, slot));
        }
        push(Pred::Const(slot, base));
        group.push(slot);
    }
    if ctx.strides == [1, 1] { return (out, false); }
    if let Some(Pair { scalar, unrolled }) = pointers {
        push(Pred::Eq(Slot::Value(scalar.side, scalar.cur), Slot::Value(unrolled.side, unrolled.cur)));
        // A loop-local endpoint gives no entry distance. Keep the cheap
        // cursor hypothesis without sampling unrelated entry expressions.
        let (Some((end, cur)), Some((other_end, _))) = (scalar.terms(s, seeds), unrolled.terms(s, seeds))
            else { return (out, false) };
        if s.width(end) != s.width(other_end) { return (out, false); }
        let initial = without(s, end, cur, 3).unwrap_or_else(|| s.bvsub(end, cur));
        let phase = s.extract(initial, 0, 0);
        push(Pred::DiffPhase(scalar, unrolled, phase));
        for offset in [0, 1] {
            push(Pred::DiffOffset(scalar, unrolled, offset));
        }
        push(Pred::DiffGeTwo(unrolled));
        for parity in [0, 1] { push(Pred::DiffParity(unrolled, parity)); }
    }
    // A one-bit result can depend on arbitrarily wide operands. Defer
    // *all* sampled guesses, including generic parity and offset guesses.
    if !ctx.sampled { return (out, true); }
    if let Some(Pair { scalar, unrolled }) = pointers {
        // Cursor identity says nothing about accumulator identity. Sample
        // carried equalities alongside the distances, prioritizing header
        // phis over registers. Never reintroduce entry-only SSA guards.
        slots.clear();
        for d in [scalar, unrolled] {
            let state = &seeds[d.side];
            let header = &ctx.fs[d.side].blocks[ctx.headers[d.side]];
            for param in &header.params {
                if param.id != d.cur && param.id != d.end {
                    slots.push((Slot::Value(d.side, param.id), state.values[&param.id]));
                }
            }
            slots.extend(state.registers.iter().map(|(&id, &t)| (Slot::Register(d.side, id), t)));
        }
    }
    // Concrete entry-sample pruning only drops obviously false candidates;
    // base-case Houdini still proves every retained predicate on all inputs.
    let mut scalar = [Vec::new(), Vec::new()];
    let mut eval = sample.evaluator(s);
    for &(slot, term) in &slots {
        if !s.sort(term).is_bv() { continue; }
        let width = s.width(term);
        if width == 0 || width > 64 || scalar[slot.side()].len() >= 24 { continue; }
        let Some(val) = eval.eval_bv(term) else { continue; };
        let v = val.low_u64();
        if pointers.is_none() {
            if width >= 2 {
                push(Pred::Parity(slot, v & 1));
                if v >= 2 { push(Pred::GeTwo(slot)); }
            }
            if v != 0 { push(Pred::NonZero(slot)); }
        }
        scalar[slot.side()].push((slot, width, v));
    }
    let mut extra_eq = 0usize;
    let mut extra_off = 0usize;
    // Propose matching register/value IDs before arbitrary cross-name pairs so
    // an all-zero sample model cannot starve loop-carried phis out of the cap.
    for want_same_slot in [true, false] {
        for &(s0, w0, v0) in &scalar[0] {
            for &(s1, w1, v1) in &scalar[1] {
                if w0 != w1 || same_slot(s0, s1) != want_same_slot { continue; }
                if v0 == v1 {
                    if !want_same_slot && extra_eq >= 32 { continue; }
                    if seen.insert(Pred::Eq(s0, s1)) {
                        out.push(Pred::Eq(s0, s1));
                        if !want_same_slot { extra_eq += 1; }
                    }
                } else if pointers.is_none() && w0 >= 2 && extra_off < 32 {
                    let mask = if w0 == 64 { u64::MAX } else { (1u64 << w0) - 1 };
                    let d = v0.wrapping_sub(v1) & mask;
                    let neg = d.wrapping_neg() & mask;
                    let off = if (1..=4).contains(&d) {
                        Some(d as i64)
                    } else if (1..=4).contains(&neg) {
                        Some(-(neg as i64))
                    } else {
                        None
                    };
                    if let Some(off) = off && seen.insert(Pred::Offset(s0, s1, off)) {
                        out.push(Pred::Offset(s0, s1, off));
                        extra_off += 1;
                    }
                }
            }
        }
    }
    (out, false)
}

fn parity_terms(s: &Terms, state: &State) -> Vec<(Slot, Term, u32)> {
    let mut out = Vec::new();
    for (&id, &t) in &state.registers {
        if s.sort(t).is_bv() && (2..=64).contains(&s.width(t)) {
            out.push((Slot::Register(0, id), t, s.width(t)));
        }
        if out.len() >= 16 { return out; }
    }
    let mut keys: Vec<_> = state.values.keys().copied().collect();
    keys.sort_unstable();
    for id in keys {
        let t = state.values[&id];
        if s.sort(t).is_bv() && (2..=64).contains(&s.width(t)) {
            out.push((Slot::Value(0, id), t, s.width(t)));
        }
        if out.len() >= 16 { break; }
    }
    out
}

fn same_slot(a: Slot, b: Slot) -> bool {
    match (a, b) {
        (Slot::Register(_, x), Slot::Register(_, y)) => x == y,
        (Slot::Value(_, x), Slot::Value(_, y)) => x == y,
        _ => false,
    }
}

fn parity_mismatch(s: &mut Terms, term: Term, parity: u64) -> Term {
    let bit = s.extract(term, 0, 0);
    let want = s.bv_u64(parity, 1);
    let eq = s.eq(bit, want);
    s.not(eq)
}

fn parity_match(s: &mut Terms, term: Term, parity: u64) -> Term {
    let bit = s.extract(term, 0, 0);
    let want = s.bv_u64(parity, 1);
    s.eq(bit, want)
}

pub(super) fn parity_peel_guards(
    e: &mut Engine<'_>,
    pre_align_domain: Term,
    two_cut: &State,
    one_cut: &State,
) -> Result<Vec<Term>, RamError> {
    let one_vars = parity_terms(&e.s, one_cut);
    let two_vars = parity_terms(&e.s, two_cut);
    let mut seen = HashSet::<(Term, u64)>::new();
    let mut guards = Vec::new();
    for (one_slot, one_term, one_w) in one_vars {
        for parity in [0u64, 1u64] {
            let bad_p = parity_mismatch(&mut e.s, one_term, parity);
            if solve(&mut e.s, &[pre_align_domain, one_cut.path, bad_p])?.is_some() {
                continue;
            }
            // Match variables on the 2-step side that agree with `one_term`
            // whenever they already have the target parity (preferring same ID).
            let mut matched: Vec<_> = two_vars.iter().copied().filter(|&(_, _, w)| w == one_w).collect();
            matched.sort_by_key(|&(slot, _, _)| !same_slot(slot, one_slot));
            for (_, two_term, _) in matched {
                if seen.contains(&(two_term, parity)) { continue; }
                let two_bad = parity_mismatch(&mut e.s, two_term, parity);
                if solve(&mut e.s, &[pre_align_domain, two_cut.path, two_bad])?.is_none() {
                    continue;
                }
                let two_ok = parity_match(&mut e.s, two_term, parity);
                let diff = unequal(&mut e.s, two_term, one_term);
                if solve(&mut e.s, &[pre_align_domain, two_cut.path, one_cut.path, two_ok, diff])?.is_none() {
                    seen.insert((two_term, parity));
                    guards.push(two_bad);
                    if guards.len() >= 4 { return Ok(guards); }
                }
            }
        }
    }
    Ok(guards)
}
