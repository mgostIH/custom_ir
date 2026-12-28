//! Summary merging and phased entry alignment for relational cut induction.
use super::predicates::parity_peel_guards;
use super::*;

fn merge_summary(s: &mut Terms, dst: &mut Summary, src: Summary) -> Result<(), RamError> {
    dst.clipped = s.or2(dst.clipped, src.clipped);
    if !is_false(s, src.covered) {
        let path = src.covered;
        if is_false(s, dst.covered) {
            dst.kind = src.kind;
            dst.memory = src.memory;
            dst.registers = src.registers;
            dst.returns = src.returns;
            dst.context = src.context;
            dst.target = src.target;
            dst.events = src.events;
        } else {
            merge(s, path, &mut dst.kind, src.kind);
            merge(s, path, &mut dst.memory, src.memory);
            for (out, value) in dst.registers.iter_mut().zip(src.registers) {
                merge(s, path, out, value);
            }
            if dst.returns.is_empty() {
                dst.returns = src.returns;
            } else {
                for (out, value) in dst.returns.iter_mut().zip(src.returns) {
                    merge(s, path, out, value);
                }
            }
            merge(s, path, &mut dst.context, src.context);
            merge(s, path, &mut dst.target, src.target);
            for (i, (present, event)) in src.events.into_iter().enumerate() {
                if let Some((out_present, out_event)) = dst.events.get_mut(i) {
                    *out_present = s.or2(*out_present, present);
                    out_event.merge(s, present, event);
                } else {
                    dst.events.push((present, event));
                }
            }
        }
        dst.covered = s.or2(dst.covered, path);
    }
    if let Some(incoming) = src.cut && !is_false(s, incoming.path) {
        if let Some(existing) = &mut dst.cut {
            if is_false(s, existing.path) {
                *existing = incoming;
            } else {
                if !existing.can_join(&incoming) {
                    return Err("non-lockstep paths to cut".into());
                }
                existing.join(s, incoming);
            }
        } else {
            dst.cut = Some(incoming);
        }
    }
    Ok(())
}

pub(super) struct ScheduleCtx<'a> {
    pub(super) fs: [&'a Function; 2],
    pub(super) headers: [usize; 2],
    pub(super) strides: [usize; 2],
    pub(super) contract: &'a Contract<'a>,
    pub(super) limits: RamLimits,
    pub(super) pointers: Option<Pair>,
    pub(super) sampled: bool,
}

fn tail_quota(stride: usize, pointer: bool) -> Option<usize> {
    stride.checked_sub(usize::from(pointer)).filter(|&n| n >= 1)
}

impl<'a> ScheduleCtx<'a> {
    /// The peer has already exited: another cut here is a failed alignment,
    /// never a successor of the paired loop. Keep it as a proof obligation
    /// instead of mixing an infeasible tail into the live cursor/CRC phis.
    pub(super) fn finish_tail(
        &self, e: &mut Engine<'a>, dst: &mut Summary, start: State, side: usize,
    ) -> Result<(), RamError> {
        // A unilateral tail has one finite quota. It may never replenish
        // that quota by returning to the paired cut.
        let count = tail_quota(self.strides[side], self.pointers.is_some())
            .ok_or("scalar tail requires a positive header quota")?;
        let cut = Some((self.headers[side], count));
        let mut tail = e.run_one(self.fs[side], self.contract, self.limits, cut, Some(start), side)?;
        if let Some(unmatched) = tail.cut.take() {
            tail.clipped = e.s.or2(tail.clipped, unmatched.path);
        }
        merge_summary(&mut e.s, dst, tail)
    }
}

/// Advance the scalar side where its peer has exited, or peel a prologue
/// under a candidate guard. The caller must check the complete alignment.
pub(super) fn advance_entry<'a>(
    e: &mut Engine<'a>,
    ctx: &ScheduleCtx<'a>,
    entry: &mut [Summary; 2],
    two: usize,
    advance_exit: bool,
    peel_cond: Option<Term>,
) -> Result<(), RamError> {
    let Some(mut base) = entry[two].cut.take() else { return Ok(()) };
    if advance_exit {
        let peer = 1 - two;
        let adv_path = e.s.and2(base.path, entry[peer].covered);
        if !is_false(&e.s, adv_path) {
            if solve(&mut e.s, &[e.domain, adv_path])?.is_some() {
                let mut adv = base.clone();
                adv.path = adv_path;
                ctx.finish_tail(e, &mut entry[two], adv, two)?;
                let not_exit = e.s.not(entry[peer].covered);
                base.path = e.s.and2(base.path, not_exit);
            } else if let Some(cut) = &mut entry[peer].cut && cut.path == e.s.not(adv_path) {
                // Both cuts exclude the infeasible tail. Do not bit-blast
                // its already-proved complement again to sample a cut.
                cut.path = e.s.tt();
            }
        }
    }
    let peel_guard = peel_cond.unwrap_or_else(|| e.s.ff());
    let not_peel = e.s.not(peel_guard);
    let stay_path = e.s.and2(base.path, not_peel);
    let peel_path = e.s.and2(base.path, peel_guard);
    let peel = if !is_false(&e.s, peel_path) && solve(&mut e.s, &[e.domain, peel_path])?.is_some() {
        Some(State { path: peel_path, ..base.clone() })
    } else {
        None
    };
    if !is_false(&e.s, stay_path) {
        base.path = stay_path;
        entry[two].cut = Some(base);
    }
    if let Some(peel) = peel {
        let stepped = e.run_one(ctx.fs[two], ctx.contract, ctx.limits, Some((ctx.headers[two], 1)), Some(peel), two)?;
        merge_summary(&mut e.s, &mut entry[two], stepped)?;
    }
    Ok(())
}

/// The common entry was executed once. Only a speculative peel adds
/// decisions that must wait for this particular alignment to win.
pub(super) struct Alignment {
    pub(super) domain: Term,
    pub(super) entry: [Summary; 2],
    pub(super) projections: ProjectionTelemetry,
}

impl Alignment {
    pub(super) fn direct(domain: Term, entry: [Summary; 2]) -> Self {
        Self { domain, entry, projections: ProjectionTelemetry::default() }
    }
}

pub(super) fn align_entries<'a>(
    e: &mut Engine<'a>,
    ctx: &ScheduleCtx<'a>,
    entry: [Summary; 2],
) -> Result<Vec<Alignment>, RamError> {
    // `induct_aligned` checks non-vacuity on the selected alignment.
    let pre_align_domain = e.domain;
    let direct_ok = e.entry_model(&entry, ctx.contract)?.is_none();
    if ctx.strides == [1, 1] {
        return if direct_ok {
            Ok(vec![Alignment::direct(pre_align_domain, entry)])
        } else {
            Err("entry segments did not align".into())
        };
    }
    let two = usize::from(ctx.strides[0] == 1);
    let one = 1 - two;
    let has_one_exit = !is_false(&e.s, entry[one].covered);
    let mut out = Vec::new();
    let mut last_align_err = None;
    let mut attempt = |e: &mut Engine<'a>, guard| -> Result<(), RamError> {
        e.domain = pre_align_domain;
        let mut aligned = entry.clone();
        let (advanced, projections) = e.stage_projections(|e| advance_entry(e, ctx, &mut aligned, two, has_one_exit, guard));
        let checked = advanced.and_then(|()| e.entry_model(&aligned, ctx.contract));
        match checked {
            Ok(None) => out.push(Alignment { domain: e.domain, entry: aligned, projections }),
            Ok(Some(_)) => {}
            // A speculative peel can exceed its own segment or snapshot
            // budget without invalidating the direct alignment.
            Err(why) if FailureScope::of(why.failure) != FailureScope::State => return Err(why),
            Err(why) => last_align_err = Some(why),
        }
        Ok(())
    };
    if !direct_ok && entry[two].cut.is_some() && has_one_exit {
        attempt(e, None)?;
    }
    if let (Some(two_cut), Some(one_cut)) = (&entry[two].cut, &entry[one].cut) {
        for guard in parity_peel_guards(e, pre_align_domain, two_cut, one_cut)? {
            attempt(e, Some(guard))?;
        }
    }
    if direct_ok {
        // Prefer any parity-peeled alignment first so prologue-peeled loops
        // do not waste step budget on the unaligned direct cut.
        out.push(Alignment::direct(pre_align_domain, entry));
    }
    if out.is_empty() {
        return Err(last_align_err.unwrap_or_else(|| "entry segments did not align".into()));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::tail_quota;

    #[test]
    fn a_scalar_tail_cannot_wrap_or_resume_with_zero_quota() {
        assert_eq!(tail_quota(0, true), None);
        assert_eq!(tail_quota(1, true), None);
        assert_eq!(tail_quota(0, false), None);
        assert_eq!(tail_quota(2, true), Some(1));
        assert_eq!(tail_quota(2, false), Some(2));
    }
}
