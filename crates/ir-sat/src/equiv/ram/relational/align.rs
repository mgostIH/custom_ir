//! Summary merging and phased entry alignment for relational cut induction.
use super::predicates::parity_peel_guards;
use super::*;

fn clone_summary(summary: &Summary) -> Summary {
    Summary {
        cut: summary.cut.clone(),
        covered: summary.covered,
        clipped: summary.clipped,
        kind: summary.kind,
        returns: summary.returns.clone(),
        context: summary.context,
        target: summary.target,
        registers: summary.registers.clone(),
        memory: summary.memory,
        events: summary.events.clone(),
    }
}

pub(super) fn merge_summary(s: &mut Terms, dst: &mut Summary, src: Summary) -> Result<(), String> {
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
}

fn try_align_entry<'a>(
    e: &mut Engine<'a>,
    ctx: &ScheduleCtx<'a>,
    entry: &[Summary; 2],
    pre_align_domain: Term,
    two: usize,
    advance_exit: bool,
    peel_cond: Option<Term>,
) -> Result<Option<[Summary; 2]>, String> {
    e.domain = pre_align_domain;
    let one = 1 - two;
    let mut aligned_two = clone_summary(&entry[two]);
    aligned_two.cut = None;
    if let Some(base_cut) = &entry[two].cut {
        let exit_guard = if advance_exit { entry[one].covered } else { e.s.ff() };
        let not_exit = e.s.not(exit_guard);
        let peel_guard = peel_cond.unwrap_or_else(|| e.s.ff());
        let not_peel = e.s.not(peel_guard);
        let stay_path = e.s.and(&[base_cut.path, not_exit, not_peel]);
        if !is_false(&e.s, stay_path) {
            let mut stay = base_cut.clone();
            stay.path = stay_path;
            aligned_two.cut = Some(stay);
        }
        if advance_exit {
            let adv_path = e.s.and2(base_cut.path, exit_guard);
            if !is_false(&e.s, adv_path) && solve(&mut e.s, &[e.domain, adv_path])?.is_some() {
                let mut adv = base_cut.clone();
                adv.path = adv_path;
                let stepped = e.run_one(ctx.fs[two], ctx.contract, ctx.limits, Some((ctx.headers[two], 2)), Some(adv), two)?;
                merge_summary(&mut e.s, &mut aligned_two, stepped)?;
            }
        }
        if peel_cond.is_some() {
            let peel_path = e.s.and(&[base_cut.path, not_exit, peel_guard]);
            if !is_false(&e.s, peel_path) && solve(&mut e.s, &[e.domain, peel_path])?.is_some() {
                let mut peel = base_cut.clone();
                peel.path = peel_path;
                let stepped = e.run_one(ctx.fs[two], ctx.contract, ctx.limits, Some((ctx.headers[two], 1)), Some(peel), two)?;
                merge_summary(&mut e.s, &mut aligned_two, stepped)?;
            }
        }
    }
    let aligned = if two == 0 {
        [aligned_two, clone_summary(&entry[1])]
    } else {
        [clone_summary(&entry[0]), aligned_two]
    };
    let bad = e.violation(&aligned, ctx.contract);
    if solve(&mut e.s, &[e.domain, bad])?.is_none() {
        Ok(Some(aligned))
    } else {
        Ok(None)
    }
}

pub(super) fn align_entries<'a>(
    e: &mut Engine<'a>,
    ctx: &ScheduleCtx<'a>,
    entry: [Summary; 2],
) -> Result<Vec<(Term, [Summary; 2])>, String> {
    e.require_domain(&[])?;
    let pre_align_domain = e.domain;
    let bad = e.violation(&entry, ctx.contract);
    let direct_ok = solve(&mut e.s, &[pre_align_domain, bad])?.is_none();
    if ctx.strides == [1, 1] {
        return if direct_ok {
            Ok(vec![(pre_align_domain, entry)])
        } else {
            Err("entry segments did not align".into())
        };
    }
    let two = if ctx.strides[0] == 2 { 0 } else { 1 };
    let one = 1 - two;
    let has_one_exit = !is_false(&e.s, entry[one].covered);
    let mut out = Vec::new();
    let mut last_align_err = None;
    if !direct_ok && entry[two].cut.is_some() && has_one_exit {
        match try_align_entry(e, ctx, &entry, pre_align_domain, two, true, None) {
            Ok(Some(aligned)) => out.push((e.domain, aligned)),
            Ok(None) => {}
            Err(why) if hard_induction_error(&why) => return Err(why),
            Err(why) => last_align_err = Some(why),
        }
    }
    if let (Some(two_cut), Some(one_cut)) = (&entry[two].cut, &entry[one].cut) {
        let guards = parity_peel_guards(e, pre_align_domain, two_cut, one_cut)?;
        for guard in guards {
            match try_align_entry(e, ctx, &entry, pre_align_domain, two, has_one_exit, Some(guard)) {
                Ok(Some(aligned)) => out.push((e.domain, aligned)),
                Ok(None) => {}
                Err(why) if hard_induction_error(&why) => return Err(why),
                Err(why) => last_align_err = Some(why),
            }
        }
    }
    if direct_ok {
        // Prefer any parity-peeled alignment first so prologue-peeled loops
        // do not waste step budget on the unaligned direct cut.
        out.push((pre_align_domain, entry));
    }
    if out.is_empty() {
        return Err(last_align_err.unwrap_or_else(|| "entry segments did not align".into()));
    }
    Ok(out)
}

pub(super) fn is_solver_limit(reason: &str) -> bool {
    reason.contains("gate limit")
        || reason.contains("tick limit")
        || reason.contains("term limit")
        || reason.contains("refinement limit")
        || reason.contains("internal error")
}

pub(super) fn hard_induction_error(reason: &str) -> bool {
    is_solver_limit(reason)
        || reason.contains("retained ROM")
        || reason.contains("byte-store term budget")
        || reason.contains("solver term budget")
        || reason.contains("segment work budget")
        || reason.contains("table work budget")
        || reason.contains("term or host snapshot budget")
        || reason.contains("stack disjointness")
        || reason.contains("empty paired step domain")
        || reason.contains("empty stack domain")
        || reason.contains("no joint canonical execution")
}
