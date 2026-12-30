use arch_common::MachineTarget;
use ir_core::{
    ast::{BlockId, ContextId as Mode, RegId},
    provenance::Address,
};
use ir_sat::proof::{
    AttemptBudget, BoundarySlot, BvVal, ContextArena, ContextId, Error, Exhaustion, ExprId, Goal,
    Layout, ObligationId, Origin, Peaks, Procedure, QueryAttempt, QueryKind, QueryOutcome,
    QueryPurpose, QueryRun, RawArena, RawGoal, RawObligationPlan, RawOp, RawOwner,
    RawProcedurePlan, RawRole, RawSort, Slice, Solver, SourceId, Term, Terms, Universal,
    WitnessKind, Work,
    frame_lemmas::{Access, CheckedConsequence, Claim, Coverage, Frame, Scope},
    slicing::{
        Evidence, Limits, LiveAssertion, Miter, Outcome, Partition, Plan, Span, Violation,
        record_conjuncts,
    },
    with_query_telemetry,
};
use sat_smt::SolveResult;
use std::{cell::RefCell, rc::Rc, sync::Arc};

fn budget() -> AttemptBudget {
    AttemptBudget::new(Work::UNLIMITED, u64::MAX)
}

fn scope(s: &mut Terms) -> Result<Scope<'static>, Error> {
    Ok(Scope {
        origin: Origin::Entry,
        state: ContextArena::new(&[None])?.id(0)?,
        path: s.tt(),
        source_fact_ids: &[],
        proof_dependencies: &[],
    })
}

fn span(s: &mut Terms, ram: Term, base: u64, len: u64) -> Result<Slice, Error> {
    let base = s.bv_u64(base, 64);
    let len = s.bv_u64(len, 64);
    Slice::new(s, MachineTarget::X86_SYSV, ram, base, len)
}

fn frame(
    s: &mut Terms,
    name: &str,
    before: Term,
    after: Term,
    written: Slice,
) -> Result<Universal, Error> {
    Universal::physical(s, name, |s, j| {
        let allowed = written.contains(s, j)?;
        let a = s.select(before, j);
        let b = s.select(after, j);
        let same = s.eq(a, b);
        Ok(s.or2(allowed, same))
    })
}

fn checked(
    s: &mut Solver,
    scope: Scope<'_>,
    claim: Claim<'_>,
) -> Result<CheckedConsequence, Error> {
    let proof = claim.prove(s, &mut budget(), scope)?;
    let p = proof.provenance(s)?;
    assert!(matches!(
        s.check_sat_assuming(&p.refutation),
        SolveResult::Unsat(_)
    ));
    let guarded = proof.consequence().term(s)?;
    let bad = s.not(guarded);
    assert!(matches!(
        s.check_sat_assuming(&[bad]),
        SolveResult::Unsat(_)
    ));
    Ok(proof)
}

#[test]
fn guarded_disjointness_and_frame_preserve_only_the_matching_snapshot_byte() -> Result<(), Error> {
    let mut s = Solver::new();
    let before = s.declare_array("before", 64, 8);
    let after = s.declare_array("after", 64, 8);
    let dst = s.declare_bv("dst", 64);
    let input = span(&mut s, before, 32, 4)?;
    let written = Slice::new(&mut s, MachineTarget::X86_SYSV, before, dst, input.length())?;
    let j = s.bv_u64(33, 64);
    let offset = s.bv_u64(1, 64);
    let fact = frame(&mut s, Universal::FRAME_LABEL, before, after, written)?;
    let (_, batch) = fallback_case(false)?;
    let source_fact_ids = [batch.premises()[0].0, batch.premises()[1].0];
    let proof_dependencies = [batch.violations()[0].id];
    let scope = Scope {
        origin: Origin::Cut(2),
        state: batch.context(),
        path: s.declare_bool("path"),
        source_fact_ids: &source_fact_ids,
        proof_dependencies: &proof_dependencies,
    };
    let disjoint = checked(
        &mut s,
        scope,
        Claim::Disjoint {
            observed: input,
            written,
            address: j,
        },
    )?;
    let d = disjoint.provenance(&s)?;
    let overlap = s.eq(dst, j);
    let hit = s.not(d.conclusion);
    // Even on the selected path the layout doesn't imply disjointness.
    assert!(matches!(
        s.check_sat_assuming(&[scope.path, overlap, hit]),
        SolveResult::Sat(_)
    ));
    assert!(matches!(
        s.check_sat_assuming(&[d.guard, overlap]),
        SolveResult::Unsat(_)
    ));
    let preservation = checked(
        &mut s,
        scope,
        Claim::Frame(Frame {
            observed: input,
            after,
            address: j,
            writes: &[written],
            fact: &fact,
        }),
    )?;
    let p = preservation.provenance(&s)?;
    assert_eq!(p.index_substitution, Some((fact.binder(), j)));
    assert_eq!(p.origin, Origin::Cut(2));
    assert_eq!(&*p.source_fact_ids, &source_fact_ids);
    assert_eq!(&*p.proof_dependencies, &proof_dependencies);
    assert_eq!(
        (p.state, p.slice.ram(), p.after),
        (scope.state, before, after)
    );
    let immutable = checked(
        &mut s,
        scope,
        Claim::Immutable {
            input: input.snapshot(),
            after,
            offset,
            preservation: Some(&preservation),
        },
    )?;
    let read = immutable.provenance(&s)?;
    assert_eq!(read.address, j);
    assert!(matches!(
        s.check_sat_assuming(&[read.guard]),
        SolveResult::Sat(_)
    ));
    let changed = s.not(read.conclusion);
    let distant = s.bv_u64(100, 64);
    let apart = s.eq(dst, distant);
    let consequence = immutable.consequence().term(&s)?;
    // Dropping confinement must leave even a disjoint byte unconstrained.
    assert!(matches!(
        s.check_sat_assuming(&[scope.path, apart, consequence, changed]),
        SolveResult::Sat(_)
    ));
    let wrong = s.bv_zero(64);
    assert!(matches!(
        Claim::Immutable {
            input: input.snapshot(),
            after,
            offset: wrong,
            preservation: Some(&preservation)
        }
        .prove(&mut s, &mut budget(), scope),
        Err(Error::InvalidContext)
    ));
    let missing = Scope {
        proof_dependencies: &[],
        ..scope
    };
    assert!(matches!(
        Claim::Immutable {
            input: input.snapshot(),
            after,
            offset,
            preservation: Some(&preservation)
        }
        .prove(&mut s, &mut budget(), missing),
        Err(Error::InvalidContext)
    ));
    assert!(matches!(
        immutable.provenance(&Solver::new()),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn overlapping_memmove_needs_direction_specific_preservation() -> Result<(), Error> {
    let mut s = Solver::new();
    let before = s.declare_array("before", 64, 8);
    let src = span(&mut s, before, 10, 4)?;
    let dst = span(&mut s, before, 11, 4)?;
    let address = dst.base();
    let old = s.select(before, address);
    let changed = s.bvnot(old);
    let after = s.store(before, address, changed);
    let scope = scope(&mut s)?;
    let fact = frame(&mut s, Universal::FRAME_LABEL, before, after, dst)?;
    let shortcut = Claim::Frame(Frame {
        observed: src,
        after,
        address,
        writes: &[dst],
        fact: &fact,
    });
    assert!(matches!(
        shortcut.prove(&mut s, &mut budget(), scope),
        Err(Error::Unsupported(_))
    ));
    let offset = s.declare_bv("i", 64);
    let no_proof = Claim::Immutable {
        input: src.snapshot(),
        after,
        offset,
        preservation: None,
    };
    assert!(matches!(
        no_proof.prove(&mut s, &mut budget(), scope),
        Err(Error::InvalidContext)
    ));
    let preserve = || Claim::Preserve {
        input: src,
        after,
        offset,
    };
    assert!(matches!(
        preserve().prove(&mut s, &mut budget(), scope),
        Err(Error::Refuted {
            goal: Goal::Frame,
            ..
        })
    ));
    let one = s.bv_u64(1, 64);
    let prefix = s.bvult(offset, one);
    let proof = checked(
        &mut s,
        Scope {
            path: prefix,
            ..scope
        },
        preserve(),
    )?;
    let read = checked(
        &mut s,
        scope,
        Claim::Immutable {
            input: src.snapshot(),
            after,
            offset,
            preservation: Some(&proof),
        },
    )?;
    let p = read.provenance(&s)?;
    let collision = s.eq(offset, one);
    let different = s.not(p.conclusion);
    assert!(matches!(
        s.check_sat_assuming(&[collision, different]),
        SolveResult::Sat(_)
    ));
    assert!(matches!(
        s.check_sat_assuming(&[collision, p.guard]),
        SolveResult::Unsat(_)
    ));
    checked(
        &mut s,
        scope,
        Claim::Immutable {
            input: src.snapshot(),
            after: before,
            offset,
            preservation: None,
        },
    )?;
    Ok(())
}

#[test]
fn mapped_bytes_keep_canonical_halves_empty_ranges_and_last_byte() -> Result<(), Error> {
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let scope = scope(&mut s)?;
    for (base, len, offset, valid, active) in [
        (u64::MAX, 0, 0, true, false),
        (1 << 47, 0, 0, false, false),
        (u64::MAX, 1, 0, true, true),
        (u64::MAX, 2, 1, false, false),
        ((1 << 47) - 1, 2, 0, false, false),
        (0, u64::MAX, 0, false, false),
        (u64::MAX - 3, 4, 3, true, true),
        (u64::MAX - 3, 4, 4, true, false),
    ] {
        let slice = span(&mut s, ram, base, len)?;
        let offset = s.bv_u64(offset, 64);
        let proof = checked(&mut s, scope, Claim::Mapped { slice, offset })?;
        let p = proof.provenance(&s)?;
        assert_eq!(s.bool_value(slice.valid()), Some(valid));
        assert_eq!(s.bool_value(p.guard), Some(active));
        if active {
            assert_eq!(
                s.bv_value(p.address).and_then(BvVal::to_u64),
                Some(u64::MAX)
            );
        }
    }
    Ok(())
}

#[test]
fn narrow_native_offsets_are_zero_extended_before_ram_selection() -> Result<(), Error> {
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let scope = scope(&mut s)?;
    let base = s.bv_u64(0xffff_fffc, 32);
    let n = s.bv_u64(4, 32);
    let input = Slice::new(&mut s, MachineTarget::GBA, ram, base, n)?;
    let offset = s.declare_bv("offset", 32);
    let proof = checked(
        &mut s,
        scope,
        Claim::Mapped {
            slice: input,
            offset,
        },
    )?;
    let p = proof.provenance(&s)?;
    assert_eq!(p.pointer_width, 32);
    assert_eq!(s.width(p.address), 64);
    let three = s.bv_u64(3, 32);
    let last = s.eq(offset, three);
    let physical = s.bv_u64(0xffff_ffff, 64);
    let at = s.eq(p.address, physical);
    let wrong = s.not(at);
    assert!(matches!(
        s.check_sat_assuming(&[p.guard, last]),
        SolveResult::Sat(_)
    ));
    assert!(matches!(
        s.check_sat_assuming(&[p.guard, last, wrong]),
        SolveResult::Unsat(_)
    ));
    let layout = Layout {
        reads: vec![input],
        ..Layout::default()
    };
    let lane = checked(
        &mut s,
        scope,
        Claim::Lane {
            transfer: input,
            bytes: 4,
            lane: 3,
            access: Access::Read,
            coverage: Coverage::Span,
            layout: &layout,
        },
    )?;
    assert_eq!(lane.provenance(&s)?.address, physical);
    Ok(())
}

#[test]
fn lane_permission_distinguishes_span_union_and_write_access() -> Result<(), Error> {
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let scope = scope(&mut s)?;
    let transfer = span(&mut s, ram, u64::MAX - 1, 2)?;
    let low = span(&mut s, ram, u64::MAX - 1, 1)?;
    let high = span(&mut s, ram, u64::MAX, 1)?;
    let layout = Layout {
        reads: vec![low, high],
        modifies: vec![low],
        disjoint: vec![(low, low)],
    };
    let claim = |coverage, access, lane| Claim::Lane {
        transfer,
        bytes: 2,
        lane,
        access,
        coverage,
        layout: &layout,
    };
    for (coverage, access, guard, conclusion) in [
        (Coverage::Span, Access::Read, false, true),
        (Coverage::Lanes, Access::Read, true, true),
        (Coverage::Lanes, Access::Write, false, false),
    ] {
        let proof = checked(&mut s, scope, claim(coverage, access, 1))?;
        let p = proof.provenance(&s)?;
        assert_eq!(s.bool_value(p.guard), Some(guard));
        assert_eq!(s.bool_value(p.conclusion), Some(conclusion));
    }
    assert!(matches!(
        claim(Coverage::Span, Access::Read, 2).prove(&mut s, &mut budget(), scope),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn callee_frame_requires_the_right_site_and_local_footprint_inclusion() -> Result<(), Error> {
    let mut s = Solver::new();
    let before = s.declare_array("before", 64, 8);
    let after = s.declare_array("after", 64, 8);
    let observed = span(&mut s, before, 0, 64)?;
    let writes = [span(&mut s, before, 12, 4)?];
    let caller_writes = [span(&mut s, before, 8, 8)?];
    let site = BlockId(7);
    let name = Universal::call_label(site, Universal::FRAME_LABEL);
    let fact = frame(&mut s, &name, before, after, writes[0])?;
    let j = s.declare_bv("j", 64);
    let call = Frame {
        observed,
        after,
        address: j,
        writes: &writes,
        fact: &fact,
    };
    let scope = scope(&mut s)?;
    let proof = checked(
        &mut s,
        scope,
        Claim::Callee {
            site,
            frame: call,
            caller_writes: &caller_writes,
        },
    )?;
    let p = proof.provenance(&s)?;
    let outside = s.bv_zero(64);
    let safe = s.eq(j, outside);
    assert!(matches!(
        s.check_sat_assuming(&[p.guard, safe]),
        SolveResult::Sat(_)
    ));
    let hit = s.eq(j, writes[0].base());
    let omitted = checked(
        &mut s,
        scope,
        Claim::Callee {
            site,
            frame: call,
            caller_writes: &[],
        },
    )?;
    let p = omitted.provenance(&s)?;
    let different = s.not(p.conclusion);
    assert!(matches!(
        s.check_sat_assuming(&[hit, p.guard]),
        SolveResult::Unsat(_)
    ));
    assert!(matches!(
        s.check_sat_assuming(&[hit, different]),
        SolveResult::Sat(_)
    ));
    let wrong_site = Claim::Callee {
        site: BlockId(8),
        frame: call,
        caller_writes: &caller_writes,
    };
    assert!(matches!(
        wrong_site.prove(&mut s, &mut budget(), scope),
        Err(Error::InvalidContext)
    ));
    let other = s.declare_array("other", 64, 8);
    let wrong_state = Claim::Callee {
        site,
        frame: Frame {
            after: other,
            ..call
        },
        caller_writes: &caller_writes,
    };
    assert!(matches!(
        wrong_state.prove(&mut s, &mut budget(), scope),
        Err(Error::InvalidContext)
    ));
    Ok(())
}

#[test]
fn byte_ghost_map_fires_only_its_own_binder_not_a_ram_frame() -> Result<(), Error> {
    let mut s = Solver::new();
    let ghost = s.declare_array("P", 64, 8);
    let other = s.declare_array("P", 64, 8);
    let ram = s.declare_array("ram", 64, 8);
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    let byte = s.bv_zero(8);
    let g = s.select(ghost, zero);
    let ghost_zero = s.eq(g, byte);
    let bounded = Universal::new(&mut s, "logical", zero, one, |s, j| {
        let p = s.select(ghost, j);
        Ok(s.eq(p, byte))
    })?;
    let ram_frame = Universal::physical(&mut s, Universal::FRAME_LABEL, |s, j| {
        let r = s.select(ram, j);
        let same = s.eq(r, byte);
        Ok(s.implies(ghost_zero, same))
    })?;
    let relative = Universal::new(&mut s, "relative", zero, one, |s, j| {
        let r = s.select(ram, j);
        Ok(s.eq(r, byte))
    })?
    .relative_to(&s, zero)?;
    let r0 = s.select(ram, zero);
    let r0_zero = s.eq(r0, byte);
    let different = s.not(r0_zero);
    for u in [&ram_frame, &relative] {
        let known = u.selected_instances(&mut s, &[ghost_zero])?;
        assert!(matches!(
            s.check_sat_assuming(&[ghost_zero, known, different]),
            SolveResult::Sat(_)
        ));
        let known = u.selected_instances(&mut s, &[r0_zero])?;
        assert!(matches!(
            s.check_sat_assuming(&[ghost_zero, known, different]),
            SolveResult::Unsat(_)
        ));
    }
    let q0 = s.select(other, zero);
    let irrelevant = bounded.selected_instances(&mut s, &[q0])?;
    let denied = s.not(ghost_zero);
    assert!(matches!(
        s.check_sat_assuming(&[irrelevant, denied]),
        SolveResult::Sat(_)
    ));
    let known = bounded.selected_instances(&mut s, &[ghost_zero])?;
    assert!(matches!(
        s.check_sat_assuming(&[known, denied]),
        SolveResult::Unsat(_)
    ));
    Ok(())
}

#[test]
fn based_ram_and_logical_map_use_different_keys_even_after_store_forwarding() -> Result<(), Error> {
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let p = s.declare_array("P", 64, 8);
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    let base = s.bv_u64(16, 64);
    let value = s.declare_bv("v", 8);
    let ram_at_base = s.select(ram, base);
    let p0 = s.select(p, zero);
    let p_at_base = s.select(p, base);
    let equal = s.eq(ram_at_base, p0);
    let different = s.not(equal);
    for arrays in [(ram, p), (s.store(ram, one, value), s.store(p, one, value))] {
        let fact = Universal::new(&mut s, "mixed", zero, one, |s, j| {
            let at = s.bvadd(base, j);
            let a = s.select(arrays.0, at);
            let b = s.select(arrays.1, j);
            Ok(s.eq(a, b))
        })?
        .relative_to(&s, base)?;
        for read in [ram_at_base, p0] {
            let known = fact.selected_instances(&mut s, &[read])?;
            assert!(matches!(
                s.check_sat_assuming(&[known, different]),
                SolveResult::Unsat(_)
            ));
        }
        let unrelated = fact.selected_instances(&mut s, &[p_at_base])?;
        assert!(matches!(
            s.check_sat_assuming(&[unrelated, different]),
            SolveResult::Sat(_)
        ));
    }
    Ok(())
}

#[test]
fn separately_widened_base_and_index_trigger_a_narrow_binder() -> Result<(), Error> {
    let mut s = Solver::new();
    let map = s.declare_array("P", 64, 8);
    let base = s.bv_u64(16, 32);
    let lo = s.bv_zero(32);
    let hi = s.bv_u64(1, 32);
    let byte = s.bv_zero(8);
    let fact = Universal::new(&mut s, "wide sum", lo, hi, |s, j| {
        let start = s.zext(base, 32);
        let offset = s.zext(j, 32);
        let key = s.bvadd(start, offset);
        let value = s.select(map, key);
        Ok(s.eq(value, byte))
    })?
    .relative_to(&s, base)?;
    let key = s.bv_u64(16, 64);
    let read = s.select(map, key);
    let known = fact.selected_instances(&mut s, &[read])?;
    let equal = s.eq(read, byte);
    let bad = s.not(equal);
    assert!(matches!(
        s.check_sat_assuming(&[known, bad]),
        SolveResult::Unsat(_)
    ));
    Ok(())
}

#[test]
fn forwarded_store_miss_triggers_the_original_universal() -> Result<(), Error> {
    let mut s = Solver::new();
    let a = s.declare_array("A", 64, 8);
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    let byte = s.bv_zero(8);
    let value = s.declare_bv("v", 8);
    let updated = s.store(a, one, value);
    let fact = Universal::new(&mut s, "prefix", zero, one, |s, j| {
        let read = s.select(updated, j);
        Ok(s.eq(read, byte))
    })?;
    let read = s.select(updated, zero);
    assert_eq!(read, s.select(a, zero));
    let known = fact.selected_instances(&mut s, &[read])?;
    let eq = s.eq(read, byte);
    let violation = s.not(eq);
    assert!(matches!(
        s.check_sat_assuming(&[known, violation]),
        SolveResult::Unsat(_)
    ));
    Ok(())
}

fn plan(raw: RawArena) -> RawObligationPlan {
    RawObligationPlan::new(
        SourceId {
            image_namespace: 0,
            entry: Address {
                context: Mode(0),
                pc: 0x1000,
            },
            original: [1; 32],
            subject: [2; 32],
            image: None,
            abi: [3; 32],
        },
        raw,
    )
}

fn goal(assertion: ExprId, deps: &[ObligationId]) -> RawGoal {
    RawGoal {
        from: Origin::Entry,
        to: 0,
        goal: Goal::Assertion,
        label: "assert".into(),
        assertion,
        role: RawRole::Violation,
        dependencies: deps.into(),
    }
}

fn var(raw: &mut RawArena, ctx: ContextId, name: &str) -> Result<ExprId, Error> {
    Ok(raw
        .declare(ctx, RawOwner::Boundary, name, RawSort::Bool)?
        .expr())
}

fn cover(miter: &Miter<ExprId>, plan: &RawObligationPlan) -> Result<Vec<Partition>, Error> {
    let Plan::CompleteCover(parts) =
        miter.partition(plan.arena().expressions(), Limits::default())?
    else {
        panic!("expected selective cover")
    };
    Ok(parts)
}

#[test]
fn raw_conjunct_and_violation_occurrences_survive_folding_and_export() -> Result<(), Error> {
    let mut raw = RawArena::new(&[None])?;
    let ctx = raw.contexts().id(0)?;
    let x = var(&mut raw, ctx, "x")?;
    let y = var(&mut raw, ctx, "y")?;
    let tt = raw.boolean(true);
    let ff = raw.boolean(false);
    let xx = raw.apply(RawOp::And, &[x, x])?;
    let ty = raw.apply(RawOp::And, &[tt, y])?;
    let root = raw.apply(RawOp::And, &[xx, ty])?;
    let nx = raw.apply(RawOp::Not, &[x])?;
    let ny = raw.apply(RawOp::Not, &[y])?;
    let mut p = plan(raw);
    p.premise(ctx, ff)?; // IDs deliberately differ from query-local positions.
    assert!(matches!(
        record_conjuncts(&mut p, ctx, &[root], 3),
        Err(Error::Resource(Exhaustion::BudgetExceeded(
            "premise_occurrences"
        )))
    ));
    let ids = record_conjuncts(&mut p, ctx, &[root], 4)?;
    assert_eq!(
        ids.iter().map(|id| id.index()).collect::<Vec<_>>(),
        [1, 2, 3, 4]
    );
    let goals = [nx, ny, nx, ff, ff]
        .map(|b| p.obligation(ctx, goal(b, &[])))
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
    let q = p.query(
        ctx,
        &[tt],
        &ids,
        QueryPurpose::RejectAny(goals.clone().into()),
    )?;
    let m = Miter::capture(&p, q, &[])?;
    assert_eq!(
        m.premises(),
        &[(ids[0], x), (ids[1], x), (ids[2], tt), (ids[3], y)]
    );
    let parts = cover(&m, &p)?;
    assert_eq!(
        parts,
        [
            Partition {
                premises: vec![0, 1],
                violations: vec![0, 2]
            },
            Partition {
                premises: vec![3],
                violations: vec![1]
            },
            Partition {
                premises: vec![],
                violations: vec![3, 4]
            },
        ]
    );
    assert_eq!(m.weaken_conjuncts(&parts[0])?, [0, 1, 2, 5]);
    assert_eq!(m.weaken_conjuncts(&parts[2])?, [0, 5]);
    for (part, selected) in parts.iter().zip(m.materialize(&mut p, &parts)?) {
        let sub = &p.queries()[selected.index()];
        assert_eq!(sub.plan.roots()[0], tt);
        assert_eq!(
            &*sub.premises,
            part.premises
                .iter()
                .map(|&i| ids[i as usize])
                .collect::<Vec<_>>()
        );
        assert_eq!(
            sub.plan.obligations(),
            part.violations
                .iter()
                .map(|&i| goals[i as usize])
                .collect::<Vec<_>>()
        );
    }
    let mut s = Solver::new();
    let lowered = p.lower(&mut s)?;
    let Outcome::Unsat(proof) = m.solve(
        p.arena().expressions(),
        &lowered,
        &mut s,
        &mut budget(),
        Limits::default(),
    )?
    else {
        panic!("all slots were implied")
    };
    let rules = proof.complete_cover(&[9, 11, 14])?;
    assert_eq!(rules[0].premises, &[0, 1]);
    assert_eq!(rules[2].violations, &[3, 4]);
    assert_eq!(rules[2].proof, 14);
    assert_eq!(proof.complete_cover(&[9, 11]), Err(Error::InvalidContext));
    let mut broken = parts.clone();
    broken[2].violations.pop();
    assert_eq!(m.validate_cover(&broken), Err(Error::InvalidContext));
    broken[2].violations.push(3);
    assert_eq!(m.validate_cover(&broken), Err(Error::InvalidContext));
    broken[2].violations = vec![2, 3, 4];
    assert_eq!(m.validate_cover(&broken), Err(Error::InvalidContext));
    broken = parts.clone();
    broken[0].premises.reverse();
    assert_eq!(m.validate_cover(&broken), Err(Error::InvalidContext));
    broken[0].premises = vec![0, 0];
    assert_eq!(m.validate_cover(&broken), Err(Error::InvalidContext));
    broken[0].premises = vec![4];
    assert_eq!(m.validate_cover(&broken), Err(Error::InvalidContext));
    Ok(())
}

#[test]
fn guard_memory_and_prerequisite_support_are_transitively_closed() -> Result<(), Error> {
    let mut raw = RawArena::new(&[None])?;
    let ctx = raw.contexts().id(0)?;
    let x = var(&mut raw, ctx, "x")?;
    let g = var(&mut raw, ctx, "g")?;
    let y = var(&mut raw, ctx, "y")?;
    let guarded = raw.apply(RawOp::Implies, &[g, x])?;
    let nx = raw.apply(RawOp::Not, &[x])?;
    let ny = raw.apply(RawOp::Not, &[y])?;
    let ff = raw.boolean(false);
    let folded = raw.apply(RawOp::And, &[nx, ff])?;
    let index = std::num::NonZeroU16::new(64).expect("nonzero").try_into()?;
    let value = std::num::NonZeroU16::new(8).expect("nonzero");
    let ram = raw
        .declare(
            ctx,
            RawOwner::Boundary,
            "ram",
            RawSort::Array { index, value },
        )?
        .expr();
    let a = raw
        .declare(ctx, RawOwner::Boundary, "a", RawSort::bv(64)?)?
        .expr();
    let b = raw
        .declare(ctx, RawOwner::Boundary, "b", RawSort::bv(64)?)?
        .expr();
    let ra = raw.apply(RawOp::Select, &[ram, a])?;
    let rb = raw.apply(RawOp::Select, &[ram, b])?;
    let write = raw.apply(RawOp::Eq, &[ra, ra])?;
    let read = raw.apply(RawOp::Eq, &[rb, rb])?;
    let mut p = plan(raw);
    let ids = record_conjuncts(&mut p, ctx, &[g, guarded, y, write], 4)?;
    let first = p.obligation(ctx, goal(nx, &[]))?;
    let second = p.obligation(ctx, goal(ny, &[first]))?;
    let third = p.obligation(ctx, goal(read, &[]))?;
    let fourth = p.obligation(ctx, goal(folded, &[]))?;
    let q = p.query(
        ctx,
        &[],
        &ids,
        QueryPurpose::RejectAny(Box::new([first, second, third, fourth])),
    )?;
    let m = Miter::capture(&p, q, &[])?;
    assert_eq!(
        cover(&m, &p)?,
        [
            Partition {
                premises: vec![0, 1],
                violations: vec![0, 3]
            },
            Partition {
                premises: vec![0, 1, 2],
                violations: vec![1]
            },
            Partition {
                premises: vec![3],
                violations: vec![2]
            },
        ]
    );
    Ok(())
}

#[test]
fn aliasing_machine_bindings_cannot_refute_an_independent_raw_query() -> Result<(), Error> {
    use ir_sat::receipt::{MachineKind, Program};
    let program = Program::supplied(
        Address {
            context: Mode(0),
            pc: 0x1000,
        },
        MachineKind::X86SysVElf64,
        MachineTarget::X86_SYSV.abi(),
        ir_core::text::parse("fn @get() -> bv64 { entry: %0:bv64 = read_reg[0, bv64]\n ret %0 }")
            .map_err(Error::Unsupported)?,
    )
    .map_err(Error::Unsupported)?;
    let mut raw = RawArena::new(&[None])?;
    let ctx = raw.contexts().id(0)?;
    let x = raw.declare(ctx, RawOwner::Boundary, "x", RawSort::bv(64)?)?;
    let y = raw.declare(ctx, RawOwner::Boundary, "y", RawSort::bv(64)?)?;
    let tt = raw.boolean(true);
    let eq = raw.apply(RawOp::Eq, &[x.expr(), y.expr()])?;
    let neq = raw.apply(RawOp::Not, &[eq])?;
    let mut p = RawObligationPlan::new(SourceId::new(&program, 0), raw);
    let id = p.obligation(ctx, goal(neq, &[]))?;
    let q = p.query(ctx, &[tt], &[], QueryPurpose::RejectAny(Box::new([id])))?;
    let reg = BoundarySlot::EntryRegister(RegId(0));
    let procedure =
        RawProcedurePlan::new(p, Box::new([(x, reg), (y, reg)]), tt, tt, Box::default())?;
    let p = procedure.obligations();
    let m = Miter::capture(p, q, &[])?;
    let mut s = Solver::new();
    let live = Procedure::new(&mut s, &program)?;
    let aliased = procedure.lower(&mut s, &live)?;
    assert_eq!(aliased.term(&s, neq)?, s.ff());
    let raw = p.arena().expressions();
    assert!(matches!(
        m.solve(raw, &aliased, &mut s, &mut budget(), Limits::default()),
        Err(Error::InvalidTerm)
    ));
    let independent = p.lower(&mut s)?;
    assert!(matches!(
        m.solve(raw, &independent, &mut s, &mut budget(), Limits::default())?,
        Outcome::FullSat(_)
    ));
    Ok(())
}

#[test]
fn external_dependencies_share_one_lowering_and_consume_support_fuel() -> Result<(), Error> {
    let mut raw = RawArena::new(&[None])?;
    let ctx = raw.contexts().id(0)?;
    let x = var(&mut raw, ctx, "x")?;
    let y = var(&mut raw, ctx, "y")?;
    let nx = raw.apply(RawOp::Not, &[x])?;
    let ny = raw.apply(RawOp::Not, &[y])?;
    let mut p = plan(raw);
    let premises = [p.premise(ctx, x)?, p.premise(ctx, y)?];
    let deps = (0..32)
        .map(|_| p.obligation(ctx, goal(nx, &[])))
        .collect::<Result<Vec<_>, _>>()?;
    let other = p.obligation(ctx, goal(ny, &[]))?;
    let a = p.obligation(ctx, goal(nx, &deps))?;
    let b = p.obligation(ctx, goal(ny, &[other]))?;
    let q1 = p.query(ctx, &[], &premises, QueryPurpose::RejectAny(deps.into()))?;
    let q2 = p.query(
        ctx,
        &[],
        &premises,
        QueryPurpose::RejectAny(Box::new([other])),
    )?;
    let join = p.query(
        ctx,
        &[],
        &premises,
        QueryPurpose::RejectAny(Box::new([a, b])),
    )?;
    let left = Miter::capture(&p, q1, &[])?;
    let right = Miter::capture(&p, q2, &[])?;
    let raw = p.arena().expressions();
    let mut s = Solver::new();
    let first = p.lower(&mut s)?;
    let second = p.lower(&mut s)?;
    let mut attempt = budget();
    let limits = Limits::default();
    let Outcome::Unsat(l) = left.solve(raw, &first, &mut s, &mut attempt, limits)? else {
        panic!("x implies x")
    };
    let Outcome::Unsat(alien) = right.solve(raw, &second, &mut s, &mut attempt, limits)? else {
        panic!("y implies y")
    };
    assert!(matches!(
        Miter::capture(&p, join, &[&l, &alien]),
        Err(Error::InvalidContext)
    ));
    let Outcome::Unsat(r) = right.solve(raw, &first, &mut s, &mut attempt, limits)? else {
        panic!("y implies y")
    };
    let m = Miter::capture(&p, join, &[&l, &r])?;
    assert!(matches!(
        m.solve(raw, &second, &mut s, &mut attempt, limits),
        Err(Error::InvalidContext)
    ));
    assert_eq!(
        m.partition(
            raw,
            Limits {
                max_support_work: 24,
                ..limits
            }
        )?,
        Plan::Monolithic
    );
    assert!(matches!(m.partition(raw, limits)?, Plan::CompleteCover(_)));
    assert!(matches!(
        m.solve(raw, &first, &mut s, &mut attempt, limits)?,
        Outcome::Unsat(_)
    ));
    Ok(())
}

#[test]
fn unproved_prerequisites_and_witness_queries_cannot_enter_the_cover() -> Result<(), Error> {
    let mut raw = RawArena::new(&[None])?;
    let ctx = raw.contexts().id(0)?;
    let x = var(&mut raw, ctx, "x")?;
    let nx = raw.apply(RawOp::Not, &[x])?;
    let tt = raw.boolean(true);
    let mut p = plan(raw);
    let px = p.premise(ctx, x)?;
    let first = p.obligation(ctx, goal(nx, &[]))?;
    let second = p.obligation(ctx, goal(nx, &[first]))?;
    let witness = p.obligation(
        ctx,
        RawGoal {
            role: RawRole::Witness(WitnessKind::Entry),
            ..goal(x, &[])
        },
    )?;
    let w = p.query(
        ctx,
        &[tt],
        &[px],
        QueryPurpose::Witness {
            kind: WitnessKind::Entry,
            obligation: witness,
        },
    )?;
    let first_q = p.query(
        ctx,
        &[tt],
        &[px],
        QueryPurpose::RejectAny(Box::new([first])),
    )?;
    let second_q = p.query(
        ctx,
        &[tt],
        &[px],
        QueryPurpose::RejectAny(Box::new([second])),
    )?;
    let weaker = p.query(ctx, &[tt], &[], QueryPurpose::RejectAny(Box::new([second])))?;
    assert!(matches!(
        Miter::capture(&p, w, &[]),
        Err(Error::InvalidContext)
    ));
    assert!(matches!(
        Miter::capture(&p, second_q, &[]),
        Err(Error::InvalidContext)
    ));
    let mut s = Solver::new();
    let lowered = p.lower(&mut s)?;
    let m = Miter::capture(&p, first_q, &[])?;
    let Outcome::Unsat(proof) = m.solve(
        p.arena().expressions(),
        &lowered,
        &mut s,
        &mut budget(),
        Limits::default(),
    )?
    else {
        panic!("x implies x")
    };
    let next = Miter::capture(&p, second_q, &[&proof])?;
    assert_eq!(next.prerequisites(), &[first_q]);
    assert!(matches!(
        Miter::capture(&p, weaker, &[&proof]),
        Err(Error::InvalidContext)
    ));
    assert!(matches!(
        p.solve(w, &lowered, &mut s, &mut budget())?,
        SolveResult::Sat(_)
    ));
    Ok(())
}

fn fallback_case(contradiction: bool) -> Result<(RawObligationPlan, Miter<ExprId>), Error> {
    let mut raw = RawArena::new(&[None])?;
    let ctx = raw.contexts().id(0)?;
    let x = var(&mut raw, ctx, "x")?;
    let y = var(&mut raw, ctx, "y")?;
    let z = var(&mut raw, ctx, "z")?;
    let nx = raw.apply(RawOp::Not, &[x])?;
    let ny = raw.apply(RawOp::Not, &[y])?;
    let tt = raw.boolean(true);
    let mut p = plan(raw);
    let mut ids = record_conjuncts(&mut p, ctx, &[x, y], 2)?;
    if contradiction {
        ids.push(p.premise(ctx, ny)?);
    }
    let a = p.obligation(ctx, goal(nx, &[]))?;
    let b = p.obligation(ctx, goal(z, &[]))?;
    let q = p.query(ctx, &[tt], &ids, QueryPurpose::RejectAny(Box::new([a, b])))?;
    let m = Miter::capture(&p, q, &[])?;
    Ok((p, m))
}

#[test]
fn weakened_sat_is_discarded_and_failed_partition_blocks_partial_closure() -> Result<(), Error> {
    for contradiction in [true, false] {
        let (p, m) = fallback_case(contradiction)?;
        let mut s = Solver::new();
        let lowered = p.lower(&mut s)?;
        let records = Rc::new(RefCell::new(Vec::new()));
        let sink = Rc::clone(&records);
        let result = with_query_telemetry(
            QueryRun::Proof,
            move |r| sink.borrow_mut().push(r.clone()),
            || {
                m.solve(
                    p.arena().expressions(),
                    &lowered,
                    &mut s,
                    &mut budget(),
                    Limits::default(),
                )
            },
        )?;
        let log = records.borrow();
        assert_eq!(log.len(), 3);
        assert!(log.iter().all(|r| r.site.kind == QueryKind::RejectAny));
        assert!(matches!(log[0].outcome, QueryOutcome::Unsat(_)));
        assert_eq!(log[1].outcome, QueryOutcome::Sat);
        assert!(log[1].site.premises.is_empty());
        assert_eq!(log[2].site.attempt, QueryAttempt::Retry(1));
        assert_eq!(log[2].site.premises, p.queries()[0].premises);
        assert_eq!(&*log[2].site.obligations, p.queries()[0].plan.obligations());
        if contradiction {
            let Outcome::Unsat(proof) = result else {
                panic!("spurious weakened model escaped")
            };
            assert!(matches!(proof.evidence(), Evidence::Monolithic(_)));
        } else {
            let Outcome::FullSat(model) = result else {
                panic!("failed partition authorized a proof")
            };
            let mut eval = model.evaluator(&s);
            for &(_, premise) in m.premises() {
                assert_eq!(eval.eval_bool(lowered.term(&s, premise)?), Some(true));
            }
            assert_eq!(
                eval.eval_bool(lowered.term(&s, m.violations()[1].assertion)?),
                Some(true)
            );
        }
    }
    Ok(())
}

#[test]
fn planning_caps_fall_back_and_solver_fuel_is_aggregate() -> Result<(), Error> {
    let (p, m) = fallback_case(true)?;
    let mut s = Solver::new();
    let lower = p.lower(&mut s)?;
    for limits in [
        Limits {
            max_partitions: 1,
            ..Limits::default()
        },
        Limits {
            max_indices: 2,
            ..Limits::default()
        },
        Limits {
            max_support_work: 1,
            ..Limits::default()
        },
    ] {
        let mut attempt = budget();
        assert_eq!(
            m.partition(p.arena().expressions(), limits)?,
            Plan::Monolithic
        );
        let Outcome::Unsat(proof) = m.solve(
            p.arena().expressions(),
            &lower,
            &mut s,
            &mut attempt,
            limits,
        )?
        else {
            panic!("full premises inconsistent")
        };
        assert!(matches!(proof.evidence(), Evidence::Monolithic(_)));
        assert_eq!(attempt.spent().checker_work, 1);
    }
    for checker_work in [1, 2] {
        let mut attempt = AttemptBudget::new(
            Work {
                checker_work,
                ..Work::UNLIMITED
            },
            u64::MAX,
        );
        let outcome = m.solve(
            p.arena().expressions(),
            &lower,
            &mut s,
            &mut attempt,
            Limits::default(),
        );
        assert!(matches!(
            outcome,
            Err(Error::Resource(Exhaustion::BudgetExceeded("checker_work")))
        ));
        assert_eq!(attempt.spent().checker_work, checker_work);
    }
    Ok(())
}

fn live_span(
    s: &mut Terms,
    raw: &Miter<ExprId>,
    address: Term,
    permitted: Slice,
    write: bool,
) -> Result<Miter<Term>, Error> {
    let reach = s.tt();
    let mut layout = Layout::default();
    if write {
        layout.modifies.push(permitted);
    } else {
        layout.reads.push(permitted);
    }
    let transfer = Span {
        reach,
        address,
        bytes: 2,
        write,
        layout: Arc::new(layout),
    };
    Miter::live(
        s,
        raw.context(),
        reach,
        &[],
        [Violation {
            id: raw.violations()[0].id,
            assertion: LiveAssertion::Span(transfer),
            dependencies: Arc::default(),
        }],
    )
}

#[test]
fn span_permissions_require_the_native_pointer_ring_at_both_limits() -> Result<(), Error> {
    let (_, raw) = fallback_case(false)?;
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let crossing = span(&mut s, ram, u64::from(u32::MAX), 2)?;
    let narrow = s.bv_u64(u64::from(u32::MAX), 32);
    assert!(matches!(
        live_span(&mut s, &raw, narrow, crossing, false),
        Err(Error::InvalidTerm)
    ));
    for (target, width, max) in [
        (MachineTarget::GBA, 32, u64::from(u32::MAX)),
        (MachineTarget::X86_SYSV, 64, u64::MAX),
    ] {
        let start = s.bv_u64(max - 1, width);
        let last = s.bv_u64(max, width);
        let len = s.bv_u64(2, width);
        let permitted = Slice::new(&mut s, target, ram, start, len)?;
        let wrong_width = s.bv_zero(if width == 32 { 64 } else { 32 });
        assert!(matches!(
            live_span(&mut s, &raw, wrong_width, permitted, true),
            Err(Error::InvalidTerm)
        ));
        for (address, denied) in [(start, false), (last, true)] {
            let mut m = live_span(&mut s, &raw, address, permitted, true)?;
            assert_eq!(s.bool_value(m.violations()[0].assertion), Some(denied));
            m.refine_span(&mut s, &mut budget(), 0)?;
            assert_eq!(s.bool_value(m.violations()[0].assertion), Some(denied));
        }
    }
    Ok(())
}

#[test]
fn failed_live_node_reservation_does_not_consume_a_span() -> Result<(), Error> {
    let (_, raw) = fallback_case(false)?;
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let permitted = span(&mut s, ram, 100, 8)?;
    let address = s.declare_bv("address", 64);
    let mut m = live_span(&mut s, &raw, address, permitted, false)?;
    let fast = m.violations()[0].assertion;
    let mut limited = budget().with_peaks(Peaks {
        live_nodes: s.len() as u64,
        retained_bytes: u64::MAX,
    });
    assert_eq!(
        m.refine_span(&mut s, &mut limited, 0),
        Err(Error::Resource(Exhaustion::BudgetExceeded("live_nodes")))
    );
    assert_eq!(m.violations()[0].assertion, fast);
    m.refine_span(&mut s, &mut budget(), 0)?;
    let last = s.bv_u64(107, 64);
    let at_end = s.eq(address, last);
    let allowed = s.not(m.violations()[0].assertion);
    assert!(matches!(
        s.check_sat_assuming(&[at_end, allowed]),
        SolveResult::Unsat(_)
    ));
    Ok(())
}

#[test]
fn exact_lane_refinement_recertifies_every_live_slot_and_never_uses_an_equal_neighbor()
-> Result<(), Error> {
    let (mut p, raw) = fallback_case(false)?;
    let ctx = raw.context();
    let third = p.obligation(ctx, goal(raw.violations()[1].assertion, &[]))?;
    let mut s = Solver::new();
    let domain = s.tt();
    let x = s.declare_bool("x");
    let y = s.declare_bool("y");
    let nx = s.not(x);
    let ny = s.not(y);
    let ram = s.declare_array("ram", 64, 8);
    let lo = span(&mut s, ram, 100, 1)?;
    let hi = span(&mut s, ram, 101, 1)?;
    let premises = [(raw.premises()[0].0, x), (raw.premises()[1].0, y)];
    let first = raw.violations()[0].id;
    let second = raw.violations()[1].id;
    let permission = Span {
        reach: domain,
        address: lo.base(),
        bytes: 2,
        write: false,
        layout: Arc::new(Layout {
            reads: vec![lo, hi],
            ..Layout::default()
        }),
    };
    let mut m = Miter::live(
        &mut s,
        ctx,
        domain,
        &premises,
        [
            Violation {
                id: first,
                assertion: LiveAssertion::Guarded(nx),
                dependencies: Arc::default(),
            },
            Violation {
                id: second,
                assertion: LiveAssertion::Guarded(ny),
                dependencies: Arc::default(),
            },
            Violation {
                id: third,
                assertion: LiveAssertion::Span(permission.clone()),
                dependencies: Arc::default(),
            },
        ],
    )?;
    let mut attempt = budget();
    assert!(matches!(
        m.solve(&mut s, &mut attempt, Limits::default())?,
        Outcome::FullSat(_)
    ));
    m.refine_span(&mut s, &mut attempt, 2)?;
    assert_eq!(m.violations()[2].id, third);
    assert_eq!(
        m.refine_span(&mut s, &mut attempt, 2),
        Err(Error::InvalidContext)
    );
    let before = attempt.spent();
    let Outcome::Unsat(proof) = m.solve(&mut s, &mut attempt, Limits::default())? else {
        panic!("adjacent slices cover both bytes")
    };
    assert_eq!(proof.complete_cover(&[1, 2, 3])?[2].violations, &[2]);
    assert_eq!(attempt.spent().delta_since(before).checker_work, 3);
    let mut duplicate = Miter::live(
        &mut s,
        ctx,
        domain,
        &premises,
        [
            Violation {
                id: first,
                assertion: LiveAssertion::Guarded(domain),
                dependencies: Arc::default(),
            },
            Violation {
                id: second,
                assertion: LiveAssertion::Span(permission),
                dependencies: Arc::from([first]),
            },
        ],
    )?;
    assert_eq!(
        duplicate.violations()[0].assertion,
        duplicate.violations()[1].assertion
    );
    assert_eq!(
        duplicate.refine_span(&mut s, &mut attempt, 0),
        Err(Error::InvalidContext)
    );
    duplicate.refine_span(&mut s, &mut attempt, 1)?;
    assert_eq!(&*duplicate.violations()[1].dependencies, &[first]);
    assert_eq!(
        duplicate.partition(&s, Limits::default())?,
        Plan::Monolithic
    );
    assert!(matches!(
        duplicate.solve(&mut s, &mut attempt, Limits::default())?,
        Outcome::FullSat(_)
    ));
    Ok(())
}
