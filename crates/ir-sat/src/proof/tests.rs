use super::*;
use arch_common::MachineTarget;
use sat_smt::SolveResult;

fn implies(s: &mut Solver, domain: Term, claim: Term) {
    let bad = s.not(claim);
    assert!(matches!(
        s.check_sat_assuming(&[domain, bad]),
        SolveResult::Unsat(_)
    ));
}

#[test]
fn unconditional_second_consequence_keeps_first_call_prerequisite() -> Result<(), Error> {
    struct Calls;
    impl Execution<1> for Calls {
        type Live = Term;

        fn start(&self, s: &mut Terms, _: Origin, _: [usize; 1]) -> Result<Term, Error> {
            Ok(s.tt())
        }

        fn execute(
            &self,
            s: &mut Terms,
            at: Cut<&Term, 1>,
            _: Term,
        ) -> Result<Vec<Arm<Term, 1>>, Error> {
            let output = s.declare_bool("result");
            let edge = Edge {
                target: at.phase + 1,
                steps: [1],
            };
            let mut arm = Arm::new(0, edge, s.tt(), output);
            if at.phase == 0 {
                arm.require_named(s, "pre_0", *at.live)?;
            }
            arm.consequences
                .get_or_insert_default()
                .assert("preserved", s.eq(output, *at.live));
            Ok(vec![arm])
        }

        fn annotation(&self, _: &mut Terms, at: Cut<&Term, 1>) -> Result<Annotation, Error> {
            Ok(Annotation::assertion(*at.live))
        }
    }

    let flow = |i| Phase {
        locations: [i],
        boundary: Boundary::Flow,
        edges: vec![Edge {
            target: i + 1,
            steps: [1],
        }],
    };
    let exit = Phase {
        locations: [2],
        boundary: Boundary::Exit,
        edges: vec![],
    };
    let graph = PhaseGraph::new(vec![flow(0), flow(1), exit], Progress::Ranked)?;
    let mut s = Solver::new();
    let all = s.tt();
    let mut limited = AttemptBudget::new(Work::UNLIMITED, u64::MAX).with_peaks(Peaks::default());
    assert!(matches!(
        graph.check_exact_with_budget(&mut s, all, all, &Calls, 2, &mut limited),
        Err(Error::Resource(Exhaustion::BudgetExceeded("live_nodes")))
    ));
    assert_eq!(s.stats().checks, 0);
    let proof = graph.check_exact(&mut s, all, all, &Calls, 2)?;
    let pre = proof
        .obligations()
        .iter()
        .find(|o| o.label == "pre_0")
        .expect("first call");
    let post = proof
        .obligations()
        .iter()
        .find(|o| o.goal == Goal::Exit(2))
        .expect("exit");
    assert_eq!(&*post.dependencies, &[pre.id]);
    Ok(())
}

#[test]
fn exact_domain_and_stricter_entry_witness_are_distinct() -> Result<(), Error> {
    struct Exit(Term);
    impl Execution<1> for Exit {
        type Live = ();
        fn start(&self, _: &mut Terms, _: Origin, _: [usize; 1]) -> Result<(), Error> {
            Ok(())
        }
        fn execute(
            &self,
            _: &mut Terms,
            _: Cut<&(), 1>,
            _: Term,
        ) -> Result<Vec<Arm<(), 1>>, Error> {
            unreachable!("entry is an exit")
        }
        fn annotation(&self, s: &mut Terms, _: Cut<&(), 1>) -> Result<Annotation, Error> {
            Ok(Annotation::assertion(s.tt()))
        }
        fn witness(&self, _: &mut Terms, _: Origin, _: &()) -> Result<Term, Error> {
            Ok(self.0)
        }
    }

    let graph = PhaseGraph::new(
        vec![Phase {
            locations: [0],
            boundary: Boundary::Exit,
            edges: vec![],
        }],
        Progress::Ranked,
    )?;
    let mut s = Solver::new();
    let domain = s.declare_bool("requested");
    let all = s.tt();
    let extra = s.declare_bool("stricter");
    for (constraint, expected) in [(all, vec![domain]), (extra, vec![domain, extra])] {
        let checked = graph.check_exact(&mut s, domain, all, &Exit(constraint), 0)?;
        let plan = checked.plan();
        let mut witnessed = Vec::new();
        let mut covered = false;
        for query in plan.queries() {
            match query.purpose() {
                QueryPurpose::Witness { kind, obligation } => {
                    assert_eq!(*kind, WitnessKind::Entry);
                    let assertion = plan.get(*obligation).expect("witness").assertion.term(&s)?;
                    witnessed.push(assertion);
                }
                QueryPurpose::RejectAny(ids) => {
                    covered |= ids
                        .iter()
                        .any(|id| plan.get(*id).expect("goal").goal == Goal::Coverage(0));
                }
                QueryPurpose::Conjunction => panic!("unclassified live query"),
            }
        }
        assert!(covered);
        assert_eq!(witnessed, expected);
    }
    let impossible = s.not(domain);
    assert!(matches!(
        graph.check_exact(&mut s, domain, all, &Exit(impossible), 0),
        Err(Error::EmptyDomain(Origin::Entry))
    ));
    Ok(())
}

#[test]
fn query_peak_includes_array_extensionality_witnesses() {
    let mut s = Solver::new();
    s.set_exhaustive_limit(0);
    s.update_config(|cfg| cfg.prop_steps = 0);
    let a = s.declare_array("a", 16, 8);
    let b = s.declare_array("b", 16, 8);
    let equal = s.eq(a, b);
    let differ = s.not(equal);
    let mut budget = AttemptBudget::new(Work::UNLIMITED, u64::MAX).with_peaks(Peaks {
        live_nodes: s.len() as u64,
        retained_bytes: u64::MAX,
    });
    assert!(matches!(
        budget.query(&mut s, &[differ]),
        Err(Exhaustion::BudgetExceeded("live_nodes"))
    ));
    assert!(s.stats().theory.extensionality_lemmas > 0);
}

fn linear_goal(s: &mut Solver) -> Term {
    let x = s.declare_bv("x", 32);
    let factor = s.bv_u64(13, 32);
    let product = s.bvmul(x, factor);
    let target = s.bv_u64(0xabcdef01, 32);
    s.eq(product, target)
}

#[test]
fn linear_work_is_not_charged_as_cdcl_ticks() {
    let mut s = Solver::new();
    let goal = linear_goal(&mut s);
    let mut budget = AttemptBudget::new(
        Work {
            cdcl_ticks: 0,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        budget.query(&mut s, &[goal]),
        Ok(SolveResult::Sat(_))
    ));
    assert!(budget.spent().linear_work > 0);
    assert_eq!(budget.spent().cdcl_ticks, 0);
    let mut limited = AttemptBudget::new(
        Work {
            cdcl_ticks: 0,
            linear_work: 0,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        limited.query(&mut s, &[goal]),
        Err(Exhaustion::BudgetExceeded("linear_work"))
    ));
}

#[test]
fn both_query_budgets_respect_caller_limits_and_restore_after_failure() {
    for lifetime in [true, false] {
        let mut s = Solver::new();
        let goal = linear_goal(&mut s);
        let all = s.tt();
        s.set_tick_limit(Some(1));
        s.set_exhaustive_limit(100);
        let check = |s: &mut Solver, ticks, root| {
            if lifetime {
                QueryBudget::new(ticks).check(s, &[root])
            } else {
                AttemptBudget::new(Work::UNLIMITED, ticks)
                    .query(s, &[root])
                    .expect("caller limit")
            }
        };
        assert!(matches!(
            check(&mut s, u64::MAX, goal),
            SolveResult::Unknown(sat_smt::Reason::TickLimit)
        ));
        assert_eq!(s.config().tick_limit, Some(1));
        assert_eq!(s.config().exhaustive_limit, 100);
        s.set_tick_limit(None);
        let allowance = QueryBudget::spent(&s) + 10;
        assert!(matches!(check(&mut s, allowance, all), SolveResult::Sat(_)));
        assert_eq!(s.config().tick_limit, None);
        assert_eq!(s.config().exhaustive_limit, 100);
    }
}

#[test]
fn retained_bytes_restore_the_outer_reservation_on_unwind() -> Result<(), Error> {
    let mut budget = AttemptBudget::new(Work::UNLIMITED, u64::MAX).with_peaks(Peaks {
        live_nodes: u64::MAX,
        retained_bytes: 10,
    });
    budget.with_retained(4, |budget| {
        let unwind = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            budget.with_retained::<()>(6, |_| panic!("interrupted build"))
        }));
        assert!(unwind.is_err());
        assert_eq!(
            budget.with_retained(7, |_| Ok(())),
            Err(Error::Resource(Exhaustion::BudgetExceeded(
                "retained_bytes"
            )))
        );
        budget.with_retained(6, |_| Ok(()))
    })?;
    budget.with_retained(10, |_| Ok(()))
}

#[test]
fn query_limits_are_restored_even_on_unwind() {
    for lifetime in [true, false] {
        let mut s = Solver::new();
        s.set_tick_limit(Some(300));
        s.set_exhaustive_limit(100);
        let word = s.bv_zero(8);
        let unwind = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // The solver rejects a non-Boolean assumption.
            if lifetime {
                let _ = QueryBudget::new(70).check(&mut s, &[word]);
            } else {
                let _ = AttemptBudget::new(Work::UNLIMITED, 70).query(&mut s, &[word]);
            }
        }));
        assert!(unwind.is_err());
        assert_eq!(s.config().tick_limit, Some(300));
        assert_eq!(s.config().exhaustive_limit, 100);
    }
}

#[test]
fn both_query_budgets_preflight_configured_and_cached_term_limits() {
    let mut s = Solver::new();
    let all = s.tt();
    let check = |s: &mut Solver| {
        let mut budget = AttemptBudget::new(Work::UNLIMITED, u64::MAX);
        assert!(matches!(
            QueryBudget::default().check(s, &[all]),
            SolveResult::Unknown(sat_smt::Reason::TermLimit)
        ));
        assert!(matches!(
            budget.query(s, &[all]),
            Ok(SolveResult::Unknown(sat_smt::Reason::TermLimit))
        ));
        assert_eq!(s.stats().checks, 0);
    };
    s.set_term_limit(Some(0));
    check(&mut s);
    s.set_term_limit(None);
    s.set_limit(Some(0));
    check(&mut s);
}

#[test]
fn slices_reject_wraparound_gap_crossings_and_noncanonical_bases() -> Result<(), Error> {
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let tt = s.tt();
    for (target, base, size, expected) in [
        (MachineTarget::X86_SYSV, u64::MAX, 1, true),
        (MachineTarget::X86_SYSV, u64::MAX, 2, false),
        (MachineTarget::X86_SYSV, u64::MAX, 0, true),
        (MachineTarget::X86_SYSV, 1 << 47, 0, false),
        (MachineTarget::X86_SYSV, (1 << 47) - 1, 2, false),
        (MachineTarget::X86_SYSV, 0, u64::MAX, false),
        (MachineTarget::MIPS_O32, 0x8000_0000, 1, false),
        (MachineTarget::MIPS_O32, 0xffff_ffff_8000_0000, 4, true),
        (MachineTarget::GBA, 0xffff_ffff, 2, false),
    ] {
        let width = u32::from(target.profile().register_pointer_width().bits());
        let addr = s.bv_u64(base, width);
        let len = s.bv_u64(size, width);
        let slice = Slice::new(&mut s, target, ram, addr, len)?;
        let ok = if expected {
            slice.valid()
        } else {
            s.not(slice.valid())
        };
        implies(&mut s, tt, ok);
        let past = slice.read_byte(&mut s, len)?;
        let accepted = past.check(&mut s, |s, _| s.tt());
        let invalid = s.not(accepted);
        implies(&mut s, tt, invalid);
    }
    let zero = s.bv_zero(32);
    assert!(matches!(
        Slice::new(&mut s, MachineTarget::X86_SYSV, ram, zero, zero),
        Err(Error::InvalidTerm)
    ));
    let non_byte = s.declare_array("words", 64, 16);
    assert!(matches!(
        Slice::new(&mut s, MachineTarget::GBA, non_byte, zero, zero),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn span_containment_uses_full_flat_coordinates_and_no_exclusive_end() -> Result<(), Error> {
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let x86 = MachineTarget::X86_SYSV;
    let mips = MachineTarget::MIPS_O32;
    let gba = MachineTarget::GBA;
    let high = 0xffff_ffff_8000_0000;
    let last = u64::MAX;
    for (target, base, size, address, count, expected) in [
        (x86, 16, 8, 16, 8, true),
        (x86, 16, 8, 20, 4, true),
        (x86, 16, 8, 15, 2, false),
        (x86, 16, 8, 21, 4, false),
        (x86, 16, 0, 16, 1, false),
        (x86, 16, 0, 16, 0, true),
        (x86, 16, 8, 24, 0, true),
        (x86, last, 1, 0, 0, false),
        (x86, 16, 1, 16, 2, false),
        (x86, last - 7, 8, last - 3, 4, true),
        (x86, last - 7, 8, last - 2, 4, false),
        (x86, (1 << 47) - 1, 2, (1 << 47) - 1, 1, false),
        (x86, 0, last, 0, 2, false),
        (mips, high, 8, high + 4, 4, true),
        (mips, high, 8, 0x8000_0004, 4, false),
        (mips, 0x8000_0000, 8, 0x8000_0000, 4, false),
        (gba, 0xffff_fffc, 4, 0xffff_fffc, 4, true),
        (gba, 0xffff_fffc, 5, 0xffff_fffc, 4, false),
        (gba, 0, 4, 1 << 32, 4, false),
    ] {
        let width = u32::from(target.profile().register_pointer_width().bits());
        let addr = s.bv_u64(base, width);
        let len = s.bv_u64(size, width);
        let slice = Slice::new(&mut s, target, ram, addr, len)?;
        let at = s.bv_u64(address, 64);
        let bytes = s.bv_u64(count, 64);
        let allowed = slice.contains_span(&mut s, at, bytes)?;
        assert_eq!(s.bool_value(allowed), Some(expected), "{base:#x}+{size}");
    }
    Ok(())
}

#[test]
fn adjacent_or_overlapping_slices_need_exact_permission_checks() -> Result<(), Error> {
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let at = s.bv_u64(128, 64);
    let four = s.bv_u64(4, 64);
    let two = s.bv_u64(2, 64);
    let low = Slice::new(&mut s, MachineTarget::X86_SYSV, ram, at, two)?;
    for (base, len, hole) in [(130, 2, None), (129, 3, None), (131, 1, Some(2))] {
        let base = s.bv_u64(base, 64);
        let len = s.bv_u64(len, 64);
        let high = Slice::new(&mut s, MachineTarget::X86_SYSV, ram, base, len)?;
        let spans = [low, high];
        let fast = Layout::covers_span(&mut s, &spans, at, four)?;
        assert_eq!(s.bool_value(fast), Some(false));
        for offset in 0..4 {
            let lane = s.bv_u64(128 + offset, 64);
            let exact = Layout::covers(&mut s, &spans, lane)?;
            assert_eq!(s.bool_value(exact), Some(Some(offset) != hole));
        }
    }
    Ok(())
}

#[test]
fn exact_flat32_permissions_ground_entry_table_selects_erased_by_span_checks() -> Result<(), Error> {
    use crate::receipt::{MachineKind, Program};
    use ir_core::{ast::ContextId, provenance::Address};

    let body = Program::supplied(
        Address { context: ContextId(0), pc: 32 },
        MachineKind::GbaAapcs,
        MachineTarget::GBA.abi(),
        ir_core::text::parse(
            "fn @load() -> bv32 { entry:
             %0:bv32 = read_mem[bv32, le, align=4] 128:bv32
             ret %0 }",
        )
        .map_err(Error::Unsupported)?,
    )
    .map_err(Error::Unsupported)?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let ram = p.entry().ram();
    let one = s.bv_u64(1, 32);
    let mut seed = s.tt();
    // Only the permission bases select the table. The physical transfer
    // itself reads 128..131, not 4096..4099.
    for i in 0..4 {
        let index = s.bv_u64(4096 + i, 64);
        let byte = s.select(ram, index);
        let base = s.zext(byte, 24);
        p.layout.reads.push(Slice::new(&mut s, p.target(), ram, base, one)?);
        let expected = s.bv_u64(128 + i, 8);
        let equal = s.eq(byte, expected);
        seed = s.and2(seed, equal);
    }
    let seed = InhabitationSeed::new(&s, LiveExpr::new(&s, seed))?;
    let yes = LiveExpr::boolean(&mut s, true);
    let table = s.bv_u64(4096, 32);
    let start = s.bv_u64(128, 32);
    let lo = s.bv_zero(32);
    let hi = s.bv_u64(4, 32);
    for gap in [false, true] {
        let fact = Universal::new(&mut s, "table", lo, hi, |s, i| {
            let at = s.bvadd(table, i);
            let physical = s.zext(at, 32);
            let byte = s.select(ram, physical);
            let base = s.zext(byte, 24);
            let expected = s.bvadd(start, i);
            let equal = s.eq(base, expected);
            if gap {
                let two = s.bv_u64(2, 32);
                let skipped = s.eq(i, two);
                Ok(s.or2(skipped, equal))
            } else {
                Ok(equal)
            }
        })?
        .relative_to(&s, table)?;
        let plan = ContractPlan::new(
            EntryContract::new(&s, yes)?.for_all(fact),
            EntryContract::new(&s, yes)?,
            seed,
        );
        let result = p.check_contract(&mut s, &plan, 1);
        if gap {
            // The seed still covers byte two; it is not a proof premise.
            assert!(matches!(result, Err(Error::Diagnostic(d)) if d.clause == "reads byte +2"));
        } else {
            result?;
        }
    }
    Ok(())
}

#[test]
fn snapshot_does_not_follow_live_ram_and_symbolic_frame_detects_overlap() -> Result<(), Error> {
    let mut s = Solver::new();
    let ram = s.declare_array("ram", 64, 8);
    let base = s.declare_bv("base", 64);
    let n = s.declare_bv("n", 64);
    let at = s.declare_bv("store", 64);
    let one = s.bv_u64(1, 64);
    let bytes = Slice::new(&mut s, MachineTarget::X86_SYSV, ram, base, n)?;
    let store = Slice::new(&mut s, MachineTarget::X86_SYSV, ram, at, one)?;
    let saved = bytes.snapshot();
    let prior = s.select(ram, at);
    let changed = s.bvnot(prior);
    let updated = s.store(ram, at, changed);
    let separate = bytes.disjoint(&mut s, store)?;
    let preserved = saved.preserved(&mut s, updated)?;
    preserved.prove(&mut s, separate)?;
    let overlap = bytes.contains(&mut s, at)?;
    let collision = s.and2(overlap, store.valid());
    assert!(matches!(
        preserved.prove(&mut s, collision),
        Err(Error::Diagnostic(_))
    ));
    let index = s.bvsub(at, base);
    let old = saved.read_byte(&mut s, index)?;
    let live = bytes.at(&s, updated)?.read_byte(&mut s, index)?;
    let same = old.equals(&mut s, live);
    let different = s.not(same);
    implies(&mut s, collision, different);
    let empty = s.bv_zero(64);
    let empty = Slice::new(&mut s, MachineTarget::X86_SYSV, ram, at, empty)?;
    let disjoint = empty.disjoint(&mut s, store)?;
    implies(&mut s, store.valid(), disjoint);
    Ok(())
}

#[test]
fn introduction_is_fresh_and_elimination_cannot_escape_the_original_domain() -> Result<(), Error> {
    let mut s = Solver::new();
    let lo = s.declare_bv("lo", 8);
    let hi = s.declare_bv("hi", 8);
    let empty = s.bvuge(lo, hi);
    let nonempty = s.bvult(lo, hi);
    let never = Universal::new(&mut s, "never", lo, hi, |s, _| Ok(s.ff()))?;
    never.prove(&mut s, empty)?;
    let error = never.prove(&mut s, nonempty).expect_err("nonempty range");
    assert!(matches!(&error, Error::Diagnostic(d) if d.index.is_some()));
    let fact = Universal::new(&mut s, "between", lo, hi, |s, j| Ok(s.bvult(j, hi)))?;
    let proved = fact.prove(&mut s, nonempty)?;
    let claim = proved.instantiate(&mut s, lo)?;
    let all = s.tt();
    implies(&mut s, all, claim);
    assert_eq!(
        proved.instantiate(&mut s, hi),
        Err(Error::OutOfBounds("between".into()))
    );
    let fixed = s.bv_u64(3, 8);
    let low = s.eq(lo, fixed);
    let first = s.bv_u64(2, 8);
    let low_domain = s.and2(low, nonempty);
    let p = fact.prove(&mut s, low_domain)?;
    assert!(matches!(
        p.instantiate(&mut s, first),
        Err(Error::OutOfBounds(_))
    ));
    let captured = s.eq(fact.binder(), lo);
    assert!(matches!(
        fact.prove(&mut s, captured),
        Err(Error::IndexCapture)
    ));
    assert!(matches!(
        Universal::with_index(&mut s, "capture", lo, hi, |_, _| lo, |s, _| Ok(s.tt())),
        Err(Error::IndexCapture)
    ));
    assert!(matches!(
        Universal::new(&mut s, "witness", lo, hi, |s, j| {
            let witness = s.declare_bv("existential", 8);
            Ok(s.eq(j, witness))
        }),
        Err(Error::IndexCapture)
    ));
    let alien = s.declare_fun("not-abv", &[Sort::BitVec(8)], Sort::Bool);
    assert!(matches!(
        Universal::new(&mut s, "uf", lo, hi, |s, j| Ok(s.apply(alien, &[j]))),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn binder_cannot_escape_through_another_clause_or_a_read_base() -> Result<(), Error> {
    let mut s = Solver::new();
    let zero = s.bv_zero(8);
    let one = s.bv_u64(1, 8);
    let u = Universal::new(&mut s, "first", zero, one, |s, j| Ok(s.eq(j, zero)))?;
    let j = u.binder();
    let base = s.bvadd(j, one);
    assert!(matches!(
        u.clone().relative_to(&s, base),
        Err(Error::IndexCapture)
    ));
    let uf = s.declare_fun("not-abv", &[Sort::BitVec(8)], Sort::BitVec(8));
    let alien = s.apply(uf, &[one]);
    assert!(matches!(
        u.clone().relative_to(&s, alien),
        Err(Error::InvalidTerm)
    ));
    let mut clauses = Clauses::default();
    clauses.for_all(u);
    clauses.for_all(Universal::new(&mut s, "depends", zero, one, |s, k| {
        Ok(s.eq(j, k))
    })?);
    assert_eq!(clauses.validate(&s, None), Err(Error::IndexCapture));
    Ok(())
}

#[test]
fn relative_read_underflow_cannot_wrap_into_the_interval() -> Result<(), Error> {
    use logic::{Candidate, instances};
    let mut s = Solver::new();
    let lo = s.bv_u64(254, 8);
    let hi = s.bv_u64(255, 8);
    let base = s.bv_u64(2, 8);
    let address = s.bv_zero(8);
    let value = s.declare_bv("value", 8);
    let fact =
        Universal::new(&mut s, "byte", lo, hi, |s, j| Ok(s.eq(value, j)))?.relative_to(&s, base)?;
    let reads = [Candidate::ReadMem(address)];
    // 0 - 2 = 254 mod 256, but there is no nonwrapping relative address.
    let known = instances(&mut s, std::slice::from_ref(&fact), &reads)?;
    let all = s.tt();
    implies(&mut s, all, known);
    let known = instances(&mut s, &[fact], &[reads[0].clone(), Candidate::Cursor(lo)])?;
    let at_cursor = s.eq(value, lo);
    implies(&mut s, known, at_cursor);
    Ok(())
}

#[test]
fn non_byte_map_select_triggers_unbased_universal_without_polluting_frame() -> Result<(), Error> {
    use logic::{instances, selected_indices};
    let mut s = Solver::new();
    let map = s.declare_array("P", 64, 64);
    let ram = s.declare_array("ram", 64, 8);
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    let p0 = s.select(map, zero);
    let req = s.eq(p0, zero);
    let mut candidates = Vec::new();
    selected_indices(&s, &[req], &mut candidates);
    let bounded = Universal::new(&mut s, "P_zero", zero, one, |s, j| {
        let pj = s.select(map, j);
        let z = s.bv_zero(64);
        Ok(s.eq(pj, z))
    })?;
    let known_bounded = instances(&mut s, &[bounded], &candidates)?;
    implies(&mut s, known_bounded, req);
    let frame = Universal::physical(&mut s, Universal::FRAME_LABEL, |s, a| {
        let b = s.select(ram, a);
        let z = s.bv_zero(8);
        Ok(s.eq(b, z))
    })?;
    let known_frame = instances(&mut s, &[frame], &candidates)?;
    let r0 = s.select(ram, zero);
    let z8 = s.bv_zero(8);
    let r0_is_zero = s.eq(r0, z8);
    let bad = s.not(r0_is_zero);
    assert!(
        matches!(s.check_sat_assuming(&[known_frame, bad]), sat_smt::SolveResult::Sat(_)),
        "non-byte map select must not instantiate physical byte-RAM frame"
    );
    // Out-of-range non-byte map select (1 not in [0, 1)) must not fire unguarded.
    let p1 = s.select(map, one);
    let p1_eq_0 = s.eq(p1, zero);
    let p1_eq_1 = s.eq(p1, one);
    let mut oob_candidates = Vec::new();
    selected_indices(&s, &[p1_eq_0], &mut oob_candidates);
    let bounded_oob = Universal::new(&mut s, "P_zero_oob", zero, one, |s, j| {
        let pj = s.select(map, j);
        let z = s.bv_zero(64);
        Ok(s.eq(pj, z))
    })?;
    let known_oob = instances(&mut s, &[bounded_oob], &oob_candidates)?;
    assert!(
        matches!(s.check_sat_assuming(&[known_oob, p1_eq_1]), sat_smt::SolveResult::Sat(_)),
        "range guard must prevent instantiating P[1] from [0, 1)"
    );
    // Relative-base universal must also ignore ReadMap selects.
    let rel = Universal::new(&mut s, "rel_byte", zero, one, |s, j| {
        let b = s.select(ram, j);
        let z = s.bv_zero(8);
        Ok(s.eq(b, z))
    })?
    .relative_to(&s, zero)?;
    let known_rel = instances(&mut s, &[rel], &candidates)?;
    assert!(
        matches!(s.check_sat_assuming(&[known_rel, bad]), sat_smt::SolveResult::Sat(_)),
        "non-byte map select must not instantiate relative-base byte universal"
    );
    Ok(())
}

#[test]
fn functional_map_store_preserves_prefix_and_updates_successor() -> Result<(), Error> {
    let mut s = Solver::new();
    let raw = s.declare_array("P", 8, 8);
    let p = Map::new(&s, raw)?;
    let k = s.declare_bv("k", 8);
    let i = s.declare_bv("i", 8);
    let r = s.declare_bv("r", 8);
    let zero = s.bv_zero(8);
    let one = s.bv_u64(1, 8);
    let next = s.bvadd(k, one);
    let sum = s.bvadd(i, r);
    let updated = p.store(&mut s, next, sum)?;
    let prior = Universal::new(&mut s, "prefix", zero, next, |s, j| {
        let a = p.select(s, j)?;
        let b = updated.select(s, j)?;
        Ok(s.eq(a, b))
    })?;
    let nowrap = s.bvugt(next, k);
    prior.prove(&mut s, nowrap)?;
    let at = updated.select(&mut s, next)?;
    let new = s.eq(at, sum);
    implies(&mut s, nowrap, new);
    let bad = s.bv_zero(16);
    assert!(matches!(p.store(&mut s, k, bad), Err(Error::InvalidTerm)));
    assert_eq!(p.select(&mut s, bad), Err(Error::InvalidTerm));
    Ok(())
}

#[test]
fn matrices_reject_empty_ragged_and_incompatible_dimensions() -> Result<(), Error> {
    assert_eq!(LinearMap::new(Vec::new()), Err(Error::InvalidTerm));
    let a = BvVal::from_u128(1, 2);
    let b = BvVal::from_u128(1, 3);
    assert_eq!(LinearMap::new(vec![a.clone(), b]), Err(Error::InvalidTerm));
    let expand = LinearMap::new(vec![a])?;
    assert_eq!(expand.then(&expand), Err(Error::InvalidTerm));
    let mut s = Solver::new();
    let wrong = s.bv_zero(2);
    assert_eq!(expand.apply(&mut s, wrong), Err(Error::InvalidTerm));
    Ok(())
}

#[test]
fn matrix_composition_checks_every_column_without_solver_gates() -> Result<(), Error> {
    let cols = |a, b| vec![BvVal::from_u128(a, 2), BvVal::from_u128(b, 2)];
    let swap = LinearMap::new(cols(2, 1))?;
    let id = LinearMap::new(cols(1, 2))?;
    assert_eq!(swap.then(&swap)?, id);
    assert_ne!(swap.then(&LinearMap::new(cols(2, 0))?)?, id);
    let mut s = Solver::new();
    let x = s.declare_bv("x", 2);
    let composed = swap.apply(&mut s, x)?;
    let composed = swap.apply(&mut s, composed)?;
    let same = s.eq(composed, x);
    let domain = s.tt();
    implies(&mut s, domain, same);
    Ok(())
}
