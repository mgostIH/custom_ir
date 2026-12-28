//! Check the separation between proposals, inductive proofs and execution witnesses.
use std::borrow::Cow;

use ir_analysis::view::PreparedFunction;
use ir_core::{ast::{BlockId, Operand, Term}, text::parse};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::{self, Cmp, Rhs, Scope, Synthesis, Verdict},
    path::{Limits, SolverBudget}, symabs,
};

fn subject<T>(ir: &str, run: impl FnOnce(Scope<'_, '_>, &Synthesis) -> Result<T, String>) -> Result<T, String> {
    let image = ReadOnlyImage::new(&[])?;
    let f = PreparedFunction::new(Cow::Owned(parse(ir)?), &image, None, false)?;
    let limits = Limits::default();
    let budget = SolverBudget::new(limits.max_calls, limits.max_ticks);
    let trace = Synthesis::default();
    run(Scope::new(&f, limits).with_solver_budget(&budget).with_synthesis(&trace), &trace)
}

#[test]
fn first_header_visit_requires_a_guarded_entry_model() -> Result<(), String> {
    let ir = "fn @guarded(%x:bv32) -> () {
        entry:
          %rare:bv1 = eq %x, 0x12345678:bv32
          br_if %rare, header, done
        header: jump header
        done: ret
    }";
    subject(ir, |scope, _| {
        let report = check::reach(&scope, BlockId(1))?;
        let Verdict::Witnessed(run) = report else { panic!("{report:?}") };
        assert_eq!(run.params[0].low_u64(), 0x12345678);
        let empty = SolverBudget::new(0, 1000);
        assert!(matches!(check::reach(&scope.with_solver_budget(&empty), BlockId(1))?,
            Verdict::Unknown(check::Unknown::Budget(check::Budget::Calls))));
        Ok(())
    })
}

#[test]
fn required_reach_can_choose_but_not_assume_a_concrete_memory_host() -> Result<(), String> {
    use ir_core::provenance::Site;
    let ir = "fn @guard() -> () {
        entry:
          %byte:bv8 = read_mem[bv8, le, align=1] 16:bv64
          %rare:bv1 = eq %byte, 37:bv8
          br_if %rare, hit, other
        hit: ret
        other: ret
    }";
    subject(ir, |scope, _| {
        let report = check::reach_site_with_options(&scope, Site::Term(BlockId(1)),
            check::CheckOptions { require_reachable: true })?;
        let Verdict::Witnessed(run) = report.verdict else { panic!("{report:?}") };
        assert_eq!(run.memory.get(&16), Some(&37));
        let limited = SolverBudget::new(2, 1_000_000);
        let report = check::reach_site_with_options(&scope.with_solver_budget(&limited), Site::Term(BlockId(1)),
            check::CheckOptions { require_reachable: true })?;
        assert_eq!(report.verdict, Verdict::Unknown(check::Unknown::Budget(check::Budget::Calls)));
        let report = check::reach_site_with_options(&scope.with_replay_steps(1), Site::Term(BlockId(1)),
            check::CheckOptions { require_reachable: true })?;
        assert!(matches!(report.verdict, Verdict::Unknown(check::Unknown::Replay(_))));
        Ok(())
    })
}

fn result(scope: Scope<'_, '_>, at: BlockId) -> Result<(Verdict, Vec<String>), String> {
    let Term::Return(values) = &scope.function().blocks[at.0 as usize].term else { panic!("expected return") };
    let (verdict, proof) = check::assert_formula(&scope, at, &[vec![(&values[0], Cmp::Eq, Rhs::constant(0))]])?;
    Ok((verdict, proof.map(|p| p.invariants).unwrap_or_default()))
}

const AFFINE: &str = "fn @walk(%base: bv8, %n: bv8) -> bv8 {
  entry: jump loop(5:bv8, %base)
  loop(%i: bv8, %p: bv8):
    %more: bv1 = ult %i, %n
    br_if %more, body, done
  body:
    %next: bv8 = add %i, 1:bv8
    %addr: bv8 = add %p, 6:bv8
    jump loop(%next, %addr)
  done:
    %steps: bv8 = sub %i, 5:bv8
    %bytes: bv8 = mul %steps, 6:bv8
    %delta: bv8 = sub %p, %base
    %diff: bv8 = sub %delta, %bytes
    ret %diff
}";

#[test]
fn nonzero_initial_index_and_non_power_of_two_stride_include_zero_trip_and_wrap() -> Result<(), String> {
    subject(AFFINE, |scope, trace| {
        let (verdict, facts) = result(scope, BlockId(3))?;
        assert_eq!(verdict, Verdict::Proved);
        assert!(facts.iter().any(|s| s.contains("6*(%") && s.contains("- 0x5")), "{facts:?}");
        assert!(facts.iter().any(|s| s.contains("& 0x1 == 0x0")), "{facts:?}");
        assert!(!facts.iter().any(|s| s.contains("without wrap")));
        let steps = trace.take();
        assert!(steps.iter().any(|s| s.outcome == check::TacticOutcome::NotReproduced && !s.contributed));
        assert!(steps.last().is_some_and(|s| s.contributed && s.tactic == check::TacticKind::GoalRecurrence));
        Ok(())
    })
}

#[test]
fn guarded_footprint_requires_a_representable_exclusive_end() -> Result<(), String> {
    let ir = "fn @span() -> bv8 {
      entry: jump header(0:bv8, 8:bv8)
      header(%i: bv8, %p: bv8):
        %more: bv1 = ult %i, 7:bv8
        br_if %more, body, done
      body:
        %j: bv8 = add %i, 1:bv8
        %next: bv8 = add %p, 4:bv8
        jump header(%j, %next)
      done: ret %p
    }";
    for (base, fits) in [(8, true), (240, false)] {
        subject(&ir.replace(", 8:bv8", &format!(", {base}:bv8")), |scope, trace| {
            let ptr = Operand::Value(scope.function().blocks[1].params[1].id);
            let report = symabs::tighten(&scope, BlockId(2), &ptr)?;
            let steps = trace.take();
            assert_eq!(report.status, symabs::Status::OuterOnly);
            assert_eq!(steps[0].invariants.iter().any(|s| s.contains("without wrap")), fits, "{steps:?}");
            if fits { assert_eq!(report.outer.and_then(|v| v.unsigned()), Some((8, 32))); }
            else { assert!(matches!(check::assert(&scope, BlockId(3), &ptr, Cmp::Uge, Rhs::constant(base))?, Verdict::Witnessed(_))); }
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn product_is_checked_even_for_symbolic_divisor_and_shift_scale() -> Result<(), String> {
    let ir = "fn @div(%n: bv4, %d: bv4) -> bv4 {
        entry: jump loop(0:bv4, %n)
        loop(%q: bv4, %r: bv4):
          %done: bv1 = ult %r, %d
          br_if %done, exit, step
        step:
          %next: bv4 = add %q, 1:bv4
          %rem: bv4 = sub %r, %d
          jump loop(%next, %rem)
        exit:
          %prod: bv4 = mul %q, %d
          %sum: bv4 = add %prod, %r
          %err: bv4 = sub %n, %sum
          ret %err
    }";
    let shift = ir.replace(", %d: bv4", ", %k: bv4")
        .replace("entry: jump", "entry:\n          %d: bv4 = shl 1:bv4, %k\n          jump")
        .replace("mul %q, %d", "shl %q, %k");
    for input in [ir, &shift] {
        subject(input, |scope, _| {
            let (verdict, facts) = result(scope, BlockId(3))?;
            assert_eq!(verdict, Verdict::Proved);
            assert!(facts.iter().any(|s| s.contains(" * ") && s.contains(" + %")), "{facts:?}");
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn cut_models_are_not_witnesses_but_later_visits_can_refute() -> Result<(), String> {
    let ir = "fn @visits() -> bv8 {
        entry: jump loop(126:bv8)
        loop(%i: bv8):
          %more: bv1 = ult %i, 130:bv8
          br_if %more, step, done
        step:
          %next: bv8 = add %i, 1:bv8
          jump loop(%next)
        done: ret %i
    }";
    subject(ir, |scope, trace| {
        let i = Operand::Value(scope.function().blocks[1].params[0].id);
        let run = |scope: Scope<'_, '_>| check::assert(&scope, BlockId(1), &i, Cmp::Sge, Rhs::constant(0));
        assert!(matches!(run(scope.with_replay_steps(2))?, Verdict::Unknown(_)));
        assert!(!trace.take().iter().any(|s| s.contributed));
        let Verdict::Witnessed(w) = run(scope)? else { panic!("missed signed overflow") };
        assert_eq!(w.values[0].low_u64(), 128);
        assert!(trace.take().iter().any(|s| s.outcome == check::TacticOutcome::Witnessed && s.tactic == check::TacticKind::EntryReplay));
        Ok(())
    })
}

#[test]
fn preserved_register_must_hold_on_every_edge_and_at_the_declared_width() -> Result<(), String> {
    let ir = "fn @keep(%n: bv8) -> bv8 {
        entry:
          %before: bv8 = read_reg[4, bv8]
          jump loop(0:bv8)
        loop(%i: bv8):
          %more: bv1 = ult %i, %n
          br_if %more, body, done
        body:
          %j: bv8 = add %i, 1:bv8
          jump loop(%j)
        done:
          %after: bv8 = read_reg[4, bv8]
          %diff: bv8 = sub %after, %before
          ret %diff
    }";
    subject(ir, |scope, _| {
        let (verdict, facts) = result(scope, BlockId(3))?;
        assert_eq!(verdict, Verdict::Proved);
        assert!(facts.iter().any(|c| c.contains("reg4 ==")), "{facts:?}");
        let narrow = Operand::Value(scope.function().blocks[1].insts[0].results[0].id);
        let wide = Operand::Value(scope.function().params[0].id);
        assert!(check::assert(&scope, BlockId(1), &narrow, Cmp::Eq, Rhs::Value(&wide)).is_err());
        Ok(())
    })?;
    let clobber = ir.replace("jump loop(%j)", "write_reg[4, bv8] %i\n          jump loop(%j)");
    subject(&clobber, |scope, _| {
        let (verdict, facts) = result(scope.with_replay_steps(1), BlockId(3))?;
        assert!(matches!(verdict, Verdict::Unknown(_)) && facts.is_empty(), "{verdict:?}, {facts:?}");
        Ok(())
    })
}

#[test]
fn disjunctions_cannot_supply_a_false_cut_premise() -> Result<(), String> {
    let ir = "fn @guard(%n: bv8) -> bv8 {
        entry: jump header(0:bv8)
        header(%i: bv8):
          %more: bv1 = ult %i, %n
          br_if %more, body, done
        body:
          %j: bv8 = add %i, 1:bv8
          jump header(%j)
        done: ret %i
    }";
    subject(ir, |scope, trace| {
        let i = Operand::Value(scope.function().blocks[1].params[0].id);
        let n = Operand::Value(scope.function().params[0].id);
        let check = |rhs| check::assert_formula(&scope.with_replay_steps(1), BlockId(3), &[
            vec![(&i, Cmp::Eq, Rhs::constant(0))], vec![(&i, Cmp::Eq, rhs)],
        ]);
        let (verdict, proof) = check(Rhs::Value(&n))?;
        assert_eq!(verdict, Verdict::Proved);
        let clauses = proof.expect("induction").invariants;
        assert!(!clauses.iter().any(|c| c.contains("== 0x0")), "{clauses:?}");
        let _ = trace.take();
        let (verdict, proof) = check(Rhs::constant(1))?;
        assert!(matches!(verdict, Verdict::Unknown(_)) && proof.is_none());
        assert!(!trace.take().iter().any(|s| s.contributed));
        Ok(())
    })
}

#[test]
fn model_guided_entry_replay_uses_the_parameter_not_just_fixed_samples() -> Result<(), String> {
    let ir = "fn @rare(%n: bv8) -> bv8 {
        entry: jump header(0:bv8)
        header(%i: bv8):
          %more: bv1 = ult %i, %n
          br_if %more, body, done
        body:
          %j: bv8 = add %i, 1:bv8
          jump header(%j)
        done: ret %n
    }";
    subject(ir, |scope, trace| {
        let n = Operand::Value(scope.function().params[0].id);
        let verdict = check::assert(&scope, BlockId(3), &n, Cmp::Ne, Rhs::constant(13))?;
        let Verdict::Witnessed(run) = verdict else { panic!("{verdict:?}") };
        assert_eq!(run.params[0].low_u64(), 13);
        assert_eq!(run.values, run.params);
        let steps = trace.take();
        assert!(steps[0].outcome == check::TacticOutcome::InductiveModel && !steps[0].contributed);
        assert!(steps[1].outcome == check::TacticOutcome::Witnessed && steps[1].contributed);
        Ok(())
    })
}

#[test]
fn entry_register_model_survives_overwrite_and_replays_at_the_instruction() -> Result<(), String> {
    use ir_core::{ast::RegId, provenance::Site};
    let ir = "fn @rare() -> bv8 {
        entry:
          %n: bv8 = read_reg[4, bv8]
          write_reg[4, bv8] 0:bv8
          jump header(0:bv8)
        header(%i: bv8):
          %more: bv1 = ult %i, %n
          br_if %more, body, done
        body:
          %j: bv8 = add %i, 1:bv8
          jump header(%j)
        done:
          %rare: bv1 = eq %n, 13:bv8
          br_if %rare, hit, other
        hit:
          %byte: bv8 = read_mem[bv8, le, align=1] 16:bv32
          ret %byte
        other: ret %n
    }";
    subject(ir, |scope, trace| {
        let n = Operand::Value(scope.function().blocks[0].insts[0].results[0].id);
        let verdict = check::assert(&scope, BlockId(3), &n, Cmp::Ne, Rhs::constant(13))?;
        let Verdict::Witnessed(run) = verdict else { panic!("{verdict:?}") };
        assert_eq!(run.registers[&RegId(4)].low_u64(), 13);
        assert_eq!(run.values[0], run.registers[&RegId(4)]);
        assert_eq!(trace.take()[0].outcome, check::TacticOutcome::InductiveModel);
        let (verdict, _) = check::reach_site(&scope, Site::Inst(BlockId(4), 0))?;
        let Verdict::Witnessed(run) = verdict else { panic!("{verdict:?}") };
        assert_eq!(run.registers[&RegId(4)].low_u64(), 13);
        assert!(run.memory.is_empty());
        assert!(trace.take().iter().any(|s| s.goal == check::GoalKind::Reach && s.tactic == check::TacticKind::EntryReplay && s.contributed));
        Ok(())
    })
}

#[test]
fn preheader_read_remains_an_entry_hint_after_a_write() -> Result<(), String> {
    let ir = "fn @setup() -> bv8 {
        entry: jump setup
        setup:
          %n: bv8 = read_reg[4, bv8]
          write_reg[4, bv8] 0:bv8
          jump header(0:bv8)
        header(%i: bv8):
          %more: bv1 = ult %i, %n
          br_if %more, body, done
        body:
          %j: bv8 = add %i, 1:bv8
          jump header(%j)
        done: ret %n
    }";
    subject(ir, |scope, _| {
        let n = Operand::Value(scope.function().blocks[1].insts[0].results[0].id);
        let verdict = check::assert(&scope, BlockId(4), &n, Cmp::Ne, Rhs::constant(13))?;
        let Verdict::Witnessed(run) = verdict else { panic!("{verdict:?}") };
        assert_eq!(run.registers[&ir_core::ast::RegId(4)].low_u64(), 13);
        assert_eq!(run.values[0].low_u64(), 13);
        Ok(())
    })
}

#[test]
fn instruction_replay_stops_before_a_later_havoc() -> Result<(), String> {
    use ir_core::provenance::Site;
    let ir = "fn @prefix(%n: bv8) -> bv8 {
        entry: jump header(0:bv8)
        header(%i: bv8):
          %more: bv1 = ult %i, %n
          br_if %more, body, done
        body:
          %j: bv8 = add %i, 1:bv8
          jump header(%j)
        done:
          %rare: bv1 = eq %n, 13:bv8
          br_if %rare, hit, other
        hit:
          %copy: bv8 = add %n, 1:bv8
          %abstract: bv8 = havoc[bv8]
          ret %abstract
        other: ret %n
    }";
    subject(ir, |scope, _| {
        let hit = BlockId(4);
        let report = check::reach_site_report(&scope, Site::Inst(hit, 0))?;
        let Verdict::Witnessed(run) = report.verdict else { panic!("{report:?}") };
        assert_eq!(run.params[0].low_u64(), 13);
        assert!(matches!(check::reach(&scope, hit)?, Verdict::Unknown(_)));
        Ok(())
    })
}

#[test]
fn tactic_budget_reports_the_start_even_if_the_backend_overruns() -> Result<(), String> {
    let ir = "fn @square(%x: bv32, %again: bv1) -> bv32 {
        entry: jump header
        header:
          %square: bv32 = mul %x, %x
          br_if %again, header, done
        done: ret %square
    }";
    subject(ir, |scope, trace| {
        // Allow linear preprocessing to decline the nonlinear square before bit blasting.
        let ticks = 8_192;
        let budget = SolverBudget::new(32, ticks);
        let square = Operand::Value(scope.function().blocks[1].insts[0].results[0].id);
        let verdict = check::assert(&scope.with_solver_budget(&budget), BlockId(1), &square, Cmp::Ne, Rhs::constant(169))?;
        assert!(matches!(verdict, Verdict::Unknown(_)));
        let steps = trace.take();
        assert_eq!(steps[0].budget, (32, ticks));
        assert_eq!(steps[0].cost, budget.work());
        assert!(steps[0].cost.1 > steps[0].budget.1, "expected term-boundary overrun: {steps:?}");
        assert!(!steps[0].contributed);
        Ok(())
    })
}

#[test]
fn trivial_queries_skip_search_and_exhaustion_cannot_admit_a_claim() -> Result<(), String> {
    subject(AFFINE, |scope, trace| {
        let base = Operand::Value(scope.function().params[0].id);
        assert_eq!(check::assert(&scope, BlockId(0), &base, Cmp::Eq, Rhs::Value(&base))?, Verdict::Proved);
        assert!(trace.take().is_empty());
        let budget = SolverBudget::new(1, 100000);
        let (verdict, facts) = result(scope.with_solver_budget(&budget), BlockId(3))?;
        assert!(matches!(verdict, Verdict::Unknown(_)) && facts.is_empty());
        assert_eq!(budget.work().0, 1);
        assert!(!trace.take().iter().any(|s| s.contributed));
        Ok(())
    })
}
