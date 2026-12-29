//! All transitions below come from the original verified bodies. Scripts
//! provide only domain terms, cuts, ghost assignments and postconditions.
use arch_common::MachineTarget;
use ir_core::{
    ast::{BlockId, ContextId, RegId, ValueId},
    provenance::Address,
};
use ir_sat::{
    proof::{
        AttemptBudget, CheckedSummary, Classification, Dependencies, Diagnostic, Error,
        EvidenceKind, Exhaustion, Goal, Origin, Procedure, QueryPurpose, Scope, Slice, Solver,
        TerminationStatus, Universal, Unsigned, WitnessKind, Work,
    },
    receipt::{MachineKind, Program},
};

fn program(pc: u64, ir: &str) -> Result<Program, Error> {
    program_on(MachineKind::X86SysVElf64, pc, ir)
}

fn program_on(kind: MachineKind, pc: u64, ir: &str) -> Result<Program, Error> {
    let body = ir_core::text::parse(ir).map_err(Error::Unsupported)?;
    Program::supplied(
        Address {
            context: ContextId(0),
            pc,
        },
        kind,
        kind.target().abi(),
        body,
    )
    .map_err(Error::Unsupported)
}

fn diagnostic(error: Error) -> Box<Diagnostic> {
    let Error::Diagnostic(d) = error else {
        panic!("expected a diagnostic: {error}")
    };
    d
}

fn range(s: &mut Solver, p: &Procedure<'_>, base: u64, len: u64) -> Result<Slice, Error> {
    let width = u32::from(p.target().profile().register_pointer_width().bits());
    let base = s.bv_u64(base, width);
    let len = s.bv_u64(len, width);
    Slice::new(s, p.target(), p.entry().ram(), base, len)
}

#[derive(Clone, Copy)]
enum Trigger {
    Read,
    Cursor,
    Explicit,
}

fn triggered(trigger: Trigger, offset: u64) -> Result<CheckedSummary, Error> {
    let (successor, end) = match trigger {
        Trigger::Read => (
            "jump cut",
            "cut:\n%1:bv64 = add %0, 4096:bv64\n%2:bv8 = read_mem[bv8, le, align=1] %1\nret %2",
        ),
        Trigger::Cursor => ("jump cut(%0)", "cut(%1:bv64): ret 23:bv8"),
        Trigger::Explicit => ("jump cut", "cut: ret 23:bv8"),
    };
    let code = format!(
        "fn @read(%0:bv64) -> bv8 {{ entry:\nwrite_mem[bv8, le, align=1] 4097:bv64, 23:bv8\n{successor}\n{end}\n}}"
    );
    let body = program(1, &code)?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let i = p.entry().value(ValueId(0))?;
    let selected = s.bv_u64(offset, 64);
    p.requested = s.eq(i, selected);
    let bytes = range(&mut s, &p, 4096, 3)?;
    p.layout.reads.push(bytes);
    p.layout.modifies.push(bytes);
    let lo = s.bv_u64(1, 64);
    let hi = s.bv_u64(2, 64);
    let value = s.bv_u64(23, 8);
    let cut = p.cut(&mut s, BlockId(1))?;
    let ram = cut.state().ram();
    let fact = Universal::new(&mut s, "initialized", lo, hi, |s, j| {
        let at = s.bvadd(bytes.base(), j);
        let b = s.select(ram, at);
        Ok(s.eq(b, value))
    })?
    .relative_to(&s, bytes.base())?;
    cut.clauses.for_all(fact);
    match trigger {
        Trigger::Read => p
            .ensures
            .assert("read result", s.eq(p.exit().returns()[0], value)),
        Trigger::Cursor | Trigger::Explicit => {
            if let Trigger::Cursor = trigger {
                let cursor = cut.state().value(ValueId(1))?;
                cut.clauses
                    .assert("cursor tracks argument", s.eq(cursor, i));
            } else {
                cut.instantiate("initialized", i);
            }
            let at = s.bvadd(bytes.base(), i);
            let b = s.select(p.exit().ram(), at);
            p.ensures.assert("selected byte", s.eq(b, value));
        }
    }
    p.check(&mut s, 2)
}

#[test]
fn actual_reads_cursors_and_explicit_instantiation_require_both_bounds() -> Result<(), Error> {
    for trigger in [Trigger::Read, Trigger::Cursor, Trigger::Explicit] {
        let checked = triggered(trigger, 1)?;
        let plan = checked.proof().plan();
        assert!(plan.queries().iter().any(|q| matches!(
            q.purpose(),
            QueryPurpose::Witness { kind: WitnessKind::SampledCut, obligation }
                if plan.get(*obligation).is_some_and(|o|
                    o.from == Origin::Cut(1) && o.evidence == EvidenceKind::SampledWitness)
        )));
        for offset in [0, 2] {
            let d = diagnostic(triggered(trigger, offset).expect_err("guard unavailable"));
            assert_eq!(d.from, Origin::Cut(1));
            assert_eq!(d.to, 2);
            assert!(d.universals.iter().any(|u| u == "initialized"));
            match trigger {
                Trigger::Read => assert!(d.to_string().contains("ReadMem")),
                Trigger::Cursor => assert!(d.to_string().contains("cursor")),
                Trigger::Explicit => assert!(d.clause.contains("lo <= index < hi")),
            }
        }
    }
    Ok(())
}

#[test]
fn prior_ghost_witness_and_enclosing_predicates_cannot_capture_j() -> Result<(), Error> {
    let body = program(11, "fn @f(%0:bv8) -> () { entry: ret }")?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let x = p.entry().value(ValueId(0))?;
    let one = s.bv_u64(1, 8);
    let prior = s.bvadd(x, one);
    p.ghost(&mut s, "prior", prior)?;
    let lo = s.bv_zero(8);
    let hi = s.bv_ones(8);
    assert!(matches!(
        Universal::with_index(
            &mut s,
            "capture prior",
            lo,
            hi,
            |_, _| x,
            |s, j| Ok(s.eq(j, x))
        ),
        Err(Error::IndexCapture)
    ));
    let u = Universal::new(&mut s, "fresh", lo, hi, |s, j| Ok(s.bvult(j, hi)))?;
    let captured = s.bvadd(u.binder(), one);
    assert!(matches!(
        p.ghost(&mut s, "escape", captured),
        Err(Error::UnboundVariable(_))
    ));
    p.ensures.assert("captured", s.eq(u.binder(), x));
    p.ensures.for_all(u);
    assert!(matches!(
        p.check(&mut s, 1),
        Err(Error::UnboundVariable(_) | Error::IndexCapture)
    ));
    Ok(())
}

const TWO_LOOPS: &str = "fn @two(%0:bv8) -> bv8 {
entry: jump first(0:bv8)
first(%1:bv8):
 %2:bv1 = ult %1, %0
 br_if %2, grow, second(0:bv8)
grow:
 %3:bv8 = add %1, 1:bv8
 jump first(%3)
second(%4:bv8):
 %5:bv1 = ult %4, %0
 br_if %5, use, end
use:
 %6:bv8 = add %4, 1:bv8
 jump second(%6)
end: ret %4
}";

#[derive(Clone, Copy)]
enum Mutation {
    None,
    WrongGhost,
    BadType,
    Stall,
    Underflow,
}

fn two_loops(mutation: Mutation) -> Result<CheckedSummary, Error> {
    let body = program(12, TWO_LOOPS)?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let n = p.entry().value(ValueId(0))?;
    let zero = s.bv_zero(8);
    let one = s.bv_u64(1, 8);
    let no = s.ff();
    let max = s.bv_ones(8);
    p.requested = s.bvult(n, max);
    let init = s.const_array(8, zero);
    p.ghost(&mut s, "P", init)?;
    p.ghost(&mut s, "k", zero)?;
    p.ghost(&mut s, "seen", no)?;
    let first = p.cut(&mut s, BlockId(1))?;
    let i = first.state().value(ValueId(1))?;
    let k = first.state().ghost("k")?;
    let map = first.state().ghosts().map(&s, "P")?;
    let seen = first.state().ghost("seen")?;
    let positive = s.bvugt(i, zero);
    first.clauses.assert("seen", s.eq(seen, positive));
    first.clauses.assert("progress", s.eq(i, k));
    first.clauses.assert("valid", s.bvule(i, n));
    let next = s.bvadd(k, one);
    let prefix = Universal::new(&mut s, "prefix", zero, next, |s, j| {
        let value = map.select(s, j)?;
        Ok(s.eq(value, j))
    })?;
    first.clauses.for_all(prefix);
    let length = Unsigned::word(&mut s, n)?;
    let done = Unsigned::word(&mut s, k)?;
    let remaining = match mutation {
        Mutation::Stall => length,
        Mutation::Underflow => done.minus(&mut s, length)?,
        Mutation::None | Mutation::WrongGhost | Mutation::BadType => length.minus(&mut s, done)?,
    };
    first.rank = vec![Unsigned::constant(&mut s, 1), remaining];
    let value = if matches!(mutation, Mutation::WrongGhost) {
        i
    } else {
        s.bvadd(i, one)
    };
    first.update(0, "P", map.store(&mut s, next, value)?.term())?;
    first.update(
        0,
        "k",
        if matches!(mutation, Mutation::BadType) {
            no
        } else {
            next
        },
    )?;
    first.update(0, "seen", s.tt())?;
    let second = p.cut(&mut s, BlockId(3))?;
    let i = second.state().value(ValueId(4))?;
    let k = second.state().ghost("k")?;
    let map = second.state().ghosts().map(&s, "P")?;
    let seen = second.state().ghost("seen")?;
    let positive = s.bvugt(n, zero);
    second.clauses.assert("seen", s.eq(seen, positive));
    second.clauses.assert("frozen k", s.eq(k, n));
    second.clauses.assert("valid", s.bvule(i, n));
    let end = s.bvadd(n, one);
    second
        .clauses
        .for_all(Universal::new(&mut s, "complete", zero, end, |s, j| {
            let value = map.select(s, j)?;
            Ok(s.eq(value, j))
        })?);
    let counter = Unsigned::word(&mut s, i)?;
    second.rank = vec![
        Unsigned::constant(&mut s, 0),
        length.minus(&mut s, counter)?,
    ];
    let unchanged = s.eq(p.exit().returns()[0], n);
    p.ensures
        .assert("machine result independent of ghosts", unchanged);
    p.ensures
        .assert("RAM unchanged", s.eq(p.entry().ram(), p.exit().ram()));
    let r = RegId(0);
    p.ensures
        .assert("bank unchanged", s.eq(p.entry().reg(r)?, p.exit().reg(r)?));
    p.ensures
        .assert("seen input", s.eq(p.exit().ghost("seen")?, positive));
    let map = p.exit().ghosts().map(&s, "P")?;
    p.ensures
        .for_all(Universal::new(&mut s, "P at exit", zero, end, |s, j| {
            let value = map.select(s, j)?;
            Ok(s.eq(value, j))
        })?);
    p.check(&mut s, 9)
}

#[test]
fn two_loop_lexicographic_progress_and_ghost_map_are_checked_on_all_edges() -> Result<(), Error> {
    let proof = two_loops(Mutation::None)?;
    assert_eq!(proof.termination(), TerminationStatus::Total);
    assert!(
        proof
            .proof()
            .obligations()
            .iter()
            .any(|o| o.label == "P at exit")
    );
    assert_eq!(
        two_loops(Mutation::BadType).expect_err("ill-typed assignment"),
        Error::InvalidGhost("k".into())
    );
    let bad = diagnostic(two_loops(Mutation::WrongGhost).expect_err("wrong prefix update"));
    assert_eq!(bad.clause, "prefix");
    assert!(bad.index.is_some());
    assert!(bad.values.iter().any(|(name, _)| name.contains("ghost.k")));
    for mode in [Mutation::Stall, Mutation::Underflow] {
        let fail = diagnostic(two_loops(mode).expect_err("rank"));
        assert!(matches!(fail.goal, Goal::Descent { .. }));
    }
    Ok(())
}

const COPY: &str = "fn @copy(%0:bv64) -> bv64 {
entry: jump head(0:bv64)
head(%1:bv64):
 %2:bv1 = ult %1, %0
 br_if %2, body, done
body:
 %3:bv64 = add %1, 4096:bv64
 %4:bv8 = read_mem[bv8, le, align=1] %3
 %5:bv64 = add %1, 8192:bv64
 %6:bv1 = eq %1, 0:bv64
 %7:bv8 = xor %4, 1:bv8
 %8:bv8 = select %6, %4, %4
 write_mem[bv8, le, align=1] %5, %8
 %9:bv64 = add %1, 1:bv64
 jump head(%9)
done: ret %1
}";

fn copy(mutant: bool, false_step: bool, replay: Option<usize>) -> Result<CheckedSummary, Error> {
    let code = if mutant {
        COPY.replace("select %6, %4", "select %6, %7")
    } else {
        COPY.to_owned()
    };
    let body = program(13, &code)?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let n = p.entry().value(ValueId(0))?;
    let zero = s.bv_zero(64);
    let full = s.bv_u64(4, 64);
    p.requested = s.bvule(n, full);
    let src = s.bv_u64(4096, 64);
    let dst = s.bv_u64(8192, 64);
    let input = Slice::new(&mut s, p.target(), p.entry().ram(), src, n)?;
    let output = Slice::new(&mut s, p.target(), p.entry().ram(), dst, n)?;
    p.layout.reads.push(input);
    p.layout.modifies.push(output);
    p.layout.disjoint.push((input, output));
    let snapshot = input.snapshot();
    let cut = p.cut(&mut s, BlockId(1))?;
    let i = cut.state().value(ValueId(1))?;
    let live = output.at(&s, cut.state().ram())?;
    cut.clauses.assert("i <= n", s.bvule(i, n));
    cut.clauses.for_all(
        Universal::new(&mut s, "copied prefix", zero, i, |s, j| {
            let a = snapshot.read_byte(s, j)?;
            let b = live.read_byte(s, j)?;
            Ok(a.equals(s, b))
        })?
        .relative_to(&s, dst)?,
    );
    let length = Unsigned::word(&mut s, n)?;
    let consumed = Unsigned::word(&mut s, i)?;
    cut.rank = vec![length.minus(&mut s, consumed)?];
    if false_step {
        p.point(&mut s, BlockId(2))?.clauses.for_all(Universal::new(
            &mut s,
            "bad step",
            zero,
            n,
            |s, _| Ok(s.ff()),
        )?);
    }
    let result = output.at(&s, p.exit().ram())?;
    p.ensures.assert("length", s.eq(p.exit().returns()[0], n));
    p.ensures
        .for_all(Universal::new(&mut s, "copy", zero, n, |s, j| {
            let a = snapshot.read_byte(s, j)?;
            let b = result.read_byte(s, j)?;
            Ok(a.equals(s, b))
        })?);
    match replay {
        None => p.check(&mut s, 5),
        Some(limit) => p.check_with_replay(&mut s, 5, limit),
    }
}

#[test]
fn original_copy_and_one_byte_mutant_distinguish_all_four_failure_classes() -> Result<(), Error> {
    let proof = copy(false, false, None)?;
    assert!(
        proof
            .proof()
            .obligations()
            .iter()
            .any(|o| o.label == Universal::FRAME_LABEL)
    );
    for (mutant, step, limit, class) in [
        (true, false, None, Classification::RefutedCutObligation),
        (false, true, None, Classification::OneStepCutWitness),
        (
            true,
            false,
            Some(100),
            Classification::EntryReplayedCounterexample,
        ),
        (true, false, Some(1), Classification::InconclusiveReplay),
    ] {
        let d = diagnostic(copy(mutant, step, limit).expect_err("failed proof"));
        assert_eq!(d.classification, class, "{d}");
        assert_eq!((d.from, d.to), (Origin::Cut(1), 1));
        assert_eq!(d.clause, if step { "bad step" } else { "copied prefix" });
        assert!(d.index.is_some(), "{d}");
        assert!(d.values.iter().any(|(name, _)| name == "entry.%0"), "{d}");
        assert!(d.universals.iter().any(|label| label == "copied prefix"));
        assert!(d.hints.iter().any(|h| h.contains("ReadMem")));
        assert!(d.to_string().contains("j="));
        if limit == Some(1) {
            assert!(
                d.reason
                    .as_deref()
                    .is_some_and(|r| r.contains("exhausted 1 steps"))
            );
        }
    }
    Ok(())
}

const INCREMENT: &str = "fn @increment() -> () { entry:
 %0:bv64 = read_reg[0, bv64]
 %1:bv64 = add %0, 1:bv64
 write_reg[0, bv64] %1
 ret
}";
const CALLER: &str = "fn @caller() -> bv64 { entry:
 call 0:bv32, 32:bv64, next
next: call 0:bv32, 32:bv64, exit
exit:
 %0:bv64 = read_reg[0, bv64]
 ret %0
}";

#[test]
fn implicit_register_preservation_depends_on_each_call_but_not_ordinary_edges() -> Result<(), Error>
{
    let body = program(
        32,
        "fn @leaf() -> () { entry: write_reg[1,bv64] 0:bv64\n ret }",
    )?;
    let caller = program(48, CALLER)?;
    let mut s = Solver::new();
    let mut child = Procedure::new(&mut s, &body)?;
    let r = RegId(0);
    let zero = s.bv_zero(64);
    child.requested = s.eq(child.entry().reg(r)?, zero);
    let leaf = child.check(&mut s, 1)?;
    let mut p = Procedure::new(&mut s, &caller)?;
    p.requested = s.eq(p.entry().reg(r)?, zero);
    p.call(BlockId(0), &leaf)?;
    p.call(BlockId(1), &leaf)?;
    let yes = s.tt();
    p.point(&mut s, BlockId(2))?.clauses.assert("ordinary", yes);
    p.ensures
        .assert("preserved", s.eq(p.exit().returns()[0], p.entry().reg(r)?));
    let checked = p.check(&mut s, 3)?;
    let goals = checked.proof().obligations();
    let prerequisites: Vec<_> = goals
        .iter()
        .filter(|o| {
            matches!(
                o.label.as_str(),
                "call target and context" | "callee requires"
            )
        })
        .map(|o| o.id)
        .collect();
    assert_eq!(prerequisites.len(), 4);
    let post = goals.iter().find(|o| o.label == "preserved").expect("post");
    assert_eq!(&*post.dependencies, prerequisites);
    Ok(())
}

#[test]
fn sequential_calls_preserve_scope_termination_target_and_preconditions() -> Result<(), Error> {
    let body = program(32, INCREMENT)?;
    let caller = program(48, CALLER)?;
    let mut s = Solver::new();
    let mut child = Procedure::new(&mut s, &body)?;
    let one = s.bv_u64(1, 64);
    let r = RegId(0);
    let next = s.bvadd(child.entry().reg(r)?, one);
    child
        .ensures
        .assert("one increment", s.eq(child.exit().reg(r)?, next));
    child.assume_environment("external synchronization");
    let compose = |s: &mut Solver, target: &Program, lemma: &CheckedSummary, status| {
        let mut p = Procedure::new(s, target)?;
        p.call(BlockId(0), lemma)?;
        p.call(BlockId(1), lemma)?;
        p.termination = status;
        let two = s.bv_u64(2, 64);
        let expected = s.bvadd(p.entry().reg(r)?, two);
        p.ensures
            .assert("two increments", s.eq(p.exit().returns()[0], expected));
        p.check(s, 3)
    };
    let verified = child.check(&mut s, 1)?;
    let result = compose(&mut s, &caller, &verified, TerminationStatus::Total)?;
    assert_eq!(result.scope(), Scope::Conditional);
    assert!(result.assumptions().contains("external synchronization"));
    assert_eq!(
        result.require(TerminationStatus::Total, Scope::Closed),
        Err(Error::ConditionalDependency)
    );
    assert!(result.dependencies().edges()[result.name()].contains(verified.name()));
    let plan = result.proof().plan();
    let pre: Vec<_> = plan
        .obligations()
        .iter()
        .filter(|o| o.label == "callee requires")
        .collect();
    let post = plan
        .obligations()
        .iter()
        .find(|o| o.label == "two increments")
        .expect("post");
    assert_eq!(pre.len(), 2);
    assert!(pre[0].dependencies.is_empty());
    assert!(pre[1].dependencies.contains(&pre[0].id));
    assert!(post.dependencies.contains(&pre[0].id));
    assert!(post.dependencies.contains(&pre[1].id));
    assert!(
        post.dependencies
            .windows(2)
            .all(|pair| pair[0].index() < pair[1].index())
    );
    for goal in plan.obligations() {
        for &id in goal.dependencies.iter() {
            assert!(id.index() < goal.id.index());
            assert!(
                plan.contexts()
                    .contains(plan.get(id).expect("earlier VC").context, goal.context)
            );
        }
    }
    let no_call = program(48, "fn @caller() -> bv64 { entry: ret 0:bv64 }")?;
    let mut proposal = ir_sat::proof::TransitionDescription::original(&caller);
    proposal.edges[0].block = &no_call.original().function().blocks[0];
    assert!(matches!(
        ir_sat::proof::TransitionEvidence::check(&result, &proposal),
        Err(Error::InvalidTransition)
    ));
    let wrong = program(49, &CALLER.replace("32:bv64", "33:bv64"))?;
    let d = diagnostic(
        compose(&mut s, &wrong, &verified, TerminationStatus::Total).expect_err("wrong target"),
    );
    assert_eq!(d.clause, "call target and context");
    let conflicting_root = program(32, CALLER)?;
    assert_eq!(
        compose(
            &mut s,
            &conflicting_root,
            &verified,
            TerminationStatus::Total
        )
        .expect_err("a different root occupies the dependency's name"),
        Error::DuplicateLabel(verified.name().into())
    );
    child.termination = TerminationStatus::Partial;
    let partial = child.check(&mut s, 1)?;
    assert_eq!(
        compose(&mut s, &caller, &partial, TerminationStatus::Total).expect_err("total"),
        Error::PartialDependency
    );
    let partial = compose(&mut s, &caller, &partial, TerminationStatus::Partial)?;
    assert_eq!(
        partial.require(TerminationStatus::Total, Scope::Conditional),
        Err(Error::PartialDependency)
    );
    child.requested = s.eq(child.entry().reg(r)?, one);
    let constrained = child.check(&mut s, 1)?;
    let d = diagnostic(
        compose(&mut s, &caller, &constrained, TerminationStatus::Partial)
            .expect_err("unproved precondition"),
    );
    assert_eq!(d.clause, "callee requires");
    // This postcondition repeats the prerequisite. Importing it before
    // proving the call admissible would make the first guard vacuous.
    child.ensures.assert("entry was one", child.requested);
    let circular = child.check(&mut s, 1)?;
    let d = diagnostic(
        compose(&mut s, &caller, &circular, TerminationStatus::Partial)
            .expect_err("postcondition cannot establish its own prerequisite"),
    );
    assert_eq!(d.clause, "callee requires");
    Ok(())
}

#[test]
fn repeated_calls_have_independently_addressable_universal_bounds() -> Result<(), Error> {
    let body = program(32, INCREMENT)?;
    let caller = program(48, CALLER)?;
    let mut s = Solver::new();
    let mut child = Procedure::new(&mut s, &body)?;
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    let two = s.bv_u64(2, 64);
    let r = RegId(0);
    let lo = child.entry().reg(r)?;
    let hi = s.bvadd(lo, one);
    let out = child.exit().reg(r)?;
    child
        .ensures
        .for_all(Universal::new(&mut s, "step", lo, hi, |s, j| {
            let next = s.bvadd(j, one);
            Ok(s.eq(out, next))
        })?);
    let lemma = child.check(&mut s, 1)?;
    let first = Universal::call_label(BlockId(0), "step");
    let second = Universal::call_label(BlockId(1), "step");
    let mut compose = |label: &str, index| {
        let mut p = Procedure::new(&mut s, &caller)?;
        p.requested = s.eq(p.entry().reg(r)?, zero);
        p.call(BlockId(0), &lemma)?;
        p.call(BlockId(1), &lemma)?;
        let exit = p.point(&mut s, BlockId(2))?;
        exit.instantiate(&first, zero);
        exit.instantiate(label, index);
        p.ensures.assert("result", s.eq(p.exit().returns()[0], two));
        p.check(&mut s, 3)
    };
    compose(&second, one)?;
    for (name, wrong) in [(&first, one), (&second, zero)] {
        let d = diagnostic(compose(name, wrong).expect_err("wrong call's bounds"));
        assert_eq!(d.clause, format!("{name}: lo <= index < hi"));
        assert!(d.universals.contains(&first) && d.universals.contains(&second));
    }
    assert_eq!(
        compose("step", one).expect_err("unqualified hint"),
        Error::UnknownUniversal("step".into())
    );
    Ok(())
}

#[test]
fn generated_frames_do_not_shadow_user_clauses() -> Result<(), Error> {
    let body = program(
        32,
        "fn @store() -> () { entry:
        write_mem[bv8, le, align=1] 128:bv64, 12:bv8
        ret
    }",
    )?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let span = range(&mut s, &p, 128, 1)?;
    p.layout.modifies.push(span);
    let byte = s.select(p.exit().ram(), span.base());
    let twelve = s.bv_u64(12, 8);
    p.ensures
        .assert("preserves outside modifies", s.eq(byte, twelve));
    p.check(&mut s, 1)?;
    let lo = s.bv_zero(8);
    p.ensures.for_all(Universal::new(
        &mut s,
        Universal::FRAME_LABEL,
        lo,
        twelve,
        |s, j| Ok(s.bvult(j, twelve)),
    )?);
    assert_eq!(
        p.check(&mut s, 1).expect_err("reserved frame namespace"),
        Error::DuplicateLabel(Universal::FRAME_LABEL.into())
    );
    Ok(())
}

#[test]
fn summaries_check_each_byte_read_and_modified_even_if_restored() -> Result<(), Error> {
    let code = "fn @store() -> () { entry:
 %0:bv16 = read_mem[bv16, le, align=1] 128:bv64
 write_mem[bv16, le, align=1] 128:bv64, 12:bv16
 write_mem[bv16, le, align=1] 128:bv64, %0
 ret
}";
    let body = program(32, code)?;
    let caller = program(
        48,
        "fn @caller() -> () { entry: call 0:bv32, 32:bv64, exit\nexit: ret }",
    )?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let lo = range(&mut s, &p, 128, 1)?;
    let both = range(&mut s, &p, 128, 2)?;
    p.layout.reads.push(lo);
    p.layout.modifies.push(both);
    assert_eq!(
        diagnostic(p.check(&mut s, 1).expect_err("second read lane")).clause,
        "reads byte +1"
    );
    p.layout.reads[0] = both;
    p.layout.modifies[0] = lo;
    assert_eq!(
        diagnostic(p.check(&mut s, 1).expect_err("restored store")).clause,
        "modifies byte +1"
    );
    p.layout.modifies[0] = both;
    let summary = p.check(&mut s, 1)?;
    let mut parent = Procedure::new(&mut s, &caller)?;
    parent.call(BlockId(0), &summary)?;
    let span = range(&mut s, &parent, 128, 2)?;
    parent.layout.reads.push(span);
    assert_eq!(
        diagnostic(
            parent
                .check(&mut s, 2)
                .expect_err("callee not allowed to write")
        )
        .clause,
        "callee modifies"
    );
    parent.layout.modifies.push(span);
    parent.check(&mut s, 2)?;
    Ok(())
}

#[test]
fn native_spans_preserve_byte_order_and_target_coordinates() -> Result<(), Error> {
    use MachineKind::{GbaAapcs, MipsO32N64, X86SysVElf64};
    for (kind, address, store, load) in [
        (X86SysVElf64, u64::MAX - 3, "le", "be"),
        (GbaAapcs, 0xffff_fffc, "le", "be"),
        (MipsO32N64, 0xffff_ffff_8000_0000, "be", "le"),
    ] {
        let bits = kind.target().profile().register_pointer_width().bits();
        let body = program_on(
            kind,
            32,
            &format!(
                "fn @swap() -> bv32 {{ entry:
                 write_mem[bv32, {store}, align=4] {address}:bv{bits}, 287454020:bv32
                 %0:bv32 = read_mem[bv32, {load}, align=4] {address}:bv{bits}
                 ret %0 }}"
            ),
        )?;
        let mut s = Solver::new();
        let mut p = Procedure::new(&mut s, &body)?;
        let span = range(&mut s, &p, address, 4)?;
        p.layout.modifies.push(span);
        p.layout.reads.push(span);
        let reversed = s.bv_u64(0x4433_2211, 32);
        p.ensures
            .assert("reversed", s.eq(p.exit().returns()[0], reversed));
        let mut budget = AttemptBudget::new(Work::UNLIMITED, u64::MAX);
        let checked = p.check_with_budget(&mut s, 1, &mut budget)?;
        let plan = checked.proof().plan();
        assert_eq!(budget.spent().checker_work, plan.queries().len() as u64);
        let checks = plan
            .obligations()
            .iter()
            .filter(|o| o.goal == Goal::Assertion)
            .map(|o| o.label.as_str());
        assert!(checks.eq([VALID_TRANSFER, "modifies 4 bytes", VALID_TRANSFER, "reads 4 bytes"]));
    }
    Ok(())
}

const VALID_TRANSFER: &str = "canonical, aligned, non-wrapping transfer";

#[test]
fn invalid_transfer_precedes_permissions_even_if_all_wrapped_lanes_are_allowed() -> Result<(), Error> {
    use MachineKind::{GbaAapcs, MipsO32N64, X86SysVElf64};
    for (kind, address, align, allowed) in [
        (GbaAapcs, 0xffff_fffe, 1, &[(0xffff_fffe, 2), (0, 2)][..]),
        (MipsO32N64, 0x8000_0000, 1, &[(0xffff_ffff_8000_0000, 4)]),
        (MipsO32N64, 0x7fff_fffe, 1, &[]),
        (X86SysVElf64, (1 << 47) - 2, 1, &[]),
        (X86SysVElf64, u64::MAX - 1, 1, &[(u64::MAX - 1, 2), (0, 2)]),
        (X86SysVElf64, 129, 4, &[(128, 8)]),
    ] {
        let bits = kind.target().profile().register_pointer_width().bits();
        let body = program_on(
            kind,
            32,
            &format!(
                "fn @load() -> bv32 {{ entry:
                 %0:bv32 = read_mem[bv32, le, align={align}] {address}:bv{bits}
                 ret %0 }}"
            ),
        )?;
        let mut s = Solver::new();
        let mut p = Procedure::new(&mut s, &body)?;
        for &(base, len) in allowed {
            p.layout.reads.push(range(&mut s, &p, base, len)?);
        }
        let d = diagnostic(p.check(&mut s, 1).expect_err("invalid transfer"));
        assert_eq!(d.clause, VALID_TRANSFER, "{kind:?} {address:#x}");
    }
    Ok(())
}

#[test]
fn mixed_miter_keeps_checked_slots_order_and_call_dependencies() -> Result<(), Error> {
    let leaf = program(32, "fn @leaf() -> () { entry: ret }")?;
    let caller = program(
        48,
        "fn @caller(%0:bv64) -> () { entry:
         %1:bv64 = add %0, 128:bv64
         %2:bv32 = read_mem[bv32, le, align=1] %1
         %3:bv32 = read_mem[bv32, be, align=1] %0
         %4:bv32 = read_mem[bv32, le, align=1] 129:bv64
         call 0:bv32, 32:bv64, done
         done: ret }",
    )?;
    let mut s = Solver::new();
    let child = Procedure::new(&mut s, &leaf)?.check(&mut s, 1)?;
    let mut p = Procedure::new(&mut s, &caller)?;
    p.call(BlockId(0), &child)?;
    let address = p.entry().value(ValueId(0))?;
    let base = s.bv_u64(128, 64);
    p.requested = s.eq(address, base);
    for (at, len) in [(128, 2), (130, 3), (256, 4)] {
        p.layout.reads.push(range(&mut s, &p, at, len)?);
    }
    p.ensures.assert("post", s.tt());
    let mut attempt = AttemptBudget::new(Work::UNLIMITED, u64::MAX);
    let summary = p.check_with_budget(&mut s, 2, &mut attempt)?;
    let plan = summary.proof().plan();
    let slots: Vec<_> = plan
        .obligations()
        .iter()
        .filter(|o| o.label == "reads 4 bytes")
        .collect();
    assert_eq!(slots.len(), 3);
    let post = plan.obligations().iter().find(|o| o.label == "post").expect("post");
    for slot in &slots {
        assert!(post.dependencies.contains(&slot.id));
        assert!(slot.id.index() < post.id.index());
    }
    // Only the second and third reads straddle. Check the actual retained
    // formulas, not just satisfiability under the restricted domain.
    let first = s.bvadd(address, base);
    let four = s.bv_u64(4, 64);
    let mut allowed = s.ff();
    for span in &p.layout.reads {
        let hit = span.contains_span(&mut s, first, four)?;
        allowed = s.or2(allowed, hit);
    }
    assert_eq!(slots[0].assertion.term(&s)?, s.not(allowed));
    let mut lanes = Vec::new();
    for i in 0..4 {
        let offset = s.bv_u64(i, 64);
        let at = s.bvadd(address, offset);
        let mut allowed = s.ff();
        for span in &p.layout.reads {
            let hit = span.contains(&mut s, at)?;
            allowed = s.or2(allowed, hit);
        }
        lanes.push(s.not(allowed));
    }
    assert_eq!(slots[1].assertion.term(&s)?, s.or(&lanes));
    assert_eq!(slots[2].assertion.term(&s)?, s.ff());
    assert_eq!(slots[2].evidence, EvidenceKind::Direct);
    let mut rejects = plan
        .queries()
        .iter()
        .filter(|q| matches!(q.purpose(), QueryPurpose::RejectAny(_)));
    let query = rejects.next().expect("checked mixed segment");
    assert!(rejects.next().is_none(), "speculative query retained");
    let segment = plan.obligations().iter().skip_while(|o| o.goal != Goal::Assertion);
    assert!(query.obligations().iter().copied().eq(segment.map(|o| o.id)));
    let assertions = query
        .obligations()
        .iter()
        .map(|&id| plan.get(id).expect("slot").assertion.term(&s))
        .collect::<Result<Vec<_>, _>>()?;
    assert_eq!(query.roots()[2].term(&s)?, s.or(&assertions));
    assert_eq!(summary.proof().evidence().len(), 1);
    let checks = attempt.spent().checker_work;
    assert!(checks > plan.queries().len() as u64);
    // Neither the SAT fast query alone nor all the prefix/lane checks
    // without the final mixed refutation can issue a proof.
    for checker_work in [2, checks - 1] {
        let mut tight = AttemptBudget::new(Work { checker_work, ..Work::UNLIMITED }, u64::MAX);
        assert!(matches!(
            p.check_with_budget(&mut s, 2, &mut tight),
            Err(Error::Resource(Exhaustion::BudgetExceeded("checker_work")))
        ));
        assert_eq!(tight.spent().checker_work, checker_work);
    }
    Ok(())
}

#[test]
fn exact_fallback_reports_holes_and_the_first_reachable_lane_model() -> Result<(), Error> {
    let body = program(
        32,
        "fn @copy(%0:bv64) -> () { entry:
         %1:bv128 = read_mem[bv128, be, align=1] %0
         write_mem[bv64, le, align=1] 120:bv64, 0:bv64
         ret }",
    )?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let addr = p.entry().value(ValueId(0))?;
    let base = s.bv_u64(128, 64);
    p.requested = s.eq(addr, base);
    let lo = range(&mut s, &p, 128, 7)?;
    let hi = range(&mut s, &p, 136, 8)?;
    p.layout.reads.extend([lo, hi]);
    let hole = diagnostic(p.check(&mut s, 1).expect_err("one-byte hole"));
    assert_eq!(hole.clause, "reads byte +7");
    // Overlapping reads now cover all bytes, but neither slice covers the
    // whole transfer. Continue past that spurious failure to ShortFrame.
    p.layout.reads[0] = range(&mut s, &p, 128, 9)?;
    p.layout.modifies.push(range(&mut s, &p, 121, 7)?);
    let short = diagnostic(p.check(&mut s, 1).expect_err("ShortFrame"));
    assert_eq!(short.clause, "modifies byte +0");

    for guarded in [true, false] {
        let branch = if guarded {
            "%1:bv1 = eq %0, 129:bv64\nbr_if %1, read, done\nread:"
        } else {
            ""
        };
        let body = program(
            48,
            &format!(
                "fn @wrong_lane(%0:bv64) -> () {{ entry: {branch}
                 %2:bv128 = read_mem[bv128, le, align=1] %0
                 jump done
                 done: ret }}"
            ),
        )?;
        let mut p = Procedure::new(&mut s, &body)?;
        let addr = p.entry().value(ValueId(0))?;
        let low = s.bv_u64(127, 64);
        let high = s.bv_u64(129, 64);
        let before = s.eq(addr, low);
        let after = s.eq(addr, high);
        p.requested = s.or2(before, after);
        p.layout.reads.push(range(&mut s, &p, 128, 16)?);
        let d = diagnostic(p.check(&mut s, 5).expect_err("wrong_lane"));
        let (lane, model) = if guarded { (15, "0x81") } else { (0, "0x7f") };
        assert_eq!(d.clause, format!("reads byte +{lane}"));
        assert!(d.values.iter().any(|(name, v)| name == "%0" && v == model));
    }
    Ok(())
}

#[test]
fn mismatched_abi_and_mutual_lemma_cycles_are_rejected() -> Result<(), Error> {
    let ir = ir_core::text::parse(INCREMENT).map_err(Error::Unsupported)?;
    let bad = Program::supplied(
        Address {
            context: ContextId(0),
            pc: 64,
        },
        MachineKind::X86SysVElf64,
        MachineTarget::X86_WIN64.abi(),
        ir,
    )
    .map_err(Error::Unsupported)?;
    let mut s = Solver::new();
    assert!(matches!(
        Procedure::new(&mut s, &bad),
        Err(Error::AbiMismatch)
    ));
    let dag = [
        ("a".into(), ["b".into()].into()),
        ("b".into(), ["a".into()].into()),
    ]
    .into();
    assert_eq!(
        Dependencies::check(dag),
        Err(Error::DependencyCycle(vec![
            "a".into(),
            "b".into(),
            "a".into()
        ]))
    );
    assert_eq!(
        Dependencies::check([("a".into(), ["b".into()].into())].into()),
        Err(Error::MissingDependency("b".into()))
    );
    Ok(())
}
