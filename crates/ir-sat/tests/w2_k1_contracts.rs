//! Small original-IR call chain. The only route from the producer's logical
//! map to the consumer's quantified premise is the checked call binding.
use arch_common::MachineTarget;
use ir_core::{
    ast::{BlockId, ContextId, RegId},
    provenance::Address,
};
use ir_sat::proof::Procedure;
use ir_sat::{
    proof::{
        AttemptBudget, BvVal, CallBinding, CheckedSummary, Classification, ContractPlan,
        EntryContract, Error, Exhaustion, GhostRole, InhabitationSeed, LiveExpr, Origin, Peaks,
        QueryPurpose, RawExprArena, RawOp, RawSort, Slice, Solver, State, Term, TerminationStatus,
        Terms, Universal, WitnessKind, Work,
    },
    receipt::{MachineKind, Program},
};
use std::num::NonZeroU16;

fn program(pc: u64, ir: &str) -> Result<Program, Error> {
    Program::supplied(
        Address {
            context: ContextId(0),
            pc,
        },
        MachineKind::X86SysVElf64,
        MachineTarget::X86_SYSV.abi(),
        ir_core::text::parse(ir).map_err(Error::Unsupported)?,
    )
    .map_err(Error::Unsupported)
}

const PRODUCER: &str = "fn @producer() -> () { entry:
    write_mem[bv8, le, align=1] 4096:bv64, 65:bv8
    ret }";
const CONSUMER: &str = "fn @consumer() -> () { entry:
    %b:bv8 = read_mem[bv8, le, align=1] 4096:bv64
    %w:bv64 = zext[bv64] %b
    write_reg[0, bv64] %w
    ret }";
const WRAPPER: &str = "fn @wrapper() -> bv64 { entry:
    call 0:bv32, 32:bv64, between
between:
    %sp:bv64 = read_reg[4, bv64]
    write_mem[bv8, le, align=1] %sp, 0:bv8
    call 0:bv32, 48:bv64, done
done:
    %r:bv64 = read_reg[0, bv64]
    ret %r }";

fn map_sort() -> RawSort {
    RawSort::Array {
        index: NonZeroU16::new(64)
            .expect("index")
            .try_into()
            .expect("bv64"),
        value: NonZeroU16::new(8).expect("byte"),
    }
}

fn equals_literal(
    s: &mut Terms,
    value: LiveExpr,
    width: u16,
    expected: u128,
) -> Result<LiveExpr, Error> {
    let mut raw = RawExprArena::new();
    let x = raw.declare("x", RawSort::bv(width)?);
    let literal = raw.bv(BvVal::from_u128(expected, width.into()));
    let equal = raw.apply(RawOp::Eq, &[x.expr(), literal])?;
    LiveExpr::from_raw(s, &raw, equal, &[(x, value)])
}

fn byte(s: &mut Terms, p: &Procedure<'_>, at: u64) -> Result<Slice, Error> {
    let base = s.bv_u64(at, 64);
    let len = s.bv_u64(1, 64);
    Slice::new(s, p.target(), p.entry().ram(), base, len)
}

fn relation(s: &mut Terms, ram: Term, map: Term, name: &str) -> Result<Universal, Error> {
    let base = s.bv_u64(4096, 64);
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    Universal::new(s, name, zero, one, |s, j| {
        let at = s.bvadd(base, j);
        let a = s.select(ram, at);
        let b = s.select(map, j);
        Ok(s.eq(a, b))
    })?
    .relative_to(s, base)
}

fn producer(s: &mut Solver, partial: bool, pre: bool) -> Result<CheckedSummary, Error> {
    let body = program(32, PRODUCER)?;
    let mut p = Procedure::new(s, &body)?;
    p.assume_environment("producer owns scratch");
    if partial {
        p.termination = TerminationStatus::Partial;
    }
    let zero = s.bv_zero(64);
    if pre {
        p.requested = s.eq(p.entry().reg(RegId(2))?, zero);
    }
    let tmp = byte(s, &p, 4096)?;
    p.layout.modifies.push(tmp);
    let default = s.bv_zero(8);
    let init = s.const_array(64, default);
    p.ghost(s, "built", init)?;
    let value = s.bv_u64(65, 8);
    let pt = p.point(s, BlockId(0))?;
    let next = s.store(pt.state().ghost("built")?, zero, value);
    pt.update(0, "built", next)?;
    p.export(s, "built", "map")?;
    let out = p.exit().ghost("built")?;
    let first = s.select(out, zero);
    p.ensures.assert("constructed", s.eq(first, value));
    p.ensures
        .for_all(relation(s, p.exit().ram(), out, "produced")?);
    p.check(s, 1)
}

fn consumer(s: &mut Solver) -> Result<CheckedSummary, Error> {
    let body = program(48, CONSUMER)?;
    let mut p = Procedure::new(s, &body)?;
    p.assume_environment("consumer reads scratch");
    p.import(s, "P", map_sort())?;
    let map = p.entry().ghost("P")?;
    let tmp = byte(s, &p, 4096)?;
    p.layout.reads.push(tmp);
    let mut raw = RawExprArena::new();
    let ram = raw.declare("ram", map_sort());
    let param = raw.declare("P", map_sort());
    let zero = raw.bv(BvVal::from_u128(0, 64));
    let base = raw.bv(BvVal::from_u128(4096, 64));
    let memory = raw.apply(RawOp::Select, &[ram.expr(), base])?;
    let first = raw.apply(RawOp::Select, &[param.expr(), zero])?;
    let equal = raw.apply(RawOp::Eq, &[memory, first])?;
    let inputs = [
        (ram, p.entry().live_ram(s)?),
        (param, p.entry().live_ghost(s, "P")?),
    ];
    let seed = LiveExpr::from_raw(s, &raw, equal, &inputs)?;
    let yes = LiveExpr::boolean(s, true);
    let requested =
        EntryContract::new(s, yes)?.for_all(relation(s, p.entry().ram(), map, "encoding")?);
    let required =
        EntryContract::new(s, seed)?.for_all(relation(s, p.entry().ram(), map, "needed")?);
    let contract = ContractPlan::new(requested, required, InhabitationSeed::new(s, seed)?);
    let zero = s.bv_zero(64);
    let first = s.select(map, zero);
    let expected = s.zext(first, 56);
    p.ensures
        .assert("observed", s.eq(p.exit().reg(RegId(0))?, expected));
    // Leaking this postcondition before discharging the call would hide
    // a corrupting store in the wrapper.
    p.ensures
        .for_all(relation(s, p.exit().ram(), map, "still encoded")?);
    p.check_contract(s, &contract, 1)
}

fn wrapper<'a>(s: &mut Solver, body: &'a Program, sp: u64) -> Result<Procedure<'a>, Error> {
    let mut p = Procedure::new(s, body)?;
    let tmp = byte(s, &p, 4096)?;
    let slot = byte(s, &p, sp)?;
    p.requested = s.eq(p.entry().reg(RegId(4))?, slot.base());
    p.layout.modifies.extend([tmp, slot]);
    p.layout.reads.push(tmp);
    Ok(p)
}

fn chain(sp: u64, pre: bool, partial: bool, expected: u64) -> Result<CheckedSummary, Error> {
    let mut s = Solver::new();
    let a = producer(&mut s, partial, pre)?;
    let b = consumer(&mut s)?;
    let body = program(64, WRAPPER)?;
    let mut p = wrapper(&mut s, &body, sp)?;
    p.call_with(
        &mut s,
        BlockId(0),
        &a,
        CallBinding::new().export("map", "result", map_sort()),
    )?;
    p.call_with(
        &mut s,
        BlockId(1),
        &b,
        CallBinding::new().import("P", "result"),
    )?;
    let result = s.bv_u64(expected, 64);
    p.ensures
        .assert("wrapper result", s.eq(p.exit().returns()[0], result));
    p.check_with_replay(&mut s, 3, 32)
}

#[test]
fn exported_map_crosses_a_disjoint_stack_store() -> Result<(), Error> {
    let checked = chain(8192, false, false, 65)?;
    assert!(checked.assumptions().contains("producer owns scratch"));
    assert!(checked.assumptions().contains("consumer reads scratch"));
    let obligations = checked.proof().obligations();
    let encoding = obligations
        .iter()
        .find(|o| o.label == "encoding")
        .expect("bounded prerequisite");
    let end = obligations
        .iter()
        .find(|o| o.label == "wrapper result")
        .expect("exit");
    assert!(end.dependencies.contains(&encoding.id));
    assert!(!encoding.dependencies.is_empty());
    assert_eq!(checked.exit().ghosts().role("result")?, GhostRole::Exported);
    Ok(())
}

#[test]
fn corrupting_store_cannot_transport_the_quantified_precondition() {
    assert!(
        matches!(chain(4096, false, false, 65), Err(Error::Diagnostic(d))
        if d.clause == "encoding" && d.index.is_some())
    );
}

#[test]
fn producer_precondition_and_totality_are_not_optional() {
    assert!(
        matches!(chain(8192, true, false, 65), Err(Error::Diagnostic(d))
        if d.clause == "callee requires" && d.classification == Classification::InconclusiveReplay)
    );
    assert_eq!(
        chain(8192, false, true, 65).expect_err("partial"),
        Error::PartialDependency
    );
}

#[test]
fn replay_follows_both_original_callees_and_the_continuation() {
    let Err(Error::Diagnostic(d)) = chain(8192, false, false, 64) else {
        panic!("wrong return")
    };
    assert_eq!(
        d.classification,
        Classification::EntryReplayedCounterexample,
        "{d}"
    );
    let replay = d.replay.expect("actual return");
    assert_eq!(replay.block, BlockId(2));
    assert!(replay.values.contains(&("return.0".into(), "0x41".into())));
}

#[test]
fn bindings_reject_missing_duplicate_foreign_and_mistyped_entries_atomically() -> Result<(), Error>
{
    let mut s = Solver::new();
    let a = producer(&mut s, false, false)?;
    let b = consumer(&mut s)?;
    let body = program(64, WRAPPER)?;
    let mut p = wrapper(&mut s, &body, 8192)?;
    let map = map_sort();
    let mut foreign = Solver::new();
    let other = Procedure::new(&mut foreign, &body)?
        .entry()
        .live_ram(&foreign)?;
    let invalid = CallBinding::new().import_expr(&foreign, "P", other)?;
    assert_eq!(
        p.call_with(&mut s, BlockId(1), &b, invalid),
        Err(Error::InvalidTerm)
    );
    let zero = s.bv_zero(64);
    p.ghost(&mut s, "ordinary", zero)?;
    p.point(&mut s, BlockId(0))?.update(0, "ordinary", zero)?;
    assert!(matches!(
        p.call(BlockId(0), &a),
        Err(Error::InvalidGhost(_))
    ));
    assert!(matches!(
        p.call(BlockId(1), &b),
        Err(Error::InvalidGhost(_))
    ));
    for invalid in [
        CallBinding::new(),
        CallBinding::new().export("map", "result", RawSort::bv(64)?),
        CallBinding::new().export("built", "result", map),
        CallBinding::new().export("map", "ordinary", map),
        CallBinding::new()
            .export("map", "result", map)
            .export("map", "extra", map),
    ] {
        assert!(matches!(
            p.call_with(&mut s, BlockId(0), &a, invalid),
            Err(Error::InvalidGhost(_))
        ));
        assert!(p.exit().ghost("result").is_err());
    }
    p.call_with(
        &mut s,
        BlockId(0),
        &a,
        CallBinding::new().export("map", "result", map),
    )?;
    assert!(
        p.point(&mut s, BlockId(0))?
            .state()
            .ghost("result")
            .is_err()
    );
    let after = p.point(&mut s, BlockId(1))?;
    let actual = after.state().live_ghost(&s, "result")?;
    assert!(matches!(
        after.update(0, "result", actual.term(&s)?),
        Err(Error::InvalidGhost(_))
    ));
    for invalid in [
        CallBinding::new(),
        CallBinding::new().import("P", "ordinary"),
        CallBinding::new()
            .import("P", "result")
            .import("P", "result"),
        CallBinding::new()
            .import("P", "result")
            .import("extra", "result"),
    ] {
        assert!(matches!(
            p.call_with(&mut s, BlockId(1), &b, invalid),
            Err(Error::InvalidGhost(_))
        ));
    }
    let valid = CallBinding::new().import_expr(&s, "P", actual)?;
    p.call_with(&mut s, BlockId(1), &b, valid)?;
    p.check(&mut s, 3)?;
    Ok(())
}

#[test]
fn swapped_points_cannot_seed_a_local_over_an_import() -> Result<(), Error> {
    let mut s = Solver::new();
    let body = program(16, "fn @idle() -> () { entry: ret }")?;
    let mut a = Procedure::new(&mut s, &body)?;
    let mut b = Procedure::new(&mut s, &body)?;
    let block = BlockId(0);
    let one = s.bv_u64(1, 64);
    std::mem::swap(a.point(&mut s, block)?, b.point(&mut s, block)?);
    let before = s.len();
    assert_eq!(b.ghost(&mut s, "I", one), Err(Error::InvalidCut(0)));
    assert_eq!(
        a.import(&mut s, "I", RawSort::bv(64)?),
        Err(Error::InvalidCut(0))
    );
    assert_eq!(s.len(), before);
    for proc in [&mut a, &mut b] {
        assert!(proc.entry().ghost("I").is_err());
        assert!(proc.exit().ghost("I").is_err());
        // Reacquiring a foreign point to swap back or update it is itself
        // rejected; the owner's entry and exit were never modified.
        assert!(matches!(
            proc.point(&mut s, block),
            Err(Error::InvalidCut(0))
        ));
        assert!(matches!(proc.cut(&mut s, block), Err(Error::InvalidCut(0))));
        assert!(matches!(proc.check(&mut s, 1), Err(Error::InvalidCut(0))));
    }
    Ok(())
}

#[test]
fn a_foreign_continuation_cannot_partially_install_call_outputs() -> Result<(), Error> {
    let mut s = Solver::new();
    let child = producer(&mut s, false, false)?;
    let body = program(64, WRAPPER)?;
    let mut a = wrapper(&mut s, &body, 8192)?;
    let mut b = wrapper(&mut s, &body, 8192)?;
    let continuation = BlockId(1);
    let zero = s.bv_zero(8);
    let initial = s.const_array(64, zero);
    a.point(&mut s, BlockId(2))?;
    std::mem::swap(
        a.point(&mut s, continuation)?,
        b.point(&mut s, continuation)?,
    );
    let before = s.len();
    assert_eq!(b.ghost(&mut s, "x", initial), Err(Error::InvalidCut(1)));
    let binding = CallBinding::new().export("map", "x", map_sort());
    assert_eq!(
        a.call_with(&mut s, BlockId(0), &child, binding),
        Err(Error::InvalidCut(1))
    );
    assert_eq!(s.len(), before);
    assert!(a.exit().ghost("x").is_err());
    assert!(a.point(&mut s, BlockId(2))?.state().ghost("x").is_err());
    Ok(())
}

#[test]
fn equal_indices_from_distinct_arenas_cannot_be_rebranded_as_call_inputs() -> Result<(), Error> {
    let mut s = Solver::new();
    let mut foreign = Solver::new();
    let body = program(
        64,
        "fn @invoke() -> () { entry: call 0:bv32, 32:bv64, done\ndone: ret }",
    )?;
    let mut caller = Procedure::new(&mut s, &body)?;
    let other = Procedure::new(&mut foreign, &body)?;
    let reg = RegId(0);
    let local = caller.entry().live_reg(&s, reg)?;
    let alien = other.entry().live_reg(&foreign, reg)?;
    assert_eq!(local.term(&s)?, alien.term(&foreign)?);
    assert_eq!(other.entry().live_reg(&s, reg), Err(Error::InvalidTerm));
    assert!(matches!(
        CallBinding::new().import_expr(&s, "x", alien),
        Err(Error::InvalidTerm)
    ));

    let leaf = program(32, "fn @take() -> () { entry: ret }")?;
    let mut child = Procedure::new(&mut s, &leaf)?;
    let word = RawSort::bv(64)?;
    child.import(&mut s, "x", word)?;
    let inverted = s.bvnot(child.entry().reg(reg)?);
    child.requested = s.eq(child.entry().ghost("x")?, inverted);
    let summary = child.check(&mut s, 1)?;
    let wrong = CallBinding::new().import_expr(&foreign, "x", alien)?;
    assert_eq!(
        caller.call_with(&mut s, BlockId(0), &summary, wrong),
        Err(Error::InvalidTerm)
    );

    let mut raw = RawExprArena::new();
    let input = raw.declare("input", word);
    let root = raw.apply(RawOp::BvNot, &[input.expr()])?;
    assert_eq!(
        LiveExpr::from_raw(&mut s, &raw, root, &[(input, alien)]),
        Err(Error::InvalidTerm)
    );
    let actual = LiveExpr::from_raw(&mut s, &raw, root, &[(input, local)])?;
    let valid = CallBinding::new().import_expr(&s, "x", actual)?;
    caller.call_with(&mut s, BlockId(0), &summary, valid)?;
    caller.check(&mut s, 2)?;
    Ok(())
}

#[test]
fn imported_parameters_are_immutable_at_points_and_cuts() -> Result<(), Error> {
    let mut s = Solver::new();
    let body = program(48, CONSUMER)?;
    let mut p = Procedure::new(&mut s, &body)?;
    p.point(&mut s, BlockId(0))?;
    p.import(&mut s, "P", map_sort())?;
    let input = p.entry().ghost("P")?;
    assert_eq!(p.exit().ghost("P")?, input);
    let cut = p.cut(&mut s, BlockId(0))?;
    assert_eq!(cut.state().ghost("P")?, input);
    assert_eq!(cut.state().ghosts().role("P")?, GhostRole::Imported);
    assert_eq!(
        cut.update(0, "P", input),
        Err(Error::InvalidGhost("P".into()))
    );
    assert!(matches!(
        p.export(&s, "P", "leak"),
        Err(Error::InvalidGhost(_))
    ));
    Ok(())
}

#[test]
fn witnesses_require_strict_dominance_not_registration_order() -> Result<(), Error> {
    let mut s = Solver::new();
    let a = producer(&mut s, false, false)?;
    let b = consumer(&mut s)?;
    for (source, producer_site, consumer_site) in [
        (
            "fn @early() -> () { entry: call 0:bv32, 48:bv64, next
            next: call 0:bv32, 32:bv64, end
            end: ret }",
            1,
            0,
        ),
        (
            "fn @branch(%x:bv1) -> () { entry: br_if %x, make, use
            make: call 0:bv32, 32:bv64, use
            use: call 0:bv32, 48:bv64, end
            end: ret }",
            1,
            2,
        ),
    ] {
        let body = program(64, source)?;
        let mut p = Procedure::new(&mut s, &body)?;
        p.call_with(
            &mut s,
            BlockId(producer_site),
            &a,
            CallBinding::new().export("map", "later", map_sort()),
        )?;
        assert_eq!(
            p.call_with(
                &mut s,
                BlockId(consumer_site),
                &b,
                CallBinding::new().import("P", "later")
            ),
            Err(Error::InvalidGhost("later".into()))
        );
    }
    Ok(())
}

#[test]
fn duplicate_targets_and_reliance_on_own_output_are_rejected() -> Result<(), Error> {
    let mut s = Solver::new();
    let leaf = program(32, "fn @relay() -> () { entry: ret }")?;
    let body = program(
        64,
        "fn @caller() -> () { entry: call 0:bv32, 32:bv64, next\nnext: ret }",
    )?;
    let mut child = Procedure::new(&mut s, &leaf)?;
    let word = RawSort::bv(64)?;
    child.import(&mut s, "in", word)?;
    let input = child.entry().ghost("in")?;
    for name in ["a", "b"] {
        child.ghost(&mut s, name, input)?;
        child.export(&s, name, name)?;
    }
    let summary = child.check(&mut s, 1)?;
    let mut caller = Procedure::new(&mut s, &body)?;
    let zero = s.bv_zero(64);
    caller.ghost(&mut s, "old", zero)?;
    for binding in [
        CallBinding::new()
            .import("in", "old")
            .export("a", "x", word)
            .export("b", "x", word),
        CallBinding::new()
            .import("in", "x")
            .export("a", "x", word)
            .export("b", "y", word),
    ] {
        assert!(matches!(
            caller.call_with(&mut s, BlockId(0), &summary, binding),
            Err(Error::InvalidGhost(_))
        ));
        assert!(caller.exit().ghost("x").is_err());
    }
    Ok(())
}

#[test]
fn same_producer_twice_opens_independent_existentials() -> Result<(), Error> {
    let mut s = Solver::new();
    let leaf = program(32, "fn @make() -> () { entry: ret }")?;
    let mut child = Procedure::new(&mut s, &leaf)?;
    let low = s.extract(child.entry().reg(RegId(0))?, 7, 0);
    let map = s.const_array(64, low);
    child.ghost(&mut s, "built", map)?;
    child.export(&s, "built", "map")?;
    let zero = s.bv_zero(64);
    let cell = s.select(child.exit().ghost("built")?, zero);
    child.ensures.assert("first cell", s.eq(cell, low));
    let summary = child.check(&mut s, 1)?;
    let body = program(
        64,
        "fn @twice() -> () { entry:
        write_reg[0,bv64] 1:bv64
        call 0:bv32, 32:bv64, again
        again: write_reg[0,bv64] 2:bv64
        call 0:bv32, 32:bv64, done
        done: ret }",
    )?;
    let mut p = Procedure::new(&mut s, &body)?;
    for (i, dst) in [(0, "left"), (1, "right")] {
        p.call_with(
            &mut s,
            BlockId(i),
            &summary,
            CallBinding::new().export("map", dst, map_sort()),
        )?;
    }
    let a = s.select(p.exit().ghost("left")?, zero);
    let b = s.select(p.exit().ghost("right")?, zero);
    let one = s.bv_u64(1, 8);
    let two = s.bv_u64(2, 8);
    p.ensures.assert("first", s.eq(a, one));
    p.ensures.assert("second", s.eq(b, two));
    let checked = p.check(&mut s, 3)?;
    assert_eq!(checked.children().len(), 1);
    assert_eq!(checked.invocations().len(), 2);
    // Reusing a binder would make the two actual postconditions contradictory
    // and prove even this false equality by vacuity.
    p.ensures.assert("alias", s.eq(a, b));
    assert!(matches!(p.check(&mut s, 3), Err(Error::Diagnostic(d)) if d.clause == "alias"));
    Ok(())
}

#[test]
fn cut_must_explicitly_transport_the_opened_witness() -> Result<(), Error> {
    let mut s = Solver::new();
    let producer = producer(&mut s, false, false)?;
    let consumer = consumer(&mut s)?;
    let body = program(64, WRAPPER)?;
    let mut p = wrapper(&mut s, &body, 8192)?;
    p.cut(&mut s, BlockId(1))?;
    p.call_with(
        &mut s,
        BlockId(0),
        &producer,
        CallBinding::new().export("map", "w", map_sort()),
    )?;
    p.call_with(
        &mut s,
        BlockId(1),
        &consumer,
        CallBinding::new().import("P", "w"),
    )?;
    let cut = p.cut(&mut s, BlockId(1))?;
    let sp = s.bv_u64(8192, 64);
    cut.clauses
        .assert("stack", s.eq(cut.state().reg(RegId(4))?, sp));
    assert!(
        matches!(p.check(&mut s, 3), Err(Error::Diagnostic(d)) if d.from == Origin::Cut(1) && d.clause == "encoding")
    );
    let cut = p.cut(&mut s, BlockId(1))?;
    let invariant = relation(
        &mut s,
        cut.state().ram(),
        cut.state().ghost("w")?,
        "live map",
    )?;
    cut.clauses.for_all(invariant);
    p.check(&mut s, 3)?;
    Ok(())
}

#[test]
fn expression_imports_freeze_the_post_instruction_machine_and_pre_update_ghost() -> Result<(), Error>
{
    let mut s = Solver::new();
    let leaf = program(32, "fn @take() -> () { entry: ret }")?;
    let mut child = Procedure::new(&mut s, &leaf)?;
    let word = RawSort::bv(64)?;
    child.import(&mut s, "x", word)?;
    child.import(&mut s, "prior", word)?;
    let seven = s.bv_u64(7, 64);
    let nine = s.bv_u64(9, 64);
    let current = s.eq(child.entry().ghost("x")?, child.entry().reg(RegId(0))?);
    let old = s.eq(child.entry().ghost("prior")?, seven);
    child.requested = s.and2(current, old);
    let summary = child.check(&mut s, 1)?;
    let body = program(
        64,
        "fn @caller() -> () { entry: write_reg[0,bv64] 9:bv64
        call 0:bv32, 32:bv64, next
        next: ret }",
    )?;
    let mut p = Procedure::new(&mut s, &body)?;
    p.ghost(&mut s, "local", seven)?;
    let pt = p.point(&mut s, BlockId(0))?;
    let current = pt.state().live_reg(&s, RegId(0))?;
    pt.update(0, "local", nine)?;
    let bindings = CallBinding::new()
        .import_expr(&s, "x", current)?
        .import("prior", "local");
    p.call_with(&mut s, BlockId(0), &summary, bindings)?;
    p.ensures
        .assert("parallel update", s.eq(p.exit().ghost("local")?, nine));
    p.check(&mut s, 2)?;
    Ok(())
}

#[test]
fn an_unpublished_local_is_not_a_free_postcondition_variable() -> Result<(), Error> {
    let mut s = Solver::new();
    let body = program(32, "fn @leaf() -> () { entry: ret }")?;
    let mut p = Procedure::new(&mut s, &body)?;
    let zero = s.bv_zero(8);
    p.ghost(&mut s, "private", zero)?;
    p.ghost(&mut s, "public", zero)?;
    p.export(&s, "public", "out")?;
    p.ensures
        .assert("leaked", s.eq(p.exit().ghost("private")?, zero));
    assert!(matches!(p.check(&mut s, 1), Err(Error::UnboundVariable(_))));
    Ok(())
}

#[test]
fn equal_index_foreign_predicates_cannot_define_contracts_or_seeds() -> Result<(), Error> {
    let body = program(16, "fn @idle() -> () { entry: ret }")?;
    let mut s = Solver::new();
    let mut foreign = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let other = Procedure::new(&mut foreign, &body)?;
    let local_input = p.entry().live_reg(&s, RegId(0))?;
    let foreign_input = other.entry().live_reg(&foreign, RegId(0))?;
    let local = equals_literal(&mut s, local_input, 64, 7)?;
    let alien = equals_literal(&mut foreign, foreign_input, 64, 9)?;
    assert_eq!(local.term(&s)?, alien.term(&foreign)?);
    assert!(matches!(
        EntryContract::new(&s, alien),
        Err(Error::InvalidTerm)
    ));
    assert!(matches!(
        InhabitationSeed::new(&s, alien),
        Err(Error::InvalidTerm)
    ));
    assert!(matches!(
        EntryContract::new(&s, local_input),
        Err(Error::InvalidTerm)
    ));
    assert!(matches!(
        InhabitationSeed::new(&s, local_input),
        Err(Error::InvalidTerm)
    ));

    let requested = EntryContract::new(&s, local)?;
    let seed = InhabitationSeed::new(&s, local)?;
    let mut plan = ContractPlan::new(requested.clone(), requested, seed);
    assert_eq!(plan.trigger(&s, foreign_input), Err(Error::InvalidTerm));
    plan.trigger(&s, local_input)?;
    let seven = s.bv_u64(7, 64);
    p.ensures
        .assert("local predicate", s.eq(p.exit().reg(RegId(0))?, seven));
    let checked = p.check_contract(&mut s, &plan, 1)?;
    assert_eq!(
        checked
            .inhabitation()
            .expect("checked seed")
            .seed()
            .predicate(&s)?,
        local.term(&s)?
    );
    Ok(())
}

#[test]
fn scalars_and_lower_bound_samples_do_not_inhabit_a_universal() -> Result<(), Error> {
    let mut s = Solver::new();
    let body = program(16, "fn @idle() -> () { entry: ret }")?;
    let p = Procedure::new(&mut s, &body)?;
    let yes = LiveExpr::boolean(&mut s, true);
    let zero = s.bv_zero(8);
    let two = s.bv_u64(2, 8);
    let empty = Universal::new(&mut s, "impossible", zero, two, |s, j| Ok(s.eq(j, zero)))?;
    let all = EntryContract::new(&s, yes)?;
    let domain = all.clone().for_all(empty);
    let contract = ContractPlan::new(domain, all.clone(), InhabitationSeed::new(&s, yes)?);
    let e = p
        .check_contract(&mut s, &contract, 1)
        .expect_err("at j = 1");
    assert!(matches!(e, Error::Unsupported(reason) if reason.contains("impossible")));
    let no = LiveExpr::boolean(&mut s, false);
    let contract = ContractPlan::new(all.clone(), all.clone(), InhabitationSeed::new(&s, no)?);
    assert_eq!(
        p.check_contract(&mut s, &contract, 1)
            .expect_err("unsat seed"),
        Error::EmptyDomain(Origin::Entry)
    );
    let contract = ContractPlan::new(
        EntryContract::new(&s, no)?,
        all,
        InhabitationSeed::new(&s, yes)?,
    );
    assert!(
        matches!(p.check_contract(&mut s, &contract, 1), Err(Error::Unsupported(reason)) if reason.contains("requested scalar"))
    );
    Ok(())
}

fn encoding_predicates(
    s: &mut Terms,
    entry: &State,
    prefix_sort: RawSort,
    nonempty: bool,
) -> Result<(LiveExpr, LiveExpr), Error> {
    use RawOp::{Add, And, Eq, Select, Ule};
    let mut raw = RawExprArena::new();
    let word = RawSort::bv(64)?;
    let inputs = [
        (
            raw.declare("prefix", prefix_sort),
            entry.live_ghost(s, "prefix")?,
        ),
        (raw.declare("n", word), entry.live_reg(s, RegId(0))?),
        (raw.declare("k", word), entry.live_reg(s, RegId(1))?),
        (raw.declare("m", word), entry.live_reg(s, RegId(2))?),
        (raw.declare("sp", word), entry.live_reg(s, RegId(4))?),
        (raw.declare("ram", map_sort()), entry.live_ram(s)?),
    ];
    let [prefix, n, k, m, sp, ram] = inputs.map(|(id, _)| id.expr());
    let zero = raw.bv(BvVal::from_u128(0, 64));
    let one = raw.bv(BvVal::from_u128(1, 64));
    let stack = raw.bv(BvVal::from_u128(12296, 64));
    let twice = raw.apply(Add, &[k, k])?;
    let p0 = raw.apply(Select, &[prefix, zero])?;
    let mut scalar = raw.apply(Ule, &[n, one])?;
    for pair in [[k, n], [m, twice], [p0, zero], [sp, stack]] {
        let equal = raw.apply(Eq, &pair)?;
        scalar = raw.apply(And, &[scalar, equal])?;
    }
    for offset in 0..8 {
        let at = raw.bv(BvVal::from_u128(12296 + offset, 64));
        let token = raw.apply(Select, &[ram, at])?;
        let expected = raw.bv(BvVal::from_u128(if offset == 0 { 0x40 } else { 0 }, 8));
        let equal = raw.apply(Eq, &[token, expected])?;
        scalar = raw.apply(And, &[scalar, equal])?;
    }
    let size = raw.apply(Eq, &[n, if nonempty { one } else { zero }])?;
    let mut seed = raw.apply(And, &[scalar, size])?;
    if nonempty {
        let after = raw.apply(Select, &[prefix, one])?;
        let grows = raw.apply(Eq, &[after, one])?;
        seed = raw.apply(And, &[seed, grows])?;
        for (addr, byte) in [(4096, 0x41), (8192, 1), (8193, 0x41)] {
            let index = raw.bv(BvVal::from_u128(addr, 64));
            let actual = raw.apply(Select, &[ram, index])?;
            let expected = raw.bv(BvVal::from_u128(byte, 8));
            let equal = raw.apply(Eq, &[actual, expected])?;
            seed = raw.apply(And, &[seed, equal])?;
        }
    }
    Ok((
        LiveExpr::from_raw(s, &raw, scalar, &inputs)?,
        LiveExpr::from_raw(s, &raw, seed, &inputs)?,
    ))
}

fn encoding(nonempty: bool) -> Result<(), Error> {
    let mut s = Solver::new();
    let body = program(16, "fn @valid() -> () { entry: ret }")?;
    let mut p = Procedure::new(&mut s, &body)?;
    let size = NonZeroU16::new(64).expect("word");
    let prefix_sort = RawSort::Array {
        index: size.try_into()?,
        value: size,
    };
    p.import(&mut s, "prefix", prefix_sort)?;
    let (scalar, seed) = encoding_predicates(&mut s, p.entry(), prefix_sort, nonempty)?;
    let prefix = p.entry().ghost("prefix")?;
    let n = p.entry().reg(RegId(0))?;
    let k = p.entry().reg(RegId(1))?;
    let m = p.entry().reg(RegId(2))?;
    let ram = p.entry().ram();
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    let src = s.bv_u64(4096, 64);
    let tmp = s.bv_u64(8192, 64);
    let source = Slice::new(&mut s, p.target(), ram, src, n)?;
    let scratch = Slice::new(&mut s, p.target(), ram, tmp, m)?;
    p.layout.reads.extend([source, scratch]);
    p.layout.disjoint.push((source, scratch));
    let count = s.bv_u64(1, 8);
    let encoding = Universal::new(&mut s, "encoded run", zero, k, |s, j| {
        let next = s.bvadd(j, one);
        let before = s.select(prefix, j);
        let after = s.select(prefix, next);
        let expected = s.bvadd(before, one);
        let grows = s.eq(after, expected);
        let from = s.bvadd(src, before);
        let input = s.select(ram, from);
        let off = s.bvadd(j, j);
        let at = s.bvadd(tmp, off);
        let len = s.select(ram, at);
        let unit = s.eq(len, count);
        let data = s.bvadd(at, one);
        let encoded = s.select(ram, data);
        let same = s.eq(input, encoded);
        Ok(s.and(&[grows, unit, same]))
    })?;
    let required = Universal::new(&mut s, "strict prefix", zero, k, |s, j| {
        let next = s.bvadd(j, one);
        let at = s.select(prefix, next);
        Ok(s.eq(at, one))
    })?;
    let yes = LiveExpr::boolean(&mut s, true);
    let plan = ContractPlan::new(
        EntryContract::new(&s, scalar)?.for_all(encoding),
        EntryContract::new(&s, yes)?.for_all(required),
        InhabitationSeed::new(&s, seed)?,
    );
    let checked = p.check_contract(&mut s, &plan, 1)?;
    let evidence = checked.inhabitation().expect("checked seed");
    let queries = evidence.plan().queries();
    assert!(matches!(
        queries[0].purpose(),
        QueryPurpose::Witness {
            kind: WitnessKind::Entry,
            ..
        }
    ));
    assert_eq!(queries[0].roots()[0], seed);
    assert_eq!(checked.requested_contract().scalar(&s)?, scalar.term(&s)?);
    let proof = queries
        .iter()
        .find(|q| {
            q.obligations().iter().any(|id| {
                evidence
                    .plan()
                    .get(*id)
                    .is_some_and(|o| o.label == "seed implies encoded run")
            })
        })
        .expect("seed proof");
    assert_eq!(proof.roots().len(), 2);
    assert_eq!(proof.roots()[0], seed);
    assert!(s.assertions().is_empty());
    Ok(())
}

#[test]
fn empty_valid_encoding_seed() -> Result<(), Error> {
    encoding(false)
}

#[test]
fn nonempty_valid_encoding_seed() -> Result<(), Error> {
    encoding(true)
}

#[test]
fn coverage_and_induction_are_not_restricted_to_the_seed() -> Result<(), Error> {
    let mut s = Solver::new();
    let body = program(16, "fn @idle() -> () { entry: ret }")?;
    let mut p = Procedure::new(&mut s, &body)?;
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    let input = p.entry().live_reg(&s, RegId(0))?;
    let x = input.term(&s)?;
    let seed = equals_literal(&mut s, input, 64, 0)?;
    let yes = LiveExpr::boolean(&mut s, true);
    let requested = EntryContract::new(&s, yes)?;
    let required = Universal::new(&mut s, "only seed", zero, one, |s, j| Ok(s.eq(x, j)))?;
    let mut plan = ContractPlan::new(
        requested.clone(),
        requested.clone().for_all(required),
        InhabitationSeed::new(&s, seed)?,
    );
    assert_eq!(
        p.check_contract(&mut s, &plan, 1).expect_err("narrowed"),
        Error::NarrowedDomain
    );
    plan.required = requested;
    p.ensures.assert("narrowed exit", seed.term(&s)?);
    assert!(
        matches!(p.check_contract(&mut s, &plan, 1), Err(Error::Diagnostic(d)) if d.clause == "narrowed exit")
    );
    let mut budget = AttemptBudget::new(
        Work {
            checker_work: 1,
            ..Work::UNLIMITED
        },
        u64::MAX,
    );
    assert!(matches!(
        p.check_contract_with_budget(&mut s, &plan, 1, None, &mut budget),
        Err(Error::Resource(Exhaustion::BudgetExceeded("checker_work")))
    ));
    assert_eq!(budget.spent().checker_work, 1);
    assert!(s.assertions().is_empty());
    let mut other = Solver::new();
    let foreign = Procedure::new(&mut other, &body)?;
    assert!(matches!(
        foreign.check_contract(&mut other, &plan, 1),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn replay_observes_immutable_imports_in_machine_postconditions() -> Result<(), Error> {
    let mut s = Solver::new();
    let body = program(16, "fn @one() -> bv8 { entry: ret 1:bv8 }")?;
    let mut p = Procedure::new(&mut s, &body)?;
    p.import(&mut s, "expected", RawSort::bv(8)?)?;
    let two = s.bv_u64(2, 8);
    p.requested = s.eq(p.entry().ghost("expected")?, two);
    p.ensures.assert(
        "return equals input",
        s.eq(p.exit().returns()[0], p.exit().ghost("expected")?),
    );
    let Error::Diagnostic(d) = p.check_with_replay(&mut s, 1, 1).expect_err("1 != 2") else {
        panic!("missing diagnostic");
    };
    assert_eq!(
        d.classification,
        Classification::EntryReplayedCounterexample,
        "{d}"
    );
    let replay = d.replay.expect("independent return discrepancy");
    assert!(replay.values.contains(&("return.0".into(), "0x1".into())));
    Ok(())
}

#[test]
fn attempt_fuel_caps_validation_and_steps_before_replay() -> Result<(), Error> {
    let body = program(16, "fn @one() -> bv8 { entry: ret 1:bv8 }")?;
    for (cap, prior, expected, score) in [
        (0, 0, 0, u64::MAX),
        (3, 1, 2, u64::MAX),
        (3, 0, 3, u64::MAX),
        (3, 0, 3, 100_000),
    ] {
        let mut s = Solver::new();
        let mut p = Procedure::new(&mut s, &body)?;
        let lo = s.bv_zero(8);
        let hi = s.bv_u64(2, 8);
        let yes = LiveExpr::boolean(&mut s, true);
        let valid = Universal::new(&mut s, "two indices", lo, hi, |s, j| Ok(s.bvult(j, hi)))?;
        let plan = ContractPlan::new(
            EntryContract::new(&s, yes)?.for_all(valid),
            EntryContract::new(&s, yes)?,
            InhabitationSeed::new(&s, yes)?,
        );
        p.ensures
            .assert("wrong return", s.eq(p.exit().returns()[0], hi));
        let mut budget = AttemptBudget::new(
            Work {
                replay_steps: cap,
                ..Work::UNLIMITED
            },
            score,
        );
        budget.reserve(
            Work {
                replay_steps: prior,
                ..Work::default()
            },
            Peaks::default(),
        )?;
        let error = p
            .check_contract_with_budget(&mut s, &plan, 1, Some(10_000), &mut budget)
            .expect_err("wrong return");
        assert_eq!(budget.spent().replay_steps, prior + expected);
        let Error::Diagnostic(d) = error else {
            panic!("{error}");
        };
        if expected == 3 {
            assert_eq!(
                d.classification,
                Classification::EntryReplayedCounterexample,
                "{d}"
            );
        } else {
            assert_eq!(d.classification, Classification::InconclusiveReplay, "{d}");
            assert!(d.replay.is_none());
            let stopped = if expected == 0 {
                "before validation"
            } else {
                "at bb0"
            };
            assert!(
                d.reason.as_deref().is_some_and(|r| r.contains(stopped)),
                "{d}"
            );
        }
    }
    Ok(())
}

#[test]
fn replay_uses_only_score_left_after_induction_and_diagnostic_queries() -> Result<(), Error> {
    let body = program(
        16,
        "fn @sum() -> bv8 { entry:
        %a:bv8 = add 3:bv8, 4:bv8
        %b:bv8 = add %a, 2:bv8
        %c:bv8 = add %b, 1:bv8
        ret %c }",
    )?;
    let run = |score_limit, steps| -> Result<_, Error> {
        let mut s = Solver::new();
        let mut p = Procedure::new(&mut s, &body)?;
        p.ensures.assert("never", s.ff());
        let mut budget = AttemptBudget::new(Work::UNLIMITED, score_limit);
        let failure = p
            .check_requested_with_replay_and_budget(&mut s, p.requested, 1, steps, &mut budget)
            .expect_err("false postcondition");
        let Error::Diagnostic(d) = failure else {
            return Err(failure);
        };
        Ok((d, budget.spent()))
    };
    // Same induction, no replay. Include its still-unbilled expression nodes
    // when deciding whether there is enough score to execute the RET.
    let (_, induction) = run(u64::MAX, 0)?;
    let score = induction.score();
    for remaining in [0, 3, 4] {
        let (d, spent) = run(score + remaining, 10_000)?;
        assert_eq!(spent.replay_steps, remaining);
        assert_eq!(spent.score(), score + remaining);
        if remaining < 4 {
            assert_eq!(d.classification, Classification::InconclusiveReplay);
            assert!(d.replay.is_none());
        } else {
            assert_eq!(
                d.classification,
                Classification::EntryReplayedCounterexample
            );
            assert!(d.replay.is_some());
        }
    }
    Ok(())
}

#[test]
fn replay_score_includes_the_new_concrete_return_before_ret() -> Result<(), Error> {
    let body = program(
        16,
        "fn @toggle(%x:bv8) -> bv8 { entry: %y:bv8 = xor %x, 85:bv8\n ret %y }",
    )?;
    let run = |score_limit, steps| -> Result<_, Error> {
        let mut s = Solver::new();
        let mut p = Procedure::new(&mut s, &body)?;
        let input = s.bv_u64(0xb1, 8);
        p.requested = s.eq(p.entry().value(ir_core::ast::ValueId(0))?, input);
        p.ensures.assert("never", s.ff());
        let mut budget = AttemptBudget::new(Work::UNLIMITED, score_limit);
        let failure = p
            .check_requested_with_replay_and_budget(&mut s, p.requested, 1, steps, &mut budget)
            .expect_err("false postcondition");
        let Error::Diagnostic(d) = failure else {
            return Err(failure);
        };
        Ok((d, budget.spent(), s.len()))
    };
    let (_, induction, initial) = run(u64::MAX, 0)?;
    let score = induction.score();
    let (short, spent, nodes) = run(score + 2, 2)?;
    assert_eq!(short.classification, Classification::InconclusiveReplay);
    assert!(short.replay.is_none());
    assert_eq!(spent.replay_steps, 1);
    assert_eq!(spent.score(), score + 1);
    assert_eq!(nodes, initial);

    let (full, spent, nodes) = run(score + 3, 2)?;
    assert_eq!(
        full.classification,
        Classification::EntryReplayedCounterexample
    );
    assert_eq!(spent.replay_steps, 2);
    assert_eq!(spent.score(), score + 3);
    assert_eq!(nodes, initial + 1);
    assert!(
        full.replay
            .expect("concrete replay")
            .values
            .contains(&("return.0".into(), "0xe4".into()))
    );
    Ok(())
}

#[test]
fn retained_seed_plan_must_fit_before_its_first_query() -> Result<(), Error> {
    let body = program(16, "fn @noop() -> () { entry: ret }")?;
    let mut s = Solver::new();
    let mut p = Procedure::new(&mut s, &body)?;
    let lo = s.bv_zero(8);
    let hi = s.bv_u64(2, 8);
    let yes = LiveExpr::boolean(&mut s, true);
    let valid = Universal::new(&mut s, "entry bound", lo, hi, |s, j| Ok(s.bvult(j, hi)))?;
    let plan = ContractPlan::new(
        EntryContract::new(&s, yes)?.for_all(valid.clone()),
        EntryContract::new(&s, yes)?.for_all(valid),
        InhabitationSeed::new(&s, yes)?,
    );
    // A failing induction retains no phase proof: its peak is precisely the
    // summary plus the checked domain, not the larger successful proof.
    p.ensures.assert("impossible", s.ff());
    let mut ample = AttemptBudget::new(Work::UNLIMITED, u64::MAX);
    assert!(
        matches!(p.check_contract_with_budget(&mut s, &plan, 1, None, &mut ample),
        Err(Error::Diagnostic(d)) if d.clause == "impossible")
    );
    let mut tight = AttemptBudget::new(Work::UNLIMITED, u64::MAX).with_peaks(Peaks {
        live_nodes: u64::MAX,
        retained_bytes: ample.peaks().retained_bytes - 1,
    });
    let before = s.len();
    assert!(matches!(
        p.check_contract_with_budget(&mut s, &plan, 1, None, &mut tight),
        Err(Error::Resource(Exhaustion::BudgetExceeded(
            "retained_bytes"
        )))
    ));
    assert_eq!(tight.spent(), Work::default());
    assert_eq!(s.len(), before);
    assert!(s.assertions().is_empty());
    Ok(())
}

#[test]
fn replay_enumerates_beyond_the_sample_or_remains_inconclusive() -> Result<(), Error> {
    for (concrete, fuel, class) in [
        (false, 3, Classification::InconclusiveReplay),
        (true, 1, Classification::InconclusiveReplay),
        (true, 3, Classification::EntryReplayedCounterexample),
    ] {
        let mut s = Solver::new();
        let body = program(16, "fn @id(%x:bv8) -> bv8 { entry: ret %x }")?;
        let mut p = Procedure::new(&mut s, &body)?;
        let x = p.entry().live_value(&s, ir_core::ast::ValueId(0))?;
        let zero = s.bv_zero(8);
        let one = s.bv_u64(1, 8);
        let two = s.bv_u64(2, 8);
        let yes = LiveExpr::boolean(&mut s, true);
        let seed = equals_literal(&mut s, x, 8, 1)?;
        let valid = Universal::new(&mut s, "entry encoding", zero, two, |s, j| {
            let sample = s.eq(j, zero);
            Ok(s.or2(sample, seed.term(s)?))
        })?;
        let requested = EntryContract::new(&s, if concrete { seed } else { yes })?.for_all(valid);
        let plan = ContractPlan::new(
            requested,
            EntryContract::new(&s, yes)?,
            InhabitationSeed::new(&s, seed)?,
        );
        p.ensures.assert(
            "return",
            s.eq(p.exit().returns()[0], if concrete { two } else { one }),
        );
        let error = p
            .check_contract_with_replay(&mut s, &plan, 1, fuel)
            .expect_err("failed ground VC");
        let Error::Diagnostic(d) = error else {
            panic!("{error}")
        };
        assert_eq!(d.classification, class, "{d}");
        if !concrete {
            assert!(
                d.reason
                    .as_deref()
                    .is_some_and(|r| r.contains("entry encoding at 1")),
                "{d}"
            );
        }
    }
    Ok(())
}

#[test]
fn an_incorrect_return_continuation_is_not_rewritten() -> Result<(), Error> {
    let mut s = Solver::new();
    let leaf = program(32, "fn @leaf() -> () { entry: ret }")?;
    let child = Procedure::new(&mut s, &leaf)?.check(&mut s, 1)?;
    let body = program(
        64,
        "fn @caller(%x:bv1) -> bv8 { entry: br_if %x, invoke, good
        invoke: call 0:bv32, 32:bv64, bad
        good: ret 1:bv8
        bad: ret 0:bv8 }",
    )?;
    let mut p = Procedure::new(&mut s, &body)?;
    p.call(BlockId(1), &child)?;
    let one = s.bv_u64(1, 8);
    p.ensures
        .assert("right continuation", s.eq(p.exit().returns()[0], one));
    let error = p
        .check_with_replay(&mut s, 5, 8)
        .expect_err("bad continuation");
    assert!(
        matches!(error, Error::Diagnostic(d) if d.classification == Classification::EntryReplayedCounterexample
        && d.replay.as_ref().is_some_and(|r| r.block == BlockId(3)))
    );
    Ok(())
}

#[test]
fn machine_call_must_push_the_linked_return_token() -> Result<(), Box<dyn std::error::Error>> {
    use arch_common::{
        DirectCall, Exits, Lifted, Lifter, RegDesc, Transfer, Window,
        registers::x86::{LONG, RSP},
    };
    use ir_core::{
        ast::Width,
        provenance::{Bundle, Site, SourceInst},
    };

    // The test crate has no x86 decoder dependency. Decode the two instructions
    // here, injecting a one-bit fault only in the CALL's stored token, never
    // in the linker's resume address or the callee's return relation.
    struct NearCall {
        corrupt: bool,
    }
    impl Lifter for NearCall {
        fn register(&self, id: RegId) -> Option<RegDesc> {
            (id == RSP).then_some(RegDesc {
                id,
                width: Width::B64,
                name: "rsp",
            })
        }

        fn is_ordinary_near_return(&self, bytes: &[u8]) -> bool {
            bytes == [0xc3]
        }

        fn lift(&self, w: Window<'_>) -> Result<Lifted, String> {
            let at = |pc| Address { context: LONG, pc };
            let (len, transfer, ir) = match w.bytes {
                [0xe8, a, b, c, d, ..] => {
                    let resume = at(w.address.pc + 5);
                    let offset = i32::from_le_bytes([*a, *b, *c, *d]);
                    let target = at(resume.pc.wrapping_add_signed(i64::from(offset)));
                    let token = resume.pc ^ u64::from(self.corrupt);
                    let call = DirectCall {
                        block: BlockId(0),
                        target,
                        original_target: None,
                        resume,
                    };
                    (
                        5,
                        Transfer::DirectCall(call),
                        format!(
                            "fn @near_call() -> () {{ entry:
                        %sp:bv64 = read_reg[4,bv64]
                        %slot:bv64 = sub %sp, 8:bv64
                        write_reg[4,bv64] %slot
                        write_mem[bv64, le, align=1] %slot, {token}:bv64
                        indirect_jump {}:bv32, {}:bv64 }}",
                            LONG.0, target.pc
                        ),
                    )
                }
                [0xc3, ..] => (
                    1,
                    Transfer::Other,
                    format!(
                        "fn @near_return() -> () {{ entry:
                    %sp:bv64 = read_reg[4,bv64]
                    %token:bv64 = read_mem[bv64, le, align=1] %sp
                    %next:bv64 = add %sp, 8:bv64
                    write_reg[4,bv64] %next
                    indirect_jump {}:bv32, %token }}",
                        LONG.0
                    ),
                ),
                _ => return Err("expected CALL rel32 or near RET".into()),
            };
            let function = ir_core::text::parse(&ir)?;
            let source: Bundle = [SourceInst {
                address: w.address,
                bytes: w.bytes[..len].into(),
            }]
            .into();
            let provenance = (0..function.blocks[0].insts.len())
                .map(|i| Site::Inst(BlockId(0), i))
                .chain([Site::Term(BlockId(0))])
                .map(|site| (site, source.clone()))
                .collect();
            Ok(Lifted::new(function, provenance, len).with_exits(Exits::new(transfer, [None; 2])))
        }
    }

    let image = [0xe8, 1, 0, 0, 0, 0xc3, 0xc3];
    let machine = MachineKind::X86SysVElf64;
    let at = |pc| Address { context: LONG, pc };
    for corrupt in [false, true] {
        let lifter = NearCall { corrupt };
        let lift = |windows: &[Address]| {
            Program::linked(
                machine,
                machine.target().abi(),
                &lifter,
                0x1000,
                &image,
                windows[0],
                windows,
            )
        };
        let caller = lift(&[at(0x1000), at(0x1005)])?;
        let callee = lift(&[at(0x1006)])?;
        let site = *caller
            .machine_body()
            .ok_or("not machine code")?
            .calls
            .keys()
            .next()
            .ok_or("missing call")?;
        let mut s = Solver::new();
        let top = s.bv_u64(0x2010, 64);
        let slot = s.bv_u64(0x2008, 64);
        let eight = s.bv_u64(8, 64);
        let mut child = Procedure::new(&mut s, &callee)?;
        child.requested = s.eq(child.entry().reg(RSP)?, slot);
        child.layout.reads.push(Slice::new(
            &mut s,
            child.target(),
            child.entry().ram(),
            slot,
            eight,
        )?);
        child.ensure_stack_return(&mut s)?;
        let summary = child.check(&mut s, 16)?;
        let mut p = Procedure::new(&mut s, &caller)?;
        p.requested = s.eq(p.entry().reg(RSP)?, top);
        let pushed = Slice::new(&mut s, p.target(), p.entry().ram(), slot, eight)?;
        let popped = Slice::new(&mut s, p.target(), p.entry().ram(), top, eight)?;
        p.layout.reads.extend([pushed, popped]);
        p.layout.modifies.push(pushed);
        p.call(site, &summary)?;
        p.ensure_stack_return(&mut s)?;
        let result = p.check(&mut s, 16);
        if corrupt {
            assert!(matches!(result, Err(Error::Diagnostic(d))
                if d.clause == "ABI stack and linked continuation token"));
        } else {
            result?;
        }
    }
    Ok(())
}

#[test]
fn missing_callee_during_original_replay_is_inconclusive() -> Result<(), Error> {
    let mut s = Solver::new();
    let wrong = program(32, "fn @other() -> () { entry: ret }")?;
    let other = Procedure::new(&mut s, &wrong)?.check(&mut s, 1)?;
    let body = program(
        64,
        "fn @caller() -> () { entry: call 0:bv32, 48:bv64, done\ndone: ret }",
    )?;
    let mut p = Procedure::new(&mut s, &body)?;
    for bound in [false, true] {
        if bound {
            p.call(BlockId(0), &other)?;
        }
        let error = p.check_with_replay(&mut s, 2, 8).expect_err("missing body");
        assert!(
            matches!(error, Error::Diagnostic(d) if d.classification == Classification::InconclusiveReplay
            && d.reason.as_deref().is_some_and(|r| r.contains("callee")) && d.replay.is_none())
        );
    }
    Ok(())
}

#[test]
fn failed_witness_construction_alone_is_not_a_machine_discrepancy() -> Result<(), Error> {
    let mut s = Solver::new();
    let body = program(32, "fn @one() -> bv8 { entry: ret 1:bv8 }")?;
    let mut p = Procedure::new(&mut s, &body)?;
    let zero = s.bv_zero(8);
    let one = s.bv_u64(1, 8);
    p.ghost(&mut s, "guess", zero)?;
    p.export(&s, "guess", "result")?;
    p.ensures
        .assert("construction", s.eq(p.exit().ghost("guess")?, one));
    p.ensures.assert("actual", s.eq(p.exit().returns()[0], one));
    let error = p
        .check_with_replay(&mut s, 1, 4)
        .expect_err("wrong witness");
    assert!(
        matches!(error, Error::Diagnostic(d) if d.classification == Classification::InconclusiveReplay
        && d.reason.as_deref().is_some_and(|r| r.contains("witness construction")) && d.replay.is_none())
    );
    p.ensures
        .assert("wrong observation", s.eq(p.exit().returns()[0], zero));
    let error = p
        .check_with_replay(&mut s, 1, 4)
        .expect_err("wrong machine observation");
    assert!(
        matches!(error, Error::Diagnostic(d) if d.classification == Classification::EntryReplayedCounterexample
        && d.replay.as_ref().is_some_and(|r| r.clause == "wrong observation"))
    );
    Ok(())
}
