use super::super::{EDGES, array};
use super::{Buffers, Result, encoding, instruction, layout, remaining, slice};
use ir_sat::proof::{
    BvVal, CheckedSummary, ContractPlan, EntryContract, Error, ExprId, InhabitationSeed, LiveExpr,
    Origin, Procedure, RawExprArena, RawOp, RawSort, Scope, Slice, Solver, State,
    TerminationStatus, Terms, Unsigned,
};
use ir_sdk::verify::script::{BlockId, Body, Register, X86Reg, bytes_eq};

#[path = "contract.rs"]
mod contract;

// GCC's inline loop uses (RDI,R9,R10,R11); the separate decoder uses
// (R8,RDI,R9,R10). RDX is the output offset in both. The imports at a
// separate entry are frozen, unlike the inline encoder's mutable locals.
pub(super) fn invariant(
    s: &mut Terms,
    plan: &mut Procedure<'_>,
    buffers: Buffers,
    out: Slice,
    block: BlockId,
    run: Option<(X86Reg, X86Reg)>,
) -> Result<(), Error> {
    let inner = run.is_some();
    let cut = plan.cut(s, block)?;
    let state = cut.state();
    let n = buffers.src.length();
    let k = state.ghost("k")?;
    let p = state.ghosts().map(s, "P")?;
    let zero = s.bv_zero(64);
    let first = p.select(s, zero)?;
    let last = p.select(s, k)?;
    let m = s.bvadd(k, k);
    let (cursor_reg, out_reg, tmp_reg, len_reg) = if buffers.out.is_some() {
        (X86Reg::RDI, X86Reg::R9, X86Reg::R10, X86Reg::R11)
    } else {
        (X86Reg::R8, X86Reg::RDI, X86Reg::R9, X86Reg::R10)
    };
    let t = state.reg(cursor_reg.id())?;
    let half = s.extract(t, 63, 1);
    let l = s.zext(half, 1);
    let twice = s.bvadd(l, l);
    let start = p.select(s, l)?;
    let y = state.reg(X86Reg::RDX.id())?;
    let j = if inner {
        state.reg(X86Reg::RAX.id())?
    } else {
        zero
    };
    let position = s.bvadd(start, j);
    let runs = encoding(s, state, buffers, None, "live encoded runs")?;
    let prefix = bytes_eq(
        s,
        "decoded prefix",
        state.ram(),
        out,
        buffers.src.snapshot(),
        y,
    )?;
    let registers = [
        (X86Reg::RSP, buffers.sp, "stack pointer"),
        (out_reg, out.base(), "output pointer"),
        (tmp_reg, buffers.tmp.base(), "temporary pointer"),
        (len_reg, m, "encoded length"),
    ];
    for (reg, expected, label) in registers {
        let actual = cut.state().reg(reg.id())?;
        cut.clauses.assert(label, s.eq(actual, expected));
    }
    let before_end = if inner { s.bvult(l, k) } else { s.bvule(l, k) };
    let low = s.extract(j, 7, 0);
    let cursor = s.concat(l, low);
    cut.clauses.assert("P[0] = 0", s.eq(first, zero));
    cut.clauses.assert("P[k] = n", s.eq(last, n));
    cut.clauses.assert("k <= n", s.bvule(k, n));
    cut.clauses.assert("pair boundary", s.eq(t, twice));
    cut.clauses.assert("pair in bounds", before_end);
    cut.clauses.assert("output cursor", s.eq(y, position));
    cut.clauses.assert("prefix in bounds", s.bvule(y, n));
    cut.clauses.for_all(runs);
    cut.clauses.for_all(prefix);
    // Request the run's count at d=0 and the next output byte at d=j.
    cut.cursor(cursor);
    let phase = if let Some((count_reg, value_reg)) = run {
        let one = s.bv_u64(1, 64);
        let next = s.bvadd(l, one);
        let end = p.select(s, next)?;
        let r = s.bvsub(end, start);
        let count = cut.state().reg(count_reg.id())?;
        let value = s.extract(cut.state().reg(value_reg.id())?, 7, 0);
        let index = s.bvadd(t, one);
        let tmp = buffers.tmp.at(s, cut.state().ram())?;
        let loaded = tmp
            .read_byte(s, index)?
            .check(s, |s, byte| s.eq(byte, value));
        let max = s.bv_u64(255, 64);
        cut.clauses.assert("next run", s.bvult(start, end));
        cut.clauses.assert("run in bounds", s.bvule(end, n));
        cut.clauses.assert("count", s.eq(count, r));
        cut.clauses.assert("count fits byte", s.bvule(r, max));
        cut.clauses.assert("loaded byte", loaded);
        cut.clauses.assert("within run", s.bvule(j, r));
        remaining(s, max, j)?
    } else {
        Unsigned::constant(s, 256)
    };
    cut.rank
        .extend([Unsigned::constant(s, 0), remaining(s, k, l)?, phase]);
    Ok(())
}

pub(super) fn check(s: &mut Solver, body: &Body) -> Result<(CheckedSummary, std::time::Duration)> {
    let mut plan = Procedure::new(s, body.program())?;
    // The logical source snapshot is a flat byte array plus its absolute
    // coordinate, not a fourth machine argument and not decoder entry RAM.
    let word = RawSort::bv(64)?;
    for (name, sort) in [
        ("k", word),
        ("P", array(64)?),
        ("src_snapshot", array(8)?),
        ("src_base", word),
        ("n", word),
    ] {
        plan.import(s, name, sort)?;
    }
    let entry = plan.entry();
    let n = entry.ghost("n")?;
    let m = entry.reg(X86Reg::RSI.id())?;
    let sp = entry.reg(X86Reg::RSP.id())?;
    let src = Slice::new(
        s,
        plan.target(),
        entry.ghost("src_snapshot")?,
        entry.ghost("src_base")?,
        n,
    )?;
    let tmp = slice(s, &plan, X86Reg::RDI, m)?;
    let out = slice(s, &plan, X86Reg::RDX, n)?;
    let buffers = Buffers {
        src,
        tmp,
        sp,
        out: None,
    };
    let encoded = encoding(s, entry, buffers, None, "encoded runs")?;
    let (scalar, empty, nonempty, inconsistent) = contract::predicates(s, entry)?;
    let base = EntryContract::new(s, scalar)?;
    let complete = base.clone().for_all(encoded);
    layout(s, &mut plan, &[tmp, out], 0)?;
    let pairs = instruction(body, &[0x4d, 0x39, 0xd0])?;
    let emit = instruction(body, &[0x48, 0x39, 0xc8])?;
    invariant(s, &mut plan, buffers, out, pairs, None)?;
    invariant(
        s,
        &mut plan,
        buffers,
        out,
        emit,
        Some((X86Reg::RCX, X86Reg::RSI)),
    )?;
    let returned = plan.exit().reg(X86Reg::RAX.id())?;
    plan.ensures.assert("decoded length", s.eq(returned, n));
    plan.ensures.for_all(bytes_eq(
        s,
        "decoded bytes",
        plan.exit().ram(),
        out,
        src.snapshot(),
        n,
    )?);

    let zero = s.bv_zero(64);
    let replacement = s.const_array(64, zero);
    assert_eq!(
        plan.point(s, pairs)?.update(0, "P", replacement),
        Err(Error::InvalidGhost("P".into()))
    );
    let missing = ContractPlan::new(base, complete.clone(), empty);
    assert_eq!(
        plan.check_contract(s, &missing, EDGES)
            .expect_err("missing encoding"),
        Error::NarrowedDomain
    );
    let mut contract = ContractPlan::new(complete.clone(), complete, inconsistent);
    assert!(matches!(plan.check_contract(s, &contract, EDGES),
        Err(Error::Unsupported(reason)) if reason == "seed does not establish encoded runs"));
    let no = LiveExpr::boolean(s, false);
    contract.inhabitation = InhabitationSeed::new(s, no)?;
    assert_eq!(
        plan.check_contract(s, &contract, EDGES)
            .expect_err("unsatisfiable seed"),
        Error::EmptyDomain(Origin::Entry)
    );
    println!(
        "rle_decode: rejected imported P update, missing quantified precondition, inconsistent encoding and unsatisfiable seed"
    );
    contract.inhabitation = empty;
    let first = plan.check_contract(s, &contract, EDGES)?;
    first.require(TerminationStatus::Total, Scope::Conditional)?;
    contract.inhabitation = nonempty;
    let start = std::time::Instant::now();
    let checked = plan.check_contract(s, &contract, EDGES)?;
    let prove = start.elapsed();
    checked.require(TerminationStatus::Total, Scope::Conditional)?;
    assert!(checked.inhabitation().is_some() && first.inhabitation().is_some());
    println!(
        "rle_decode @ {:#x}: total, quantified encoded runs; independent empty and nonempty seeds checked",
        checked.address().pc
    );
    Ok((checked, prove))
}
