//! The translation-validation cases: one SMT-LIB2 counterexample query per case.
//!
//! `main.rs` prints them for `tools/verify_equiv.py` (Z3); `ir-sat/tests/equiv_suite.rs`
//! solves them offline with `sat-smt`. Both keep their own expected verdicts.
use std::collections::BTreeMap;

use arch_common::{Lifted, Lifter, Window};
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use ir_core::{
    ast::{
        BarrierReason, Binding, Bits, Block, ContextId, Function, Inst, Op, Operand, RegId, Term,
        ValueId, Width,
    },
    provenance::Address,
    smt,
};
use ir_passes::{canonical_body, cfg};

const BASE: u64 = 0x0800_0000;

const ARM_DIAMOND: [u32; 6] = [
    0xe150_0001, // cmp r0, r1
    0x1a00_0001, // bne BASE+16
    0xe283_2001, // add r2, r3, #1
    0xea00_0000, // b BASE+20
    0x4283_2002, // addmi r2, r3, #2
    0xe382_4000, // orr r4, r2, #0
];

const THUMB_DIAMOND: [u16; 7] = [
    0x2800, // cmp r0, #0
    0xd001, // beq BASE+8
    0x685a, // ldr r2, [r3, #4]
    0xe000, // b BASE+10
    0x605a, // str r2, [r3, #4]
    0x3201, // adds r2, #1
    0x601a, // str r2, [r3]
];

fn lift(address: Address, bytes: &[u8]) -> Result<Lifted, String> {
    let lifted = Gba.lift(Window { address, bytes })?;
    if lifted.len != bytes.len()
        || lifted
            .function
            .blocks
            .iter()
            .any(|block| matches!(block.term, Term::TrapExit(_)))
    {
        return Err(format!("expected a supported instruction at {address:?}"));
    }
    Ok(lifted)
}

fn single(context: ContextId, bytes: &[u8]) -> Result<Function, String> {
    let f = lift(Address { context, pc: BASE }, bytes)?.function;
    if f.blocks.len() != 1 {
        return Err(format!("expected one block in {}", f.name));
    }
    Ok(f)
}

fn diamond<const N: usize>(context: ContextId, code: &[[u8; N]]) -> Result<Function, String> {
    let entry = Address { context, pc: BASE };
    let mut lifted = BTreeMap::new();
    for (i, bytes) in code.iter().enumerate() {
        let address = Address {
            context,
            pc: BASE + (i * N) as u64,
        };
        lifted.insert(address, lift(address, bytes)?);
    }
    let f = cfg::link(entry, &lifted)?;
    if !f
        .blocks
        .iter()
        .any(|block| matches!(block.term, Term::BranchIf { .. }))
    {
        return Err(format!("expected a linked branch in {}", f.name));
    }
    Ok(f)
}

/// `(case name, SMT-LIB2 query)`.
pub type Query = (String, String);

fn emit(
    out: &mut Vec<Query>,
    name: &str,
    lifted: &Function,
    candidate: &Function,
) -> Result<(), String> {
    let query = canonical_body(candidate, &ir_passes::CANONICAL)
        .and_then(|l1| smt::equivalence(lifted, &l1))
        .map_err(|error| format!("{name}: {error}"))?;
    out.push((name.to_owned(), query));
    Ok(())
}

fn host_state_cases(out: &mut Vec<Query>) -> Result<(), String> {
    let reg = RegId(0);
    let after_event = ValueId(0);
    let value = Operand::Imm(Bits::from_u64(Width::B32, 7));
    let f = Function {
        name: "host_state".into(),
        params: vec![],
        returns: vec![Width::B32],
        blocks: vec![Block {
            params: vec![],
            insts: vec![
                Inst {
                    op: Op::WriteReg(reg, Width::B32),
                    results: vec![],
                    args: vec![value.clone()],
                },
                Inst {
                    op: Op::Barrier(BarrierReason::Fence),
                    results: vec![],
                    args: vec![],
                },
                Inst {
                    op: Op::ReadReg(reg, Width::B32),
                    results: vec![Binding {
                        id: after_event,
                        width: Width::B32,
                    }],
                    args: vec![],
                },
            ],
            term: Term::Return(vec![Operand::Value(after_event)]),
        }],
    };
    emit(out, "host-state", &f, &f)?;

    // The host can observe the register write before the barrier.
    let mut delayed = f.clone();
    delayed.blocks[0].insts.swap(0, 1);
    emit(out, "host-delayed-write", &f, &delayed)?;

    // The host can change the register during the barrier.
    let mut stale = f.clone();
    stale.blocks[0].term = Term::Return(vec![value]);
    emit(out, "host-stale-read", &f, &stale)
}

fn memory_cases(out: &mut Vec<Query>) -> Result<(), String> {
    use ir_core::{
        MemoryContract::{Normal, PreciseFaults},
        text::parse,
    };

    let f = parse(
        "fn @mem() -> bv8 {
        entry:
            write_reg[0, bv8] 7:bv8
            write_mem[bv8, le, align=1] 3:bv32, 1:bv8
            %v: bv8 = read_mem[bv8, le, align=1] 4:bv32
            %r: bv8 = read_reg[0, bv8]
            write_reg[0, bv8] %v
            ret %r
    }",
    )?;
    let normal = ir_passes::canonical_body(&f, &ir_passes::ObservationContract::canonical(Normal, ir_passes::HostBus::GenericBus))?;
    let precise = ir_passes::canonical_body(&f, &ir_passes::ObservationContract::canonical(PreciseFaults, ir_passes::HostBus::GenericBus))?;
    for (name, contract, rhs) in [
        ("mem-normal", Normal, &normal),
        ("mem-precise", PreciseFaults, &precise),
        ("mem-missing-fault-snapshot", PreciseFaults, &normal),
    ] {
        out.push((name.to_owned(), smt::equivalence_with_contract(&f, rhs, contract)?));
    }
    let before = parse(
        "fn @caller() -> bv8 {
        entry:
            write_reg[0, bv8] 7:bv8
            call 0:bv32, 256:bv32, resume
        resume:
            %r: bv8 = read_reg[0, bv8]
            ret %r
    }",
    )?;
    emit(out, "call-suspension", &before, &before)?;
    let mut stale = before.clone();
    stale.blocks[1].term = Term::Return(vec![Operand::Imm(Bits::from_u64(Width::B8, 7))]);
    emit(out, "call-clobber", &before, &stale)
}

fn trap_sink_cases(out: &mut Vec<Query>) -> Result<(), String> {
    let f = ir_core::text::parse(
        "fn @trap_sink(%cold: bv1, %a: bv8, %b: bv8, %in: bv1) -> bv8 {
        entry:
            %root: bv8 = add %a, %b
            %sum: bv8, %carry: bv1, %overflow: bv1 = adc %root, %a, %in
            %word: bv8 = xor %sum, %b
            br_if %cold, fail, done
        fail:
            write_reg[0, bv8] %word
            write_reg[1, bv1] %carry
            trap_exit[7]
        done:
            ret %a
    }",
    )?;
    emit(out, "trap-sink", &f, &f)?;

    // Unlike the positive case, the result is live on the hot path too. Delaying
    // the computation until the trap and substituting its input at the return is wrong.
    let mut hot = f.clone();
    let word = hot.blocks[0].insts[2].results[0].id;
    hot.blocks[2].term = Term::Return(vec![Operand::Value(word)]);
    emit(out, "trap-sink-ignored-hot-use", &hot, &f)
}

/// Canonical cleanup: identical expressions shared from a dominating block,
/// self-cancelling idioms (`xor eax, eax`, `pxor`, `sub`/`cmp x, x`) and the
/// register reads that leaves unused.
fn canonical_cases(out: &mut Vec<Query>) -> Result<(), String> {
    let f = ir_core::text::parse(
        "fn @shared(%c: bv1) -> (bv32, bv32, bv1, bv1, bv1, bv32) {
        entry:
            %r: bv64 = read_reg[0, bv64]
            %x: bv128 = read_reg[32, bv128]
            %lo: bv32 = extract[0, bv32] %r
            %lo2: bv32 = extract[0, bv32] %r
            %zero: bv32 = xor %lo, %lo2
            %d: bv32, %bo: bv1, %v: bv1 = sbb %lo2, %lo, 0:bv1
            %below: bv1 = ult %lo, %lo2
            %clear: bv128 = xor %x, %x
            write_reg[32, bv128] %clear
            br_if %c, left, join(%zero)
        left:
            %again: bv32 = extract[0, bv32] %r
            %sum: bv32 = add %again, %d
            jump join(%sum)
        join(%p: bv32):
            ret %p, %d, %bo, %v, %below, %lo
    }",
    )?;
    emit(out, "canonical-shared", &f, &f)?;

    // The borrow guard matters: `sbb x, x, b` is `-b`, not zero.
    let borrow = ir_core::text::parse(
        "fn @borrow(%a: bv8, %in: bv1) -> (bv8, bv1) {
        entry:
            %d: bv8, %bo: bv1, %v: bv1 = sbb %a, %a, %in
            ret %d, %bo
    }",
    )?;
    let zero = ir_core::text::parse(
        "fn @borrow(%a: bv8, %in: bv1) -> (bv8, bv1) {
        entry:
            ret 0:bv8, 0:bv1
    }",
    )?;
    emit(out, "self-borrow-in", &borrow, &zero)
}

/// Every case, in a fixed order.
pub fn all() -> Result<Vec<Query>, String> {
    let mut out = Vec::new();

    let arm = single(ARM, &0xe091_0102u32.to_le_bytes())?; // adds r0, r1, r2, lsl #2
    let thumb = single(THUMB, &0x791au16.to_le_bytes())?; // ldrb r2, [r3, #4]
    let arm_diamond = diamond(ARM, &ARM_DIAMOND.map(u32::to_le_bytes))?;
    let thumb_diamond = diamond(THUMB, &THUMB_DIAMOND.map(u16::to_le_bytes))?;
    for (name, f) in [
        ("arm-single", &arm),
        ("thumb-single", &thumb),
        ("arm-diamond", &arm_diamond),
        ("thumb-diamond", &thumb_diamond),
    ] {
        emit(&mut out, name, f, f)?;
    }

    // Flip the branch predicate; both arms still reach the same final PC.
    let mut arm_swapped = ARM_DIAMOND;
    arm_swapped[1] = 0x0a00_0001; // beq BASE+16
    let arm_swapped = diamond(ARM, &arm_swapped.map(u32::to_le_bytes))?;
    emit(&mut out, "branch-state", &arm_diamond, &arm_swapped)?;

    // Change only the address of the taken arm's store.
    let mut thumb_offset = THUMB_DIAMOND;
    thumb_offset[4] = 0x609a; // str r2, [r3, #8]
    let thumb_offset = diamond(THUMB, &thumb_offset.map(u16::to_le_bytes))?;
    emit(
        &mut out,
        "dereference-address",
        &thumb_diamond,
        &thumb_offset,
    )?;

    // Same dereference, but the result reaches a different architectural register.
    let thumb_dest = single(THUMB, &0x791cu16.to_le_bytes())?; // ldrb r4, [r3, #4]
    emit(&mut out, "dereference-state", &thumb, &thumb_dest)?;

    host_state_cases(&mut out)?;
    memory_cases(&mut out)?;
    trap_sink_cases(&mut out)?;
    canonical_cases(&mut out)?;
    Ok(out)
}
