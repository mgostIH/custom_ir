use crate::{
    CF, DF, GP, OF,
    build::{Builder, lit},
    scalar::{write_af, write_szp},
};
use iced_x86::{Code, Instruction, Mnemonic, OpKind, Register as R};
use ir_core::ast::*;

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "only implicit string operands and direction-flag mnemonics dispatch here"
)]
pub(super) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    match i.mnemonic() {
        Mnemonic::Cld => {
            b.write(DF, lit(Width::B1, 0));
            return Ok(true);
        }
        Mnemonic::Std => {
            b.write(DF, lit(Width::B1, 1));
            return Ok(true);
        }
        _ => {}
    }
    if lift_scas(b, i)? {
        return Ok(true);
    }
    let (width, movs, acc) = match i.code() {
        Code::Movsb_m8_m8 => (Width::B8, true, R::AL),
        Code::Movsw_m16_m16 => (Width::B16, true, R::AX),
        Code::Movsd_m32_m32 => (Width::B32, true, R::EAX),
        Code::Movsq_m64_m64 => (Width::B64, true, R::RAX),
        Code::Stosb_m8_AL => (Width::B8, false, R::AL),
        Code::Stosw_m16_AX => (Width::B16, false, R::AX),
        Code::Stosd_m32_EAX => (Width::B32, false, R::EAX),
        Code::Stosq_m64_RAX => (Width::B64, false, R::RAX),
        _ => return Ok(false),
    };
    if i.has_repne_prefix() {
        return Ok(false);
    }
    let (src_reg, dst_reg, count_reg, address_width) = match i.op0_kind() {
        OpKind::MemoryESEDI => (R::ESI, R::EDI, R::ECX, Width::B32),
        OpKind::MemoryESRDI => (R::RSI, R::RDI, R::RCX, Width::B64),
        _ => return Ok(false),
    };
    let df = b.read(DF, Width::B1);
    let size = u64::from(width.bits() / 8);
    let delta = b.emit(Op::Select, address_width, &[
        df, lit(address_width, size.wrapping_neg()), lit(address_width, size),
    ]);
    let access = Access { width, endian: Endian::Little, align: 1 };
    let accumulator = if movs { None } else { Some(b.gpr(acc)?) };
    let segment_base = if movs { b.segment_base(i.memory_segment()) } else { None };
    let iteration = |b: &mut Builder| {
        let source = if movs { Some(b.gpr(src_reg)?) } else { None };
        let value = if let Some(src) = source {
            let addr = b.extend(src, Width::B64, false);
            let addr = if let Some(base) = segment_base {
                b.bin(Binary::Add, base, addr)
            } else {
                addr
            };
            b.check_access(addr, width, GP);
            b.emit(Op::ReadMem(access), width, &[addr])
        } else {
            accumulator.expect("STOS accumulator")
        };
        let dst = b.gpr(dst_reg)?;
        let addr = b.extend(dst, Width::B64, false);
        b.check_access(addr, width, GP);
        b.write_mem(addr, access, value);
        // A fault leaves this iteration's indexes (and REP counter) unchanged.
        if let Some(src) = source {
            let next = b.bin(Binary::Add, src, delta);
            b.store_register(src_reg, next)?;
        }
        let next = b.bin(Binary::Add, dst, delta);
        b.store_register(dst_reg, next)
    };
    if i.has_rep_prefix() {
        let count = b.gpr(count_reg)?;
        b.repeat_counted(count, |b, count| {
            iteration(b)?;
            let next = b.bin(Binary::Sub, count, lit(address_width, 1));
            b.store_register(count_reg, next)?;
            Ok(next)
        })?;
    } else {
        iteration(b)?;
    }
    Ok(true)
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for SCAS string scan instructions"
)]
fn lift_scas(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    let (width, acc_reg) = match i.code() {
        Code::Scasb_AL_m8 => (Width::B8, R::AL),
        Code::Scasw_AX_m16 => (Width::B16, R::AX),
        Code::Scasd_EAX_m32 => (Width::B32, R::EAX),
        Code::Scasq_RAX_m64 => (Width::B64, R::RAX),
        _ => return Ok(false),
    };
    let (dst_reg, count_reg, address_width) = match i.op1_kind() {
        OpKind::MemoryESEDI => (R::EDI, R::ECX, Width::B32),
        OpKind::MemoryESRDI => (R::RDI, R::RCX, Width::B64),
        _ => return Ok(false),
    };
    let size = u64::from(width.bits() / 8);
    let access = Access { width, endian: Endian::Little, align: 1 };

    // Read DF and the accumulator inside the step body so a zero-count REP/REPE/REPNE SCAS
    // never depends on DF or RAX in partial-state evaluation.
    let step_scas = |b: &mut Builder| -> Result<
        (
            crate::build::Val,
            crate::build::Val,
            crate::build::Val,
            crate::build::Val,
            crate::build::Val,
        ),
        String,
    > {
        let df = b.read(DF, Width::B1);
        let delta = b.emit(Op::Select, address_width, &[
            df,
            lit(address_width, size.wrapping_neg()),
            lit(address_width, size),
        ]);
        let acc = b.gpr(acc_reg)?;
        let dst = b.gpr(dst_reg)?;
        let addr = b.extend(dst, Width::B64, false);
        b.check_access(addr, width, GP);
        let mem_val = b.emit(Op::ReadMem(access), width, &[addr]);
        // A faulting memory read leaves RDI, RCX, and all flags uncommitted.
        let [diff, cf, of] = b.carry(true, acc, mem_val, lit(Width::B1, 0));
        let next_dst = b.bin(Binary::Add, dst, delta);
        b.store_register(dst_reg, next_dst)?;
        Ok((acc, mem_val, diff, cf, of))
    };

    let commit_flags = |b: &mut Builder, (acc, mem_val, diff, cf, of)| {
        b.write(CF, cf);
        b.write(OF, of);
        write_af(b, acc, mem_val, diff);
        write_szp(b, diff);
    };

    if i.has_repe_prefix() || i.has_repne_prefix() {
        let repne = i.has_repne_prefix();
        let count = b.gpr(count_reg)?;
        // When count == 0, `repeat_while` skips the body and commit block completely,
        // preserving RDI and all flags untouched without reading DF or RAX. If a later
        // iteration faults, prior iterations' RCX/RDI progress is retained while entry
        // flags remain untouched, matching the Intel SDM rule for REP/REPE/REPNE SCAS.
        b.repeat_while(
            count,
            |b, cur_count| {
                let state @ (_, _, diff, _, _) = step_scas(b)?;
                let next_count = b.bin(Binary::Sub, cur_count, lit(address_width, 1));
                b.store_register(count_reg, next_count)?;
                let zf = b.bin(Binary::Eq, diff, lit(width, 0));
                let keep_going = if repne { b.un(Unary::Not, zf) } else { zf };
                Ok((next_count, keep_going, state))
            },
            |b, final_state| {
                commit_flags(b, final_state);
                Ok(())
            },
        )?;
    } else {
        let state = step_scas(b)?;
        commit_flags(b, state);
    }
    Ok(true)
}
