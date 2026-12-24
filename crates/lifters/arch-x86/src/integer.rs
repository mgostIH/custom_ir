#![allow(
    clippy::wildcard_enum_match_arm,
    reason = "each integer instruction family consumes a small subset of iced-x86 mnemonics"
)]

use crate::{
    AF, CF, DE, OF, PF, SF, UNDEFINED_RESULT, ZF,
    build::{Builder, Val, lit},
    scalar::{integer, msb, undefined_flags, write_af, write_szp},
};
use iced_x86::{Code, Instruction, Mnemonic as M, OpKind, Register as R};
use ir_core::ast::*;

pub(crate) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    match i.mnemonic() {
        M::Mul | M::Imul => multiply(b, i)?,
        M::Div | M::Idiv => divide(b, i)?,
        M::Cbw | M::Cwde | M::Cdqe | M::Cwd | M::Cdq | M::Cqo => sign_extend(b, i)?,
        M::Bt | M::Bts | M::Btr | M::Btc => bit_test(b, i)?,
        M::Bsf | M::Bsr | M::Lzcnt | M::Tzcnt | M::Popcnt => bit_count(b, i)?,
        M::Bswap => byte_swap(b, i)?,
        M::Shld | M::Shrd => double_shift(b, i)?,
        M::Xchg | M::Xadd | M::Cmpxchg => exchange(b, i)?,
        M::Cmpxchg16b => cmpxchg16b(b, i)?,
        M::Crc32 => crc32(b, i)?,
        _ => return Ok(false),
    }
    Ok(true)
}

fn accumulators(w: Width) -> (R, R) {
    match w {
        Width::B8 => (R::AL, R::AH),
        Width::B16 => (R::AX, R::DX),
        Width::B32 => (R::EAX, R::EDX),
        Width::B64 => (R::RAX, R::RDX),
        _ => unreachable!("integer operand width"),
    }
}

fn unknown(b: &mut Builder, w: Width) -> Val {
    b.emit(Op::ReadInput(UNDEFINED_RESULT, w), w, &[])
}

fn write_undefined(b: &mut Builder, input: Val, flags: &[RegId]) {
    for &flag in flags {
        let bit = match flag {
            CF => 0,
            PF => 2,
            AF => 4,
            ZF => 6,
            SF => 7,
            OF => 11,
            _ => unreachable!("integer status flag"),
        };
        let value = b.extract(input, bit, Width::B1);
        b.write(flag, value);
    }
}

fn write_pair(b: &mut Builder, lo: Val, hi: Val) -> Result<(), String> {
    let (a, d) = accumulators(lo.width());
    if lo.width() == Width::B8 {
        let ax = b.concat(hi, lo);
        b.store_register(R::AX, ax)
    } else {
        b.store_register(a, lo)?;
        b.store_register(d, hi)
    }
}

fn multiply(b: &mut Builder, i: &Instruction) -> Result<(), String> {
    let signed = i.mnemonic() == M::Imul;
    let w = integer(i, 0)?;
    let wide = Width::new(2 * w.bits()).expect("double integer width");
    let (lhs, rhs) = match i.op_count() {
        1 => (b.gpr(accumulators(w).0)?, b.operand(i, 0, w)?),
        2 => (b.operand(i, 0, w)?, b.operand(i, 1, w)?),
        3 => (b.operand(i, 1, w)?, b.operand(i, 2, w)?),
        _ => unreachable!("MUL/IMUL operand count"),
    };
    let lhs = b.extend(lhs, wide, signed);
    let rhs = b.extend(rhs, wide, signed);
    let product = b.bin(Binary::Mul, lhs, rhs);
    let lo = b.extract(product, 0, w);
    let expected = b.extend(lo, wide, signed);
    let overflow = b.bin(Binary::Ne, product, expected);
    let flags = undefined_flags(b);
    if i.op_count() == 1 {
        let hi = b.extract(product, w.bits(), w);
        write_pair(b, lo, hi)?;
    } else {
        b.store(i, 0, lo)?;
    }
    b.write(CF, overflow);
    b.write(OF, overflow);
    write_undefined(b, flags, &[PF, AF, ZF, SF]);
    Ok(())
}

fn divide(b: &mut Builder, i: &Instruction) -> Result<(), String> {
    let signed = i.mnemonic() == M::Idiv;
    let w = integer(i, 0)?;
    let divisor = b.operand(i, 0, w)?;
    let nonzero = b.bin(Binary::Ne, divisor, lit(w, 0));
    b.require(nonzero, DE);
    let dividend = if w == Width::B8 {
        b.gpr(R::AX)?
    } else {
        let (a, d) = accumulators(w);
        let lo = b.gpr(a)?;
        let hi = b.gpr(d)?;
        b.concat(hi, lo)
    };
    let divisor = b.extend(divisor, dividend.width(), signed);
    let quotient = b.bin(if signed { Binary::SDiv } else { Binary::UDiv }, dividend, divisor);
    let lo = b.extract(quotient, 0, w);
    let extended = b.extend(lo, dividend.width(), signed);
    // Even the wide signed min/-1 overflow cannot pass this round-trip check.
    let fits = b.bin(Binary::Eq, quotient, extended);
    b.require(fits, DE);
    let remainder = b.bin(if signed { Binary::SRem } else { Binary::URem }, dividend, divisor);
    let remainder = b.extract(remainder, 0, w);
    let flags = undefined_flags(b);
    write_pair(b, lo, remainder)?;
    write_undefined(b, flags, &[CF, PF, AF, ZF, SF, OF]);
    Ok(())
}

fn sign_extend(b: &mut Builder, i: &Instruction) -> Result<(), String> {
    let (src, dst, width, pair) = match i.mnemonic() {
        M::Cbw => (R::AL, R::AX, Width::B16, false),
        M::Cwde => (R::AX, R::EAX, Width::B32, false),
        M::Cdqe => (R::EAX, R::RAX, Width::B64, false),
        M::Cwd => (R::AX, R::DX, Width::B16, true),
        M::Cdq => (R::EAX, R::EDX, Width::B32, true),
        M::Cqo => (R::RAX, R::RDX, Width::B64, true),
        _ => unreachable!("sign-extension mnemonic"),
    };
    let value = b.gpr(src)?;
    let value = if pair { msb(b, value) } else { value };
    let value = b.extend(value, width, true);
    b.store_register(dst, value)
}

fn bit_test(b: &mut Builder, i: &Instruction) -> Result<(), String> {
    let w = integer(i, 0)?;
    let log2 = w.bits().trailing_zeros();
    let index = b.operand(i, 1, w)?;
    if i.op0_kind() == OpKind::Memory && i.op1_kind() == OpKind::Register {
        // Register indexes are signed for the address adjustment. Immediates and
        // register destinations simply mask the index, without touching another word.
        let words = b.bin(Binary::AShr, index, lit(w, log2.into()));
        let offset = b.bin(Binary::Shl, words, lit(w, (log2 - 3).into()));
        b.offset_address(i, offset)?;
    }
    let index = b.bin(Binary::And, index, lit(w, u64::from(w.bits() - 1)));
    let old = b.operand(i, 0, w)?;
    let shifted = b.bin(Binary::LShr, old, index);
    let carry = b.extract(shifted, 0, Width::B1);
    let flags = undefined_flags(b);
    if i.mnemonic() != M::Bt {
        let mask = b.bin(Binary::Shl, lit(w, 1), index);
        let result = match i.mnemonic() {
            M::Bts => b.bin(Binary::Or, old, mask),
            M::Btr => {
                let keep = b.un(Unary::Not, mask);
                b.bin(Binary::And, old, keep)
            }
            M::Btc => b.bin(Binary::Xor, old, mask),
            _ => unreachable!("bit-test mnemonic"),
        };
        b.store(i, 0, result)?;
    }
    b.write(CF, carry);
    write_undefined(b, flags, &[PF, AF, SF, OF]);
    Ok(())
}

fn bit_count(b: &mut Builder, i: &Instruction) -> Result<(), String> {
    let w = integer(i, 0)?;
    let src = b.operand(i, 1, w)?;
    let zero = b.bin(Binary::Eq, src, lit(w, 0));
    let m = i.mnemonic();
    let result = b.un(
        match m {
            M::Bsf | M::Tzcnt => Unary::Ctz,
            M::Bsr | M::Lzcnt => Unary::Clz,
            _ => Unary::Popcnt,
        },
        src,
    );
    if matches!(m, M::Bsf | M::Bsr) {
        let flags = undefined_flags(b);
        b.conditional(zero, |b| {
            if w == Width::B32 {
                // No architectural destination value is specified on this path;
                // do not impose the normal 32-bit write's upper-half clearing.
                let v = unknown(b, Width::B64);
                b.write(RegId(i.op0_register().full_register().number() as u16), v);
                Ok(())
            } else {
                let v = unknown(b, w);
                b.store(i, 0, v)
            }
        }, |b| {
            let v = if m == M::Bsr {
                b.bin(Binary::Sub, lit(w, u64::from(w.bits() - 1)), result)
            } else {
                result
            };
            b.store(i, 0, v)
        })?;
        b.write(ZF, zero);
        write_undefined(b, flags, &[CF, PF, AF, SF, OF]);
    } else if m == M::Popcnt {
        b.store(i, 0, result)?;
        b.write(ZF, zero);
        for flag in [CF, PF, AF, SF, OF] {
            b.write(flag, lit(Width::B1, 0));
        }
    } else {
        let flags = undefined_flags(b);
        b.store(i, 0, result)?;
        let zf = b.bin(Binary::Eq, result, lit(w, 0));
        b.write(ZF, zf);
        b.write(CF, zero);
        write_undefined(b, flags, &[PF, AF, SF, OF]);
    }
    Ok(())
}

fn byte_swap(b: &mut Builder, i: &Instruction) -> Result<(), String> {
    let w = integer(i, 0)?;
    let value = if w == Width::B16 {
        unknown(b, w)
    } else {
        let input = b.operand(i, 0, w)?;
        let mut result = b.extract(input, 0, Width::B8);
        for bit in (8..w.bits()).step_by(8) {
            let byte = b.extract(input, bit, Width::B8);
            result = b.concat(result, byte);
        }
        result
    };
    b.store(i, 0, value)
}

fn double_shift(b: &mut Builder, i: &Instruction) -> Result<(), String> {
    let w = integer(i, 0)?;
    let dst = b.operand(i, 0, w)?;
    let src = b.operand(i, 1, w)?;
    let raw = b.operand(i, 2, Width::B8)?;
    let mask = if w == Width::B64 { 63 } else { 31 };
    let count = if let Val::Imm(_, raw) = raw {
        lit(Width::B8, raw & mask)
    } else {
        b.bin(Binary::And, raw, lit(Width::B8, mask))
    };
    let zero_count = |b: &mut Builder| {
        if i.op0_kind() == OpKind::Memory || w == Width::B32 {
            b.store(i, 0, dst)?;
        }
        Ok(())
    };
    let active = |b: &mut Builder| {
        let defined = |b: &mut Builder| {
            let left = i.mnemonic() == M::Shld;
            let (op, pair, lo) = if left {
                (Binary::Shl, b.concat(dst, src), w.bits())
            } else {
                (Binary::LShr, b.concat(src, dst), 0)
            };
            let count = b.extend(count, pair.width(), false);
            let shifted = b.bin(op, pair, count);
            let result = b.extract(shifted, lo, w);
            let carry_index = if left {
                let count = b.extend(count, w, false);
                b.bin(Binary::Sub, lit(w, w.bits().into()), count)
            } else {
                let count = b.extend(count, w, false);
                b.bin(Binary::Sub, count, lit(w, 1))
            };
            let bits = b.bin(Binary::LShr, dst, carry_index);
            let carry = b.extract(bits, 0, Width::B1);
            let witness = undefined_flags(b);
            b.store(i, 0, result)?;
            let af = b.extract(witness, 4, Width::B1);
            let unknown_of = b.extract(witness, 11, Width::B1);
            let old_sign = msb(b, dst);
            let new_sign = msb(b, result);
            let changed = b.bin(Binary::Xor, old_sign, new_sign);
            let one = b.bin(Binary::Eq, count, lit(count.width(), 1));
            let overflow = b.emit(Op::Select, Width::B1, &[one, changed, unknown_of]);
            b.write(AF, af);
            b.write(CF, carry);
            b.write(OF, overflow);
            write_szp(b, result);
            Ok(())
        };
        let undefined_result = |b: &mut Builder| {
            let result = unknown(b, w);
            let flags = undefined_flags(b);
            b.store(i, 0, result)?;
            write_undefined(b, flags, &[CF, PF, AF, ZF, SF, OF]);
            Ok(())
        };
        if w != Width::B16 {
            defined(b)
        } else if let Val::Imm(_, n) = count {
            if n <= 16 { defined(b) } else { undefined_result(b) }
        } else {
            let valid = b.bin(Binary::ULe, count, lit(count.width(), 16));
            b.conditional(valid, defined, undefined_result)
        }
    };
    match count {
        Val::Imm(_, 0) => zero_count(b),
        Val::Imm(..) => active(b),
        Val::Ssa(..) => {
            let zero = b.bin(Binary::Eq, count, lit(count.width(), 0));
            b.conditional(zero, zero_count, active)
        }
    }
}

fn exchange(b: &mut Builder, i: &Instruction) -> Result<(), String> {
    let w = integer(i, 0)?;
    let dst = b.operand(i, 0, w)?;
    let src = b.operand(i, 1, w)?;
    let mem = i.op0_kind() == OpKind::Memory;
    match i.mnemonic() {
        M::Xchg => {
            b.store(i, 0, src)?;
            b.store(i, 1, dst)?;
        }
        M::Xadd => {
            let [result, cf, of] = b.carry(false, dst, src, lit(Width::B1, 0));
            if mem {
                b.store(i, 0, result)?;
                b.store(i, 1, dst)?;
            } else {
                // If both operands alias, their sum is the final register value.
                b.store(i, 1, dst)?;
                b.store(i, 0, result)?;
            }
            b.write(CF, cf);
            b.write(OF, of);
            write_af(b, dst, src, result);
            write_szp(b, result);
        }
        M::Cmpxchg => {
            let acc = accumulators(w).0;
            let old = b.gpr(acc)?;
            let [difference, cf, of] = b.carry(true, old, dst, lit(Width::B1, 0));
            let equal = b.bin(Binary::Eq, difference, lit(w, 0));
            b.conditional(equal, |b| b.store(i, 0, src), |b| {
                if mem {
                    // The memory destination gets a write cycle even on failure.
                    b.store(i, 0, dst)?;
                }
                b.store_register(acc, dst)
            })?;
            b.write(CF, cf);
            b.write(OF, of);
            write_af(b, old, dst, difference);
            write_szp(b, difference);
        }
        _ => unreachable!("exchange mnemonic"),
    }
    Ok(())
}

/// 128-bit compare-and-exchange (`CMPXCHG16B` / `LOCK CMPXCHG16B`), scoped to
/// the single-threaded memory model with x86-64's architectural 16-byte alignment check.
fn cmpxchg16b(b: &mut Builder, i: &Instruction) -> Result<(), String> {
    if i.code() != Code::Cmpxchg16b_m128 {
        return Err("unsupported cmpxchg16b encoding".into());
    }
    b.require_aligned_xmm(i)?;
    let w128 = Width::new(128).expect("128-bit CAS width");
    let mem = b.operand(i, 0, w128)?;
    let rax = b.gpr(R::RAX)?;
    let rdx = b.gpr(R::RDX)?;
    let rbx = b.gpr(R::RBX)?;
    let rcx = b.gpr(R::RCX)?;
    let expected = b.concat(rdx, rax);
    let replacement = b.concat(rcx, rbx);
    let equal = b.bin(Binary::Eq, mem, expected);
    b.conditional(
        equal,
        |b| b.store(i, 0, replacement),
        |b| {
            // SDM: write cycle still occurs on mismatch.
            b.store(i, 0, mem)?;
            let lo = b.extract(mem, 0, Width::B64);
            let hi = b.extract(mem, 64, Width::B64);
            b.store_register(R::RAX, lo)?;
            b.store_register(R::RDX, hi)
        },
    )?;
    b.write(ZF, equal);
    Ok(())
}

/// SSE4.2 `CRC32` (CRC32C Castagnoli, bit-reflected polynomial `0x82F6_3B78`).
fn crc32(b: &mut Builder, i: &Instruction) -> Result<(), String> {
    let (dst_w, src_w) = match i.code() {
        Code::Crc32_r32_rm8 => (Width::B32, Width::B8),
        Code::Crc32_r64_rm8 => (Width::B64, Width::B8),
        Code::Crc32_r32_rm16 => (Width::B32, Width::B16),
        Code::Crc32_r32_rm32 => (Width::B32, Width::B32),
        Code::Crc32_r64_rm64 => (Width::B64, Width::B64),
        _ => return Err("unsupported crc32 encoding".into()),
    };
    let dst = b.operand(i, 0, dst_w)?;
    let src = b.operand(i, 1, src_w)?;
    let mut acc = b.extract(dst, 0, Width::B32);
    let poly = lit(Width::B32, 0x82f6_3b78);
    let nbytes = src_w.bits() / 8;
    for byte_idx in 0..nbytes {
        let byte = b.extract(src, byte_idx * 8, Width::B8);
        let byte32 = b.extend(byte, Width::B32, false);
        acc = b.bin(Binary::Xor, acc, byte32);
        for _ in 0..8 {
            let lsb = b.extract(acc, 0, Width::B1);
            let shifted = b.bin(Binary::LShr, acc, lit(Width::B32, 1));
            let xored = b.bin(Binary::Xor, shifted, poly);
            acc = b.emit(Op::Select, Width::B32, &[lsb, xored, shifted]);
        }
    }
    let out = b.extend(acc, dst_w, false);
    b.store(i, 0, out)
}
