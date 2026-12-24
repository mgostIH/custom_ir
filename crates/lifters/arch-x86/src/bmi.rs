//! VEX-encoded GPR-only BMI1 and BMI2 instructions.
//!
//! Strictly gated by an exact `iced_x86::Code` allowlist: NEVER touches XMM/YMM
//! vector state and NEVER admits VEX vector instructions (those wait for Round 73's
//! split `ymm0h..15h` register bank).

use crate::{
    AF, CF, OF, PF, SF, ZF,
    build::{Builder, Val, lit},
    scalar::{integer, msb, undefined_flags},
};
use iced_x86::{Code, Instruction, Register as R};
use ir_core::ast::*;

fn write_undefined(b: &mut Builder, input: Val, flags: &[RegId]) {
    for &flag in flags {
        let bit = match flag {
            CF => 0,
            PF => 2,
            AF => 4,
            ZF => 6,
            SF => 7,
            OF => 11,
            _ => unreachable!("status flag"),
        };
        let value = b.extract(input, bit, Width::B1);
        b.write(flag, value);
    }
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for VEX-encoded GPR-only BMI1/BMI2"
)]
pub(crate) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    match i.code() {
        VEX_Andn_r32_r32_rm32 | VEX_Andn_r64_r64_rm64 => {
            let w = integer(i, 0)?;
            let src1 = b.operand(i, 1, w)?;
            let src2 = b.operand(i, 2, w)?;
            let not_src1 = b.un(Unary::Not, src1);
            let res = b.bin(Binary::And, not_src1, src2);
            let flags = undefined_flags(b);
            b.store(i, 0, res)?;
            let sf = msb(b, res);
            let zf = b.bin(Binary::Eq, res, lit(w, 0));
            b.write(SF, sf);
            b.write(ZF, zf);
            b.write(CF, lit(Width::B1, 0));
            b.write(OF, lit(Width::B1, 0));
            write_undefined(b, flags, &[AF, PF]);
            Ok(true)
        }
        VEX_Bextr_r32_rm32_r32 | VEX_Bextr_r64_rm64_r64 => {
            let w = integer(i, 0)?;
            let src1 = b.operand(i, 1, w)?;
            let ctrl = b.operand(i, 2, w)?;
            let start8 = b.extract(ctrl, 0, Width::B8);
            let len8 = b.extract(ctrl, 8, Width::B8);
            let w_bits = u64::from(w.bits());
            let start_ok = b.bin(Binary::ULt, start8, lit(Width::B8, w_bits));
            let start_w = b.extend(start8, w, false);
            let shifted_raw = b.bin(Binary::LShr, src1, start_w);
            let shifted = b.emit(Op::Select, w, &[start_ok, shifted_raw, lit(w, 0)]);

            let len_lt_w = b.bin(Binary::ULt, len8, lit(Width::B8, w_bits));
            let len_w = b.extend(len8, w, false);
            let one_shl_len = b.bin(Binary::Shl, lit(w, 1), len_w);
            let partial_mask = b.bin(Binary::Sub, one_shl_len, lit(w, 1));
            let mask = b.emit(Op::Select, w, &[len_lt_w, partial_mask, lit(w, u64::MAX)]);
            let res = b.bin(Binary::And, shifted, mask);

            let flags = undefined_flags(b);
            b.store(i, 0, res)?;
            let zf = b.bin(Binary::Eq, res, lit(w, 0));
            b.write(ZF, zf);
            b.write(CF, lit(Width::B1, 0));
            b.write(OF, lit(Width::B1, 0));
            write_undefined(b, flags, &[AF, PF, SF]);
            Ok(true)
        }
        VEX_Blsi_r32_rm32 | VEX_Blsi_r64_rm64 => {
            let w = integer(i, 0)?;
            let src = b.operand(i, 1, w)?;
            let neg = b.un(Unary::Neg, src);
            let res = b.bin(Binary::And, neg, src);
            let flags = undefined_flags(b);
            b.store(i, 0, res)?;
            let sf = msb(b, res);
            let zf = b.bin(Binary::Eq, res, lit(w, 0));
            let cf = b.bin(Binary::Ne, src, lit(w, 0));
            b.write(SF, sf);
            b.write(ZF, zf);
            b.write(CF, cf);
            b.write(OF, lit(Width::B1, 0));
            write_undefined(b, flags, &[AF, PF]);
            Ok(true)
        }
        VEX_Blsmsk_r32_rm32 | VEX_Blsmsk_r64_rm64 => {
            let w = integer(i, 0)?;
            let src = b.operand(i, 1, w)?;
            let dec = b.bin(Binary::Sub, src, lit(w, 1));
            let res = b.bin(Binary::Xor, dec, src);
            let flags = undefined_flags(b);
            b.store(i, 0, res)?;
            let sf = msb(b, res);
            let cf = b.bin(Binary::Eq, src, lit(w, 0));
            b.write(SF, sf);
            b.write(ZF, lit(Width::B1, 0));
            b.write(CF, cf);
            b.write(OF, lit(Width::B1, 0));
            write_undefined(b, flags, &[AF, PF]);
            Ok(true)
        }
        VEX_Blsr_r32_rm32 | VEX_Blsr_r64_rm64 => {
            let w = integer(i, 0)?;
            let src = b.operand(i, 1, w)?;
            let dec = b.bin(Binary::Sub, src, lit(w, 1));
            let res = b.bin(Binary::And, dec, src);
            let flags = undefined_flags(b);
            b.store(i, 0, res)?;
            let sf = msb(b, res);
            let zf = b.bin(Binary::Eq, res, lit(w, 0));
            let cf = b.bin(Binary::Eq, src, lit(w, 0));
            b.write(SF, sf);
            b.write(ZF, zf);
            b.write(CF, cf);
            b.write(OF, lit(Width::B1, 0));
            write_undefined(b, flags, &[AF, PF]);
            Ok(true)
        }
        VEX_Bzhi_r32_rm32_r32 | VEX_Bzhi_r64_rm64_r64 => {
            let w = integer(i, 0)?;
            let src1 = b.operand(i, 1, w)?;
            let src2 = b.operand(i, 2, w)?;
            let idx8 = b.extract(src2, 0, Width::B8);
            let w_bits = u64::from(w.bits());
            let saturated = b.bin(Binary::ULe, lit(Width::B8, w_bits), idx8);
            let idx_w = b.extend(idx8, w, false);
            let bit = b.bin(Binary::Shl, lit(w, 1), idx_w);
            let mask = b.bin(Binary::Sub, bit, lit(w, 1));
            let masked = b.bin(Binary::And, src1, mask);
            let res = b.emit(Op::Select, w, &[saturated, src1, masked]);
            let flags = undefined_flags(b);
            b.store(i, 0, res)?;
            let sf = msb(b, res);
            let zf = b.bin(Binary::Eq, res, lit(w, 0));
            b.write(SF, sf);
            b.write(ZF, zf);
            b.write(CF, saturated);
            b.write(OF, lit(Width::B1, 0));
            write_undefined(b, flags, &[AF, PF]);
            Ok(true)
        }
        VEX_Mulx_r32_r32_rm32 | VEX_Mulx_r64_r64_rm64 => {
            let w = integer(i, 0)?;
            let wide = Width::new(2 * w.bits()).expect("double integer width");
            let implicit_rdx = if w == Width::B64 { R::RDX } else { R::EDX };
            let lhs = b.gpr(implicit_rdx)?;
            let rhs = b.operand(i, 2, w)?;
            let lhs_wide = b.extend(lhs, wide, false);
            let rhs_wide = b.extend(rhs, wide, false);
            let prod = b.bin(Binary::Mul, lhs_wide, rhs_wide);
            let lo = b.extract(prod, 0, w);
            let hi = b.extract(prod, w.bits(), w);
            // SDM: if dest_hi (op0) and dest_lo (op1) name the same register,
            // the high half wins. Write op1 first, then op0.
            b.store(i, 1, lo)?;
            b.store(i, 0, hi)?;
            Ok(true)
        }
        VEX_Rorx_r32_rm32_imm8 | VEX_Rorx_r64_rm64_imm8 => {
            let w = integer(i, 0)?;
            let src = b.operand(i, 1, w)?;
            let mask = u64::from(w.bits() - 1);
            let count = lit(w, u64::from(i.immediate8()) & mask);
            let res = b.bin(Binary::Ror, src, count);
            b.store(i, 0, res)?;
            Ok(true)
        }
        VEX_Shlx_r32_rm32_r32
        | VEX_Shlx_r64_rm64_r64
        | VEX_Shrx_r32_rm32_r32
        | VEX_Shrx_r64_rm64_r64
        | VEX_Sarx_r32_rm32_r32
        | VEX_Sarx_r64_rm64_r64 => {
            let w = integer(i, 0)?;
            let src1 = b.operand(i, 1, w)?;
            let src2 = b.operand(i, 2, w)?;
            let count = b.bin(Binary::And, src2, lit(w, u64::from(w.bits() - 1)));
            let op = match i.code() {
                VEX_Shlx_r32_rm32_r32 | VEX_Shlx_r64_rm64_r64 => Binary::Shl,
                VEX_Shrx_r32_rm32_r32 | VEX_Shrx_r64_rm64_r64 => Binary::LShr,
                _ => Binary::AShr,
            };
            let res = b.bin(op, src1, count);
            b.store(i, 0, res)?;
            Ok(true)
        }
        VEX_Pdep_r32_r32_rm32 | VEX_Pdep_r64_r64_rm64 => {
            let w = integer(i, 0)?;
            let src = b.operand(i, 1, w)?;
            let mask = b.operand(i, 2, w)?;
            let mut res = lit(w, 0);
            let mut src_rem = src;
            for bit in 0..w.bits() {
                let m_bit = b.extract(mask, bit, Width::B1);
                let s_bit = b.extract(src_rem, 0, Width::B1);
                let both = b.bin(Binary::And, m_bit, s_bit);
                let placed = b.emit(Op::Select, w, &[both, lit(w, 1u64 << bit), lit(w, 0)]);
                res = b.bin(Binary::Or, res, placed);
                if bit + 1 < w.bits() {
                    let shifted = b.bin(Binary::LShr, src_rem, lit(w, 1));
                    src_rem = b.emit(Op::Select, w, &[m_bit, shifted, src_rem]);
                }
            }
            b.store(i, 0, res)?;
            Ok(true)
        }
        VEX_Pext_r32_r32_rm32 | VEX_Pext_r64_r64_rm64 => {
            let w = integer(i, 0)?;
            let src = b.operand(i, 1, w)?;
            let mask = b.operand(i, 2, w)?;
            let mut res = lit(w, 0);
            for bit in (0..w.bits()).rev() {
                let m_bit = b.extract(mask, bit, Width::B1);
                let s_bit = b.extract(src, bit, Width::B1);
                let s_ext = b.extend(s_bit, w, false);
                let shl = b.bin(Binary::Shl, res, lit(w, 1));
                let pushed = b.bin(Binary::Or, shl, s_ext);
                res = b.emit(Op::Select, w, &[m_bit, pushed, res]);
            }
            b.store(i, 0, res)?;
            Ok(true)
        }
        _ => Ok(false),
    }
}
