#![allow(
    clippy::wildcard_enum_match_arm,
    reason = "each packed instruction family consumes a small subset of iced-x86 mnemonics"
)]

use crate::{
    build::{Builder, Val, lit, width_of},
    simd::{XMM_WIDTH, packed_source},
};
use iced_x86::{Instruction, Mnemonic as M, OpKind};
use ir_core::ast::*;

pub(super) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use M::*;
    let m = i.mnemonic();
    if !(i.op0_register().is_xmm() || i.op1_register().is_xmm()) {
        return Ok(false);
    }
    let result = match m {
        Pmovmskb | Movmskps | Movmskpd => {
            let lane = match m { Pmovmskb => Width::B8, Movmskps => Width::B32, _ => Width::B64 };
            let src = b.operand(i, 1, XMM_WIDTH)?;
            let mask = lanes(b, 128 / lane.bits(), |b, n| {
                b.extract(src, (n + 1) * lane.bits() - 1, Width::B1)
            });
            b.extend(mask, width_of(i, 0)?, false)
        }
        Pinsrw => {
            let index = u16::from(i.immediate8() & 7);
            let dst = b.operand(i, 0, XMM_WIDTH)?;
            let src = b.operand(i, 1, width_of(i, 1)?)?;
            let src = b.extract(src, 0, Width::B16);
            let mut result = src;
            if index != 0 {
                let width = Width::new(index * 16).expect("lanes below index");
                let low = b.extract(dst, 0, width);
                result = b.concat(result, low);
            }
            if index != 7 {
                let width = Width::new((7 - index) * 16).expect("lanes above index");
                let high = b.extract(dst, (index + 1) * 16, width);
                result = b.concat(high, result);
            }
            result
        }
        Pextrw => {
            let src = b.operand(i, 1, XMM_WIDTH)?;
            let value = lane(b, src, Width::B16, u16::from(i.immediate8() & 7));
            b.extend(value, width_of(i, 0)?, false)
        }
        Pshufd | Pshuflw | Pshufhw | Shufps | Shufpd => shuffle(b, i)?,
        Punpcklbw | Punpcklwd | Punpckldq | Punpcklqdq | Punpckhbw | Punpckhwd | Punpckhdq
        | Punpckhqdq | Unpcklps | Unpcklpd | Unpckhps | Unpckhpd => interleave(b, i)?,
        Psrlw | Psrld | Psrlq | Psllw | Pslld | Psllq | Psraw | Psrad | Psrldq | Pslldq => {
            packed_shift(b, i)?
        }
        Pmuludq => {
            let (dst, src) = operands(b, i)?;
            lanes(b, 2, |b, n| {
                let lhs = lane(b, dst, Width::B32, 2 * n);
                let rhs = lane(b, src, Width::B32, 2 * n);
                let lhs = b.extend(lhs, Width::B64, false);
                let rhs = b.extend(rhs, Width::B64, false);
                b.bin(Binary::Mul, lhs, rhs)
            })
        }
        Packuswb | Packsswb | Packssdw => pack(b, i)?,
        Pcmpeqb | Pcmpeqw | Pcmpeqd | Pcmpgtb | Pcmpgtw | Pcmpgtd | Pminub | Pmaxub | Pminsw
        | Pmaxsw | Paddusb | Paddusw | Psubusb | Psubusw | Pavgb | Pavgw => lane_arithmetic(b, i)?,
        _ => return Ok(false),
    };
    b.store(i, 0, result)?;
    Ok(true)
}

fn operands(b: &mut Builder, i: &Instruction) -> Result<(Val, Val), String> {
    let dst = b.operand(i, 0, XMM_WIDTH)?;
    let src = if i.op0_register() == i.op1_register() { dst } else { packed_source(b, i)? };
    Ok((dst, src))
}

fn lane(b: &mut Builder, v: Val, w: Width, n: u16) -> Val {
    b.extract(v, w.bits() * n, w)
}

fn lanes(b: &mut Builder, count: u16, mut each: impl FnMut(&mut Builder, u16) -> Val) -> Val {
    let mut result = each(b, count - 1);
    for n in (0..count - 1).rev() {
        let next = each(b, n);
        result = b.concat(result, next);
    }
    result
}

fn shuffle(b: &mut Builder, i: &Instruction) -> Result<Val, String> {
    use M::*;
    let imm = u16::from(i.immediate8());
    Ok(match i.mnemonic() {
        Pshufd => {
            let src = packed_source(b, i)?;
            lanes(b, 4, |b, n| lane(b, src, Width::B32, (imm >> (2 * n)) & 3))
        }
        Pshuflw | Pshufhw => {
            let src = packed_source(b, i)?;
            let high = i.mnemonic() == Pshufhw;
            let base = if high { 4 } else { 0 };
            let shuffled = lanes(b, 4, |b, n| lane(b, src, Width::B16, base + ((imm >> (2 * n)) & 3)));
            let fixed = lane(b, src, Width::B64, u16::from(!high));
            if high { b.concat(shuffled, fixed) } else { b.concat(fixed, shuffled) }
        }
        Shufps => {
            let (dst, src) = operands(b, i)?;
            lanes(b, 4, |b, n| lane(b, if n < 2 { dst } else { src }, Width::B32, (imm >> (2 * n)) & 3))
        }
        Shufpd => {
            let (dst, src) = operands(b, i)?;
            let low = lane(b, dst, Width::B64, imm & 1);
            let high = lane(b, src, Width::B64, (imm >> 1) & 1);
            b.concat(high, low)
        }
        _ => unreachable!("shuffle mnemonic"),
    })
}

fn interleave(b: &mut Builder, i: &Instruction) -> Result<Val, String> {
    use M::*;
    let (w, high) = match i.mnemonic() {
        Punpcklbw => (Width::B8, false),
        Punpckhbw => (Width::B8, true),
        Punpcklwd => (Width::B16, false),
        Punpckhwd => (Width::B16, true),
        Punpckldq | Unpcklps => (Width::B32, false),
        Punpckhdq | Unpckhps => (Width::B32, true),
        Punpcklqdq | Unpcklpd => (Width::B64, false),
        _ => (Width::B64, true),
    };
    let (dst, src) = operands(b, i)?;
    let base = if high { 64 / w.bits() } else { 0 };
    Ok(lanes(b, 128 / w.bits(), |b, n| lane(b, if n % 2 == 0 { dst } else { src }, w, base + n / 2)))
}

fn packed_shift(b: &mut Builder, i: &Instruction) -> Result<Val, String> {
    use M::*;
    let m = i.mnemonic();
    let dst = b.operand(i, 0, XMM_WIDTH)?;
    if matches!(m, Pslldq | Psrldq) {
        let op = if m == Pslldq { Binary::Shl } else { Binary::LShr };
        return Ok(b.bin(op, dst, lit(XMM_WIDTH, 8 * u64::from(i.immediate8()))));
    }
    let w = match m {
        Psllw | Psrlw | Psraw => Width::B16,
        Pslld | Psrld | Psrad => Width::B32,
        _ => Width::B64,
    };
    let op = match m {
        Psllw | Pslld | Psllq => Binary::Shl,
        Psraw | Psrad => Binary::AShr,
        _ => Binary::LShr,
    };
    let count = if i.op1_kind() == OpKind::Immediate8 {
        lit(w, u64::from(i.immediate8()))
    } else {
        let src = if i.op0_register() == i.op1_register() { dst } else { packed_source(b, i)? };
        let count = lane(b, src, Width::B64, 0);
        if w == Width::B64 {
            count
        } else {
            // Clamp before narrowing; the full low qword is the unsigned count.
            let limit = lit(Width::B64, w.bits().into());
            let small = b.bin(Binary::ULt, count, limit);
            let count = lane(b, count, w, 0);
            b.emit(Op::Select, w, &[small, count, lit(w, w.bits().into())])
        }
    };
    Ok(lanes(b, 128 / w.bits(), |b, n| {
        let val = lane(b, dst, w, n);
        b.bin(op, val, count)
    }))
}

fn pack(b: &mut Builder, i: &Instruction) -> Result<Val, String> {
    let (src_w, dst_w) = if i.mnemonic() == M::Packssdw {
        (Width::B32, Width::B16)
    } else {
        (Width::B16, Width::B8)
    };
    let (dst, src) = operands(b, i)?;
    let unsigned = i.mnemonic() == M::Packuswb;
    let sign_bit = 1u64 << (dst_w.bits() - 1);
    let min = if unsigned { 0 } else { sign_bit.wrapping_neg() };
    let max = if unsigned { 2 * sign_bit - 1 } else { sign_bit - 1 };
    let per_input = 128 / src_w.bits();
    Ok(lanes(b, 2 * per_input, |b, n| {
        let val = lane(b, if n < per_input { dst } else { src }, src_w, n % per_input);
        let below = b.bin(Binary::SLt, val, lit(src_w, min));
        let above = b.bin(Binary::SLt, lit(src_w, max), val);
        let val = b.extract(val, 0, dst_w);
        let val = b.emit(Op::Select, dst_w, &[below, lit(dst_w, min), val]);
        b.emit(Op::Select, dst_w, &[above, lit(dst_w, max), val])
    }))
}

fn lane_arithmetic(b: &mut Builder, i: &Instruction) -> Result<Val, String> {
    use M::*;
    let m = i.mnemonic();
    let w = match m {
        Pcmpeqb | Pcmpgtb | Pminub | Pmaxub | Paddusb | Psubusb | Pavgb => Width::B8,
        Pcmpeqd | Pcmpgtd => Width::B32,
        _ => Width::B16,
    };
    let (dst, src) = operands(b, i)?;
    let zero = lit(w, 0);
    let ones = lit(w, u64::MAX);
    Ok(lanes(b, 128 / w.bits(), |b, n| {
        let lhs = lane(b, dst, w, n);
        let rhs = lane(b, src, w, n);
        match m {
            Pcmpeqb | Pcmpeqw | Pcmpeqd | Pcmpgtb | Pcmpgtw | Pcmpgtd => {
                let op = if matches!(m, Pcmpgtb | Pcmpgtw | Pcmpgtd) { Binary::SLt } else { Binary::Eq };
                let yes = b.bin(op, rhs, lhs);
                b.extend(yes, w, true)
            }
            Pminub | Pmaxub | Pminsw | Pmaxsw => {
                let op = if matches!(m, Pminsw | Pmaxsw) { Binary::SLt } else { Binary::ULt };
                let less = b.bin(op, lhs, rhs);
                let (yes, no) = if matches!(m, Pminub | Pminsw) { (lhs, rhs) } else { (rhs, lhs) };
                b.emit(Op::Select, w, &[less, yes, no])
            }
            Paddusb | Paddusw | Psubusb | Psubusw => {
                let sub = matches!(m, Psubusb | Psubusw);
                let [val, carry, _] = b.carry(sub, lhs, rhs, lit(Width::B1, 0));
                b.emit(Op::Select, w, &[carry, if sub { zero } else { ones }, val])
            }
            _ => {
                // Rounded average (a+b+1)>>1; one extra bit prevents overflow.
                let wide = Width::new(w.bits() + 1).expect("average width");
                let lhs = b.extend(lhs, wide, false);
                let rhs = b.extend(rhs, wide, false);
                let sum = b.bin(Binary::Add, lhs, rhs);
                let rounded = b.bin(Binary::Add, sum, lit(wide, 1));
                b.extract(rounded, 1, w)
            }
        }
    }))
}
