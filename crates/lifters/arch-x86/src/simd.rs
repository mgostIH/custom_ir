use crate::build::{Builder, Val};
use iced_x86::{Instruction, Mnemonic, OpKind};
use ir_core::ast::*;

pub(super) const XMM_WIDTH: Width = Width::new(128).expect("positive XMM width");

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "only the documented SSE2 subset dispatches here"
)]
pub(crate) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    if moves(b, i)? || crate::packed::lift(b, i)? || crate::float::lift(b, i)? {
        return Ok(true);
    }
    // Only legacy XMM forms are admitted here, never MMX.
    if i.op_count() != 2
        || i.op0_kind() != OpKind::Register
        || !xmm_or_mem(i, 1)
        || !i.op0_register().is_xmm()
    {
        return Ok(false);
    }

    use Mnemonic::*;
    let op = match i.mnemonic() {
        Pxor | Xorps | Xorpd => Op::Binary(Binary::Xor),
        Por | Orps | Orpd => Op::Binary(Binary::Or),
        Pand | Andps | Andpd | Andnps | Andnpd | Pandn => Op::Binary(Binary::And),
        Paddb => packed(Width::B8, Binary::Add),
        Paddw => packed(Width::B16, Binary::Add),
        Paddd => packed(Width::B32, Binary::Add),
        Paddq => packed(Width::B64, Binary::Add),
        Psubb => packed(Width::B8, Binary::Sub),
        Psubw => packed(Width::B16, Binary::Sub),
        Psubd => packed(Width::B32, Binary::Sub),
        Psubq => packed(Width::B64, Binary::Sub),
        _ => return Ok(false),
    };
    let src = if i.op0_register() == i.op1_register() {
        None
    } else {
        Some(packed_source(b, i)?)
    };
    let dst = b.operand(i, 0, XMM_WIDTH)?;
    let src = src.unwrap_or(dst);
    let dst = if matches!(i.mnemonic(), Andnps | Andnpd | Pandn) {
        b.un(Unary::Not, dst)
    } else {
        dst
    };
    let value = b.emit(op, XMM_WIDTH, &[dst, src]);
    b.store(i, 0, value)?;
    Ok(true)
}

fn xmm_or_mem(i: &Instruction, n: u32) -> bool {
    i.op_kind(n) == OpKind::Memory || i.op_register(n).is_xmm()
}

pub(super) fn packed_source(b: &mut Builder, i: &Instruction) -> Result<Val, String> {
    if i.op1_kind() == OpKind::Memory {
        b.require_aligned_xmm(i)?;
    }
    b.operand(i, 1, XMM_WIDTH)
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "only legacy SIMD move mnemonics dispatch here"
)]
fn moves(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Mnemonic::*;
    let m = i.mnemonic();
    if i.op_count() != 2 || !(i.op0_register().is_xmm() || i.op1_register().is_xmm()) {
        return Ok(false);
    }
    let dst_xmm = i.op0_register().is_xmm();
    let src_xmm = i.op1_register().is_xmm();
    let value = match m {
        Movups | Movupd | Movdqu | Movaps | Movapd | Movdqa => {
            if !(dst_xmm && src_xmm) && matches!(m, Movaps | Movapd | Movdqa) {
                b.require_aligned_xmm(i)?;
            }
            b.operand(i, 1, XMM_WIDTH)?
        }
        Movd | Movq | Movss | Movsd | Movhps | Movhpd | Movlps | Movlpd | Movlhps | Movhlps => {
            let width = if matches!(m, Movd | Movss) { Width::B32 } else { Width::B64 };
            let src_high = matches!(m, Movhps | Movhpd | Movhlps);
            let src = if src_xmm {
                let src = b.operand(i, 1, XMM_WIDTH)?;
                b.extract(src, if src_high { 64 } else { 0 }, width)
            } else {
                b.operand(i, 1, width)?
            };
            let merge = (matches!(m, Movss | Movsd) && src_xmm)
                || matches!(m, Movhps | Movhpd | Movlps | Movlpd | Movlhps | Movhlps);
            if !dst_xmm {
                src
            } else if merge {
                let dst = b.operand(i, 0, XMM_WIDTH)?;
                if matches!(m, Movhps | Movhpd | Movlhps) {
                    let low = b.extract(dst, 0, Width::B64);
                    b.concat(src, low)
                } else {
                    let upper = upper(b, dst, width);
                    b.concat(upper, src)
                }
            } else {
                b.emit(Op::ZExt(XMM_WIDTH), XMM_WIDTH, &[src])
            }
        }
        _ => return Ok(false),
    };
    b.store(i, 0, value)?;
    Ok(true)
}

pub(super) fn upper(b: &mut Builder, dst: Val, width: Width) -> Val {
    let upper_width = Width::new(XMM_WIDTH.bits() - width.bits()).expect("scalar leaves upper bits");
    b.extract(dst, width.bits(), upper_width)
}

fn packed(lane: Width, op: Binary) -> Op {
    Op::LaneMap { lane, op }
}

