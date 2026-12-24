use crate::{
    build::Builder,
    vector::{VectorDesc, XMM_WIDTH, capture_binary, read_src, upper, write_dst},
};
use iced_x86::{Code, Instruction, OpKind};
use ir_core::ast::*;

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for legacy SSE moves and bitwise/add/sub ops"
)]
pub(crate) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    if moves(b, i)? || crate::packed::lift(b, i)? || crate::float::lift(b, i)? {
        return Ok(true);
    }
    let (op, invert_dst) = match i.code() {
        Code::Pxor_xmm_xmmm128 | Code::Xorps_xmm_xmmm128 | Code::Xorpd_xmm_xmmm128 => {
            (Op::Binary(Binary::Xor), false)
        }
        Code::Por_xmm_xmmm128 | Code::Orps_xmm_xmmm128 | Code::Orpd_xmm_xmmm128 => {
            (Op::Binary(Binary::Or), false)
        }
        Code::Pand_xmm_xmmm128 | Code::Andps_xmm_xmmm128 | Code::Andpd_xmm_xmmm128 => {
            (Op::Binary(Binary::And), false)
        }
        Code::Pandn_xmm_xmmm128 | Code::Andnps_xmm_xmmm128 | Code::Andnpd_xmm_xmmm128 => {
            (Op::Binary(Binary::And), true)
        }
        Code::Paddb_xmm_xmmm128 => (packed(Width::B8, Binary::Add), false),
        Code::Paddw_xmm_xmmm128 => (packed(Width::B16, Binary::Add), false),
        Code::Paddd_xmm_xmmm128 => (packed(Width::B32, Binary::Add), false),
        Code::Paddq_xmm_xmmm128 => (packed(Width::B64, Binary::Add), false),
        Code::Psubb_xmm_xmmm128 => (packed(Width::B8, Binary::Sub), false),
        Code::Psubw_xmm_xmmm128 => (packed(Width::B16, Binary::Sub), false),
        Code::Psubd_xmm_xmmm128 => (packed(Width::B32, Binary::Sub), false),
        Code::Psubq_xmm_xmmm128 => (packed(Width::B64, Binary::Sub), false),
        _ => return Ok(false),
    };
    let desc = VectorDesc::legacy128(true);
    let (dst, src) = capture_binary(b, i, desc)?;
    let lhs = if invert_dst { b.un(Unary::Not, dst) } else { dst };
    let value = b.emit(op, desc.width(), &[lhs, src]);
    write_dst(b, i, desc, value)?;
    Ok(true)
}

pub(crate) fn lift_vex(_b: &mut Builder, _i: &Instruction) -> Result<bool, String> {
    // Populated in Phase 73.3 once the 32-byte AVX differential oracle lands.
    Ok(false)
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for legacy SSE moves and streaming stores"
)]
fn moves(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    match i.code() {
        // 128-bit unaligned loads/stores/register copies
        Movups_xmm_xmmm128
        | Movups_xmmm128_xmm
        | Movupd_xmm_xmmm128
        | Movupd_xmmm128_xmm
        | Movdqu_xmm_xmmm128
        | Movdqu_xmmm128_xmm
        | Lddqu_xmm_m128 => {
            let desc = VectorDesc::legacy128(false);
            let value = read_src(b, i, 1, desc)?;
            write_dst(b, i, desc, value)?;
            Ok(true)
        }
        // 128-bit 16-byte-aligned loads/stores/register copies (including streaming stores)
        Movaps_xmm_xmmm128
        | Movaps_xmmm128_xmm
        | Movapd_xmm_xmmm128
        | Movapd_xmmm128_xmm
        | Movdqa_xmm_xmmm128
        | Movdqa_xmmm128_xmm
        | Movntdq_m128_xmm
        | Movntps_m128_xmm
        | Movntpd_m128_xmm => {
            let desc = VectorDesc::legacy128(true);
            let value = read_src(b, i, 1, desc)?;
            write_dst(b, i, desc, value)?;
            Ok(true)
        }
        // Scalar non-temporal GPR stores (single-threaded memory model: regular unaligned store)
        Movnti_m32_r32 => {
            let v = b.operand(i, 1, Width::B32)?;
            b.store(i, 0, v)?;
            Ok(true)
        }
        Movnti_m64_r64 => {
            let v = b.operand(i, 1, Width::B64)?;
            b.store(i, 0, v)?;
            Ok(true)
        }
        // 32/64-bit moves and partial-register merges
        Movd_xmm_rm32
        | Movd_rm32_xmm
        | Movq_xmm_rm64
        | Movq_rm64_xmm
        | Movq_xmm_xmmm64
        | Movq_xmmm64_xmm
        | Movss_xmm_xmmm32
        | Movss_xmmm32_xmm
        | Movsd_xmm_xmmm64
        | Movsd_xmmm64_xmm
        | Movhps_xmm_m64
        | Movhps_m64_xmm
        | Movhpd_xmm_m64
        | Movhpd_m64_xmm
        | Movlps_xmm_m64
        | Movlps_m64_xmm
        | Movlpd_xmm_m64
        | Movlpd_m64_xmm
        | Movlhps_xmm_xmm
        | Movhlps_xmm_xmm => {
            let code = i.code();
            let dst_xmm = i.op0_kind() == OpKind::Register && i.op0_register().is_xmm();
            let src_xmm = i.op1_kind() == OpKind::Register && i.op1_register().is_xmm();
            let width = if matches!(
                code,
                Movd_xmm_rm32 | Movd_rm32_xmm | Movss_xmm_xmmm32 | Movss_xmmm32_xmm
            ) {
                Width::B32
            } else {
                Width::B64
            };
            let src_high = matches!(
                code,
                Movhps_m64_xmm | Movhpd_m64_xmm | Movhlps_xmm_xmm
            );
            let src = if src_xmm {
                let reg = b.operand(i, 1, XMM_WIDTH)?;
                b.extract(reg, if src_high { 64 } else { 0 }, width)
            } else {
                b.operand(i, 1, width)?
            };
            let merge_high = matches!(code, Movhps_xmm_m64 | Movhpd_xmm_m64 | Movlhps_xmm_xmm);
            let merge_low = (matches!(
                code,
                Movss_xmm_xmmm32 | Movss_xmmm32_xmm | Movsd_xmm_xmmm64 | Movsd_xmmm64_xmm
            ) && src_xmm)
                || matches!(code, Movlps_xmm_m64 | Movlpd_xmm_m64 | Movhlps_xmm_xmm);
            let value = if !dst_xmm {
                src
            } else if merge_high {
                let dst = b.operand(i, 0, XMM_WIDTH)?;
                let low = b.extract(dst, 0, Width::B64);
                b.concat(src, low)
            } else if merge_low {
                let dst = b.operand(i, 0, XMM_WIDTH)?;
                let hi = upper(b, dst, width);
                b.concat(hi, src)
            } else {
                b.emit(Op::ZExt(XMM_WIDTH), XMM_WIDTH, &[src])
            };
            if dst_xmm {
                write_dst(b, i, VectorDesc::legacy128(false), value)?;
            } else {
                b.store(i, 0, value)?;
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

pub(crate) fn packed(lane: Width, op: Binary) -> Op {
    Op::LaneMap { lane, op }
}
