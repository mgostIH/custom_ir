//! Unified VEX.128 and VEX.256 AVX, AVX2, and FMA3 lifter.
//!
//! Strictly gated by exact `iced_x86::Code` allowlists:
//! - VEX.128 register writes zero `ymmNh` via `VectorDesc::vex128*`.
//! - VEX.256 register writes split into `xmmN` + `ymmNh` via `VectorDesc::vex256*`.
//! - Memory stores touch zero upper registers.
//! - Only `vmovaps`/`vmovapd`/`vmovdqa`/`vmovnt*` enforce 16B/32B alignment;
//!   VEX ALU/FP/shuffle/FMA memory operands are unaligned per the Intel/AMD SDM.
//! - `LaneScope::Per128` vs `WholeVector` distinguishes two-lane AVX2 ops from
//!   true cross-lane 256-bit permutes.
//! - FMA3 uses genuinely fused single-rounding `FpKind::Fma`.

#![allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlists for VEX.128/VEX.256 AVX, AVX2, and FMA3"
)]

use crate::{
    AF, CF, OF, PF, SF, ZF,
    build::{Builder, Val, lit, width_of},
    float::{
        PackedConv, PackedFp, Scalar, SSE_POLICY, checked_mxcsr, denormal_source3,
        lift_blend_fp_desc, lift_horizontal_fp_desc, lift_packed_conversion_desc,
        lift_packed_fp_desc, lift_round_fp_desc, lift_scalar_desc, mxcsr_status, rounding,
        update_mxcsr,
    },
    packed::lift_pblendvb_desc,
    simd::packed,
    vector::{
        VectorDesc, XMM_WIDTH, YMM_WIDTH, capture_binary, capture_ternary, chunk_slice,
        lane, lane_in_chunk, lanes, lift_pmaddubsw, lift_vex256_imm_blend, per_128_lane,
        read_narrow_or_xmm, read_src, read_ymm_halves, upper, write_dst,
    },
};
use iced_x86::{Code, Instruction, OpKind};
use ir_core::ast::*;

pub(crate) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    Ok(state_transitions(b, i)?
        || moves_and_broadcasts(b, i)?
        || fp_ops(b, i)?
        || fma3(b, i)?
        || int_ops(b, i)?)
}

fn state_transitions(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    match i.code() {
        Code::VEX_Vzeroupper => {
            let zero = lit(XMM_WIDTH, 0);
            for n in 0..16u16 {
                b.write(RegId(48 + n), zero);
            }
            Ok(true)
        }
        Code::VEX_Vzeroall => {
            let zero = lit(XMM_WIDTH, 0);
            for n in 0..16u16 {
                b.write(RegId(32 + n), zero);
                b.write(RegId(48 + n), zero);
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn moves_and_broadcasts(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    let code = i.code();
    match code {
        // 128-bit unaligned loads/stores/register copies (register dst zeros ymmNh)
        VEX_Vmovups_xmm_xmmm128
        | VEX_Vmovups_xmmm128_xmm
        | VEX_Vmovupd_xmm_xmmm128
        | VEX_Vmovupd_xmmm128_xmm
        | VEX_Vmovdqu_xmm_xmmm128
        | VEX_Vmovdqu_xmmm128_xmm
        | VEX_Vlddqu_xmm_m128 => {
            let desc = VectorDesc::vex128(false);
            let value = read_src(b, i, 1, desc)?;
            write_dst(b, i, desc, value)?;
            Ok(true)
        }
        // 256-bit unaligned loads/stores/register copies
        VEX_Vmovups_ymm_ymmm256
        | VEX_Vmovups_ymmm256_ymm
        | VEX_Vmovupd_ymm_ymmm256
        | VEX_Vmovupd_ymmm256_ymm
        | VEX_Vmovdqu_ymm_ymmm256
        | VEX_Vmovdqu_ymmm256_ymm
        | VEX_Vlddqu_ymm_m256 => {
            let desc = VectorDesc::vex256(false);
            let value = read_src(b, i, 1, desc)?;
            write_dst(b, i, desc, value)?;
            Ok(true)
        }
        // 128-bit aligned loads/stores/register copies (including streaming)
        VEX_Vmovaps_xmm_xmmm128
        | VEX_Vmovaps_xmmm128_xmm
        | VEX_Vmovapd_xmm_xmmm128
        | VEX_Vmovapd_xmmm128_xmm
        | VEX_Vmovdqa_xmm_xmmm128
        | VEX_Vmovdqa_xmmm128_xmm
        | VEX_Vmovntdq_m128_xmm
        | VEX_Vmovntps_m128_xmm
        | VEX_Vmovntpd_m128_xmm
        | VEX_Vmovntdqa_xmm_m128 => {
            let desc = VectorDesc::vex128(true);
            let value = read_src(b, i, 1, desc)?;
            write_dst(b, i, desc, value)?;
            Ok(true)
        }
        // 256-bit aligned loads/stores/register copies (including streaming)
        VEX_Vmovaps_ymm_ymmm256
        | VEX_Vmovaps_ymmm256_ymm
        | VEX_Vmovapd_ymm_ymmm256
        | VEX_Vmovapd_ymmm256_ymm
        | VEX_Vmovdqa_ymm_ymmm256
        | VEX_Vmovdqa_ymmm256_ymm
        | VEX_Vmovntdq_m256_ymm
        | VEX_Vmovntps_m256_ymm
        | VEX_Vmovntpd_m256_ymm
        | VEX_Vmovntdqa_ymm_m256 => {
            let desc = VectorDesc::vex256(true);
            let value = read_src(b, i, 1, desc)?;
            write_dst(b, i, desc, value)?;
            Ok(true)
        }
        // 32/64-bit moves (scalar reg-reg forms are 3-operand VEX)
        VEX_Vmovd_xmm_rm32
        | VEX_Vmovd_rm32_xmm
        | VEX_Vmovq_xmm_rm64
        | VEX_Vmovq_rm64_xmm
        | VEX_Vmovq_xmm_xmmm64
        | VEX_Vmovq_xmmm64_xmm
        | VEX_Vmovss_xmm_m32
        | VEX_Vmovss_m32_xmm
        | VEX_Vmovsd_xmm_m64
        | VEX_Vmovsd_m64_xmm => {
            let dst_xmm = i.op0_kind() == OpKind::Register && i.op0_register().is_xmm();
            let src_xmm = i.op1_kind() == OpKind::Register && i.op1_register().is_xmm();
            let width = if matches!(
                code,
                VEX_Vmovd_xmm_rm32 | VEX_Vmovd_rm32_xmm | VEX_Vmovss_xmm_m32 | VEX_Vmovss_m32_xmm
            ) {
                Width::B32
            } else {
                Width::B64
            };
            let src = if src_xmm {
                let reg = b.operand(i, 1, XMM_WIDTH)?;
                b.extract(reg, 0, width)
            } else {
                b.operand(i, 1, width)?
            };
            if dst_xmm {
                let value = b.emit(Op::ZExt(XMM_WIDTH), XMM_WIDTH, &[src]);
                write_dst(b, i, VectorDesc::vex128(false), value)?;
            } else {
                b.store(i, 0, src)?;
            }
            Ok(true)
        }
        VEX_Vmovss_xmm_xmm_xmm
        | VEX_Vmovss_xmm_xmm_xmm_0F11
        | VEX_Vmovsd_xmm_xmm_xmm
        | VEX_Vmovsd_xmm_xmm_xmm_0F11 => {
            let w = if matches!(code, VEX_Vmovss_xmm_xmm_xmm | VEX_Vmovss_xmm_xmm_xmm_0F11) {
                Width::B32
            } else {
                Width::B64
            };
            let desc = VectorDesc::vex128(false);
            let (s1, s2) = capture_binary(b, i, desc)?;
            let lo = b.extract(s2, 0, w);
            let hi = upper(b, s1, w);
            let merged = b.concat(hi, lo);
            write_dst(b, i, desc, merged)?;
            Ok(true)
        }
        // 3-op partial register / memory high/low merges and stores
        VEX_Vmovhps_xmm_xmm_m64 | VEX_Vmovhpd_xmm_xmm_m64 | VEX_Vmovlhps_xmm_xmm_xmm => {
            let desc = VectorDesc::vex128(false);
            let s1 = read_src(b, i, 1, desc)?;
            let s2 = if i.op_kind(2) == OpKind::Memory {
                b.operand(i, 2, Width::B64)?
            } else {
                let reg = read_src(b, i, 2, desc)?;
                b.extract(reg, 0, Width::B64)
            };
            let lo = b.extract(s1, 0, Width::B64);
            let merged = b.concat(s2, lo);
            write_dst(b, i, desc, merged)?;
            Ok(true)
        }
        VEX_Vmovlps_xmm_xmm_m64 | VEX_Vmovlpd_xmm_xmm_m64 | VEX_Vmovhlps_xmm_xmm_xmm => {
            let desc = VectorDesc::vex128(false);
            let s1 = read_src(b, i, 1, desc)?;
            let s2 = if i.op_kind(2) == OpKind::Memory {
                b.operand(i, 2, Width::B64)?
            } else {
                let reg = read_src(b, i, 2, desc)?;
                b.extract(reg, 64, Width::B64)
            };
            let hi = b.extract(s1, 64, Width::B64);
            let merged = b.concat(hi, s2);
            write_dst(b, i, desc, merged)?;
            Ok(true)
        }
        VEX_Vmovhps_m64_xmm | VEX_Vmovhpd_m64_xmm => {
            let src = read_src(b, i, 1, VectorDesc::vex128(false))?;
            let hi = b.extract(src, 64, Width::B64);
            b.store(i, 0, hi)?;
            Ok(true)
        }
        VEX_Vmovlps_m64_xmm | VEX_Vmovlpd_m64_xmm => {
            let src = read_src(b, i, 1, VectorDesc::vex128(false))?;
            let lo = b.extract(src, 0, Width::B64);
            b.store(i, 0, lo)?;
            Ok(true)
        }
        // Duplication moves
        VEX_Vmovddup_xmm_xmmm64 => {
            let desc = VectorDesc::vex128(false);
            let src = read_narrow_or_xmm(b, i, 1, Width::B64)?;
            let lo = b.extract(src, 0, Width::B64);
            let merged = b.concat(lo, lo);
            write_dst(b, i, desc, merged)?;
            Ok(true)
        }
        VEX_Vmovddup_ymm_ymmm256 => {
            let desc = VectorDesc::vex256_per_lane(false);
            let src = read_src(b, i, 1, desc)?;
            let val = per_128_lane(b, desc, |b, chunk_off| {
                let lo = lane_in_chunk(b, src, chunk_off, Width::B64, 0);
                b.concat(lo, lo)
            });
            write_dst(b, i, desc, val)?;
            Ok(true)
        }
        VEX_Vmovshdup_xmm_xmmm128
        | VEX_Vmovsldup_xmm_xmmm128
        | VEX_Vmovshdup_ymm_ymmm256
        | VEX_Vmovsldup_ymm_ymmm256 => {
            let is_ymm = matches!(code, VEX_Vmovshdup_ymm_ymmm256 | VEX_Vmovsldup_ymm_ymmm256);
            let desc = if is_ymm {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let odd = matches!(code, VEX_Vmovshdup_xmm_xmmm128 | VEX_Vmovshdup_ymm_ymmm256);
            let src = read_src(b, i, 1, desc)?;
            let val = per_128_lane(b, desc, |b, chunk_off| {
                let a = lane_in_chunk(b, src, chunk_off, Width::B32, u16::from(odd));
                let c = lane_in_chunk(b, src, chunk_off, Width::B32, 2 + u16::from(odd));
                let lo = b.concat(a, a);
                let hi = b.concat(c, c);
                b.concat(hi, lo)
            });
            write_dst(b, i, desc, val)?;
            Ok(true)
        }
        // Broadcasts
        VEX_Vpbroadcastb_xmm_xmmm8
        | VEX_Vpbroadcastb_ymm_xmmm8
        | VEX_Vpbroadcastw_xmm_xmmm16
        | VEX_Vpbroadcastw_ymm_xmmm16
        | VEX_Vpbroadcastd_xmm_xmmm32
        | VEX_Vpbroadcastd_ymm_xmmm32
        | VEX_Vpbroadcastq_xmm_xmmm64
        | VEX_Vpbroadcastq_ymm_xmmm64
        | VEX_Vbroadcastss_xmm_m32
        | VEX_Vbroadcastss_xmm_xmm
        | VEX_Vbroadcastss_ymm_m32
        | VEX_Vbroadcastss_ymm_xmm
        | VEX_Vbroadcastsd_ymm_m64
        | VEX_Vbroadcastsd_ymm_xmm => {
            let (elem_w, is_ymm) = match code {
                VEX_Vpbroadcastb_xmm_xmmm8 => (Width::B8, false),
                VEX_Vpbroadcastb_ymm_xmmm8 => (Width::B8, true),
                VEX_Vpbroadcastw_xmm_xmmm16 => (Width::B16, false),
                VEX_Vpbroadcastw_ymm_xmmm16 => (Width::B16, true),
                VEX_Vpbroadcastd_xmm_xmmm32
                | VEX_Vbroadcastss_xmm_m32
                | VEX_Vbroadcastss_xmm_xmm => (Width::B32, false),
                VEX_Vpbroadcastd_ymm_xmmm32
                | VEX_Vbroadcastss_ymm_m32
                | VEX_Vbroadcastss_ymm_xmm => (Width::B32, true),
                VEX_Vpbroadcastq_xmm_xmmm64 => (Width::B64, false),
                _ => (Width::B64, true),
            };
            let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
            let raw = read_narrow_or_xmm(b, i, 1, elem_w)?;
            let elem = b.extract(raw, 0, elem_w);
            let count = desc.width().bits() / elem_w.bits();
            let val = lanes(b, count, |_, _| elem);
            write_dst(b, i, desc, val)?;
            Ok(true)
        }
        VEX_Vbroadcasti128_ymm_m128 | VEX_Vbroadcastf128_ymm_m128 => {
            let desc = VectorDesc::vex256(false);
            let chunk = b.operand(i, 1, XMM_WIDTH)?;
            let merged = b.concat(chunk, chunk);
            write_dst(b, i, desc, merged)?;
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn fp_ops(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    use FpFormat::{F32, F64};
    use PackedConv::*;
    use PackedFp::*;
    let code = i.code();
    // Scalar VEX FP
    let scalar_spec = match code {
        VEX_Vaddss_xmm_xmm_xmmm32 => Some((Scalar::Arithmetic(FpKind::Add), F32)),
        VEX_Vaddsd_xmm_xmm_xmmm64 => Some((Scalar::Arithmetic(FpKind::Add), F64)),
        VEX_Vsubss_xmm_xmm_xmmm32 => Some((Scalar::Arithmetic(FpKind::Sub), F32)),
        VEX_Vsubsd_xmm_xmm_xmmm64 => Some((Scalar::Arithmetic(FpKind::Sub), F64)),
        VEX_Vmulss_xmm_xmm_xmmm32 => Some((Scalar::Arithmetic(FpKind::Mul), F32)),
        VEX_Vmulsd_xmm_xmm_xmmm64 => Some((Scalar::Arithmetic(FpKind::Mul), F64)),
        VEX_Vdivss_xmm_xmm_xmmm32 => Some((Scalar::Arithmetic(FpKind::Div), F32)),
        VEX_Vdivsd_xmm_xmm_xmmm64 => Some((Scalar::Arithmetic(FpKind::Div), F64)),
        VEX_Vsqrtss_xmm_xmm_xmmm32 => Some((Scalar::Arithmetic(FpKind::Sqrt), F32)),
        VEX_Vsqrtsd_xmm_xmm_xmmm64 => Some((Scalar::Arithmetic(FpKind::Sqrt), F64)),
        VEX_Vminss_xmm_xmm_xmmm32 => Some((Scalar::MinMax { max: false }, F32)),
        VEX_Vminsd_xmm_xmm_xmmm64 => Some((Scalar::MinMax { max: false }, F64)),
        VEX_Vmaxss_xmm_xmm_xmmm32 => Some((Scalar::MinMax { max: true }, F32)),
        VEX_Vmaxsd_xmm_xmm_xmmm64 => Some((Scalar::MinMax { max: true }, F64)),
        VEX_Vcomiss_xmm_xmmm32 => Some((Scalar::Compare { quiet: false }, F32)),
        VEX_Vcomisd_xmm_xmmm64 => Some((Scalar::Compare { quiet: false }, F64)),
        VEX_Vucomiss_xmm_xmmm32 => Some((Scalar::Compare { quiet: true }, F32)),
        VEX_Vucomisd_xmm_xmmm64 => Some((Scalar::Compare { quiet: true }, F64)),
        VEX_Vcmpss_xmm_xmm_xmmm32_imm8 => Some((Scalar::CmpPred, F32)),
        VEX_Vcmpsd_xmm_xmm_xmmm64_imm8 => Some((Scalar::CmpPred, F64)),
        VEX_Vcvtsi2ss_xmm_xmm_rm32 | VEX_Vcvtsi2ss_xmm_xmm_rm64 => Some((Scalar::FromInt, F32)),
        VEX_Vcvtsi2sd_xmm_xmm_rm32 | VEX_Vcvtsi2sd_xmm_xmm_rm64 => Some((Scalar::FromInt, F64)),
        VEX_Vcvttss2si_r32_xmmm32 | VEX_Vcvttss2si_r64_xmmm32 => Some((Scalar::ToInt { truncate: true }, F32)),
        VEX_Vcvttsd2si_r32_xmmm64 | VEX_Vcvttsd2si_r64_xmmm64 => Some((Scalar::ToInt { truncate: true }, F64)),
        VEX_Vcvtss2si_r32_xmmm32 | VEX_Vcvtss2si_r64_xmmm32 => Some((Scalar::ToInt { truncate: false }, F32)),
        VEX_Vcvtsd2si_r32_xmmm64 | VEX_Vcvtsd2si_r64_xmmm64 => Some((Scalar::ToInt { truncate: false }, F64)),
        VEX_Vcvtss2sd_xmm_xmm_xmmm32 => Some((Scalar::Convert(F64), F32)),
        VEX_Vcvtsd2ss_xmm_xmm_xmmm64 => Some((Scalar::Convert(F32), F64)),
        _ => None,
    };
    if let Some((form, format)) = scalar_spec {
        return lift_scalar_desc(b, i, VectorDesc::vex128(false), form, format);
    }

    // Packed VEX FP (128 & 256, unaligned memory operands)
    let packed_spec = match code {
        VEX_Vaddps_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Arithmetic(FpKind::Add), F32)),
        VEX_Vaddps_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Arithmetic(FpKind::Add), F32)),
        VEX_Vaddpd_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Arithmetic(FpKind::Add), F64)),
        VEX_Vaddpd_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Arithmetic(FpKind::Add), F64)),
        VEX_Vsubps_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Arithmetic(FpKind::Sub), F32)),
        VEX_Vsubps_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Arithmetic(FpKind::Sub), F32)),
        VEX_Vsubpd_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Arithmetic(FpKind::Sub), F64)),
        VEX_Vsubpd_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Arithmetic(FpKind::Sub), F64)),
        VEX_Vmulps_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Arithmetic(FpKind::Mul), F32)),
        VEX_Vmulps_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Arithmetic(FpKind::Mul), F32)),
        VEX_Vmulpd_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Arithmetic(FpKind::Mul), F64)),
        VEX_Vmulpd_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Arithmetic(FpKind::Mul), F64)),
        VEX_Vdivps_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Arithmetic(FpKind::Div), F32)),
        VEX_Vdivps_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Arithmetic(FpKind::Div), F32)),
        VEX_Vdivpd_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Arithmetic(FpKind::Div), F64)),
        VEX_Vdivpd_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Arithmetic(FpKind::Div), F64)),
        VEX_Vsqrtps_xmm_xmmm128 => Some((VectorDesc::vex128(false), Sqrt, F32)),
        VEX_Vsqrtps_ymm_ymmm256 => Some((VectorDesc::vex256(false), Sqrt, F32)),
        VEX_Vsqrtpd_xmm_xmmm128 => Some((VectorDesc::vex128(false), Sqrt, F64)),
        VEX_Vsqrtpd_ymm_ymmm256 => Some((VectorDesc::vex256(false), Sqrt, F64)),
        VEX_Vminps_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), MinMax { max: false }, F32)),
        VEX_Vminps_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), MinMax { max: false }, F32)),
        VEX_Vminpd_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), MinMax { max: false }, F64)),
        VEX_Vminpd_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), MinMax { max: false }, F64)),
        VEX_Vmaxps_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), MinMax { max: true }, F32)),
        VEX_Vmaxps_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), MinMax { max: true }, F32)),
        VEX_Vmaxpd_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), MinMax { max: true }, F64)),
        VEX_Vmaxpd_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), MinMax { max: true }, F64)),
        VEX_Vcmpps_xmm_xmm_xmmm128_imm8 => Some((VectorDesc::vex128(false), CmpPred, F32)),
        VEX_Vcmpps_ymm_ymm_ymmm256_imm8 => Some((VectorDesc::vex256(false), CmpPred, F32)),
        VEX_Vcmppd_xmm_xmm_xmmm128_imm8 => Some((VectorDesc::vex128(false), CmpPred, F64)),
        VEX_Vcmppd_ymm_ymm_ymmm256_imm8 => Some((VectorDesc::vex256(false), CmpPred, F64)),
        _ => None,
    };
    if let Some((desc, op, format)) = packed_spec {
        return lift_packed_fp_desc(b, i, desc, op, format);
    }

    // Horizontal FP (`Per128`!)
    let hspec = match code {
        VEX_Vhaddps_xmm_xmm_xmmm128 => Some((VectorDesc::vex128_per_lane(false), FpKind::Add, F32)),
        VEX_Vhaddps_ymm_ymm_ymmm256 => Some((VectorDesc::vex256_per_lane(false), FpKind::Add, F32)),
        VEX_Vhsubps_xmm_xmm_xmmm128 => Some((VectorDesc::vex128_per_lane(false), FpKind::Sub, F32)),
        VEX_Vhsubps_ymm_ymm_ymmm256 => Some((VectorDesc::vex256_per_lane(false), FpKind::Sub, F32)),
        VEX_Vhaddpd_xmm_xmm_xmmm128 => Some((VectorDesc::vex128_per_lane(false), FpKind::Add, F64)),
        VEX_Vhaddpd_ymm_ymm_ymmm256 => Some((VectorDesc::vex256_per_lane(false), FpKind::Add, F64)),
        VEX_Vhsubpd_xmm_xmm_xmmm128 => Some((VectorDesc::vex128_per_lane(false), FpKind::Sub, F64)),
        VEX_Vhsubpd_ymm_ymm_ymmm256 => Some((VectorDesc::vex256_per_lane(false), FpKind::Sub, F64)),
        _ => None,
    };
    if let Some((desc, kind, format)) = hspec {
        return lift_horizontal_fp_desc(b, i, desc, kind, format);
    }

    // Round FP
    let rspec = match code {
        VEX_Vroundss_xmm_xmm_xmmm32_imm8 => Some((VectorDesc::vex128(false), F32, true)),
        VEX_Vroundsd_xmm_xmm_xmmm64_imm8 => Some((VectorDesc::vex128(false), F64, true)),
        VEX_Vroundps_xmm_xmmm128_imm8 => Some((VectorDesc::vex128(false), F32, false)),
        VEX_Vroundps_ymm_ymmm256_imm8 => Some((VectorDesc::vex256(false), F32, false)),
        VEX_Vroundpd_xmm_xmmm128_imm8 => Some((VectorDesc::vex128(false), F64, false)),
        VEX_Vroundpd_ymm_ymmm256_imm8 => Some((VectorDesc::vex256(false), F64, false)),
        _ => None,
    };
    if let Some((desc, format, scalar)) = rspec {
        return lift_round_fp_desc(b, i, desc, format, scalar);
    }

    // Blend FP (explicit op3 for variable blends)
    let bspec = match code {
        VEX_Vblendps_xmm_xmm_xmmm128_imm8 => Some((VectorDesc::vex128(false), Width::B32, false)),
        VEX_Vblendps_ymm_ymm_ymmm256_imm8 => Some((VectorDesc::vex256(false), Width::B32, false)),
        VEX_Vblendpd_xmm_xmm_xmmm128_imm8 => Some((VectorDesc::vex128(false), Width::B64, false)),
        VEX_Vblendpd_ymm_ymm_ymmm256_imm8 => Some((VectorDesc::vex256(false), Width::B64, false)),
        VEX_Vblendvps_xmm_xmm_xmmm128_xmm => Some((VectorDesc::vex128(false), Width::B32, true)),
        VEX_Vblendvps_ymm_ymm_ymmm256_ymm => Some((VectorDesc::vex256(false), Width::B32, true)),
        VEX_Vblendvpd_xmm_xmm_xmmm128_xmm => Some((VectorDesc::vex128(false), Width::B64, true)),
        VEX_Vblendvpd_ymm_ymm_ymmm256_ymm => Some((VectorDesc::vex256(false), Width::B64, true)),
        _ => None,
    };
    if let Some((desc, w, variable)) = bspec {
        return lift_blend_fp_desc(b, i, desc, w, variable);
    }

    // Packed conversions (same-width + widening)
    let cspec = match code {
        VEX_Vcvtdq2ps_xmm_xmmm128 => Some((VectorDesc::vex128(false), IntToFp { to: F32, count: 4 })),
        VEX_Vcvtdq2ps_ymm_ymmm256 => Some((VectorDesc::vex256(false), IntToFp { to: F32, count: 8 })),
        VEX_Vcvtdq2pd_xmm_xmmm64 => Some((VectorDesc::vex128(false), IntToFp { to: F64, count: 2 })),
        VEX_Vcvtdq2pd_ymm_xmmm128 => Some((VectorDesc::vex256(false), IntToFp { to: F64, count: 4 })),
        VEX_Vcvtps2pd_xmm_xmmm64 => Some((VectorDesc::vex128(false), FpToFp { from: F32, to: F64, count: 2 })),
        VEX_Vcvtps2pd_ymm_xmmm128 => Some((VectorDesc::vex256(false), FpToFp { from: F32, to: F64, count: 4 })),
        VEX_Vcvtpd2ps_xmm_xmmm128 => Some((VectorDesc::vex128(false), FpToFp { from: F64, to: F32, count: 2 })),
        VEX_Vcvttps2dq_xmm_xmmm128 => Some((VectorDesc::vex128(false), FpToInt { from: F32, count: 4, truncate: true })),
        VEX_Vcvttps2dq_ymm_ymmm256 => Some((VectorDesc::vex256(false), FpToInt { from: F32, count: 8, truncate: true })),
        VEX_Vcvtps2dq_xmm_xmmm128 => Some((VectorDesc::vex128(false), FpToInt { from: F32, count: 4, truncate: false })),
        VEX_Vcvtps2dq_ymm_ymmm256 => Some((VectorDesc::vex256(false), FpToInt { from: F32, count: 8, truncate: false })),
        VEX_Vcvttpd2dq_xmm_xmmm128 => Some((VectorDesc::vex128(false), FpToInt { from: F64, count: 2, truncate: true })),
        VEX_Vcvtpd2dq_xmm_xmmm128 => Some((VectorDesc::vex128(false), FpToInt { from: F64, count: 2, truncate: false })),
        _ => None,
    };
    if let Some((desc, conv)) = cspec {
        return lift_packed_conversion_desc(b, i, desc, conv);
    }

    // Narrowing 256 -> 128 conversions (always zero ymmNh via vex128)
    let narrow_spec = match code {
        VEX_Vcvtpd2ps_xmm_ymmm256 => Some((FpKind::Convert(F32), F64, Width::B32, true)),
        VEX_Vcvttpd2dq_xmm_ymmm256 => Some((FpKind::ToInt { width: Width::B32, signed: true }, F64, Width::B32, false)),
        VEX_Vcvtpd2dq_xmm_ymmm256 => Some((FpKind::ToInt { width: Width::B32, signed: true }, F64, Width::B32, false)),
        _ => None,
    };
    if let Some((kind, format, _out_w, check_denormal)) = narrow_spec {
        let src_desc = VectorDesc::vex256(false);
        let source = read_src(b, i, 1, src_desc)?;
        let mxcsr = checked_mxcsr(b);
        let rm = if code == VEX_Vcvttpd2dq_xmm_ymmm256 { lit(Width::B3, 1) } else { rounding(b, mxcsr) };
        let mut acc_status: Option<Val> = None;
        let mut out_lanes = Vec::with_capacity(4);
        for n in 0..4u16 {
            let elem = lane(b, source, Width::B64, n);
            let (val, flags) = b.fp(FpInst { kind, format, policy: SSE_POLICY }, &[elem, rm]);
            let denormal = check_denormal.then(|| crate::float::denormal_source(b, format, elem, None));
            let st = mxcsr_status(b, flags, denormal);
            acc_status = Some(match acc_status {
                Some(prev) => b.bin(Binary::Or, prev, st),
                None => st,
            });
            out_lanes.push(val);
        }
        let packed_val = lanes(b, 4, |_, n| out_lanes[usize::from(n)]);
        write_dst(b, i, VectorDesc::vex128(false), packed_val)?;
        if let Some(status) = acc_status {
            update_mxcsr(b, mxcsr, status);
        }
        return Ok(true);
    }

    // FP bitwise logical ops
    let (logic_op, invert_lhs) = match code {
        VEX_Vxorps_xmm_xmm_xmmm128
        | VEX_Vxorps_ymm_ymm_ymmm256
        | VEX_Vxorpd_xmm_xmm_xmmm128
        | VEX_Vxorpd_ymm_ymm_ymmm256
        | VEX_Vpxor_xmm_xmm_xmmm128
        | VEX_Vpxor_ymm_ymm_ymmm256 => (Binary::Xor, false),
        VEX_Vorps_xmm_xmm_xmmm128
        | VEX_Vorps_ymm_ymm_ymmm256
        | VEX_Vorpd_xmm_xmm_xmmm128
        | VEX_Vorpd_ymm_ymm_ymmm256
        | VEX_Vpor_xmm_xmm_xmmm128
        | VEX_Vpor_ymm_ymm_ymmm256 => (Binary::Or, false),
        VEX_Vandps_xmm_xmm_xmmm128
        | VEX_Vandps_ymm_ymm_ymmm256
        | VEX_Vandpd_xmm_xmm_xmmm128
        | VEX_Vandpd_ymm_ymm_ymmm256
        | VEX_Vpand_xmm_xmm_xmmm128
        | VEX_Vpand_ymm_ymm_ymmm256 => (Binary::And, false),
        VEX_Vandnps_xmm_xmm_xmmm128
        | VEX_Vandnps_ymm_ymm_ymmm256
        | VEX_Vandnpd_xmm_xmm_xmmm128
        | VEX_Vandnpd_ymm_ymm_ymmm256
        | VEX_Vpandn_xmm_xmm_xmmm128
        | VEX_Vpandn_ymm_ymm_ymmm256 => (Binary::And, true),
        _ => return Ok(false),
    };
    let is_ymm = matches!(
        code,
        VEX_Vxorps_ymm_ymm_ymmm256
            | VEX_Vxorpd_ymm_ymm_ymmm256
            | VEX_Vpxor_ymm_ymm_ymmm256
            | VEX_Vorps_ymm_ymm_ymmm256
            | VEX_Vorpd_ymm_ymm_ymmm256
            | VEX_Vpor_ymm_ymm_ymmm256
            | VEX_Vandps_ymm_ymm_ymmm256
            | VEX_Vandpd_ymm_ymm_ymmm256
            | VEX_Vpand_ymm_ymm_ymmm256
            | VEX_Vandnps_ymm_ymm_ymmm256
            | VEX_Vandnpd_ymm_ymm_ymmm256
            | VEX_Vpandn_ymm_ymm_ymmm256
    );
    let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
    let (lhs, rhs) = capture_binary(b, i, desc)?;
    let lhs = if invert_lhs { b.un(Unary::Not, lhs) } else { lhs };
    let val = b.bin(logic_op, lhs, rhs);
    write_dst(b, i, desc, val)?;
    Ok(true)
}

#[derive(Clone, Copy)]
enum FmaOrder {
    O132,
    O213,
    O231,
}

#[derive(Clone, Copy)]
enum FmaMode {
    Add,
    Sub,
    NegAdd,
    NegSub,
    AddSub,
    SubAdd,
}

fn fma3(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    use FmaMode::*;
    use FmaOrder::*;
    use FpFormat::{F32, F64};
    let (order, mode, format, width_bits, scalar) = match i.code() {
        VEX_Vfmadd132ss_xmm_xmm_xmmm32 => (O132, Add, F32, 128, true),
        VEX_Vfmadd213ss_xmm_xmm_xmmm32 => (O213, Add, F32, 128, true),
        VEX_Vfmadd231ss_xmm_xmm_xmmm32 => (O231, Add, F32, 128, true),
        VEX_Vfmadd132sd_xmm_xmm_xmmm64 => (O132, Add, F64, 128, true),
        VEX_Vfmadd213sd_xmm_xmm_xmmm64 => (O213, Add, F64, 128, true),
        VEX_Vfmadd231sd_xmm_xmm_xmmm64 => (O231, Add, F64, 128, true),
        VEX_Vfmsub132ss_xmm_xmm_xmmm32 => (O132, Sub, F32, 128, true),
        VEX_Vfmsub213ss_xmm_xmm_xmmm32 => (O213, Sub, F32, 128, true),
        VEX_Vfmsub231ss_xmm_xmm_xmmm32 => (O231, Sub, F32, 128, true),
        VEX_Vfmsub132sd_xmm_xmm_xmmm64 => (O132, Sub, F64, 128, true),
        VEX_Vfmsub213sd_xmm_xmm_xmmm64 => (O213, Sub, F64, 128, true),
        VEX_Vfmsub231sd_xmm_xmm_xmmm64 => (O231, Sub, F64, 128, true),
        VEX_Vfnmadd132ss_xmm_xmm_xmmm32 => (O132, NegAdd, F32, 128, true),
        VEX_Vfnmadd213ss_xmm_xmm_xmmm32 => (O213, NegAdd, F32, 128, true),
        VEX_Vfnmadd231ss_xmm_xmm_xmmm32 => (O231, NegAdd, F32, 128, true),
        VEX_Vfnmadd132sd_xmm_xmm_xmmm64 => (O132, NegAdd, F64, 128, true),
        VEX_Vfnmadd213sd_xmm_xmm_xmmm64 => (O213, NegAdd, F64, 128, true),
        VEX_Vfnmadd231sd_xmm_xmm_xmmm64 => (O231, NegAdd, F64, 128, true),
        VEX_Vfnmsub132ss_xmm_xmm_xmmm32 => (O132, NegSub, F32, 128, true),
        VEX_Vfnmsub213ss_xmm_xmm_xmmm32 => (O213, NegSub, F32, 128, true),
        VEX_Vfnmsub231ss_xmm_xmm_xmmm32 => (O231, NegSub, F32, 128, true),
        VEX_Vfnmsub132sd_xmm_xmm_xmmm64 => (O132, NegSub, F64, 128, true),
        VEX_Vfnmsub213sd_xmm_xmm_xmmm64 => (O213, NegSub, F64, 128, true),
        VEX_Vfnmsub231sd_xmm_xmm_xmmm64 => (O231, NegSub, F64, 128, true),

        VEX_Vfmadd132ps_xmm_xmm_xmmm128 => (O132, Add, F32, 128, false),
        VEX_Vfmadd213ps_xmm_xmm_xmmm128 => (O213, Add, F32, 128, false),
        VEX_Vfmadd231ps_xmm_xmm_xmmm128 => (O231, Add, F32, 128, false),
        VEX_Vfmadd132ps_ymm_ymm_ymmm256 => (O132, Add, F32, 256, false),
        VEX_Vfmadd213ps_ymm_ymm_ymmm256 => (O213, Add, F32, 256, false),
        VEX_Vfmadd231ps_ymm_ymm_ymmm256 => (O231, Add, F32, 256, false),
        VEX_Vfmadd132pd_xmm_xmm_xmmm128 => (O132, Add, F64, 128, false),
        VEX_Vfmadd213pd_xmm_xmm_xmmm128 => (O213, Add, F64, 128, false),
        VEX_Vfmadd231pd_xmm_xmm_xmmm128 => (O231, Add, F64, 128, false),
        VEX_Vfmadd132pd_ymm_ymm_ymmm256 => (O132, Add, F64, 256, false),
        VEX_Vfmadd213pd_ymm_ymm_ymmm256 => (O213, Add, F64, 256, false),
        VEX_Vfmadd231pd_ymm_ymm_ymmm256 => (O231, Add, F64, 256, false),

        VEX_Vfmsub132ps_xmm_xmm_xmmm128 => (O132, Sub, F32, 128, false),
        VEX_Vfmsub213ps_xmm_xmm_xmmm128 => (O213, Sub, F32, 128, false),
        VEX_Vfmsub231ps_xmm_xmm_xmmm128 => (O231, Sub, F32, 128, false),
        VEX_Vfmsub132ps_ymm_ymm_ymmm256 => (O132, Sub, F32, 256, false),
        VEX_Vfmsub213ps_ymm_ymm_ymmm256 => (O213, Sub, F32, 256, false),
        VEX_Vfmsub231ps_ymm_ymm_ymmm256 => (O231, Sub, F32, 256, false),
        VEX_Vfmsub132pd_xmm_xmm_xmmm128 => (O132, Sub, F64, 128, false),
        VEX_Vfmsub213pd_xmm_xmm_xmmm128 => (O213, Sub, F64, 128, false),
        VEX_Vfmsub231pd_xmm_xmm_xmmm128 => (O231, Sub, F64, 128, false),
        VEX_Vfmsub132pd_ymm_ymm_ymmm256 => (O132, Sub, F64, 256, false),
        VEX_Vfmsub213pd_ymm_ymm_ymmm256 => (O213, Sub, F64, 256, false),
        VEX_Vfmsub231pd_ymm_ymm_ymmm256 => (O231, Sub, F64, 256, false),

        VEX_Vfnmadd132ps_xmm_xmm_xmmm128 => (O132, NegAdd, F32, 128, false),
        VEX_Vfnmadd213ps_xmm_xmm_xmmm128 => (O213, NegAdd, F32, 128, false),
        VEX_Vfnmadd231ps_xmm_xmm_xmmm128 => (O231, NegAdd, F32, 128, false),
        VEX_Vfnmadd132ps_ymm_ymm_ymmm256 => (O132, NegAdd, F32, 256, false),
        VEX_Vfnmadd213ps_ymm_ymm_ymmm256 => (O213, NegAdd, F32, 256, false),
        VEX_Vfnmadd231ps_ymm_ymm_ymmm256 => (O231, NegAdd, F32, 256, false),
        VEX_Vfnmadd132pd_xmm_xmm_xmmm128 => (O132, NegAdd, F64, 128, false),
        VEX_Vfnmadd213pd_xmm_xmm_xmmm128 => (O213, NegAdd, F64, 128, false),
        VEX_Vfnmadd231pd_xmm_xmm_xmmm128 => (O231, NegAdd, F64, 128, false),
        VEX_Vfnmadd132pd_ymm_ymm_ymmm256 => (O132, NegAdd, F64, 256, false),
        VEX_Vfnmadd213pd_ymm_ymm_ymmm256 => (O213, NegAdd, F64, 256, false),
        VEX_Vfnmadd231pd_ymm_ymm_ymmm256 => (O231, NegAdd, F64, 256, false),

        VEX_Vfnmsub132ps_xmm_xmm_xmmm128 => (O132, NegSub, F32, 128, false),
        VEX_Vfnmsub213ps_xmm_xmm_xmmm128 => (O213, NegSub, F32, 128, false),
        VEX_Vfnmsub231ps_xmm_xmm_xmmm128 => (O231, NegSub, F32, 128, false),
        VEX_Vfnmsub132ps_ymm_ymm_ymmm256 => (O132, NegSub, F32, 256, false),
        VEX_Vfnmsub213ps_ymm_ymm_ymmm256 => (O213, NegSub, F32, 256, false),
        VEX_Vfnmsub231ps_ymm_ymm_ymmm256 => (O231, NegSub, F32, 256, false),
        VEX_Vfnmsub132pd_xmm_xmm_xmmm128 => (O132, NegSub, F64, 128, false),
        VEX_Vfnmsub213pd_xmm_xmm_xmmm128 => (O213, NegSub, F64, 128, false),
        VEX_Vfnmsub231pd_xmm_xmm_xmmm128 => (O231, NegSub, F64, 128, false),
        VEX_Vfnmsub132pd_ymm_ymm_ymmm256 => (O132, NegSub, F64, 256, false),
        VEX_Vfnmsub213pd_ymm_ymm_ymmm256 => (O213, NegSub, F64, 256, false),
        VEX_Vfnmsub231pd_ymm_ymm_ymmm256 => (O231, NegSub, F64, 256, false),

        VEX_Vfmaddsub132ps_xmm_xmm_xmmm128 => (O132, AddSub, F32, 128, false),
        VEX_Vfmaddsub213ps_xmm_xmm_xmmm128 => (O213, AddSub, F32, 128, false),
        VEX_Vfmaddsub231ps_xmm_xmm_xmmm128 => (O231, AddSub, F32, 128, false),
        VEX_Vfmaddsub132ps_ymm_ymm_ymmm256 => (O132, AddSub, F32, 256, false),
        VEX_Vfmaddsub213ps_ymm_ymm_ymmm256 => (O213, AddSub, F32, 256, false),
        VEX_Vfmaddsub231ps_ymm_ymm_ymmm256 => (O231, AddSub, F32, 256, false),
        VEX_Vfmaddsub132pd_xmm_xmm_xmmm128 => (O132, AddSub, F64, 128, false),
        VEX_Vfmaddsub213pd_xmm_xmm_xmmm128 => (O213, AddSub, F64, 128, false),
        VEX_Vfmaddsub231pd_xmm_xmm_xmmm128 => (O231, AddSub, F64, 128, false),
        VEX_Vfmaddsub132pd_ymm_ymm_ymmm256 => (O132, AddSub, F64, 256, false),
        VEX_Vfmaddsub213pd_ymm_ymm_ymmm256 => (O213, AddSub, F64, 256, false),
        VEX_Vfmaddsub231pd_ymm_ymm_ymmm256 => (O231, AddSub, F64, 256, false),

        VEX_Vfmsubadd132ps_xmm_xmm_xmmm128 => (O132, SubAdd, F32, 128, false),
        VEX_Vfmsubadd213ps_xmm_xmm_xmmm128 => (O213, SubAdd, F32, 128, false),
        VEX_Vfmsubadd231ps_xmm_xmm_xmmm128 => (O231, SubAdd, F32, 128, false),
        VEX_Vfmsubadd132ps_ymm_ymm_ymmm256 => (O132, SubAdd, F32, 256, false),
        VEX_Vfmsubadd213ps_ymm_ymm_ymmm256 => (O213, SubAdd, F32, 256, false),
        VEX_Vfmsubadd231ps_ymm_ymm_ymmm256 => (O231, SubAdd, F32, 256, false),
        VEX_Vfmsubadd132pd_xmm_xmm_xmmm128 => (O132, SubAdd, F64, 128, false),
        VEX_Vfmsubadd213pd_xmm_xmm_xmmm128 => (O213, SubAdd, F64, 128, false),
        VEX_Vfmsubadd231pd_xmm_xmm_xmmm128 => (O231, SubAdd, F64, 128, false),
        VEX_Vfmsubadd132pd_ymm_ymm_ymmm256 => (O132, SubAdd, F64, 256, false),
        VEX_Vfmsubadd213pd_ymm_ymm_ymmm256 => (O213, SubAdd, F64, 256, false),
        VEX_Vfmsubadd231pd_ymm_ymm_ymmm256 => (O231, SubAdd, F64, 256, false),
        _ => return Ok(false),
    };
    let desc = if width_bits == 256 { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
    let w = format.width();
    let (v0, v1, v2) = if scalar {
        let v0 = read_src(b, i, 0, desc)?;
        let v1 = if i.op_kind(1) == OpKind::Register && i.op_register(1) == i.op_register(0) {
            v0
        } else {
            read_src(b, i, 1, desc)?
        };
        let v2 = if i.op_kind(2) == OpKind::Memory {
            b.operand(i, 2, w)?
        } else if i.op_kind(2) == OpKind::Register && i.op_register(2) == i.op_register(0) {
            v0
        } else if i.op_kind(2) == OpKind::Register && i.op_register(2) == i.op_register(1) {
            v1
        } else {
            read_src(b, i, 2, desc)?
        };
        (v0, v1, v2)
    } else {
        capture_ternary(b, i, desc)?
    };
    let mxcsr = checked_mxcsr(b);
    let rm = rounding(b, mxcsr);
    let count = if scalar { 1u16 } else { width_bits / w.bits() };
    let sign = lit(w, format.sign_mask());
    let mut acc_status: Option<Val> = None;
    let mut out_lanes = Vec::with_capacity(usize::from(count));
    for n in 0..count {
        let l0 = lane(b, v0, w, n);
        let l1 = lane(b, v1, w, n);
        let l2 = if scalar { b.extract(v2, 0, w) } else { lane(b, v2, w, n) };
        let (a_raw, m_raw, c_raw) = match order {
            O132 => (l0, l2, l1),
            O213 => (l1, l0, l2),
            O231 => (l1, l2, l0),
        };
        let (neg_prod, neg_add) = match mode {
            Add => (false, false),
            Sub => (false, true),
            NegAdd => (true, false),
            NegSub => (true, true),
            AddSub => (false, n % 2 == 0),
            SubAdd => (false, n % 2 == 1),
        };
        let denormal = Some(denormal_source3(b, format, a_raw, m_raw, c_raw));
        let negate_non_nan = |b: &mut Builder, x: Val| {
            let mag = b.bin(Binary::And, x, lit(w, !format.sign_mask()));
            let is_nan = b.bin(Binary::ULt, lit(w, format.exp_mask()), mag);
            let flipped = b.bin(Binary::Xor, x, sign);
            b.emit(Op::Select, w, &[is_nan, x, flipped])
        };
        let a = if neg_prod { negate_non_nan(b, a_raw) } else { a_raw };
        let c = if neg_add { negate_non_nan(b, c_raw) } else { c_raw };
        let (val, raw_flags) = b.fp(FpInst { kind: FpKind::Fma, format, policy: SSE_POLICY }, &[a, m_raw, c, rm]);
        // Intel SDM FMA: when the product is 0 * inf and the addend c is a quiet NaN
        // (with neither factor an sNaN), IE remains clear rather than signaling invalid.
        let mag = |b: &mut Builder, x: Val| b.bin(Binary::And, x, lit(w, !format.sign_mask()));
        let is_zero = |b: &mut Builder, m: Val| b.bin(Binary::Eq, m, lit(w, 0));
        let is_inf = |b: &mut Builder, m: Val| b.bin(Binary::Eq, m, lit(w, format.exp_mask()));
        let is_qnan = |b: &mut Builder, m: Val| b.bin(Binary::ULe, lit(w, format.exp_mask() | format.quiet_mask()), m);
        let is_snan = |b: &mut Builder, m: Val| {
            let above_inf = b.bin(Binary::ULt, lit(w, format.exp_mask()), m);
            let below_q = b.bin(Binary::ULt, m, lit(w, format.exp_mask() | format.quiet_mask()));
            b.bin(Binary::And, above_inf, below_q)
        };
        let ma = mag(b, a);
        let mm = mag(b, m_raw);
        let mc = mag(b, c);
        let z_i = {
            let za = is_zero(b, ma);
            let im = is_inf(b, mm);
            b.bin(Binary::And, za, im)
        };
        let i_z = {
            let ia = is_inf(b, ma);
            let zm = is_zero(b, mm);
            b.bin(Binary::And, ia, zm)
        };
        let inv_prod = b.bin(Binary::Or, z_i, i_z);
        let c_qnan = is_qnan(b, mc);
        let not_snan_a = {
            let s = is_snan(b, ma);
            b.bin(Binary::Xor, s, lit(Width::B1, 1))
        };
        let not_snan_m = {
            let s = is_snan(b, mm);
            b.bin(Binary::Xor, s, lit(Width::B1, 1))
        };
        let sup0 = b.bin(Binary::And, inv_prod, c_qnan);
        let sup1 = b.bin(Binary::And, not_snan_a, not_snan_m);
        let suppress_ie = b.bin(Binary::And, sup0, sup1);
        let flags_w = Width::new(5).expect("FP flags width");
        let cleared = b.bin(Binary::And, raw_flags, lit(flags_w, 0x0f));
        let flags = b.emit(Op::Select, flags_w, &[suppress_ie, cleared, raw_flags]);
        let st = mxcsr_status(b, flags, denormal);
        acc_status = Some(match acc_status {
            Some(prev) => b.bin(Binary::Or, prev, st),
            None => st,
        });
        out_lanes.push(val);
    }
    let result = if scalar {
        let hi = upper(b, v0, w);
        b.concat(hi, out_lanes[0])
    } else {
        lanes(b, count, |_, n| out_lanes[usize::from(n)])
    };
    write_dst(b, i, desc, result)?;
    if let Some(status) = acc_status {
        update_mxcsr(b, mxcsr, status);
    }
    Ok(true)
}

fn int_ops(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    let code = i.code();

    // GPR-result masks (`vpmovmskb`, `vmovmskps`, `vmovmskpd`)
    if let Some((w, is_ymm)) = match code {
        VEX_Vpmovmskb_r32_xmm | VEX_Vpmovmskb_r64_xmm => Some((Width::B8, false)),
        VEX_Vpmovmskb_r32_ymm | VEX_Vpmovmskb_r64_ymm => Some((Width::B8, true)),
        VEX_Vmovmskps_r32_xmm | VEX_Vmovmskps_r64_xmm => Some((Width::B32, false)),
        VEX_Vmovmskps_r32_ymm | VEX_Vmovmskps_r64_ymm => Some((Width::B32, true)),
        VEX_Vmovmskpd_r32_xmm | VEX_Vmovmskpd_r64_xmm => Some((Width::B64, false)),
        VEX_Vmovmskpd_r32_ymm | VEX_Vmovmskpd_r64_ymm => Some((Width::B64, true)),
        _ => None,
    } {
        let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
        let src = read_src(b, i, 1, desc)?;
        let mask = lanes(b, desc.width().bits() / w.bits(), |b, n| {
            b.extract(src, (n + 1) * w.bits() - 1, Width::B1)
        });
        let out = b.extend(mask, width_of(i, 0)?, false);
        b.store(i, 0, out)?;
        return Ok(true);
    }

    // `vptest`, `vtestps`, `vtestpd`
    if let Some((is_ymm, lane_mask)) = match code {
        VEX_Vptest_xmm_xmmm128 => Some((false, None)),
        VEX_Vptest_ymm_ymmm256 => Some((true, None)),
        VEX_Vtestps_xmm_xmmm128 => Some((false, Some(Width::B32))),
        VEX_Vtestps_ymm_ymmm256 => Some((true, Some(Width::B32))),
        VEX_Vtestpd_xmm_xmmm128 => Some((false, Some(Width::B64))),
        VEX_Vtestpd_ymm_ymmm256 => Some((true, Some(Width::B64))),
        _ => None,
    } {
        let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
        // 2-operand VEX test reads (op0, op1).
        let unaligned = VectorDesc { aligned_mem: false, ..desc };
        let lhs = read_src(b, i, 0, unaligned)?;
        let rhs = if i.op_kind(0) == OpKind::Register
            && i.op_kind(1) == OpKind::Register
            && i.op_register(0) == i.op_register(1)
        {
            lhs
        } else {
            read_src(b, i, 1, desc)?
        };
        let (lhs, rhs) = if let Some(w) = lane_mask {
            let mut mbytes = vec![0u8; usize::from(desc.width().bits() / 8)];
            let step = usize::from(w.bits() / 8);
            for off in (step - 1..mbytes.len()).step_by(step) {
                mbytes[off] = 0x80;
            }
            let mask = b.const_bits(Bits::from_le_bytes(desc.width(), &mbytes));
            (b.bin(Binary::And, lhs, mask), b.bin(Binary::And, rhs, mask))
        } else {
            (lhs, rhs)
        };
        let and_val = b.bin(Binary::And, lhs, rhs);
        let not_lhs = b.un(Unary::Not, lhs);
        let andn_val = b.bin(Binary::And, not_lhs, rhs);
        let zero = lit(desc.width(), 0);
        let zf = b.bin(Binary::Eq, and_val, zero);
        let cf = b.bin(Binary::Eq, andn_val, zero);
        b.write(ZF, zf);
        b.write(CF, cf);
        for flag in [AF, PF, SF, OF] {
            b.write(flag, lit(Width::B1, 0));
        }
        return Ok(true);
    }

    // `vpinsr*` / `vpextr*` (128-bit only; vpinsr zeros ymmNh)
    if let Some((w, lane_count)) = match code {
        VEX_Vpinsrb_xmm_xmm_r32m8_imm8 | VEX_Vpinsrb_xmm_xmm_r64m8_imm8 => Some((Width::B8, 16u16)),
        VEX_Vpinsrw_xmm_xmm_r32m16_imm8 | VEX_Vpinsrw_xmm_xmm_r64m16_imm8 => Some((Width::B16, 8u16)),
        VEX_Vpinsrd_xmm_xmm_rm32_imm8 => Some((Width::B32, 4u16)),
        VEX_Vpinsrq_xmm_xmm_rm64_imm8 => Some((Width::B64, 2u16)),
        _ => None,
    } {
        let desc = VectorDesc::vex128(false);
        let index = u16::from(i.immediate8()) & (lane_count - 1);
        let s1 = read_src(b, i, 1, desc)?;
        let src_w = if i.op_kind(2) == OpKind::Memory { w } else { width_of(i, 2)? };
        let src_raw = b.operand(i, 2, src_w)?;
        let elem = b.extract(src_raw, 0, w);
        let mut result = elem;
        if index != 0 {
            let low_w = Width::new(index * w.bits()).expect("lanes below");
            let low = b.extract(s1, 0, low_w);
            result = b.concat(result, low);
        }
        if index != lane_count - 1 {
            let hi_w = Width::new((lane_count - 1 - index) * w.bits()).expect("lanes above");
            let hi = b.extract(s1, (index + 1) * w.bits(), hi_w);
            result = b.concat(hi, result);
        }
        write_dst(b, i, desc, result)?;
        return Ok(true);
    }

    if let Some((w, lane_count)) = match code {
        VEX_Vpextrb_r32m8_xmm_imm8 | VEX_Vpextrb_r64m8_xmm_imm8 => Some((Width::B8, 16u16)),
        VEX_Vpextrw_r32_xmm_imm8
        | VEX_Vpextrw_r64_xmm_imm8
        | VEX_Vpextrw_r32m16_xmm_imm8
        | VEX_Vpextrw_r64m16_xmm_imm8 => Some((Width::B16, 8u16)),
        VEX_Vpextrd_rm32_xmm_imm8 => Some((Width::B32, 4u16)),
        VEX_Vpextrq_rm64_xmm_imm8 => Some((Width::B64, 2u16)),
        _ => None,
    } {
        let src = read_src(b, i, 1, VectorDesc::vex128(false))?;
        let val = lane(b, src, w, u16::from(i.immediate8()) & (lane_count - 1));
        let out = if i.op0_kind() == OpKind::Memory { val } else { b.extend(val, width_of(i, 0)?, false) };
        b.store(i, 0, out)?;
        return Ok(true);
    }

    // Cross-lane 256-bit extract/insert/permute (`WholeVector`)
    match code {
        VEX_Vextracti128_xmmm128_ymm_imm8 | VEX_Vextractf128_xmmm128_ymm_imm8 => {
            let need_hi = (i.immediate8() & 1) != 0;
            let (lo, hi) = read_ymm_halves(b, i, 1, !need_hi, need_hi)?;
            let chunk = if need_hi { hi } else { lo }.expect("selected half read");
            write_dst(b, i, VectorDesc::vex128(false), chunk)?;
            return Ok(true);
        }
        VEX_Vinserti128_ymm_ymm_xmmm128_imm8 | VEX_Vinsertf128_ymm_ymm_xmmm128_imm8 => {
            let desc = VectorDesc::vex256(false);
            let into_hi = (i.immediate8() & 1) != 0;
            let (lo, hi) = read_ymm_halves(b, i, 1, into_hi, !into_hi)?;
            let s2 = read_src(b, i, 2, VectorDesc::vex128(false))?;
            let val = if into_hi {
                b.concat(s2, lo.expect("low half read"))
            } else {
                b.concat(hi.expect("high half read"), s2)
            };
            write_dst(b, i, desc, val)?;
            return Ok(true);
        }
        VEX_Vperm2i128_ymm_ymm_ymmm256_imm8 | VEX_Vperm2f128_ymm_ymm_ymmm256_imm8 => {
            let desc = VectorDesc::vex256(false);
            let imm = i.immediate8();
            let lo_sel = (imm & 3, (imm & 0x08) != 0);
            let hi_sel = ((imm >> 4) & 3, (imm & 0x80) != 0);
            let uses = |target: u8| {
                (!lo_sel.1 && lo_sel.0 == target) || (!hi_sel.1 && hi_sel.0 == target)
            };
            let s2_mem = i.op_kind(2) == OpKind::Memory;
            let s1_lo_need = uses(0);
            let s1_hi_need = uses(1);
            let s2_lo_need = s2_mem || uses(2);
            let s2_hi_need = s2_mem || uses(3);
            let same_reg = i.op_kind(1) == OpKind::Register
                && i.op_kind(2) == OpKind::Register
                && i.op_register(1) == i.op_register(2);
            let (s1_lo, s1_hi) = if same_reg {
                read_ymm_halves(b, i, 1, s1_lo_need || s2_lo_need, s1_hi_need || s2_hi_need)?
            } else {
                read_ymm_halves(b, i, 1, s1_lo_need, s1_hi_need)?
            };
            let (s2_lo, s2_hi) = if same_reg {
                (s1_lo, s1_hi)
            } else {
                read_ymm_halves(b, i, 2, s2_lo_need, s2_hi_need)?
            };
            let pick = |sel: (u8, bool)| {
                if sel.1 {
                    lit(XMM_WIDTH, 0)
                } else {
                    match sel.0 {
                        0 => s1_lo.expect("s1.lo read"),
                        1 => s1_hi.expect("s1.hi read"),
                        2 => s2_lo.expect("s2.lo read"),
                        _ => s2_hi.expect("s2.hi read"),
                    }
                }
            };
            let lo = pick(lo_sel);
            let hi = pick(hi_sel);
            let merged = b.concat(hi, lo);
            write_dst(b, i, desc, merged)?;
            return Ok(true);
        }
        VEX_Vpermq_ymm_ymmm256_imm8 | VEX_Vpermpd_ymm_ymmm256_imm8 => {
            let desc = VectorDesc::vex256(false);
            let imm = u16::from(i.immediate8());
            let is_mem = i.op_kind(1) == OpKind::Memory;
            let need_lo = is_mem || (0..4u16).any(|n| ((imm >> (2 * n)) & 3) < 2);
            let need_hi = is_mem || (0..4u16).any(|n| ((imm >> (2 * n)) & 3) >= 2);
            let (lo, hi) = read_ymm_halves(b, i, 1, need_lo, need_hi)?;
            let val = lanes(b, 4, |b, n| {
                let idx = (imm >> (2 * n)) & 3;
                if idx < 2 {
                    lane(b, lo.expect("lo half read"), Width::B64, idx)
                } else {
                    lane(b, hi.expect("hi half read"), Width::B64, idx - 2)
                }
            });
            write_dst(b, i, desc, val)?;
            return Ok(true);
        }
        VEX_Vpermd_ymm_ymm_ymmm256 | VEX_Vpermps_ymm_ymm_ymmm256 => {
            let desc = VectorDesc::vex256(false);
            let (idx_vec, data_vec) = capture_binary(b, i, desc)?;
            let elems: Vec<Val> = (0..8u16).map(|k| lane(b, data_vec, Width::B32, k)).collect();
            let val = lanes(b, 8, |b, n| {
                let sel = b.extract(idx_vec, n * 32, Width::new(3).expect("3-bit perm index"));
                let mut acc = elems[0];
                for (k, &elem) in elems.iter().enumerate().skip(1) {
                    let eq = b.bin(Binary::Eq, sel, lit(Width::new(3).expect("3-bit perm index"), k as u64));
                    acc = b.emit(Op::Select, Width::B32, &[eq, elem, acc]);
                }
                acc
            });
            write_dst(b, i, desc, val)?;
            return Ok(true);
        }
        VEX_Vpermilps_xmm_xmmm128_imm8 | VEX_Vpermilps_ymm_ymmm256_imm8 => {
            let desc = if code == VEX_Vpermilps_ymm_ymmm256_imm8 {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let src = read_src(b, i, 1, desc)?;
            let imm = u16::from(i.immediate8());
            let val = per_128_lane(b, desc, |b, off| {
                lanes(b, 4, |b, n| lane_in_chunk(b, src, off, Width::B32, (imm >> (2 * n)) & 3))
            });
            write_dst(b, i, desc, val)?;
            return Ok(true);
        }
        VEX_Vpermilpd_xmm_xmmm128_imm8 | VEX_Vpermilpd_ymm_ymmm256_imm8 => {
            let desc = if code == VEX_Vpermilpd_ymm_ymmm256_imm8 {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let src = read_src(b, i, 1, desc)?;
            let imm = u16::from(i.immediate8());
            let val = per_128_lane(b, desc, |b, off| {
                let b_idx = if desc.width() == YMM_WIDTH && off == 128 { 2 } else { 0 };
                let l0 = lane_in_chunk(b, src, off, Width::B64, (imm >> b_idx) & 1);
                let l1 = lane_in_chunk(b, src, off, Width::B64, (imm >> (b_idx + 1)) & 1);
                b.concat(l1, l0)
            });
            write_dst(b, i, desc, val)?;
            return Ok(true);
        }
        VEX_Vpermilps_xmm_xmm_xmmm128 | VEX_Vpermilps_ymm_ymm_ymmm256 => {
            let desc = if code == VEX_Vpermilps_ymm_ymm_ymmm256 {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let (data_vec, ctrl_vec) = capture_binary(b, i, desc)?;
            let val = per_128_lane(b, desc, |b, off| {
                let elems: Vec<Val> = (0..4u16).map(|k| lane_in_chunk(b, data_vec, off, Width::B32, k)).collect();
                let two_bit = Width::new(2).expect("2-bit permilps index");
                lanes(b, 4, |b, n| {
                    let sel = b.extract(ctrl_vec, off + n * 32, two_bit);
                    let mut acc = elems[0];
                    for (k, &elem) in elems.iter().enumerate().skip(1) {
                        let eq = b.bin(Binary::Eq, sel, lit(two_bit, k as u64));
                        acc = b.emit(Op::Select, Width::B32, &[eq, elem, acc]);
                    }
                    acc
                })
            });
            write_dst(b, i, desc, val)?;
            return Ok(true);
        }
        VEX_Vpermilpd_xmm_xmm_xmmm128 | VEX_Vpermilpd_ymm_ymm_ymmm256 => {
            let desc = if code == VEX_Vpermilpd_ymm_ymm_ymmm256 {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let (data_vec, ctrl_vec) = capture_binary(b, i, desc)?;
            let val = per_128_lane(b, desc, |b, off| {
                let e0 = lane_in_chunk(b, data_vec, off, Width::B64, 0);
                let e1 = lane_in_chunk(b, data_vec, off, Width::B64, 1);
                let s0 = b.extract(ctrl_vec, off + 1, Width::B1);
                let s1 = b.extract(ctrl_vec, off + 65, Width::B1);
                let l0 = b.emit(Op::Select, Width::B64, &[s0, e1, e0]);
                let l1 = b.emit(Op::Select, Width::B64, &[s1, e1, e0]);
                b.concat(l1, l0)
            });
            write_dst(b, i, desc, val)?;
            return Ok(true);
        }
        _ => {}
    }

    // `vpblendvb` (explicit op3 mask!)
    if matches!(code, VEX_Vpblendvb_xmm_xmm_xmmm128_xmm | VEX_Vpblendvb_ymm_ymm_ymmm256_ymm) {
        let desc = if code == VEX_Vpblendvb_ymm_ymm_ymmm256_ymm {
            VectorDesc::vex256(false)
        } else {
            VectorDesc::vex128(false)
        };
        let val = lift_pblendvb_desc(b, i, desc)?;
        write_dst(b, i, desc, val)?;
        return Ok(true);
    }

    // `vpblendw` (`Per128`!) and `vpblendd` (`WholeVector`!)
    if matches!(code, VEX_Vpblendw_xmm_xmm_xmmm128_imm8 | VEX_Vpblendw_ymm_ymm_ymmm256_imm8) {
        let desc = if code == VEX_Vpblendw_ymm_ymm_ymmm256_imm8 {
            VectorDesc::vex256_per_lane(false)
        } else {
            VectorDesc::vex128_per_lane(false)
        };
        let (lhs, rhs) = capture_binary(b, i, desc)?;
        let imm = i.immediate8();
        let val = per_128_lane(b, desc, |b, off| {
            lanes(b, 8, |b, n| {
                if ((imm >> n) & 1) != 0 {
                    lane_in_chunk(b, rhs, off, Width::B16, n)
                } else {
                    lane_in_chunk(b, lhs, off, Width::B16, n)
                }
            })
        });
        write_dst(b, i, desc, val)?;
        return Ok(true);
    }
    if matches!(code, VEX_Vpblendd_xmm_xmm_xmmm128_imm8 | VEX_Vpblendd_ymm_ymm_ymmm256_imm8) {
        if code == VEX_Vpblendd_ymm_ymm_ymmm256_imm8 {
            lift_vex256_imm_blend(b, i, Width::B32)?;
            return Ok(true);
        }
        let desc = VectorDesc::vex128(false);
        let (lhs, rhs) = capture_binary(b, i, desc)?;
        let imm = i.immediate8();
        let val = lanes(b, 4, |b, n| {
            if ((imm >> n) & 1) != 0 { lane(b, rhs, Width::B32, n) } else { lane(b, lhs, Width::B32, n) }
        });
        write_dst(b, i, desc, val)?;
        return Ok(true);
    }

    // Simple lane-map add/sub/mul
    if let Some((desc, lane_w, bin_op)) = match code {
        VEX_Vpaddb_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Width::B8, Binary::Add)),
        VEX_Vpaddb_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Width::B8, Binary::Add)),
        VEX_Vpaddw_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Width::B16, Binary::Add)),
        VEX_Vpaddw_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Width::B16, Binary::Add)),
        VEX_Vpaddd_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Width::B32, Binary::Add)),
        VEX_Vpaddd_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Width::B32, Binary::Add)),
        VEX_Vpaddq_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Width::B64, Binary::Add)),
        VEX_Vpaddq_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Width::B64, Binary::Add)),
        VEX_Vpsubb_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Width::B8, Binary::Sub)),
        VEX_Vpsubb_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Width::B8, Binary::Sub)),
        VEX_Vpsubw_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Width::B16, Binary::Sub)),
        VEX_Vpsubw_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Width::B16, Binary::Sub)),
        VEX_Vpsubd_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Width::B32, Binary::Sub)),
        VEX_Vpsubd_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Width::B32, Binary::Sub)),
        VEX_Vpsubq_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Width::B64, Binary::Sub)),
        VEX_Vpsubq_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Width::B64, Binary::Sub)),
        VEX_Vpmullw_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Width::B16, Binary::Mul)),
        VEX_Vpmullw_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Width::B16, Binary::Mul)),
        VEX_Vpmulld_xmm_xmm_xmmm128 => Some((VectorDesc::vex128(false), Width::B32, Binary::Mul)),
        VEX_Vpmulld_ymm_ymm_ymmm256 => Some((VectorDesc::vex256(false), Width::B32, Binary::Mul)),
        _ => None,
    } {
        let (lhs, rhs) = capture_binary(b, i, desc)?;
        let val = b.emit(packed(lane_w, bin_op), desc.width(), &[lhs, rhs]);
        write_dst(b, i, desc, val)?;
        return Ok(true);
    }

    int_ops_extended(b, i)
}

fn int_ops_extended(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    let code = i.code();

    // `vpshufb`, `vpalignr`, `vpshufd`, `vpshufhw`, `vpshuflw`, `vshufps`, `vshufpd` (`Per128`!)
    let (desc, val) = match code {
        VEX_Vpshufb_xmm_xmm_xmmm128 | VEX_Vpshufb_ymm_ymm_ymmm256 => {
            let desc = if code == VEX_Vpshufb_ymm_ymm_ymmm256 {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let (data, ctrl) = capture_binary(b, i, desc)?;
            let mask = b.const_bits(Bits::from_le_bytes(XMM_WIDTH, &[0x8fu8; 16]));
            let val = per_128_lane(b, desc, |b, off| {
                let d_chunk = chunk_slice(b, data, off);
                let c_chunk = chunk_slice(b, ctrl, off);
                let indices = b.bin(Binary::And, c_chunk, mask);
                b.emit(Op::ByteSelect, XMM_WIDTH, &[d_chunk, indices])
            });
            (desc, val)
        }
        VEX_Vpalignr_xmm_xmm_xmmm128_imm8 | VEX_Vpalignr_ymm_ymm_ymmm256_imm8 => {
            let desc = if code == VEX_Vpalignr_ymm_ymm_ymmm256_imm8 {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let imm = u16::from(i.immediate8());
            let val = per_128_lane(b, desc, |b, off| {
                if imm >= 32 {
                    lit(XMM_WIDTH, 0)
                } else {
                    let l_chunk = chunk_slice(b, lhs, off);
                    let r_chunk = chunk_slice(b, rhs, off);
                    let pair = b.concat(l_chunk, r_chunk);
                    let shifted = if imm == 0 {
                        pair
                    } else {
                        b.bin(Binary::LShr, pair, lit(YMM_WIDTH, u64::from(imm) * 8))
                    };
                    b.extract(shifted, 0, XMM_WIDTH)
                }
            });
            (desc, val)
        }
        VEX_Vpshufd_xmm_xmmm128_imm8 | VEX_Vpshufd_ymm_ymmm256_imm8 => {
            let desc = if code == VEX_Vpshufd_ymm_ymmm256_imm8 {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let src = read_src(b, i, 1, desc)?;
            let imm = u16::from(i.immediate8());
            let val = per_128_lane(b, desc, |b, off| {
                lanes(b, 4, |b, n| lane_in_chunk(b, src, off, Width::B32, (imm >> (2 * n)) & 3))
            });
            (desc, val)
        }
        VEX_Vpshuflw_xmm_xmmm128_imm8
        | VEX_Vpshuflw_ymm_ymmm256_imm8
        | VEX_Vpshufhw_xmm_xmmm128_imm8
        | VEX_Vpshufhw_ymm_ymmm256_imm8 => {
            let is_ymm = matches!(code, VEX_Vpshuflw_ymm_ymmm256_imm8 | VEX_Vpshufhw_ymm_ymmm256_imm8);
            let high = matches!(code, VEX_Vpshufhw_xmm_xmmm128_imm8 | VEX_Vpshufhw_ymm_ymmm256_imm8);
            let desc = if is_ymm {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let src = read_src(b, i, 1, desc)?;
            let imm = u16::from(i.immediate8());
            let base = if high { 4 } else { 0 };
            let val = per_128_lane(b, desc, |b, off| {
                let shuffled = lanes(b, 4, |b, n| {
                    lane_in_chunk(b, src, off, Width::B16, base + ((imm >> (2 * n)) & 3))
                });
                let fixed = lane_in_chunk(b, src, off, Width::B64, u16::from(!high));
                if high { b.concat(shuffled, fixed) } else { b.concat(fixed, shuffled) }
            });
            (desc, val)
        }
        VEX_Vshufps_xmm_xmm_xmmm128_imm8 | VEX_Vshufps_ymm_ymm_ymmm256_imm8 => {
            let desc = if code == VEX_Vshufps_ymm_ymm_ymmm256_imm8 {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let imm = u16::from(i.immediate8());
            let val = per_128_lane(b, desc, |b, off| {
                lanes(b, 4, |b, n| {
                    lane_in_chunk(b, if n < 2 { lhs } else { rhs }, off, Width::B32, (imm >> (2 * n)) & 3)
                })
            });
            (desc, val)
        }
        VEX_Vshufpd_xmm_xmm_xmmm128_imm8 | VEX_Vshufpd_ymm_ymm_ymmm256_imm8 => {
            let desc = if code == VEX_Vshufpd_ymm_ymm_ymmm256_imm8 {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let imm = u16::from(i.immediate8());
            let val = per_128_lane(b, desc, |b, off| {
                let b_idx = if desc.width() == YMM_WIDTH && off == 128 { 2 } else { 0 };
                let lo = lane_in_chunk(b, lhs, off, Width::B64, (imm >> b_idx) & 1);
                let hi = lane_in_chunk(b, rhs, off, Width::B64, (imm >> (b_idx + 1)) & 1);
                b.concat(hi, lo)
            });
            (desc, val)
        }
        // Interleaves (`Per128`!)
        VEX_Vpunpcklbw_xmm_xmm_xmmm128
        | VEX_Vpunpcklbw_ymm_ymm_ymmm256
        | VEX_Vpunpckhbw_xmm_xmm_xmmm128
        | VEX_Vpunpckhbw_ymm_ymm_ymmm256
        | VEX_Vpunpcklwd_xmm_xmm_xmmm128
        | VEX_Vpunpcklwd_ymm_ymm_ymmm256
        | VEX_Vpunpckhwd_xmm_xmm_xmmm128
        | VEX_Vpunpckhwd_ymm_ymm_ymmm256
        | VEX_Vpunpckldq_xmm_xmm_xmmm128
        | VEX_Vpunpckldq_ymm_ymm_ymmm256
        | VEX_Vpunpckhdq_xmm_xmm_xmmm128
        | VEX_Vpunpckhdq_ymm_ymm_ymmm256
        | VEX_Vpunpcklqdq_xmm_xmm_xmmm128
        | VEX_Vpunpcklqdq_ymm_ymm_ymmm256
        | VEX_Vpunpckhqdq_xmm_xmm_xmmm128
        | VEX_Vpunpckhqdq_ymm_ymm_ymmm256
        | VEX_Vunpcklps_xmm_xmm_xmmm128
        | VEX_Vunpcklps_ymm_ymm_ymmm256
        | VEX_Vunpckhps_xmm_xmm_xmmm128
        | VEX_Vunpckhps_ymm_ymm_ymmm256
        | VEX_Vunpcklpd_xmm_xmm_xmmm128
        | VEX_Vunpcklpd_ymm_ymm_ymmm256
        | VEX_Vunpckhpd_xmm_xmm_xmmm128
        | VEX_Vunpckhpd_ymm_ymm_ymmm256 => {
            let (is_ymm, w, high) = match code {
                VEX_Vpunpcklbw_xmm_xmm_xmmm128 => (false, Width::B8, false),
                VEX_Vpunpcklbw_ymm_ymm_ymmm256 => (true, Width::B8, false),
                VEX_Vpunpckhbw_xmm_xmm_xmmm128 => (false, Width::B8, true),
                VEX_Vpunpckhbw_ymm_ymm_ymmm256 => (true, Width::B8, true),
                VEX_Vpunpcklwd_xmm_xmm_xmmm128 => (false, Width::B16, false),
                VEX_Vpunpcklwd_ymm_ymm_ymmm256 => (true, Width::B16, false),
                VEX_Vpunpckhwd_xmm_xmm_xmmm128 => (false, Width::B16, true),
                VEX_Vpunpckhwd_ymm_ymm_ymmm256 => (true, Width::B16, true),
                VEX_Vpunpckldq_xmm_xmm_xmmm128 | VEX_Vunpcklps_xmm_xmm_xmmm128 => (false, Width::B32, false),
                VEX_Vpunpckldq_ymm_ymm_ymmm256 | VEX_Vunpcklps_ymm_ymm_ymmm256 => (true, Width::B32, false),
                VEX_Vpunpckhdq_xmm_xmm_xmmm128 | VEX_Vunpckhps_xmm_xmm_xmmm128 => (false, Width::B32, true),
                VEX_Vpunpckhdq_ymm_ymm_ymmm256 | VEX_Vunpckhps_ymm_ymm_ymmm256 => (true, Width::B32, true),
                VEX_Vpunpcklqdq_xmm_xmm_xmmm128 | VEX_Vunpcklpd_xmm_xmm_xmmm128 => (false, Width::B64, false),
                VEX_Vpunpcklqdq_ymm_ymm_ymmm256 | VEX_Vunpcklpd_ymm_ymm_ymmm256 => (true, Width::B64, false),
                VEX_Vpunpckhqdq_xmm_xmm_xmmm128 | VEX_Vunpckhpd_xmm_xmm_xmmm128 => (false, Width::B64, true),
                _ => (true, Width::B64, true),
            };
            let desc = if is_ymm {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let base = if high { 64 / w.bits() } else { 0 };
            let val = per_128_lane(b, desc, |b, off| {
                lanes(b, 128 / w.bits(), |b, n| {
                    lane_in_chunk(b, if n % 2 == 0 { lhs } else { rhs }, off, w, base + n / 2)
                })
            });
            (desc, val)
        }
        // Packs (`Per128`!)
        VEX_Vpackuswb_xmm_xmm_xmmm128
        | VEX_Vpackuswb_ymm_ymm_ymmm256
        | VEX_Vpacksswb_xmm_xmm_xmmm128
        | VEX_Vpacksswb_ymm_ymm_ymmm256
        | VEX_Vpackssdw_xmm_xmm_xmmm128
        | VEX_Vpackssdw_ymm_ymm_ymmm256
        | VEX_Vpackusdw_xmm_xmm_xmmm128
        | VEX_Vpackusdw_ymm_ymm_ymmm256 => {
            let is_ymm = matches!(
                code,
                VEX_Vpackuswb_ymm_ymm_ymmm256
                    | VEX_Vpacksswb_ymm_ymm_ymmm256
                    | VEX_Vpackssdw_ymm_ymm_ymmm256
                    | VEX_Vpackusdw_ymm_ymm_ymmm256
            );
            let desc = if is_ymm {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let (src_w, dst_w) = if matches!(
                code,
                VEX_Vpackssdw_xmm_xmm_xmmm128
                    | VEX_Vpackssdw_ymm_ymm_ymmm256
                    | VEX_Vpackusdw_xmm_xmm_xmmm128
                    | VEX_Vpackusdw_ymm_ymm_ymmm256
            ) {
                (Width::B32, Width::B16)
            } else {
                (Width::B16, Width::B8)
            };
            let unsigned = matches!(
                code,
                VEX_Vpackuswb_xmm_xmm_xmmm128
                    | VEX_Vpackuswb_ymm_ymm_ymmm256
                    | VEX_Vpackusdw_xmm_xmm_xmmm128
                    | VEX_Vpackusdw_ymm_ymm_ymmm256
            );
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let sign_bit = 1u64 << (dst_w.bits() - 1);
            let min = if unsigned { 0 } else { sign_bit.wrapping_neg() };
            let max = if unsigned { 2 * sign_bit - 1 } else { sign_bit - 1 };
            let per_input = 128 / src_w.bits();
            let val = per_128_lane(b, desc, |b, off| {
                lanes(b, 2 * per_input, |b, n| {
                    let v = lane_in_chunk(b, if n < per_input { lhs } else { rhs }, off, src_w, n % per_input);
                    let below = b.bin(Binary::SLt, v, lit(src_w, min));
                    let above = b.bin(Binary::SLt, lit(src_w, max), v);
                    let trunc = b.extract(v, 0, dst_w);
                    let v = b.emit(Op::Select, dst_w, &[below, lit(dst_w, min), trunc]);
                    b.emit(Op::Select, dst_w, &[above, lit(dst_w, max), v])
                })
            });
            (desc, val)
        }
        // Horizontal int add/sub (`Per128`!)
        VEX_Vphaddw_xmm_xmm_xmmm128
        | VEX_Vphaddw_ymm_ymm_ymmm256
        | VEX_Vphaddd_xmm_xmm_xmmm128
        | VEX_Vphaddd_ymm_ymm_ymmm256
        | VEX_Vphsubw_xmm_xmm_xmmm128
        | VEX_Vphsubw_ymm_ymm_ymmm256
        | VEX_Vphsubd_xmm_xmm_xmmm128
        | VEX_Vphsubd_ymm_ymm_ymmm256 => {
            let is_ymm = matches!(
                code,
                VEX_Vphaddw_ymm_ymm_ymmm256
                    | VEX_Vphaddd_ymm_ymm_ymmm256
                    | VEX_Vphsubw_ymm_ymm_ymmm256
                    | VEX_Vphsubd_ymm_ymm_ymmm256
            );
            let w = if matches!(
                code,
                VEX_Vphaddw_xmm_xmm_xmmm128
                    | VEX_Vphaddw_ymm_ymm_ymmm256
                    | VEX_Vphsubw_xmm_xmm_xmmm128
                    | VEX_Vphsubw_ymm_ymm_ymmm256
            ) {
                Width::B16
            } else {
                Width::B32
            };
            let op = if matches!(
                code,
                VEX_Vphaddw_xmm_xmm_xmmm128
                    | VEX_Vphaddw_ymm_ymm_ymmm256
                    | VEX_Vphaddd_xmm_xmm_xmmm128
                    | VEX_Vphaddd_ymm_ymm_ymmm256
            ) {
                Binary::Add
            } else {
                Binary::Sub
            };
            let desc = if is_ymm {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let count = 128 / w.bits();
            let half = count / 2;
            let val = per_128_lane(b, desc, |b, off| {
                lanes(b, count, |b, n| {
                    let (vec, p) = if n < half { (lhs, n) } else { (rhs, n - half) };
                    let a = lane_in_chunk(b, vec, off, w, 2 * p);
                    let c = lane_in_chunk(b, vec, off, w, 2 * p + 1);
                    b.bin(op, a, c)
                })
            });
            (desc, val)
        }
        // Shifts: byte-lane shifts (`Per128`), element shifts (imm or xmm/m128 count), AVX2 variable shifts
        VEX_Vpslldq_xmm_xmm_imm8
        | VEX_Vpslldq_ymm_ymm_imm8
        | VEX_Vpsrldq_xmm_xmm_imm8
        | VEX_Vpsrldq_ymm_ymm_imm8 => {
            let is_ymm = matches!(code, VEX_Vpslldq_ymm_ymm_imm8 | VEX_Vpsrldq_ymm_ymm_imm8);
            let desc = if is_ymm {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let src = read_src(b, i, 1, desc)?;
            let op = if matches!(code, VEX_Vpslldq_xmm_xmm_imm8 | VEX_Vpslldq_ymm_ymm_imm8) {
                Binary::Shl
            } else {
                Binary::LShr
            };
            let shift = u64::from(i.immediate8().min(16)) * 8;
            let val = per_128_lane(b, desc, |b, off| {
                let chunk = chunk_slice(b, src, off);
                b.bin(op, chunk, lit(XMM_WIDTH, shift))
            });
            (desc, val)
        }
        VEX_Vpsllvd_xmm_xmm_xmmm128
        | VEX_Vpsllvd_ymm_ymm_ymmm256
        | VEX_Vpsllvq_xmm_xmm_xmmm128
        | VEX_Vpsllvq_ymm_ymm_ymmm256
        | VEX_Vpsrlvd_xmm_xmm_xmmm128
        | VEX_Vpsrlvd_ymm_ymm_ymmm256
        | VEX_Vpsrlvq_xmm_xmm_xmmm128
        | VEX_Vpsrlvq_ymm_ymm_ymmm256
        | VEX_Vpsravd_xmm_xmm_xmmm128
        | VEX_Vpsravd_ymm_ymm_ymmm256 => {
            let is_ymm = matches!(
                code,
                VEX_Vpsllvd_ymm_ymm_ymmm256
                    | VEX_Vpsllvq_ymm_ymm_ymmm256
                    | VEX_Vpsrlvd_ymm_ymm_ymmm256
                    | VEX_Vpsrlvq_ymm_ymm_ymmm256
                    | VEX_Vpsravd_ymm_ymm_ymmm256
            );
            let w = if matches!(
                code,
                VEX_Vpsllvq_xmm_xmm_xmmm128
                    | VEX_Vpsllvq_ymm_ymm_ymmm256
                    | VEX_Vpsrlvq_xmm_xmm_xmmm128
                    | VEX_Vpsrlvq_ymm_ymm_ymmm256
            ) {
                Width::B64
            } else {
                Width::B32
            };
            let op = match code {
                VEX_Vpsllvd_xmm_xmm_xmmm128
                | VEX_Vpsllvd_ymm_ymm_ymmm256
                | VEX_Vpsllvq_xmm_xmm_xmmm128
                | VEX_Vpsllvq_ymm_ymm_ymmm256 => Binary::Shl,
                VEX_Vpsravd_xmm_xmm_xmmm128 | VEX_Vpsravd_ymm_ymm_ymmm256 => Binary::AShr,
                _ => Binary::LShr,
            };
            let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / w.bits(), |b, n| {
                let elem = lane(b, lhs, w, n);
                let cnt = lane(b, rhs, w, n);
                let limit = lit(w, w.bits().into());
                let small = b.bin(Binary::ULt, cnt, limit);
                let clamped = b.emit(Op::Select, w, &[small, cnt, limit]);
                b.bin(op, elem, clamped)
            });
            (desc, val)
        }
        _ => return int_ops_tail(b, i),
    };
    write_dst(b, i, desc, val)?;
    Ok(true)
}

fn int_ops_tail(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    let code = i.code();

    // Uniform packed element shifts (imm or XMM/m128 count even for YMM dst)
    if let Some((is_ymm, w, op)) = match code {
        VEX_Vpsllw_xmm_xmm_xmmm128 | VEX_Vpsllw_xmm_xmm_imm8 => Some((false, Width::B16, Binary::Shl)),
        VEX_Vpsllw_ymm_ymm_xmmm128 | VEX_Vpsllw_ymm_ymm_imm8 => Some((true, Width::B16, Binary::Shl)),
        VEX_Vpslld_xmm_xmm_xmmm128 | VEX_Vpslld_xmm_xmm_imm8 => Some((false, Width::B32, Binary::Shl)),
        VEX_Vpslld_ymm_ymm_xmmm128 | VEX_Vpslld_ymm_ymm_imm8 => Some((true, Width::B32, Binary::Shl)),
        VEX_Vpsllq_xmm_xmm_xmmm128 | VEX_Vpsllq_xmm_xmm_imm8 => Some((false, Width::B64, Binary::Shl)),
        VEX_Vpsllq_ymm_ymm_xmmm128 | VEX_Vpsllq_ymm_ymm_imm8 => Some((true, Width::B64, Binary::Shl)),
        VEX_Vpsrlw_xmm_xmm_xmmm128 | VEX_Vpsrlw_xmm_xmm_imm8 => Some((false, Width::B16, Binary::LShr)),
        VEX_Vpsrlw_ymm_ymm_xmmm128 | VEX_Vpsrlw_ymm_ymm_imm8 => Some((true, Width::B16, Binary::LShr)),
        VEX_Vpsrld_xmm_xmm_xmmm128 | VEX_Vpsrld_xmm_xmm_imm8 => Some((false, Width::B32, Binary::LShr)),
        VEX_Vpsrld_ymm_ymm_xmmm128 | VEX_Vpsrld_ymm_ymm_imm8 => Some((true, Width::B32, Binary::LShr)),
        VEX_Vpsrlq_xmm_xmm_xmmm128 | VEX_Vpsrlq_xmm_xmm_imm8 => Some((false, Width::B64, Binary::LShr)),
        VEX_Vpsrlq_ymm_ymm_xmmm128 | VEX_Vpsrlq_ymm_ymm_imm8 => Some((true, Width::B64, Binary::LShr)),
        VEX_Vpsraw_xmm_xmm_xmmm128 | VEX_Vpsraw_xmm_xmm_imm8 => Some((false, Width::B16, Binary::AShr)),
        VEX_Vpsraw_ymm_ymm_xmmm128 | VEX_Vpsraw_ymm_ymm_imm8 => Some((true, Width::B16, Binary::AShr)),
        VEX_Vpsrad_xmm_xmm_xmmm128 | VEX_Vpsrad_xmm_xmm_imm8 => Some((false, Width::B32, Binary::AShr)),
        VEX_Vpsrad_ymm_ymm_xmmm128 | VEX_Vpsrad_ymm_ymm_imm8 => Some((true, Width::B32, Binary::AShr)),
        _ => None,
    } {
        let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
        let src = read_src(b, i, 1, desc)?;
        let count = if i.op_kind(2) == OpKind::Immediate8 {
            lit(w, u64::from(i.immediate8()))
        } else {
            let cnt_vec = read_src(b, i, 2, VectorDesc::vex128(false))?;
            let cnt64 = b.extract(cnt_vec, 0, Width::B64);
            if w == Width::B64 {
                cnt64
            } else {
                let limit = lit(Width::B64, w.bits().into());
                let small = b.bin(Binary::ULt, cnt64, limit);
                let cnt_w = b.extract(cnt64, 0, w);
                b.emit(Op::Select, w, &[small, cnt_w, lit(w, w.bits().into())])
            }
        };
        let val = lanes(b, desc.width().bits() / w.bits(), |b, n| {
            let elem = lane(b, src, w, n);
            b.bin(op, elem, count)
        });
        write_dst(b, i, desc, val)?;
        return Ok(true);
    }

    // `vpmovzx*` / `vpmovsx*`
    if let Some((is_ymm, src_w, dst_w, mem_w, signed)) = match code {
        VEX_Vpmovzxbw_xmm_xmmm64 => Some((false, Width::B8, Width::B16, Width::B64, false)),
        VEX_Vpmovzxbw_ymm_xmmm128 => Some((true, Width::B8, Width::B16, XMM_WIDTH, false)),
        VEX_Vpmovzxbd_xmm_xmmm32 => Some((false, Width::B8, Width::B32, Width::B32, false)),
        VEX_Vpmovzxbd_ymm_xmmm64 => Some((true, Width::B8, Width::B32, Width::B64, false)),
        VEX_Vpmovzxbq_xmm_xmmm16 => Some((false, Width::B8, Width::B64, Width::B16, false)),
        VEX_Vpmovzxbq_ymm_xmmm32 => Some((true, Width::B8, Width::B64, Width::B32, false)),
        VEX_Vpmovzxwd_xmm_xmmm64 => Some((false, Width::B16, Width::B32, Width::B64, false)),
        VEX_Vpmovzxwd_ymm_xmmm128 => Some((true, Width::B16, Width::B32, XMM_WIDTH, false)),
        VEX_Vpmovzxwq_xmm_xmmm32 => Some((false, Width::B16, Width::B64, Width::B32, false)),
        VEX_Vpmovzxwq_ymm_xmmm64 => Some((true, Width::B16, Width::B64, Width::B64, false)),
        VEX_Vpmovzxdq_xmm_xmmm64 => Some((false, Width::B32, Width::B64, Width::B64, false)),
        VEX_Vpmovzxdq_ymm_xmmm128 => Some((true, Width::B32, Width::B64, XMM_WIDTH, false)),
        VEX_Vpmovsxbw_xmm_xmmm64 => Some((false, Width::B8, Width::B16, Width::B64, true)),
        VEX_Vpmovsxbw_ymm_xmmm128 => Some((true, Width::B8, Width::B16, XMM_WIDTH, true)),
        VEX_Vpmovsxbd_xmm_xmmm32 => Some((false, Width::B8, Width::B32, Width::B32, true)),
        VEX_Vpmovsxbd_ymm_xmmm64 => Some((true, Width::B8, Width::B32, Width::B64, true)),
        VEX_Vpmovsxbq_xmm_xmmm16 => Some((false, Width::B8, Width::B64, Width::B16, true)),
        VEX_Vpmovsxbq_ymm_xmmm32 => Some((true, Width::B8, Width::B64, Width::B32, true)),
        VEX_Vpmovsxwd_xmm_xmmm64 => Some((false, Width::B16, Width::B32, Width::B64, true)),
        VEX_Vpmovsxwd_ymm_xmmm128 => Some((true, Width::B16, Width::B32, XMM_WIDTH, true)),
        VEX_Vpmovsxwq_xmm_xmmm32 => Some((false, Width::B16, Width::B64, Width::B32, true)),
        VEX_Vpmovsxwq_ymm_xmmm64 => Some((true, Width::B16, Width::B64, Width::B64, true)),
        VEX_Vpmovsxdq_xmm_xmmm64 => Some((false, Width::B32, Width::B64, Width::B64, true)),
        VEX_Vpmovsxdq_ymm_xmmm128 => Some((true, Width::B32, Width::B64, XMM_WIDTH, true)),
        _ => None,
    } {
        let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
        let src = read_narrow_or_xmm(b, i, 1, mem_w)?;
        let val = lanes(b, desc.width().bits() / dst_w.bits(), |b, n| {
            let elem = lane(b, src, src_w, n);
            b.extend(elem, dst_w, signed)
        });
        write_dst(b, i, desc, val)?;
        return Ok(true);
    }

    // `vpabs*`, `vpsign*`, `vpmulh*`, `vpmuludq`, `vpmuldq`, `vpmaddwd`, `vpmulhrsw`, `vpsadbw`
    let (desc, val) = match code {
        VEX_Vpabsb_xmm_xmmm128
        | VEX_Vpabsb_ymm_ymmm256
        | VEX_Vpabsw_xmm_xmmm128
        | VEX_Vpabsw_ymm_ymmm256
        | VEX_Vpabsd_xmm_xmmm128
        | VEX_Vpabsd_ymm_ymmm256 => {
            let (is_ymm, w) = match code {
                VEX_Vpabsb_xmm_xmmm128 => (false, Width::B8),
                VEX_Vpabsb_ymm_ymmm256 => (true, Width::B8),
                VEX_Vpabsw_xmm_xmmm128 => (false, Width::B16),
                VEX_Vpabsw_ymm_ymmm256 => (true, Width::B16),
                VEX_Vpabsd_xmm_xmmm128 => (false, Width::B32),
                _ => (true, Width::B32),
            };
            let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
            let src = read_src(b, i, 1, desc)?;
            let val = lanes(b, desc.width().bits() / w.bits(), |b, n| {
                let x = lane(b, src, w, n);
                let neg = b.un(Unary::Neg, x);
                let is_neg = b.extract(x, w.bits() - 1, Width::B1);
                b.emit(Op::Select, w, &[is_neg, neg, x])
            });
            (desc, val)
        }
        VEX_Vpsignb_xmm_xmm_xmmm128
        | VEX_Vpsignb_ymm_ymm_ymmm256
        | VEX_Vpsignw_xmm_xmm_xmmm128
        | VEX_Vpsignw_ymm_ymm_ymmm256
        | VEX_Vpsignd_xmm_xmm_xmmm128
        | VEX_Vpsignd_ymm_ymm_ymmm256 => {
            let (is_ymm, w) = match code {
                VEX_Vpsignb_xmm_xmm_xmmm128 => (false, Width::B8),
                VEX_Vpsignb_ymm_ymm_ymmm256 => (true, Width::B8),
                VEX_Vpsignw_xmm_xmm_xmmm128 => (false, Width::B16),
                VEX_Vpsignw_ymm_ymm_ymmm256 => (true, Width::B16),
                VEX_Vpsignd_xmm_xmm_xmmm128 => (false, Width::B32),
                _ => (true, Width::B32),
            };
            let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / w.bits(), |b, n| {
                let l = lane(b, lhs, w, n);
                let r = lane(b, rhs, w, n);
                let neg = b.un(Unary::Neg, l);
                let is_neg = b.extract(r, w.bits() - 1, Width::B1);
                let is_zero = b.bin(Binary::Eq, r, lit(w, 0));
                let nz = b.emit(Op::Select, w, &[is_neg, neg, l]);
                b.emit(Op::Select, w, &[is_zero, lit(w, 0), nz])
            });
            (desc, val)
        }
        VEX_Vpmulhw_xmm_xmm_xmmm128
        | VEX_Vpmulhw_ymm_ymm_ymmm256
        | VEX_Vpmulhuw_xmm_xmm_xmmm128
        | VEX_Vpmulhuw_ymm_ymm_ymmm256 => {
            let is_ymm = matches!(code, VEX_Vpmulhw_ymm_ymm_ymmm256 | VEX_Vpmulhuw_ymm_ymm_ymmm256);
            let signed = matches!(code, VEX_Vpmulhw_xmm_xmm_xmmm128 | VEX_Vpmulhw_ymm_ymm_ymmm256);
            let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / 16, |b, n| {
                let l = lane(b, lhs, Width::B16, n);
                let r = lane(b, rhs, Width::B16, n);
                let l = b.extend(l, Width::B32, signed);
                let r = b.extend(r, Width::B32, signed);
                let p = b.bin(Binary::Mul, l, r);
                b.extract(p, 16, Width::B16)
            });
            (desc, val)
        }
        VEX_Vpmuludq_xmm_xmm_xmmm128
        | VEX_Vpmuludq_ymm_ymm_ymmm256
        | VEX_Vpmuldq_xmm_xmm_xmmm128
        | VEX_Vpmuldq_ymm_ymm_ymmm256 => {
            let is_ymm = matches!(code, VEX_Vpmuludq_ymm_ymm_ymmm256 | VEX_Vpmuldq_ymm_ymm_ymmm256);
            let signed = matches!(code, VEX_Vpmuldq_xmm_xmm_xmmm128 | VEX_Vpmuldq_ymm_ymm_ymmm256);
            let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / 64, |b, n| {
                let l = lane(b, lhs, Width::B32, 2 * n);
                let r = lane(b, rhs, Width::B32, 2 * n);
                let l = b.extend(l, Width::B64, signed);
                let r = b.extend(r, Width::B64, signed);
                b.bin(Binary::Mul, l, r)
            });
            (desc, val)
        }
        VEX_Vpmaddubsw_xmm_xmm_xmmm128 | VEX_Vpmaddubsw_ymm_ymm_ymmm256 => {
            let desc = if code == VEX_Vpmaddubsw_ymm_ymm_ymmm256 {
                VectorDesc::vex256_per_lane(false)
            } else {
                VectorDesc::vex128_per_lane(false)
            };
            let val = lift_pmaddubsw(b, i, desc)?;
            (desc, val)
        }
        VEX_Vpmaddwd_xmm_xmm_xmmm128 | VEX_Vpmaddwd_ymm_ymm_ymmm256 => {
            let desc = if code == VEX_Vpmaddwd_ymm_ymm_ymmm256 {
                VectorDesc::vex256(false)
            } else {
                VectorDesc::vex128(false)
            };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / 32, |b, n| {
                let a0 = lane(b, lhs, Width::B16, 2 * n);
                let b0 = lane(b, rhs, Width::B16, 2 * n);
                let a1 = lane(b, lhs, Width::B16, 2 * n + 1);
                let b1 = lane(b, rhs, Width::B16, 2 * n + 1);
                let a0 = b.extend(a0, Width::B32, true);
                let b0 = b.extend(b0, Width::B32, true);
                let a1 = b.extend(a1, Width::B32, true);
                let b1 = b.extend(b1, Width::B32, true);
                let p0 = b.bin(Binary::Mul, a0, b0);
                let p1 = b.bin(Binary::Mul, a1, b1);
                b.bin(Binary::Add, p0, p1)
            });
            (desc, val)
        }
        VEX_Vpmulhrsw_xmm_xmm_xmmm128 | VEX_Vpmulhrsw_ymm_ymm_ymmm256 => {
            let desc = if code == VEX_Vpmulhrsw_ymm_ymm_ymmm256 {
                VectorDesc::vex256(false)
            } else {
                VectorDesc::vex128(false)
            };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / 16, |b, n| {
                let l = lane(b, lhs, Width::B16, n);
                let r = lane(b, rhs, Width::B16, n);
                let l = b.extend(l, Width::B32, true);
                let r = b.extend(r, Width::B32, true);
                let p = b.bin(Binary::Mul, l, r);
                let s = b.bin(Binary::AShr, p, lit(Width::B32, 14));
                let rounded = b.bin(Binary::Add, s, lit(Width::B32, 1));
                b.extract(rounded, 1, Width::B16)
            });
            (desc, val)
        }
        VEX_Vpsadbw_xmm_xmm_xmmm128 | VEX_Vpsadbw_ymm_ymm_ymmm256 => {
            let desc = if code == VEX_Vpsadbw_ymm_ymm_ymmm256 {
                VectorDesc::vex256(false)
            } else {
                VectorDesc::vex128(false)
            };
            let (lhs, rhs) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / 64, |b, half| {
                let mut sum = lit(Width::B16, 0);
                for k in 0..8 {
                    let idx = half * 8 + k;
                    let a = lane(b, lhs, Width::B8, idx);
                    let c = lane(b, rhs, Width::B8, idx);
                    let a = b.extend(a, Width::B16, false);
                    let c = b.extend(c, Width::B16, false);
                    let ge = b.bin(Binary::ULe, c, a);
                    let d1 = b.bin(Binary::Sub, a, c);
                    let d2 = b.bin(Binary::Sub, c, a);
                    let abs_diff = b.emit(Op::Select, Width::B16, &[ge, d1, d2]);
                    sum = b.bin(Binary::Add, sum, abs_diff);
                }
                b.extend(sum, Width::B64, false)
            });
            (desc, val)
        }
        _ => return lane_cmp_minmax_sat_avg(b, i),
    };
    write_dst(b, i, desc, val)?;
    Ok(true)
}

#[derive(Clone, Copy)]
enum LaneOp {
    Eq,
    GtS,
    Min { signed: bool },
    Max { signed: bool },
    AddUS,
    SubUS,
    AddS,
    SubS,
    Avg,
}

fn lane_cmp_minmax_sat_avg(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    use LaneOp::*;
    let (is_ymm, w, op) = match i.code() {
        VEX_Vpcmpeqb_xmm_xmm_xmmm128 => (false, Width::B8, Eq),
        VEX_Vpcmpeqb_ymm_ymm_ymmm256 => (true, Width::B8, Eq),
        VEX_Vpcmpeqw_xmm_xmm_xmmm128 => (false, Width::B16, Eq),
        VEX_Vpcmpeqw_ymm_ymm_ymmm256 => (true, Width::B16, Eq),
        VEX_Vpcmpeqd_xmm_xmm_xmmm128 => (false, Width::B32, Eq),
        VEX_Vpcmpeqd_ymm_ymm_ymmm256 => (true, Width::B32, Eq),
        VEX_Vpcmpeqq_xmm_xmm_xmmm128 => (false, Width::B64, Eq),
        VEX_Vpcmpeqq_ymm_ymm_ymmm256 => (true, Width::B64, Eq),
        VEX_Vpcmpgtb_xmm_xmm_xmmm128 => (false, Width::B8, GtS),
        VEX_Vpcmpgtb_ymm_ymm_ymmm256 => (true, Width::B8, GtS),
        VEX_Vpcmpgtw_xmm_xmm_xmmm128 => (false, Width::B16, GtS),
        VEX_Vpcmpgtw_ymm_ymm_ymmm256 => (true, Width::B16, GtS),
        VEX_Vpcmpgtd_xmm_xmm_xmmm128 => (false, Width::B32, GtS),
        VEX_Vpcmpgtd_ymm_ymm_ymmm256 => (true, Width::B32, GtS),
        VEX_Vpcmpgtq_xmm_xmm_xmmm128 => (false, Width::B64, GtS),
        VEX_Vpcmpgtq_ymm_ymm_ymmm256 => (true, Width::B64, GtS),
        VEX_Vpminub_xmm_xmm_xmmm128 => (false, Width::B8, Min { signed: false }),
        VEX_Vpminub_ymm_ymm_ymmm256 => (true, Width::B8, Min { signed: false }),
        VEX_Vpmaxub_xmm_xmm_xmmm128 => (false, Width::B8, Max { signed: false }),
        VEX_Vpmaxub_ymm_ymm_ymmm256 => (true, Width::B8, Max { signed: false }),
        VEX_Vpminsb_xmm_xmm_xmmm128 => (false, Width::B8, Min { signed: true }),
        VEX_Vpminsb_ymm_ymm_ymmm256 => (true, Width::B8, Min { signed: true }),
        VEX_Vpmaxsb_xmm_xmm_xmmm128 => (false, Width::B8, Max { signed: true }),
        VEX_Vpmaxsb_ymm_ymm_ymmm256 => (true, Width::B8, Max { signed: true }),
        VEX_Vpminuw_xmm_xmm_xmmm128 => (false, Width::B16, Min { signed: false }),
        VEX_Vpminuw_ymm_ymm_ymmm256 => (true, Width::B16, Min { signed: false }),
        VEX_Vpmaxuw_xmm_xmm_xmmm128 => (false, Width::B16, Max { signed: false }),
        VEX_Vpmaxuw_ymm_ymm_ymmm256 => (true, Width::B16, Max { signed: false }),
        VEX_Vpminsw_xmm_xmm_xmmm128 => (false, Width::B16, Min { signed: true }),
        VEX_Vpminsw_ymm_ymm_ymmm256 => (true, Width::B16, Min { signed: true }),
        VEX_Vpmaxsw_xmm_xmm_xmmm128 => (false, Width::B16, Max { signed: true }),
        VEX_Vpmaxsw_ymm_ymm_ymmm256 => (true, Width::B16, Max { signed: true }),
        VEX_Vpminud_xmm_xmm_xmmm128 => (false, Width::B32, Min { signed: false }),
        VEX_Vpminud_ymm_ymm_ymmm256 => (true, Width::B32, Min { signed: false }),
        VEX_Vpmaxud_xmm_xmm_xmmm128 => (false, Width::B32, Max { signed: false }),
        VEX_Vpmaxud_ymm_ymm_ymmm256 => (true, Width::B32, Max { signed: false }),
        VEX_Vpminsd_xmm_xmm_xmmm128 => (false, Width::B32, Min { signed: true }),
        VEX_Vpminsd_ymm_ymm_ymmm256 => (true, Width::B32, Min { signed: true }),
        VEX_Vpmaxsd_xmm_xmm_xmmm128 => (false, Width::B32, Max { signed: true }),
        VEX_Vpmaxsd_ymm_ymm_ymmm256 => (true, Width::B32, Max { signed: true }),
        VEX_Vpaddusb_xmm_xmm_xmmm128 => (false, Width::B8, AddUS),
        VEX_Vpaddusb_ymm_ymm_ymmm256 => (true, Width::B8, AddUS),
        VEX_Vpaddusw_xmm_xmm_xmmm128 => (false, Width::B16, AddUS),
        VEX_Vpaddusw_ymm_ymm_ymmm256 => (true, Width::B16, AddUS),
        VEX_Vpsubusb_xmm_xmm_xmmm128 => (false, Width::B8, SubUS),
        VEX_Vpsubusb_ymm_ymm_ymmm256 => (true, Width::B8, SubUS),
        VEX_Vpsubusw_xmm_xmm_xmmm128 => (false, Width::B16, SubUS),
        VEX_Vpsubusw_ymm_ymm_ymmm256 => (true, Width::B16, SubUS),
        VEX_Vpaddsb_xmm_xmm_xmmm128 => (false, Width::B8, AddS),
        VEX_Vpaddsb_ymm_ymm_ymmm256 => (true, Width::B8, AddS),
        VEX_Vpaddsw_xmm_xmm_xmmm128 => (false, Width::B16, AddS),
        VEX_Vpaddsw_ymm_ymm_ymmm256 => (true, Width::B16, AddS),
        VEX_Vpsubsb_xmm_xmm_xmmm128 => (false, Width::B8, SubS),
        VEX_Vpsubsb_ymm_ymm_ymmm256 => (true, Width::B8, SubS),
        VEX_Vpsubsw_xmm_xmm_xmmm128 => (false, Width::B16, SubS),
        VEX_Vpsubsw_ymm_ymm_ymmm256 => (true, Width::B16, SubS),
        VEX_Vpavgb_xmm_xmm_xmmm128 => (false, Width::B8, Avg),
        VEX_Vpavgb_ymm_ymm_ymmm256 => (true, Width::B8, Avg),
        VEX_Vpavgw_xmm_xmm_xmmm128 => (false, Width::B16, Avg),
        VEX_Vpavgw_ymm_ymm_ymmm256 => (true, Width::B16, Avg),
        _ => return Ok(false),
    };
    let desc = if is_ymm { VectorDesc::vex256(false) } else { VectorDesc::vex128(false) };
    let (lhs_vec, rhs_vec) = capture_binary(b, i, desc)?;
    let zero = lit(w, 0);
    let ones = lit(w, u64::MAX);
    let smin = lit(w, 1u64 << (w.bits() - 1));
    let smax = lit(w, (1u64 << (w.bits() - 1)) - 1);
    let val = lanes(b, desc.width().bits() / w.bits(), |b, n| {
        let l = lane(b, lhs_vec, w, n);
        let r = lane(b, rhs_vec, w, n);
        match op {
            Eq => {
                let yes = b.bin(Binary::Eq, r, l);
                b.extend(yes, w, true)
            }
            GtS => {
                let yes = b.bin(Binary::SLt, r, l);
                b.extend(yes, w, true)
            }
            Min { signed } => {
                let lt = b.bin(if signed { Binary::SLt } else { Binary::ULt }, l, r);
                b.emit(Op::Select, w, &[lt, l, r])
            }
            Max { signed } => {
                let lt = b.bin(if signed { Binary::SLt } else { Binary::ULt }, l, r);
                b.emit(Op::Select, w, &[lt, r, l])
            }
            AddUS => {
                let [v, carry, _] = b.carry(false, l, r, lit(Width::B1, 0));
                b.emit(Op::Select, w, &[carry, ones, v])
            }
            SubUS => {
                let [v, carry, _] = b.carry(true, l, r, lit(Width::B1, 0));
                b.emit(Op::Select, w, &[carry, zero, v])
            }
            AddS | SubS => {
                let sub = matches!(op, SubS);
                let [v, _, overflow] = b.carry(sub, l, r, lit(Width::B1, 0));
                let neg = b.extract(v, w.bits() - 1, Width::B1);
                // When signed overflow occurs, result sign is inverted: negative raw -> sat max, positive raw -> sat min.
                let sat = b.emit(Op::Select, w, &[neg, smax, smin]);
                b.emit(Op::Select, w, &[overflow, sat, v])
            }
            Avg => {
                let wide = Width::new(w.bits() + 1).expect("avg width");
                let l = b.extend(l, wide, false);
                let r = b.extend(r, wide, false);
                let sum = b.bin(Binary::Add, l, r);
                let rounded = b.bin(Binary::Add, sum, lit(wide, 1));
                b.extract(rounded, 1, w)
            }
        }
    });
    write_dst(b, i, desc, val)?;
    Ok(true)
}
