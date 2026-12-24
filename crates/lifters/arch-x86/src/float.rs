use crate::{
    AF, CF, MXCSR, OF, PF, SF, ZF,
    build::{Builder, Val, lit},
    scalar::integer,
    vector::{
        VectorDesc, XMM_WIDTH, YMM_WIDTH, capture_binary, lane, lane_in_chunk, lanes, per_128_lane,
        read_narrow_or_xmm, read_src, upper, write_dst,
    },
};
use iced_x86::{Code, Instruction, OpKind};
use ir_core::ast::*;

const MXCSR_EXCEPTIONS_MASKED: u32 = 0x1f80;
const MXCSR_FLAGS_AND_RC: u32 = 0x603f;

pub(super) const SSE_POLICY: FpPolicy = FpPolicy {
    daz: false,
    ftz: false,
    nan: NanPolicy::FirstNegative,
    tininess: Tininess::After,
    trap_subnormal: false,
};

#[derive(Clone, Copy)]
pub(super) enum Scalar {
    Arithmetic(FpKind),
    MinMax { max: bool },
    Compare { quiet: bool },
    CmpPred,
    FromInt,
    ToInt { truncate: bool },
    Convert(FpFormat),
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for legacy scalar and packed floating-point ops"
)]
pub(super) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    Ok(lift_scalar(b, i)?
        || lift_packed_fp(b, i)?
        || lift_horizontal_fp(b, i)?
        || lift_round_fp(b, i)?
        || lift_blend_fp(b, i)?
        || lift_packed_conversion(b, i)?)
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for legacy scalar SSE/SSE2 FP ops"
)]
fn lift_scalar(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    use FpFormat::{F32, F64};
    use Scalar::*;
    let (form, format) = match i.code() {
        Addss_xmm_xmmm32 => (Arithmetic(FpKind::Add), F32),
        Addsd_xmm_xmmm64 => (Arithmetic(FpKind::Add), F64),
        Subss_xmm_xmmm32 => (Arithmetic(FpKind::Sub), F32),
        Subsd_xmm_xmmm64 => (Arithmetic(FpKind::Sub), F64),
        Mulss_xmm_xmmm32 => (Arithmetic(FpKind::Mul), F32),
        Mulsd_xmm_xmmm64 => (Arithmetic(FpKind::Mul), F64),
        Divss_xmm_xmmm32 => (Arithmetic(FpKind::Div), F32),
        Divsd_xmm_xmmm64 => (Arithmetic(FpKind::Div), F64),
        Sqrtss_xmm_xmmm32 => (Arithmetic(FpKind::Sqrt), F32),
        Sqrtsd_xmm_xmmm64 => (Arithmetic(FpKind::Sqrt), F64),
        Minss_xmm_xmmm32 => (MinMax { max: false }, F32),
        Minsd_xmm_xmmm64 => (MinMax { max: false }, F64),
        Maxss_xmm_xmmm32 => (MinMax { max: true }, F32),
        Maxsd_xmm_xmmm64 => (MinMax { max: true }, F64),
        Comiss_xmm_xmmm32 => (Compare { quiet: false }, F32),
        Comisd_xmm_xmmm64 => (Compare { quiet: false }, F64),
        Ucomiss_xmm_xmmm32 => (Compare { quiet: true }, F32),
        Ucomisd_xmm_xmmm64 => (Compare { quiet: true }, F64),
        Cmpss_xmm_xmmm32_imm8 => (CmpPred, F32),
        Cmpsd_xmm_xmmm64_imm8 => (CmpPred, F64),
        Cvtsi2ss_xmm_rm32 | Cvtsi2ss_xmm_rm64 => (FromInt, F32),
        Cvtsi2sd_xmm_rm32 | Cvtsi2sd_xmm_rm64 => (FromInt, F64),
        Cvttss2si_r32_xmmm32 | Cvttss2si_r64_xmmm32 => (ToInt { truncate: true }, F32),
        Cvttsd2si_r32_xmmm64 | Cvttsd2si_r64_xmmm64 => (ToInt { truncate: true }, F64),
        Cvtss2si_r32_xmmm32 | Cvtss2si_r64_xmmm32 => (ToInt { truncate: false }, F32),
        Cvtsd2si_r32_xmmm64 | Cvtsd2si_r64_xmmm64 => (ToInt { truncate: false }, F64),
        Cvtss2sd_xmm_xmmm32 => (Convert(F64), F32),
        Cvtsd2ss_xmm_xmmm64 => (Convert(F32), F64),
        _ => return Ok(false),
    };
    lift_scalar_desc(b, i, VectorDesc::legacy128(false), form, format)
}

pub(super) fn lift_scalar_desc(
    b: &mut Builder,
    i: &Instruction,
    desc: VectorDesc,
    form: Scalar,
    format: FpFormat,
) -> Result<bool, String> {
    use Scalar::*;
    let vex = desc.is_vex();
    let is_3op = vex && !matches!(form, Compare { .. } | ToInt { .. });
    let merge_idx = if vex { 1u32 } else { 0u32 };
    let rhs_idx = if is_3op { 2u32 } else { 1u32 };
    let lhs_idx = if is_3op { 1u32 } else { 0u32 };
    let has_xmm_dst = !matches!(form, Compare { .. } | ToInt { .. });

    let merge_vec = has_xmm_dst.then(|| b.operand(i, merge_idx, XMM_WIDTH)).transpose()?;
    let compare_lhs_vec = matches!(form, Compare { .. }).then(|| b.operand(i, 0, XMM_WIDTH)).transpose()?;
    let lhs_src_vec = merge_vec.or(compare_lhs_vec);
    let same_reg = i.op_kind(lhs_idx) == OpKind::Register
        && i.op_kind(rhs_idx) == OpKind::Register
        && i.op_register(lhs_idx) == i.op_register(rhs_idx);
    let same = !matches!(form, FromInt | ToInt { .. } | Convert(_) | Arithmetic(FpKind::Sqrt)) && same_reg;
    let reuse_rhs_capture = !matches!(form, FromInt | ToInt { .. }) && same_reg && lhs_src_vec.is_some();
    let rhs = if matches!(form, FromInt) {
        b.operand(i, rhs_idx, integer(i, rhs_idx)?)?
    } else if reuse_rhs_capture {
        b.extract(lhs_src_vec.expect("XMM lhs"), 0, format.width())
    } else if i.op_kind(rhs_idx) == OpKind::Memory {
        b.operand(i, rhs_idx, format.width())?
    } else {
        let xmm = b.operand(i, rhs_idx, XMM_WIDTH)?;
        b.extract(xmm, 0, format.width())
    };
    let lhs = if matches!(form, FromInt | ToInt { .. } | Convert(_) | Arithmetic(FpKind::Sqrt)) {
        None
    } else if same {
        Some(rhs)
    } else {
        Some(b.extract(lhs_src_vec.expect("XMM lhs"), 0, format.width()))
    };

    let mxcsr = checked_mxcsr(b);

    // CVT*2SI reports only invalid and precision (no denormal flag); CVTSI2S* has no FP source.
    let denormal = (!matches!(form, ToInt { .. } | FromInt))
        .then(|| denormal_source(b, format, rhs, lhs.filter(|_| !same)));

    let rm = match form {
        ToInt { truncate: true } => lit(Width::B3, 1), // CVTT always truncates, irrespective of MXCSR.RC.
        Compare { .. } | MinMax { .. } | CmpPred => lit(Width::B3, 0),
        Arithmetic(_) | FromInt | Convert(_) | ToInt { truncate: false } => rounding(b, mxcsr),
    };
    let fp = |b: &mut Builder, kind, args: &[Val]| {
        b.fp(FpInst { kind, format, policy: SSE_POLICY }, args)
    };
    let (value, flags) = match form {
        Arithmetic(kind) => {
            if let Some(lhs) = lhs { fp(b, kind, &[lhs, rhs, rm]) } else { fp(b, kind, &[rhs, rm]) }
        }
        MinMax { max } => {
            let lhs = lhs.expect("binary scalar operand");
            let args = if max { [rhs, lhs, rm] } else { [lhs, rhs, rm] };
            let (choose_lhs, flags) = fp(b, FpKind::Lt, &args);
            // Return the source unchanged for unordered or equal inputs, including
            // signaling NaNs and the two encodings of zero.
            (b.emit(Op::Select, rhs.width(), &[choose_lhs, lhs, rhs]), flags)
        }
        CmpPred => {
            let lhs = lhs.expect("binary scalar operand");
            let pred = if vex { i.immediate8() & 31 } else { i.immediate8() & 7 };
            fp_cmp_pred_avx(b, format, lhs, rhs, pred)
        }
        Compare { quiet } => {
            let args = [lhs.expect("binary scalar operand"), rhs, rm];
            let (unordered, quiet_flags) = fp(b, FpKind::Unordered, &args);
            let (less, signaling_flags) = fp(b, FpKind::Lt, &args);
            let (equal, _) = fp(b, FpKind::Eq, &args);
            let cf = b.bin(Binary::Or, less, unordered);
            let zf = b.bin(Binary::Or, equal, unordered);
            b.write(CF, cf);
            b.write(ZF, zf);
            b.write(PF, unordered);
            for flag in [AF, SF, OF] {
                b.write(flag, lit(Width::B1, 0));
            }
            let status = mxcsr_status(b, if quiet { quiet_flags } else { signaling_flags }, denormal);
            update_mxcsr(b, mxcsr, status);
            return Ok(true);
        }
        FromInt => fp(b, FpKind::FromInt { width: rhs.width(), signed: true }, &[rhs, rm]),
        ToInt { .. } => fp(b, FpKind::ToInt { width: integer(i, 0)?, signed: true }, &[rhs, rm]),
        Convert(to) => fp(b, FpKind::Convert(to), &[rhs, rm]),
    };
    if let Some(merge) = merge_vec {
        let hi = upper(b, merge, value.width());
        let merged = b.concat(hi, value);
        write_dst(b, i, VectorDesc { aligned_mem: false, ..desc }, merged)?;
    } else {
        b.store(i, 0, value)?;
    }
    let status = mxcsr_status(b, flags, denormal);
    update_mxcsr(b, mxcsr, status);
    Ok(true)
}

pub(super) fn lift_packed_fp_desc(
    b: &mut Builder,
    i: &Instruction,
    desc: VectorDesc,
    op: PackedFp,
    format: FpFormat,
) -> Result<bool, String> {
    let (lhs_idx, rhs_idx) = desc.binary_src_indices();
    let (lhs_vec, rhs_vec, same) = if matches!(op, PackedFp::Sqrt) {
        let src = read_src(b, i, desc.unary_src_index(), desc)?;
        (None, src, false)
    } else {
        let same = i.op_kind(lhs_idx) == OpKind::Register
            && i.op_kind(rhs_idx) == OpKind::Register
            && i.op_register(lhs_idx) == i.op_register(rhs_idx);
        let (lhs, rhs) = capture_binary(b, i, desc)?;
        (Some(lhs), rhs, same)
    };
    let mxcsr = checked_mxcsr(b);
    let rm = match op {
        PackedFp::Arithmetic(_) | PackedFp::Sqrt => rounding(b, mxcsr),
        PackedFp::MinMax { .. } | PackedFp::CmpPred => lit(Width::B3, 0),
    };
    let w = format.width();
    let count = desc.width().bits() / w.bits();
    let pred = if matches!(op, PackedFp::CmpPred) {
        if desc.is_vex() { i.immediate8() & 31 } else { i.immediate8() & 7 }
    } else {
        0
    };
    let mut lane_vals = Vec::with_capacity(usize::from(count));
    let mut acc_status: Option<Val> = None;
    for n in 0..count {
        let rhs = lane(b, rhs_vec, w, n);
        let lhs = lhs_vec.map(|v| if same { rhs } else { lane(b, v, w, n) });
        let denormal = Some(denormal_source(b, format, rhs, lhs.filter(|_| !same)));
        let (val, flags) = match op {
            PackedFp::Arithmetic(kind) => b.fp(
                FpInst { kind, format, policy: SSE_POLICY },
                &[lhs.expect("binary lane"), rhs, rm],
            ),
            PackedFp::Sqrt => b.fp(
                FpInst { kind: FpKind::Sqrt, format, policy: SSE_POLICY },
                &[rhs, rm],
            ),
            PackedFp::MinMax { max } => {
                let lhs = lhs.expect("binary lane");
                let args = if max { [rhs, lhs, rm] } else { [lhs, rhs, rm] };
                let (choose_lhs, flags) = b.fp(
                    FpInst { kind: FpKind::Lt, format, policy: SSE_POLICY },
                    &args,
                );
                (b.emit(Op::Select, w, &[choose_lhs, lhs, rhs]), flags)
            }
            PackedFp::CmpPred => fp_cmp_pred_avx(b, format, lhs.expect("binary lane"), rhs, pred),
        };
        let status = mxcsr_status(b, flags, denormal);
        acc_status = Some(match acc_status {
            Some(prev) => b.bin(Binary::Or, prev, status),
            None => status,
        });
        lane_vals.push(val);
    }
    let result = lanes(b, count, |_, n| lane_vals[usize::from(n)]);
    write_dst(b, i, desc, result)?;
    if let Some(status) = acc_status {
        update_mxcsr(b, mxcsr, status);
    }
    Ok(true)
}

#[derive(Clone, Copy)]
pub(super) enum PackedFp {
    Arithmetic(FpKind),
    Sqrt,
    MinMax { max: bool },
    CmpPred,
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for legacy SSE/SSE2 packed FP ops"
)]
fn lift_packed_fp(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    use FpFormat::{F32, F64};
    use PackedFp::*;
    let (op, format) = match i.code() {
        Addps_xmm_xmmm128 => (Arithmetic(FpKind::Add), F32),
        Addpd_xmm_xmmm128 => (Arithmetic(FpKind::Add), F64),
        Subps_xmm_xmmm128 => (Arithmetic(FpKind::Sub), F32),
        Subpd_xmm_xmmm128 => (Arithmetic(FpKind::Sub), F64),
        Mulps_xmm_xmmm128 => (Arithmetic(FpKind::Mul), F32),
        Mulpd_xmm_xmmm128 => (Arithmetic(FpKind::Mul), F64),
        Divps_xmm_xmmm128 => (Arithmetic(FpKind::Div), F32),
        Divpd_xmm_xmmm128 => (Arithmetic(FpKind::Div), F64),
        Sqrtps_xmm_xmmm128 => (Sqrt, F32),
        Sqrtpd_xmm_xmmm128 => (Sqrt, F64),
        Minps_xmm_xmmm128 => (MinMax { max: false }, F32),
        Minpd_xmm_xmmm128 => (MinMax { max: false }, F64),
        Maxps_xmm_xmmm128 => (MinMax { max: true }, F32),
        Maxpd_xmm_xmmm128 => (MinMax { max: true }, F64),
        Cmpps_xmm_xmmm128_imm8 => (CmpPred, F32),
        Cmppd_xmm_xmmm128_imm8 => (CmpPred, F64),
        _ => return Ok(false),
    };
    lift_packed_fp_desc(b, i, VectorDesc::legacy128(true), op, format)
}

pub(super) fn lift_horizontal_fp_desc(
    b: &mut Builder,
    i: &Instruction,
    desc: VectorDesc,
    kind: FpKind,
    format: FpFormat,
) -> Result<bool, String> {
    let (dst, src) = capture_binary(b, i, desc)?;
    let mxcsr = checked_mxcsr(b);
    let rm = rounding(b, mxcsr);
    let w = format.width();
    let per_vec = 128 / w.bits();
    let pairs = per_vec / 2;
    let mut acc_status: Option<Val> = None;
    let result = per_128_lane(b, desc, |b, chunk_off| {
        let mut out_lanes = Vec::with_capacity(usize::from(per_vec));
        for source in [dst, src] {
            for p in 0..pairs {
                let lhs = lane_in_chunk(b, source, chunk_off, w, 2 * p);
                let rhs = lane_in_chunk(b, source, chunk_off, w, 2 * p + 1);
                let denormal = Some(denormal_source(b, format, rhs, Some(lhs)));
                let (val, flags) = b.fp(FpInst { kind, format, policy: SSE_POLICY }, &[lhs, rhs, rm]);
                let st = mxcsr_status(b, flags, denormal);
                acc_status = Some(match acc_status {
                    Some(prev) => b.bin(Binary::Or, prev, st),
                    None => st,
                });
                out_lanes.push(val);
            }
        }
        lanes(b, per_vec, |_, n| out_lanes[usize::from(n)])
    });
    write_dst(b, i, desc, result)?;
    if let Some(status) = acc_status {
        update_mxcsr(b, mxcsr, status);
    }
    Ok(true)
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for SSE3 horizontal FP add/sub"
)]
fn lift_horizontal_fp(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    use FpFormat::{F32, F64};
    let (kind, format) = match i.code() {
        Haddps_xmm_xmmm128 => (FpKind::Add, F32),
        Hsubps_xmm_xmmm128 => (FpKind::Sub, F32),
        Haddpd_xmm_xmmm128 => (FpKind::Add, F64),
        Hsubpd_xmm_xmmm128 => (FpKind::Sub, F64),
        _ => return Ok(false),
    };
    lift_horizontal_fp_desc(b, i, VectorDesc::legacy128_per_lane(true), kind, format)
}

pub(super) fn lift_round_fp_desc(
    b: &mut Builder,
    i: &Instruction,
    desc: VectorDesc,
    format: FpFormat,
    scalar: bool,
) -> Result<bool, String> {
    let imm = i.immediate8();
    let use_mxcsr_rc = (imm & 0x04) != 0;
    let suppress_pe = (imm & 0x08) != 0;
    let w = format.width();
    let vex = desc.is_vex();

    let (merge_orig, src_vec) = if scalar {
        let merge_idx = if vex { 1u32 } else { 0u32 };
        let src_idx = if vex { 2u32 } else { 1u32 };
        let merge = b.operand(i, merge_idx, XMM_WIDTH)?;
        let src = if i.op_kind(src_idx) == OpKind::Memory {
            b.operand(i, src_idx, w)?
        } else {
            let xmm = b.operand(i, src_idx, XMM_WIDTH)?;
            b.extract(xmm, 0, w)
        };
        (Some(merge), src)
    } else {
        (None, read_src(b, i, desc.unary_src_index(), desc)?)
    };

    let mxcsr = checked_mxcsr(b);
    let rm = if use_mxcsr_rc {
        rounding(b, mxcsr)
    } else {
        // imm8[1:0]: 00 nearest-even (0), 01 down (2), 10 up (3), 11 trunc (1).
        let ir_rm = match imm & 0x03 {
            0 => 0u64,
            1 => 2,
            2 => 3,
            _ => 1,
        };
        lit(Width::B3, ir_rm)
    };

    let count = if scalar { 1u16 } else { desc.width().bits() / w.bits() };
    let mut acc_status: Option<Val> = None;
    let mut out_lanes = Vec::with_capacity(usize::from(count));
    for n in 0..count {
        let x = if scalar { src_vec } else { lane(b, src_vec, w, n) };
        let (rounded, flags) = round_fp_lane(b, format, x, rm, suppress_pe);
        // x86-64 ROUND{SS,SD,PS,PD} does not raise MXCSR.DE on subnormal inputs.
        let st = mxcsr_status(b, flags, None);
        acc_status = Some(match acc_status {
            Some(prev) => b.bin(Binary::Or, prev, st),
            None => st,
        });
        out_lanes.push(rounded);
    }

    let result = if scalar {
        let hi = upper(b, merge_orig.expect("scalar merge"), w);
        b.concat(hi, out_lanes[0])
    } else {
        lanes(b, count, |_, n| out_lanes[usize::from(n)])
    };
    write_dst(b, i, VectorDesc { aligned_mem: false, ..desc }, result)?;
    if let Some(status) = acc_status {
        update_mxcsr(b, mxcsr, status);
    }
    Ok(true)
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for SSE4.1 ROUNDSS/SD/PS/PD"
)]
fn lift_round_fp(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    use FpFormat::{F32, F64};
    let (format, scalar) = match i.code() {
        Roundss_xmm_xmmm32_imm8 => (F32, true),
        Roundsd_xmm_xmmm64_imm8 => (F64, true),
        Roundps_xmm_xmmm128_imm8 => (F32, false),
        Roundpd_xmm_xmmm128_imm8 => (F64, false),
        _ => return Ok(false),
    };
    lift_round_fp_desc(b, i, VectorDesc::legacy128(!scalar), format, scalar)
}

fn round_fp_lane(
    b: &mut Builder,
    format: FpFormat,
    x: Val,
    rm: Val,
    suppress_pe: bool,
) -> (Val, Val) {
    let w = format.width();
    let sign_mask = format.sign_mask();
    let exp_mask = format.exp_mask();
    let quiet_mask = format.quiet_mask();
    // Exact integer threshold: 2^23 for F32, 2^52 for F64 (also covers infinities).
    let int_threshold = match format {
        FpFormat::F32 => 0x4b00_0000_u64,
        FpFormat::F64 => 0x4330_0000_0000_0000_u64,
    };

    let sign = b.bin(Binary::And, x, lit(w, sign_mask));
    let mag = b.bin(Binary::And, x, lit(w, !sign_mask));
    let is_nan = b.bin(Binary::ULt, lit(w, exp_mask), mag);
    let qbit = b.bin(Binary::And, x, lit(w, quiet_mask));
    let qbit_zero = b.bin(Binary::Eq, qbit, lit(w, 0));
    let is_snan = b.bin(Binary::And, is_nan, qbit_zero);
    let nan_out = b.bin(Binary::Or, x, lit(w, quiet_mask));

    let is_zero = b.bin(Binary::Eq, mag, lit(w, 0));
    let is_large = b.bin(Binary::ULe, lit(w, int_threshold), mag);
    let is_passthrough = b.bin(Binary::Or, is_zero, is_large);
    let skip_conv = b.bin(Binary::Or, is_nan, is_passthrough);

    let safe_x = b.emit(Op::Select, w, &[skip_conv, lit(w, 0), x]);
    let (as_int, int_flags) = b.fp(
        FpInst {
            kind: FpKind::ToInt { width: Width::B64, signed: true },
            format,
            policy: SSE_POLICY,
        },
        &[safe_x, rm],
    );
    let (back_fp, _) = b.fp(
        FpInst {
            kind: FpKind::FromInt { width: Width::B64, signed: true },
            format,
            policy: SSE_POLICY,
        },
        &[as_int, rm],
    );
    // Preserve `-0.0` when rounding negative values in `(-1, 0)` toward zero.
    let rounded_finite = b.bin(Binary::Or, back_fp, sign);
    let non_nan_out = b.emit(Op::Select, w, &[is_passthrough, x, rounded_finite]);
    let final_val = b.emit(Op::Select, w, &[is_nan, nan_out, non_nan_out]);

    let pe = if suppress_pe {
        lit(Width::B1, 0)
    } else {
        b.extract(int_flags, 0, Width::B1)
    };
    let hi4 = b.concat(is_snan, lit(Width::B3, 0));
    let flags = b.concat(hi4, pe);
    (final_val, flags)
}

pub(super) fn lift_blend_fp_desc(
    b: &mut Builder,
    i: &Instruction,
    desc: VectorDesc,
    w: Width,
    variable: bool,
) -> Result<bool, String> {
    let (dst, src) = capture_binary(b, i, desc)?;
    let mask_vec = if variable {
        if desc.is_vex() {
            Some(read_src(b, i, 3, VectorDesc { aligned_mem: false, ..desc })?)
        } else {
            Some(b.read(RegId(32), XMM_WIDTH)) // implicit XMM0
        }
    } else {
        None
    };
    let imm = if variable { 0 } else { i.immediate8() };
    let count = desc.width().bits() / w.bits();
    let result = lanes(b, count, |b, n| {
        let d = lane(b, dst, w, n);
        let s = lane(b, src, w, n);
        if let Some(mvec) = mask_vec {
            let sel = b.extract(mvec, (n + 1) * w.bits() - 1, Width::B1);
            b.emit(Op::Select, w, &[sel, s, d])
        } else if ((imm >> n) & 1) != 0 {
            s
        } else {
            d
        }
    });
    write_dst(b, i, VectorDesc { aligned_mem: false, ..desc }, result)?;
    Ok(true)
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for SSE4.1 BLENDPS/PD/VPS/VPD"
)]
fn lift_blend_fp(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    let (w, variable) = match i.code() {
        Blendps_xmm_xmmm128_imm8 => (Width::B32, false),
        Blendpd_xmm_xmmm128_imm8 => (Width::B64, false),
        Blendvps_xmm_xmmm128 => (Width::B32, true),
        Blendvpd_xmm_xmmm128 => (Width::B64, true),
        _ => return Ok(false),
    };
    lift_blend_fp_desc(b, i, VectorDesc::legacy128(true), w, variable)
}

pub(crate) fn denormal_source3(b: &mut Builder, format: FpFormat, a: Val, c: Val, d: Val) -> Val {
    let width = format.width();
    let magnitude = |b: &mut Builder, value| b.bin(Binary::And, value, lit(width, !format.sign_mask()));
    let subnormal = |b: &mut Builder, mag| {
        let offset = b.bin(Binary::Sub, mag, lit(width, 1));
        b.bin(Binary::ULe, offset, lit(width, format.frac_mask() - 1))
    };
    let below_nan = |b: &mut Builder, mag| b.bin(Binary::ULe, mag, lit(width, format.exp_mask()));
    let ma = magnitude(b, a);
    let mc = magnitude(b, c);
    let md = magnitude(b, d);
    let sa = subnormal(b, ma);
    let sc = subnormal(b, mc);
    let sd = subnormal(b, md);
    let any_den_cd = b.bin(Binary::Or, sc, sd);
    let any_den = b.bin(Binary::Or, sa, any_den_cd);
    let na = below_nan(b, ma);
    let nc = below_nan(b, mc);
    let nd = below_nan(b, md);
    let no_nan_cd = b.bin(Binary::And, nc, nd);
    let no_nan = b.bin(Binary::And, na, no_nan_cd);
    b.bin(Binary::And, any_den, no_nan)
}

/// Evaluate one SSE (`0..=7`) or AVX (`0..=31`) FP comparison predicate, returning
/// `(all-ones-or-zero mask of format width, 5-bit IR FP exception flags)`.
pub(crate) fn fp_cmp_pred_avx(b: &mut Builder, format: FpFormat, lhs: Val, rhs: Val, pred: u8) -> (Val, Val) {
    let pred = pred & 31;
    let rm = lit(Width::B3, 0);
    let fp = |b: &mut Builder, kind| b.fp(FpInst { kind, format, policy: SSE_POLICY }, &[lhs, rhs, rm]);
    let base = pred & 3;
    let invert = (pred & 4) != 0;
    let unord_mode = (pred & 8) != 0;
    let flip_sig = (pred & 16) != 0;
    let signaling = matches!(base, 1 | 2) ^ flip_sig;
    let (raw_bit, op_flags, op_is_sig) = match (base, unord_mode) {
        (0, false) => {
            let (bit, flags) = fp(b, FpKind::Eq);
            (bit, flags, false)
        }
        (0, true) => {
            let (eq, flags) = fp(b, FpKind::Eq);
            let (u, _) = fp(b, FpKind::Unordered);
            (b.bin(Binary::Or, eq, u), flags, false)
        }
        (1, false) => {
            let (bit, flags) = fp(b, FpKind::Lt);
            (bit, flags, true)
        }
        (1, true) => {
            let (lt, flags) = fp(b, FpKind::Lt);
            let (u, _) = fp(b, FpKind::Unordered);
            (b.bin(Binary::Or, lt, u), flags, true)
        }
        (2, false) => {
            let (bit, flags) = fp(b, FpKind::Le);
            (bit, flags, true)
        }
        (2, true) => {
            let (le, flags) = fp(b, FpKind::Le);
            let (u, _) = fp(b, FpKind::Unordered);
            (b.bin(Binary::Or, le, u), flags, true)
        }
        (3, false) => {
            let (bit, flags) = fp(b, FpKind::Unordered);
            (bit, flags, false)
        }
        _ => {
            // FALSE_O / TRUE_U still raise Invalid on sNaN (or qNaN when signaling).
            let (_, flags) = fp(b, if signaling { FpKind::Lt } else { FpKind::Unordered });
            (lit(Width::B1, 0), flags, signaling)
        }
    };
    let flags = if signaling == op_is_sig {
        op_flags
    } else if signaling {
        fp(b, FpKind::Lt).1
    } else {
        fp(b, FpKind::Unordered).1
    };
    let cond = if invert { b.un(Unary::Not, raw_bit) } else { raw_bit };
    let mask = b.extend(cond, format.width(), true);
    (mask, flags)
}

#[derive(Clone, Copy)]
pub(super) enum PackedConv {
    IntToFp { to: FpFormat, count: u16 },
    FpToFp { from: FpFormat, to: FpFormat, count: u16 },
    FpToInt { from: FpFormat, count: u16, truncate: bool },
}

pub(super) fn lift_packed_conversion_desc(
    b: &mut Builder,
    i: &Instruction,
    desc: VectorDesc,
    conv: PackedConv,
) -> Result<bool, String> {
    use PackedConv::*;
    let (lane_width, count) = match conv {
        IntToFp { count, .. } => (Width::B32, count),
        FpToFp { from, count, .. } | FpToInt { from, count, .. } => (from.width(), count),
    };
    let src_bits = lane_width.bits() * count;
    let source = if src_bits == desc.width().bits() {
        read_src(b, i, desc.unary_src_index(), desc)?
    } else if src_bits == YMM_WIDTH.bits() {
        let src_desc = if desc.is_vex() {
            VectorDesc::vex256(desc.aligned_mem)
        } else {
            return Err("legacy 128-bit conversion cannot read 256-bit source".into());
        };
        read_src(b, i, desc.unary_src_index(), src_desc)?
    } else {
        read_narrow_or_xmm(
            b,
            i,
            desc.unary_src_index(),
            Width::new(src_bits).expect("positive packed conversion source width"),
        )?
    };
    let mxcsr = checked_mxcsr(b);
    let exact = matches!(conv, IntToFp { to: FpFormat::F64, .. });
    let rm = match conv {
        IntToFp { to: FpFormat::F64, .. } => lit(Width::B3, 0),
        FpToInt { truncate: true, .. } => lit(Width::B3, 1),
        IntToFp { .. } | FpToFp { .. } | FpToInt { truncate: false, .. } => rounding(b, mxcsr),
    };
    let (kind, format, check_denormal) = match conv {
        IntToFp { to, .. } => (FpKind::FromInt { width: Width::B32, signed: true }, to, false),
        FpToFp { from, to, .. } => (FpKind::Convert(to), from, true),
        FpToInt { from, .. } => (FpKind::ToInt { width: Width::B32, signed: true }, from, false),
    };
    let mut acc_status: Option<Val> = None;
    let mut out_lanes = Vec::with_capacity(usize::from(count));
    for n in 0..count {
        let src = lane(b, source, lane_width, n);
        let (val, flags) = b.fp(FpInst { kind, format, policy: SSE_POLICY }, &[src, rm]);
        if !exact {
            let denormal = check_denormal.then(|| denormal_source(b, format, src, None));
            let st = mxcsr_status(b, flags, denormal);
            acc_status = Some(match acc_status {
                Some(prev) => b.bin(Binary::Or, prev, st),
                None => st,
            });
        }
        out_lanes.push(val);
    }
    let mut value = lanes(b, count, |_, n| out_lanes[usize::from(n)]);
    if value.width() != desc.width() {
        value = b.extend(value, desc.width(), false);
    }
    write_dst(b, i, VectorDesc { aligned_mem: false, ..desc }, value)?;
    if let Some(status) = acc_status {
        update_mxcsr(b, mxcsr, status);
    }
    Ok(true)
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for legacy SSE2 packed conversions"
)]
fn lift_packed_conversion(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    use FpFormat::{F32, F64};
    use PackedConv::*;
    let conv = match i.code() {
        Cvtdq2ps_xmm_xmmm128 => IntToFp { to: F32, count: 4 },
        Cvtdq2pd_xmm_xmmm64 => IntToFp { to: F64, count: 2 },
        Cvtps2pd_xmm_xmmm64 => FpToFp { from: F32, to: F64, count: 2 },
        Cvtpd2ps_xmm_xmmm128 => FpToFp { from: F64, to: F32, count: 2 },
        Cvttps2dq_xmm_xmmm128 => FpToInt { from: F32, count: 4, truncate: true },
        Cvtps2dq_xmm_xmmm128 => FpToInt { from: F32, count: 4, truncate: false },
        Cvttpd2dq_xmm_xmmm128 => FpToInt { from: F64, count: 2, truncate: true },
        Cvtpd2dq_xmm_xmmm128 => FpToInt { from: F64, count: 2, truncate: false },
        _ => return Ok(false),
    };
    lift_packed_conversion_desc(b, i, VectorDesc::legacy128(true), conv)
}

pub(crate) fn checked_mxcsr(b: &mut Builder) -> Val {
    let mxcsr = b.read(MXCSR, Width::B32);
    // The profile requires masked exceptions, DAZ/FTZ off, and reserved bits clear.
    if !b.assumptions.default_mxcsr {
        let controls = b.bin(Binary::And, mxcsr, lit(Width::B32, u64::from(!MXCSR_FLAGS_AND_RC)));
        let supported = b.bin(Binary::Eq, controls, lit(Width::B32, u64::from(MXCSR_EXCEPTIONS_MASKED)));
        b.require(supported, TrapReason::FpControlState);
    }
    mxcsr
}

pub(crate) fn denormal_source(b: &mut Builder, format: FpFormat, rhs: Val, lhs: Option<Val>) -> Val {
    let width = format.width();
    let magnitude = |b: &mut Builder, value| b.bin(Binary::And, value, lit(width, !format.sign_mask()));
    let subnormal = |b: &mut Builder, mag| {
        // 1 <= magnitude <= frac_mask; zero wraps above the range.
        let offset = b.bin(Binary::Sub, mag, lit(width, 1));
        b.bin(Binary::ULe, offset, lit(width, format.frac_mask() - 1))
    };
    let rhs = magnitude(b, rhs);
    let rhs_denormal = subnormal(b, rhs);
    let Some(lhs) = lhs else { return rhs_denormal };
    let lhs = magnitude(b, lhs);
    let lhs_denormal = subnormal(b, lhs);
    // Both signaling and quiet NaN handling take precedence over a denormal
    // in the other operand, even for an instruction that accepts quiet NaNs.
    let below_nan = |b: &mut Builder, mag| b.bin(Binary::ULe, mag, lit(width, format.exp_mask()));
    let lhs_not_nan = below_nan(b, lhs);
    let rhs_not_nan = below_nan(b, rhs);
    let rhs_denormal = b.bin(Binary::And, rhs_denormal, lhs_not_nan);
    let lhs_denormal = b.bin(Binary::And, lhs_denormal, rhs_not_nan);
    b.bin(Binary::Or, rhs_denormal, lhs_denormal)
}

pub(crate) fn rounding(b: &mut Builder, mxcsr: Val) -> Val {
    // MXCSR 00, 01, 10, 11 (nearest, down, up, chop) -> IR 000, 010, 011, 001.
    let rc_low = b.extract(mxcsr, 13, Width::B1);
    let rc_high = b.extract(mxcsr, 14, Width::B1);
    let directed = b.bin(Binary::Xor, rc_low, rc_high);
    let mode = b.concat(directed, rc_high);
    b.concat(lit(Width::B1, 0), mode)
}

pub(crate) fn mxcsr_status(b: &mut Builder, flags: Val, denormal: Option<Val>) -> Val {
    // IR flags (high to low): IV DZ OF UF NX. MXCSR: PE UE OE ZE DE IE.
    // Invalid and divide-by-zero take precedence over a denormal operand.
    // A masked denormal exception does not suppress overflow, underflow or precision.
    let denormal = denormal.map_or(lit(Width::B1, 0), |denormal| {
        let priority_width = Width::new(2).expect("two flag bits");
        let higher_priority = b.extract(flags, 3, priority_width);
        let neither = b.bin(Binary::Eq, higher_priority, lit(priority_width, 0));
        b.bin(Binary::And, denormal, neither)
    });
    let mut status = b.extract(flags, 0, Width::B1);
    for bit in 1..4 {
        let flag = b.extract(flags, bit, Width::B1);
        status = b.concat(status, flag);
    }
    let status = b.concat(status, denormal);
    let invalid = b.extract(flags, 4, Width::B1);
    b.concat(status, invalid)
}

pub(crate) fn update_mxcsr(b: &mut Builder, mxcsr: Val, status: Val) {
    let status = b.extend(status, Width::B32, false);
    let mxcsr = b.bin(Binary::Or, mxcsr, status);
    b.write(MXCSR, mxcsr);
}
