use crate::{
    AF, CF, MXCSR, OF, PF, SF, ZF,
    build::{Builder, Val, lit},
    scalar::integer,
    simd::{XMM_WIDTH, packed_source, upper},
};
use iced_x86::{Instruction, Mnemonic as M, OpKind};
use ir_core::ast::*;

const MXCSR_EXCEPTIONS_MASKED: u32 = 0x1f80;
const MXCSR_FLAGS_AND_RC: u32 = 0x603f;

const SSE_POLICY: FpPolicy = FpPolicy {
    daz: false,
    ftz: false,
    nan: NanPolicy::FirstNegative,
    tininess: Tininess::After,
    trap_subnormal: false,
};

#[derive(Clone, Copy)]
enum Scalar {
    Arithmetic(FpKind),
    MinMax { max: bool },
    Compare { quiet: bool },
    FromInt,
    ToInt,
    Convert(FpFormat),
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "only legacy scalar floating-point mnemonics dispatch here"
)]
pub(super) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use FpFormat::{F32, F64};
    use M::*;
    use Scalar::*;
    let (form, format) = match i.mnemonic() {
        Addss => (Arithmetic(FpKind::Add), F32),
        Addsd => (Arithmetic(FpKind::Add), F64),
        Subss => (Arithmetic(FpKind::Sub), F32),
        Subsd => (Arithmetic(FpKind::Sub), F64),
        Mulss => (Arithmetic(FpKind::Mul), F32),
        Mulsd => (Arithmetic(FpKind::Mul), F64),
        Divss => (Arithmetic(FpKind::Div), F32),
        Divsd => (Arithmetic(FpKind::Div), F64),
        Sqrtss => (Arithmetic(FpKind::Sqrt), F32),
        Sqrtsd => (Arithmetic(FpKind::Sqrt), F64),
        Minss => (MinMax { max: false }, F32),
        Minsd => (MinMax { max: false }, F64),
        Maxss => (MinMax { max: true }, F32),
        Maxsd => (MinMax { max: true }, F64),
        Comiss => (Compare { quiet: false }, F32),
        Comisd => (Compare { quiet: false }, F64),
        Ucomiss => (Compare { quiet: true }, F32),
        Ucomisd => (Compare { quiet: true }, F64),
        Cvtsi2ss => (FromInt, F32),
        Cvtsi2sd => (FromInt, F64),
        Cvttss2si => (ToInt, F32),
        Cvttsd2si => (ToInt, F64),
        Cvtss2sd => (Convert(F64), F32),
        Cvtsd2ss => (Convert(F32), F64),
        _ => return lift_packed_conversion(b, i),
    };
    let dst = if matches!(form, ToInt) { None } else { Some(b.operand(i, 0, XMM_WIDTH)?) };
    let same = i.op0_register() == i.op1_register();
    let rhs = if matches!(form, FromInt) {
        b.operand(i, 1, integer(i, 1)?)?
    } else if same {
        b.extract(dst.expect("XMM destination"), 0, format.width())
    } else if i.op1_kind() == OpKind::Memory {
        b.operand(i, 1, format.width())?
    } else {
        let xmm = b.operand(i, 1, XMM_WIDTH)?;
        b.extract(xmm, 0, format.width())
    };
    let lhs = if matches!(form, FromInt | ToInt | Convert(_) | Arithmetic(FpKind::Sqrt)) {
        None
    } else if same {
        Some(rhs)
    } else {
        Some(b.extract(dst.expect("XMM destination"), 0, format.width()))
    };

    let mxcsr = checked_mxcsr(b);

    // CVTT*2SI reports only invalid and precision; CVTSI2S* has no FP source.
    let denormal = (!matches!(form, ToInt | FromInt))
        .then(|| denormal_source(b, format, rhs, lhs.filter(|_| !same)));

    let rm = match form {
        ToInt => lit(Width::B3, 1), // CVTT always truncates, irrespective of MXCSR.RC.
        Compare { .. } | MinMax { .. } => lit(Width::B3, 0),
        Arithmetic(_) | FromInt | Convert(_) => rounding(b, mxcsr),
    };
    let fp = |b: &mut Builder, kind, args: &[Val]| {
        b.fp(FpInst {
            kind,
            format,
            policy: SSE_POLICY,
        }, args)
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
        ToInt => fp(b, FpKind::ToInt { width: integer(i, 0)?, signed: true }, &[rhs, rm]),
        Convert(to) => fp(b, FpKind::Convert(to), &[rhs, rm]),
    };
    let value = if let Some(dst) = dst {
        let upper = upper(b, dst, value.width());
        b.concat(upper, value)
    } else {
        value
    };
    b.store(i, 0, value)?;
    let status = mxcsr_status(b, flags, denormal);
    update_mxcsr(b, mxcsr, status);
    Ok(true)
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "only legacy packed conversion mnemonics dispatch here"
)]
fn lift_packed_conversion(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use FpFormat::{F32, F64};
    use M::*;
    let (from, to, count) = match i.mnemonic() {
        Cvtdq2ps => (None, F32, 4),
        Cvtdq2pd => (None, F64, 2),
        Cvtps2pd => (Some(F32), F64, 2),
        Cvtpd2ps => (Some(F64), F32, 2),
        _ => return Ok(false),
    };
    let lane_width = from.map_or(Width::B32, FpFormat::width);
    let source = if lane_width.bits() * count == XMM_WIDTH.bits() {
        packed_source(b, i)?
    } else {
        let width = if i.op1_kind() == OpKind::Memory { Width::B64 } else { XMM_WIDTH };
        b.operand(i, 1, width)?
    };
    let mxcsr = checked_mxcsr(b);
    let exact = from.is_none() && to == F64;
    let rm = if exact { lit(Width::B3, 0) } else { rounding(b, mxcsr) };
    let kind = if from.is_some() {
        FpKind::Convert(to)
    } else {
        FpKind::FromInt { width: lane_width, signed: true }
    };
    let lane = |b: &mut Builder, n| {
        let src = b.extract(source, n * lane_width.bits(), lane_width);
        let (value, flags) = b.fp(FpInst { kind, format: from.unwrap_or(to), policy: SSE_POLICY }, &[src, rm]);
        let status = (!exact).then(|| {
            let denormal = from.map(|format| denormal_source(b, format, src, None));
            mxcsr_status(b, flags, denormal)
        });
        (value, status)
    };
    let (mut value, mut status) = lane(b, 0);
    for n in 1..count {
        let (next, next_status) = lane(b, n);
        value = b.concat(next, value);
        status = status.zip(next_status).map(|(a, b_status)| b.bin(Binary::Or, a, b_status));
    }
    if value.width() != XMM_WIDTH {
        value = b.extend(value, XMM_WIDTH, false);
    }
    b.store(i, 0, value)?;
    if let Some(status) = status {
        update_mxcsr(b, mxcsr, status);
    }
    Ok(true)
}

fn checked_mxcsr(b: &mut Builder) -> Val {
    let mxcsr = b.read(MXCSR, Width::B32);
    // The profile requires masked exceptions, DAZ/FTZ off, and reserved bits clear.
    if !b.assumptions.default_mxcsr {
        let controls = b.bin(Binary::And, mxcsr, lit(Width::B32, u64::from(!MXCSR_FLAGS_AND_RC)));
        let supported = b.bin(Binary::Eq, controls, lit(Width::B32, u64::from(MXCSR_EXCEPTIONS_MASKED)));
        b.require(supported, TrapReason::FpControlState);
    }
    mxcsr
}

fn denormal_source(b: &mut Builder, format: FpFormat, rhs: Val, lhs: Option<Val>) -> Val {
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

fn rounding(b: &mut Builder, mxcsr: Val) -> Val {
    // MXCSR 00, 01, 10, 11 (nearest, down, up, chop) -> IR 000, 010, 011, 001.
    let rc_low = b.extract(mxcsr, 13, Width::B1);
    let rc_high = b.extract(mxcsr, 14, Width::B1);
    let directed = b.bin(Binary::Xor, rc_low, rc_high);
    let mode = b.concat(directed, rc_high);
    b.concat(lit(Width::B1, 0), mode)
}

fn mxcsr_status(b: &mut Builder, flags: Val, denormal: Option<Val>) -> Val {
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

fn update_mxcsr(b: &mut Builder, mxcsr: Val, status: Val) {
    let status = b.extend(status, Width::B32, false);
    let mxcsr = b.bin(Binary::Or, mxcsr, status);
    b.write(MXCSR, mxcsr);
}
