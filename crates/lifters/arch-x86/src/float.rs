use crate::{
    AF, CF, MXCSR, OF, PF, SF, ZF,
    build::{Builder, Val, lit},
    scalar::integer,
    simd::{XMM_WIDTH, upper},
};
use iced_x86::{Instruction, Mnemonic as M, OpKind};
use ir_core::ast::*;

const MXCSR_EXCEPTIONS_MASKED: u32 = 0x1f80;
const MXCSR_FLAGS_AND_RC: u32 = 0x603f;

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
        _ => return Ok(false),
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

    let mxcsr = b.read(MXCSR, Width::B32);
    // The profile requires masked exceptions, DAZ/FTZ off, reserved bits clear,
    // and no subnormal input. A subnormal result can still be produced.
    let controls = b.bin(Binary::And, mxcsr, lit(Width::B32, u64::from(!MXCSR_FLAGS_AND_RC)));
    let mut supported = b.bin(Binary::Eq, controls, lit(Width::B32, u64::from(MXCSR_EXCEPTIONS_MASKED)));
    if !matches!(form, FromInt) {
        let rhs_normal = not_subnormal(b, rhs, format);
        supported = b.bin(Binary::And, supported, rhs_normal);
    }
    if let Some(lhs) = lhs && !same {
        let lhs_normal = not_subnormal(b, lhs, format);
        supported = b.bin(Binary::And, supported, lhs_normal);
    }
    b.require(supported, TrapReason::Unimplemented);

    let rm = match form {
        ToInt => lit(Width::B3, 1), // CVTT always truncates, irrespective of MXCSR.RC.
        Compare { .. } | MinMax { .. } => lit(Width::B3, 0),
        Arithmetic(_) | FromInt | Convert(_) => rounding(b, mxcsr),
    };
    let fp = |b: &mut Builder, kind, args: &[Val]| {
        b.fp(FpInst {
            kind,
            format,
            policy: FpPolicy {
                daz: false,
                ftz: false,
                nan: NanPolicy::FirstNegative,
                tininess: Tininess::After,
                trap_subnormal: false,
            },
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
            update_mxcsr(b, mxcsr, if quiet { quiet_flags } else { signaling_flags });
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
    update_mxcsr(b, mxcsr, flags);
    Ok(true)
}

fn not_subnormal(b: &mut Builder, value: Val, format: FpFormat) -> Val {
    let width = value.width();
    let magnitude = b.bin(Binary::And, value, lit(width, !format.sign_mask()));
    let normal = b.bin(Binary::ULe, lit(width, 1 << format.frac()), magnitude);
    let zero = b.bin(Binary::Eq, magnitude, lit(width, 0));
    b.bin(Binary::Or, normal, zero)
}

fn rounding(b: &mut Builder, mxcsr: Val) -> Val {
    // MXCSR 00, 01, 10, 11 (nearest, down, up, chop) -> IR 000, 010, 011, 001.
    let rc_low = b.extract(mxcsr, 13, Width::B1);
    let rc_high = b.extract(mxcsr, 14, Width::B1);
    let directed = b.bin(Binary::Xor, rc_low, rc_high);
    let mode = b.concat(directed, rc_high);
    b.concat(lit(Width::B1, 0), mode)
}

fn update_mxcsr(b: &mut Builder, mxcsr: Val, flags: Val) {
    // IR flags (high to low): IV DZ OF UF NX. MXCSR: PE UE OE ZE DE IE.
    // A denormal source cannot reach the operation, so there is no new DE flag.
    let mut status = b.extract(flags, 0, Width::B1);
    for bit in 1..4 {
        let flag = b.extract(flags, bit, Width::B1);
        status = b.concat(status, flag);
    }
    let status = b.concat(status, lit(Width::B1, 0));
    let invalid = b.extract(flags, 4, Width::B1);
    let status = b.concat(status, invalid);
    let status = b.extend(status, Width::B32, false);
    let mxcsr = b.bin(Binary::Or, mxcsr, status);
    b.write(MXCSR, mxcsr);
}
