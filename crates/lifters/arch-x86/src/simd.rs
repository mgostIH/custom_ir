use crate::{
    MXCSR, UNIMPLEMENTED,
    build::{Builder, Val, lit},
};
use iced_x86::{Instruction, Mnemonic, OpKind};
use ir_core::ast::*;

const XMM_WIDTH: Width = Width::new(128).expect("positive XMM width");
const MXCSR_EXCEPTIONS_MASKED: u32 = 0x1f80;
const MXCSR_FLAGS_AND_RC: u32 = 0x603f;

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "only the documented SSE2 subset dispatches here"
)]
pub(crate) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    // The parent dispatch admits legacy encodings only. Here we also exclude MMX forms
    // and memory forms, whose alignment and fault behavior are not modeled here.
    if i.op_count() != 2
        || i.op0_kind() != OpKind::Register
        || i.op1_kind() != OpKind::Register
        || !i.op0_register().is_xmm()
        || !i.op1_register().is_xmm()
    {
        return Ok(false);
    }

    use Mnemonic::*;
    let op = match i.mnemonic() {
        Movdqa | Movdqu => {
            let src = b.operand(i, 1, XMM_WIDTH)?;
            b.store(i, 0, src)?;
            return Ok(true);
        }
        Pxor => Op::Binary(Binary::Xor),
        Por => Op::Binary(Binary::Or),
        Pand => Op::Binary(Binary::And),
        Paddb => packed(Width::B8, Binary::Add),
        Paddw => packed(Width::B16, Binary::Add),
        Paddd => packed(Width::B32, Binary::Add),
        Paddq => packed(Width::B64, Binary::Add),
        Psubb => packed(Width::B8, Binary::Sub),
        Psubw => packed(Width::B16, Binary::Sub),
        Psubd => packed(Width::B32, Binary::Sub),
        Psubq => packed(Width::B64, Binary::Sub),
        Addss => return scalar(b, i, FpKind::Add, FpFormat::F32),
        Addsd => return scalar(b, i, FpKind::Add, FpFormat::F64),
        Subss => return scalar(b, i, FpKind::Sub, FpFormat::F32),
        Subsd => return scalar(b, i, FpKind::Sub, FpFormat::F64),
        Mulss => return scalar(b, i, FpKind::Mul, FpFormat::F32),
        Mulsd => return scalar(b, i, FpKind::Mul, FpFormat::F64),
        Divss => return scalar(b, i, FpKind::Div, FpFormat::F32),
        Divsd => return scalar(b, i, FpKind::Div, FpFormat::F64),
        Sqrtss => return scalar(b, i, FpKind::Sqrt, FpFormat::F32),
        Sqrtsd => return scalar(b, i, FpKind::Sqrt, FpFormat::F64),
        _ => return Ok(false),
    };
    let dst = b.operand(i, 0, XMM_WIDTH)?;
    let src = if i.op0_register() == i.op1_register() {
        dst
    } else {
        b.operand(i, 1, XMM_WIDTH)?
    };
    let value = b.emit(op, XMM_WIDTH, &[dst, src]);
    b.store(i, 0, value)?;
    Ok(true)
}

fn packed(lane: Width, op: Binary) -> Op {
    Op::LaneMap { lane, op }
}

fn normal_or_zero(b: &mut Builder, value: Val, format: FpFormat) -> Val {
    let width = value.width();
    let magnitude = b.bin(Binary::And, value, lit(width, !format.sign_mask()));
    let finite = b.bin(Binary::ULt, magnitude, lit(width, format.exp_mask()));
    let normal = b.bin(Binary::ULe, lit(width, 1 << format.frac()), magnitude);
    let zero = b.bin(Binary::Eq, magnitude, lit(width, 0));
    let normal_or_zero = b.bin(Binary::Or, normal, zero);
    b.bin(Binary::And, finite, normal_or_zero)
}

fn rounding(b: &mut Builder, mxcsr: Val) -> Val {
    // MXCSR 00, 01, 10, 11 (nearest, down, up, chop) -> IR 000, 010, 011, 001.
    let rc_low = b.extract(mxcsr, 13, Width::B1);
    let rc_high = b.extract(mxcsr, 14, Width::B1);
    let directed = b.bin(Binary::Xor, rc_low, rc_high);
    let mode = b.concat(directed, rc_high);
    b.concat(lit(Width::B1, 0), mode)
}

fn mxcsr_status(b: &mut Builder, flags: Val, invalid: Val) -> Val {
    // IR flags (high to low): IV DZ OF UF NX. MXCSR: PE UE OE ZE DE IE.
    // A denormal source cannot reach the operation, so there is no new DE flag.
    let mut status = b.extract(flags, 0, Width::B1);
    for bit in 1..4 {
        let flag = b.extract(flags, bit, Width::B1);
        status = b.concat(status, flag);
    }
    let status = b.concat(status, lit(Width::B1, 0));
    let status = b.concat(status, invalid);
    b.emit(Op::ZExt(Width::B32), Width::B32, &[status])
}

fn scalar(
    b: &mut Builder,
    i: &Instruction,
    kind: FpKind,
    format: FpFormat,
) -> Result<bool, String> {
    let mxcsr = b.read(MXCSR, Width::B32);
    let controls = b.bin(
        Binary::And,
        mxcsr,
        lit(Width::B32, u64::from(!MXCSR_FLAGS_AND_RC)),
    );
    let supported_controls = b.bin(
        Binary::Eq,
        controls,
        lit(Width::B32, u64::from(MXCSR_EXCEPTIONS_MASKED)),
    );

    let width = format.width();
    let dst = b.operand(i, 0, XMM_WIDTH)?;
    let same_reg = i.op0_register() == i.op1_register();
    let src = if same_reg {
        dst
    } else {
        b.operand(i, 1, XMM_WIDTH)?
    };
    let rhs = b.extract(src, 0, width);
    let lhs = if kind == FpKind::Sqrt {
        None
    } else if same_reg {
        Some(rhs)
    } else {
        Some(b.extract(dst, 0, width))
    };

    // Require masked exceptions, DAZ/FTZ off, reserved bits clear, and finite normal or
    // signed-zero inputs. In particular, do not reach the FP op for input NaN selection.
    let mut supported_inputs = normal_or_zero(b, rhs, format);
    if let Some(lhs) = lhs
        && !same_reg
    {
        let supported_lhs = normal_or_zero(b, lhs, format);
        supported_inputs = b.bin(Binary::And, supported_inputs, supported_lhs);
    }
    let supported = b.bin(Binary::And, supported_controls, supported_inputs);
    b.require(supported, UNIMPLEMENTED);

    let rm = rounding(b, mxcsr);
    let inst = FpInst {
        kind,
        format,
        policy: FpPolicy {
            daz: false,
            ftz: false,
            nan: NanPolicy::Canonical,
            tininess: Tininess::After,
            trap_subnormal: false,
        },
    };
    let (value, flags) = if let Some(lhs) = lhs {
        b.fp(inst, &[lhs, rhs, rm])
    } else {
        b.fp(inst, &[rhs, rm])
    };
    let invalid = b.extract(flags, 4, Width::B1);
    let value = if matches!(kind, FpKind::Div | FpKind::Sqrt) {
        // 0/0 and sqrt of a negative nonzero value return the x86 indefinite, not
        // the positive default NaN returned by the IR's arithmetic policy.
        let indefinite = format.sign_mask() | format.exp_mask() | format.quiet_mask();
        b.emit(Op::Select, width, &[invalid, lit(width, indefinite), value])
    } else {
        value
    };
    let upper_width =
        Width::new(XMM_WIDTH.bits() - width.bits()).expect("scalar leaves upper bits");
    let upper = b.extract(dst, width.bits(), upper_width);
    let dst = b.concat(upper, value);
    let flags = mxcsr_status(b, flags, invalid);
    let mxcsr = b.bin(Binary::Or, mxcsr, flags);
    b.store(i, 0, dst)?;
    b.write(MXCSR, mxcsr);
    Ok(true)
}
