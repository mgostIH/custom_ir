use crate::{
    AF, CF, OF,
    build::{Builder, Val, lit},
    scalar::{integer, msb, undefined_flags, write_szp},
};
use iced_x86::{Instruction, Mnemonic as M, OpKind};
use ir_core::ast::*;

pub(super) fn operation(m: M) -> Option<Binary> {
    if matches!(m, M::Shl | M::Sal) {
        Some(Binary::Shl)
    } else if m == M::Shr {
        Some(Binary::LShr)
    } else if m == M::Sar {
        Some(Binary::AShr)
    } else if m == M::Rol {
        Some(Binary::Rol)
    } else if m == M::Ror {
        Some(Binary::Ror)
    } else {
        None
    }
}

pub(super) fn lift(b: &mut Builder, i: &Instruction, op: Binary) -> Result<(), String> {
    let w = integer(i, 0)?;
    let raw = b.operand(i, 1, Width::B8)?;
    let mask = if w == Width::B64 { 63 } else { 31 };
    let count = if let Val::Imm(_, raw) = raw {
        lit(w, raw & mask)
    } else {
        let count = b.bin(Binary::And, raw, lit(Width::B8, mask));
        if w == Width::B8 {
            count
        } else {
            b.emit(Op::ZExt(w), w, &[count])
        }
    };
    let memory = i.op0_kind() == OpKind::Memory;
    // The memory operand is read/write even at count zero. A 32-bit register
    // destination is also still zero-extended, including on the zero path.
    if matches!(count, Val::Imm(_, 0)) {
        if memory || w == Width::B32 {
            let input = b.operand(i, 0, w)?;
            b.store(i, 0, input)?;
        }
        return Ok(());
    }
    let input = b.operand(i, 0, w)?;
    let active = |b: &mut Builder| {
        let value = b.bin(op, input, count);
        if matches!(op, Binary::Rol | Binary::Ror) {
            rotate(b, i, op, value, count)
        } else {
            shift(b, i, op, input, value, count)
        }
    };
    if matches!(count, Val::Imm(..)) {
        active(b)
    } else {
        let nonzero = b.bin(Binary::Ne, count, lit(w, 0));
        b.conditional(nonzero, active, |b| {
            if memory || w == Width::B32 {
                b.store(i, 0, input)?;
            }
            Ok(())
        })
    }
}

fn rotate(
    b: &mut Builder,
    i: &Instruction,
    op: Binary,
    value: Val,
    count: Val,
) -> Result<(), String> {
    // The IR rotates the value modulo its width. Flags, however, use the
    // masked count before reducing modulo the width, even on a full rotation.
    let cf = if op == Binary::Rol {
        b.extract(value, 0, Width::B1)
    } else {
        msb(b, value)
    };
    let store = |b: &mut Builder, of| {
        b.store(i, 0, value)?;
        b.write(OF, of);
        Ok(())
    };
    let one = |b: &mut Builder| {
        let (high, other) = if op == Binary::Rol {
            (msb(b, value), cf)
        } else {
            (cf, b.extract(value, value.width().bits() - 2, Width::B1))
        };
        let of = b.bin(Binary::Xor, high, other);
        store(b, of)
    };
    let many = |b: &mut Builder| {
        let witness = undefined_flags(b);
        let of = b.extract(witness, 11, Width::B1);
        store(b, of)
    };
    match count {
        Val::Imm(_, 1) => one(b)?,
        Val::Imm(..) => many(b)?,
        Val::Ssa(_) => {
            let single = b.bin(Binary::Eq, count, lit(count.width(), 1));
            b.conditional(single, one, many)?;
        }
    }
    b.write(CF, cf);
    Ok(())
}

fn shift(
    b: &mut Builder,
    i: &Instruction,
    op: Binary,
    input: Val,
    value: Val,
    count: Val,
) -> Result<(), String> {
    let witness = undefined_flags(b);
    let cf = shifted_out(b, op, input, count, witness);
    let af = b.extract(witness, 4, Width::B1);
    let of = if matches!(count, Val::Imm(_, n) if n != 1) {
        b.extract(witness, 11, Width::B1)
    } else {
        let once = if op == Binary::Shl {
            let sign = msb(b, value);
            b.bin(Binary::Xor, sign, cf)
        } else if op == Binary::LShr {
            msb(b, input)
        } else {
            lit(Width::B1, 0)
        };
        if matches!(count, Val::Imm(..)) {
            once
        } else {
            let single = b.bin(Binary::Eq, count, lit(count.width(), 1));
            let undefined = b.extract(witness, 11, Width::B1);
            b.emit(Op::Select, Width::B1, &[single, once, undefined])
        }
    };
    b.store(i, 0, value)?;
    b.write(CF, cf);
    b.write(OF, of);
    b.write(AF, af);
    write_szp(b, value);
    Ok(())
}

fn shifted_out(b: &mut Builder, op: Binary, input: Val, count: Val, witness: Val) -> Val {
    let w = input.width();
    let bits = w.bits();
    if let Val::Imm(_, n) = count {
        let n = n as u16;
        if op != Binary::AShr && n >= bits {
            return b.extract(witness, 0, Width::B1);
        }
        let bit = if op == Binary::Shl {
            bits - n
        } else {
            (n - 1).min(bits - 1)
        };
        return b.extract(input, bit, Width::B1);
    }
    let previous = b.bin(Binary::Sub, count, lit(w, 1));
    let shifted = b.bin(op, input, previous);
    let cf = if op == Binary::Shl {
        msb(b, shifted)
    } else {
        b.extract(shifted, 0, Width::B1)
    };
    if op != Binary::AShr && bits < 32 {
        let in_range = b.bin(Binary::ULt, count, lit(w, u64::from(bits)));
        let undefined = b.extract(witness, 0, Width::B1);
        b.emit(Op::Select, Width::B1, &[in_range, cf, undefined])
    } else {
        cf
    }
}
