use crate::build::{Builder, Val, lit};
use crate::{HI, LO};
use ir_core::ast::*;

// CP0 Cause.ExcCode values. The code fields in SYSCALL, BREAK and register
// traps are software parameters fetched from the instruction, not ExcCodes.
pub(crate) const SYSCALL: TrapReason = TrapReason::Arch(8);
const BREAKPOINT: TrapReason = TrapReason::Arch(9);
const OVERFLOW: TrapReason = TrapReason::Arch(12);
const TRAP: TrapReason = TrapReason::Arch(13);

/// Host input ID for the unpredictable 64-bit HI result of exceptional division.
pub const UNPREDICTABLE_HI: u32 = 0;
/// Host input ID for the unpredictable 64-bit LO result of exceptional division.
pub const UNPREDICTABLE_LO: u32 = 1;

pub(crate) fn lower(b: &mut Builder, w: u32) -> bool {
    let op = w >> 26;
    let rs = (w >> 21) & 31;
    let rt = (w >> 16) & 31;
    match op {
        0 => return special(b, w, rs, rt),
        1 => {
            let Some((cmp, swap)) = trap_test(rt) else {
                return false;
            };
            let l = b.gpr(rs);
            let r = lit(Width::B64, signed_immediate(w));
            conditional_trap(b, cmp, swap, l, r);
        }
        0x08 | 0x09 | 0x18 | 0x19 => {
            let trapping = op & 1 == 0;
            if rt != 0 || trapping {
                let width = if op < 0x18 { Width::B32 } else { Width::B64 };
                let l = source(b, rs, width);
                let r = lit(width, signed_immediate(w));
                arithmetic(b, rt, Binary::Add, trapping, l, r);
            }
        }
        0x0a..=0x0e => {
            if rt != 0 {
                let cmp_or_logic = match op {
                    0x0a => Binary::SLt,
                    0x0b => Binary::ULt,
                    0x0c => Binary::And,
                    0x0d => Binary::Or,
                    _ => Binary::Xor,
                };
                // SLTIU sign-extends the immediate before comparing it as unsigned.
                let imm = if op < 0x0c {
                    signed_immediate(w)
                } else {
                    u64::from(w as u16)
                };
                let l = b.gpr(rs);
                let v = b.bin(cmp_or_logic, l, lit(Width::B64, imm));
                let v = b.cast(v, Width::B64, false);
                b.set_gpr(rt, v);
            }
        }
        0x0f if rs == 0 => b.set_gpr(rt, lit(Width::B64, (w << 16) as i32 as i64 as u64)),
        _ => return false,
    }
    true
}

fn special(b: &mut Builder, w: u32, rs: u32, rt: u32) -> bool {
    let fun = w & 63;
    let rd = (w >> 11) & 31;
    let sa = (w >> 6) & 31;
    match fun {
        0x00 | 0x02 | 0x03 | 0x38 | 0x3a | 0x3b | 0x3c | 0x3e | 0x3f if rs == 0 => {
            if rd != 0 {
                let width = if fun < 0x38 { Width::B32 } else { Width::B64 };
                let count = if fun >= 0x3c { sa + 32 } else { sa };
                shift(b, fun, rd, rt, lit(width, u64::from(count)));
            }
        }
        0x04 | 0x06 | 0x07 | 0x14 | 0x16 | 0x17 if sa == 0 => {
            if rd != 0 {
                let width = if fun < 0x14 { Width::B32 } else { Width::B64 };
                let count = source(b, rs, width);
                let mask = lit(width, u64::from(width.bits() - 1));
                let count = b.bin(Binary::And, count, mask);
                shift(b, fun, rd, rt, count);
            }
        }
        0x0c => b.trap(SYSCALL),
        0x0d => b.trap(BREAKPOINT),
        // VR4300 accepts only the all-zero operand encoding. Its hardware
        // already orders memory, so SYNC needs no extra work on the processor.
        0x0f if w == 0x0f => b.effect(Op::Barrier(BarrierReason::Fence), &[]),
        0x10 | 0x12 if rs == 0 && rt == 0 && sa == 0 => {
            if rd != 0 {
                let v = b.reg(if fun == 0x10 { HI } else { LO }, Width::B64);
                b.set_gpr(rd, v);
            }
        }
        0x11 | 0x13 if rt == 0 && rd == 0 && sa == 0 => {
            let v = b.gpr(rs);
            b.set_reg(if fun == 0x11 { HI } else { LO }, v);
        }
        0x18..=0x1f if rd == 0 && sa == 0 => {
            let width = if fun < 0x1c { Width::B32 } else { Width::B64 };
            let signed = fun & 1 == 0;
            let l = source(b, rs, width);
            let r = source(b, rt, width);
            if fun & 2 == 0 {
                multiply(b, signed, l, r);
            } else {
                divide(b, signed, l, r);
            }
        }
        0x20..=0x23 | 0x2c..=0x2f if sa == 0 => {
            let trapping = fun & 1 == 0;
            if rd != 0 || trapping {
                let op = if fun & 2 == 0 {
                    Binary::Add
                } else {
                    Binary::Sub
                };
                let width = if fun < 0x2c { Width::B32 } else { Width::B64 };
                let l = source(b, rs, width);
                let r = source(b, rt, width);
                arithmetic(b, rd, op, trapping, l, r);
            }
        }
        0x24..=0x27 | 0x2a | 0x2b if sa == 0 => {
            if rd != 0 {
                let op = match fun {
                    0x24 => Binary::And,
                    0x25 | 0x27 => Binary::Or,
                    0x26 => Binary::Xor,
                    0x2a => Binary::SLt,
                    _ => Binary::ULt,
                };
                let l = b.gpr(rs);
                let r = b.gpr(rt);
                let v = b.bin(op, l, r);
                let v = if fun == 0x27 { b.un(Unary::Not, v) } else { v };
                let v = b.cast(v, Width::B64, false);
                b.set_gpr(rd, v);
            }
        }
        0x30..=0x34 | 0x36 => {
            let (cmp, swap) = trap_test(fun - 0x28).expect("trap function");
            let l = b.gpr(rs);
            let r = b.gpr(rt);
            conditional_trap(b, cmp, swap, l, r);
        }
        _ => return false,
    }
    true
}

fn signed_immediate(w: u32) -> u64 {
    i64::from(w as i16) as u64
}

fn source(b: &mut Builder, reg: u32, width: Width) -> Val {
    let v = b.gpr(reg);
    b.cast(v, width, false)
}

fn shift(b: &mut Builder, fun: u32, dst: u32, rt: u32, count: Val) {
    let op = match fun & 3 {
        0 => Binary::Shl,
        2 => Binary::LShr,
        _ => Binary::AShr,
    };
    let data = source(b, rt, count.width());
    let v = b.bin(op, data, count);
    let v = b.cast(v, Width::B64, true);
    b.set_gpr(dst, v);
}

fn arithmetic(b: &mut Builder, dst: u32, op: Binary, trapping: bool, l: Val, r: Val) {
    let v = b.bin(op, l, r);
    if trapping {
        // Overflow flips the left sign. For addition both inputs must have
        // the same sign (both differ from the result); for subtraction the
        // inputs must have opposite signs.
        let left_flip = b.bin(Binary::Xor, l, v);
        let other = b.bin(Binary::Xor, if op == Binary::Add { v } else { l }, r);
        let flips = b.bin(Binary::And, left_flip, other);
        let overflow = b.extract(flips, l.width().bits() - 1, Width::B1);
        b.trap_if(overflow, OVERFLOW);
    }
    if dst != 0 {
        let v = b.cast(v, Width::B64, true);
        b.set_gpr(dst, v);
    }
}

fn trap_test(rt: u32) -> Option<(Binary, bool)> {
    Some(match rt {
        0x08 => (Binary::SLe, true),
        0x09 => (Binary::ULe, true),
        0x0a => (Binary::SLt, false),
        0x0b => (Binary::ULt, false),
        0x0c => (Binary::Eq, false),
        0x0e => (Binary::Ne, false),
        _ => return None,
    })
}

fn conditional_trap(b: &mut Builder, cmp: Binary, swap: bool, l: Val, r: Val) {
    let (l, r) = if swap { (r, l) } else { (l, r) };
    let test = b.bin(cmp, l, r);
    b.trap_if(test, TRAP);
}

fn write_hilo(b: &mut Builder, hi: Val, lo: Val) {
    // Word operations sign-extend each half independently, even when unsigned.
    let hi = b.cast(hi, Width::B64, true);
    let lo = b.cast(lo, Width::B64, true);
    b.set_reg(HI, hi);
    b.set_reg(LO, lo);
}

fn multiply(b: &mut Builder, signed: bool, l: Val, r: Val) {
    let width = l.width();
    let wide = Width::new(width.bits() * 2).expect("double operand width");
    let l = b.cast(l, wide, signed);
    let r = b.cast(r, wide, signed);
    let product = b.bin(Binary::Mul, l, r);
    let hi = b.extract(product, width.bits(), width);
    let lo = b.cast(product, width, false);
    write_hilo(b, hi, lo);
}

fn divide(b: &mut Builder, signed: bool, l: Val, r: Val) {
    let width = l.width();
    let zero = b.bin(Binary::Eq, r, lit(width, 0));
    let unpredictable = if signed {
        let min = b.bin(Binary::Eq, l, lit(width, 1 << (width.bits() - 1)));
        let neg_one = b.bin(Binary::Eq, r, lit(width, u64::MAX));
        let overflow = b.bin(Binary::And, min, neg_one);
        b.bin(Binary::Or, zero, overflow)
    } else {
        zero
    };
    let (bad, good) = b.split(unpredictable);
    let join = b.block();

    // MIPS division does not signal a divide-by-zero or overflow exception.
    // Do not leak the IR's totalized division results into architectural state.
    b.at(bad);
    let hi = b.emit(Op::ReadInput(UNPREDICTABLE_HI, Width::B64), Width::B64, &[]);
    let lo = b.emit(Op::ReadInput(UNPREDICTABLE_LO, Width::B64), Width::B64, &[]);
    write_hilo(b, hi, lo);
    b.jump(join);

    b.at(good);
    let (quotient, remainder) = if signed {
        (Binary::SDiv, Binary::SRem)
    } else {
        (Binary::UDiv, Binary::URem)
    };
    let lo = b.bin(quotient, l, r);
    let hi = b.bin(remainder, l, r);
    write_hilo(b, hi, lo);
    b.jump(join);

    b.at(join);
}
