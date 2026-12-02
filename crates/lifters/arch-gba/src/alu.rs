use crate::build::{Builder, Val, bit, word};
use crate::{C, V};
use ir_core::ast::{Binary, Op, Unary, Width};
use unarm::{Ins, Op2, Op2Imm, Op2Shift, Reg, ShiftImm, ShiftOp, ShiftReg};

#[derive(Clone, Copy)]
enum Alu {
    Add,
    Adc,
    Sub,
    Sbc,
    Rsb,
    Rsc,
    Logic(Binary),
    Bic,
    Mov,
    Mvn,
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "non-ALU instructions are dispatched by the lifter"
)]
pub(crate) fn lift(b: &mut Builder, ins: &Ins) -> bool {
    use Alu::*;

    let (op, rd, rn, op2, set_flags) = match *ins {
        Ins::Add { s, rd, rn, op2, .. } => (Add, Some(rd), Some(rn), op2, s),
        Ins::Adc { s, rd, rn, op2, .. } => (Adc, Some(rd), Some(rn), op2, s),
        Ins::Sub { s, rd, rn, op2, .. } => (Sub, Some(rd), Some(rn), op2, s),
        Ins::Sbc { s, rd, rn, op2, .. } => (Sbc, Some(rd), Some(rn), op2, s),
        Ins::Rsb { s, rd, rn, op2, .. } => (Rsb, Some(rd), Some(rn), op2, s),
        Ins::Rsc { s, rd, rn, op2, .. } => (Rsc, Some(rd), Some(rn), op2, s),
        Ins::Neg { rd, rm } => (
            Sub,
            Some(rd),
            None,
            shifted(rm, ShiftOp::Lsl, Op2Shift::Imm(0)),
            true,
        ),
        Ins::Cmn { rn, op2, .. } => (Add, None, Some(rn), op2, true),
        Ins::Cmp { rn, op2, .. } => (Sub, None, Some(rn), op2, true),
        Ins::And { s, rd, rn, op2, .. } => (Logic(Binary::And), Some(rd), Some(rn), op2, s),
        Ins::Eor { s, rd, rn, op2, .. } => (Logic(Binary::Xor), Some(rd), Some(rn), op2, s),
        Ins::Orr { s, rd, rn, op2, .. } => (Logic(Binary::Or), Some(rd), Some(rn), op2, s),
        Ins::Bic { s, rd, rn, op2, .. } => (Bic, Some(rd), Some(rn), op2, s),
        Ins::Tst { rn, op2, .. } => (Logic(Binary::And), None, Some(rn), op2, true),
        Ins::Teq { rn, op2, .. } => (Logic(Binary::Xor), None, Some(rn), op2, true),
        // The classic Thumb MOV alias for ADDS Rd, Rn, #0 updates all four flags.
        Ins::Mov {
            rd,
            op2: Op2::ShiftImm(ShiftImm { rm, .. }),
            ..
        } if b.thumb && b.raw & 0xffc0 == 0x1c00 => (
            Add,
            Some(rd),
            Some(rm),
            Op2::Imm(Op2Imm {
                imm: 0,
                rotate_imm: 0,
            }),
            true,
        ),
        Ins::Mov { s, rd, op2, .. } => (Mov, Some(rd), None, op2, s),
        Ins::Mvn { s, rd, op2, .. } => (Mvn, Some(rd), None, op2, s),
        Ins::Lsl { s, rd, rn, op2, .. } => (Mov, Some(rd), None, shifted(rn, ShiftOp::Lsl, op2), s),
        Ins::Lsr { s, rd, rn, op2, .. } => (Mov, Some(rd), None, shifted(rn, ShiftOp::Lsr, op2), s),
        Ins::Asr { s, rd, rn, op2, .. } => (Mov, Some(rd), None, shifted(rn, ShiftOp::Asr, op2), s),
        Ins::Ror { s, rd, rn, op2, .. } => (Mov, Some(rd), None, shifted(rn, ShiftOp::Ror, op2), s),
        Ins::Rrx { s, rd, rm, .. } => (
            Mov,
            Some(rd),
            None,
            shifted(rm, ShiftOp::Ror, Op2Shift::Imm(0)),
            s,
        ),
        _ => return false,
    };

    // S with PC would restore an unmodeled SPSR. In Thumb's high-register
    // ADD/CMP/MOV encoding, having two low operands is unpredictable on ARMv4T.
    if (set_flags && rd == Some(Reg::Pc))
        || matches!(op2, Op2::ShiftReg(ShiftReg { rs: Reg::Pc, .. }))
        || (b.thumb && matches!(b.raw & 0xffc0, 0x4400 | 0x4500 | 0x4600))
    {
        b.unimplemented();
        return true;
    }

    let register_shift = matches!(op2, Op2::ShiftReg(_));
    let left = match rn {
        // Thumb ADR uses a word-aligned pipeline PC; high-register ADD does not.
        Some(Reg::Pc) if b.thumb && matches!((op, op2), (Add, Op2::Imm(_))) => {
            word(b.pc.wrapping_add(4) & !3)
        }
        Some(reg) => read(b, reg, register_shift),
        None => word(0),
    };
    let want_c = set_flags && matches!(op, Logic(_) | Bic | Mov | Mvn);
    let (right, shift_carry) = match op2 {
        Op2::Imm(Op2Imm { imm, rotate_imm }) => (
            word(imm),
            (want_c && rotate_imm != 0).then(|| bit(imm >> 31 != 0)),
        ),
        Op2::ShiftImm(ShiftImm { rm, shift_op, imm }) => {
            let x = b.read(rm);
            b.shift_imm(shift_op, x, imm, want_c)
        }
        Op2::ShiftReg(ShiftReg { rm, shift_op, rs }) => {
            let x = read(b, rm, true);
            let amount = b.read(rs);
            b.shift_reg(shift_op, x, amount, want_c)
        }
    };

    let (result, carry, overflow) = match op {
        Logic(kind) => (b.bin(kind, left, right), shift_carry, None),
        Bic => {
            let mask = b.un(Unary::Not, right);
            (b.bin(Binary::And, left, mask), shift_carry, None)
        }
        Mov => (right, shift_carry, None),
        Mvn => (b.un(Unary::Not, right), shift_carry, None),
        Add | Adc | Sub | Sbc | Rsb | Rsc => arithmetic(b, op, left, right, set_flags),
    };
    if let Some(rd) = rd {
        b.write(rd, result);
    }
    if set_flags {
        b.nz(result);
        if let Some(carry) = carry {
            b.set_flag(C, carry);
        }
        if let Some(overflow) = overflow {
            b.set_flag(V, overflow);
        }
    }
    true
}

fn shifted(rm: Reg, shift_op: ShiftOp, amount: Op2Shift) -> Op2 {
    match amount {
        Op2Shift::Imm(imm) => Op2::ShiftImm(ShiftImm { rm, shift_op, imm }),
        Op2Shift::Reg(rs) => Op2::ShiftReg(ShiftReg { rm, shift_op, rs }),
    }
}

fn read(b: &mut Builder, reg: Reg, register_shift: bool) -> Val {
    if !b.thumb && register_shift && reg == Reg::Pc {
        word(b.pc.wrapping_add(12))
    } else {
        b.read(reg)
    }
}

fn arithmetic(
    b: &mut Builder,
    op: Alu,
    left: Val,
    right: Val,
    set_flags: bool,
) -> (Val, Option<Val>, Option<Val>) {
    use Alu::*;
    let (left, right) = if matches!(op, Rsb | Rsc) {
        (right, left)
    } else {
        (left, right)
    };
    let sub = matches!(op, Sub | Sbc | Rsb | Rsc);
    let with_carry = matches!(op, Adc | Sbc | Rsc);
    let input = if with_carry {
        let carry = b.flag(C);
        if sub { b.un(Unary::Not, carry) } else { carry }
    } else {
        bit(false)
    };
    if set_flags {
        let [result, carry, overflow] = b.flagged(sub, left, right, input);
        // SBB returns borrow; ARM C reports no borrow.
        let carry = if sub { b.un(Unary::Not, carry) } else { carry };
        (result, Some(carry), Some(overflow))
    } else {
        let kind = if sub { Binary::Sub } else { Binary::Add };
        let mut result = b.bin(kind, left, right);
        if with_carry {
            let input = b.emit(Op::ZExt(Width::B32), Width::B32, &[input]);
            result = b.bin(kind, result, input);
        }
        (result, None, None)
    }
}
