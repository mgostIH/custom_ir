use crate::{
    C,
    build::{Builder, Val, word},
};
use ir_core::ast::{Binary, Op, Width};
use unarm::ShiftOp;

impl Builder {
    /// `0` is the encoded immediate, not a register count of zero.
    pub(crate) fn shift_imm(
        &mut self,
        kind: ShiftOp,
        x: Val,
        imm: u32,
        want_c: bool,
    ) -> (Val, Option<Val>) {
        if imm == 0 && kind == ShiftOp::Lsl {
            return (x, None);
        }
        if imm == 0 && kind == ShiftOp::Ror {
            let cin = self.flag(C);
            let shifted = self.bin(Binary::LShr, x, word(1));
            let cin = self.emit(Op::ZExt(Width::B32), Width::B32, &[cin]);
            let top = self.bin(Binary::Shl, cin, word(31));
            let v = self.bin(Binary::Or, top, shifted);
            return (v, want_c.then(|| self.bit(x, 0)));
        }
        let n = if imm == 0 { 32 } else { imm };
        let (op, carry_bit) = match kind {
            ShiftOp::Lsl => (Binary::Shl, 32 - n),
            ShiftOp::Lsr => (Binary::LShr, n - 1),
            ShiftOp::Asr => (Binary::AShr, n - 1),
            ShiftOp::Ror => (Binary::Ror, n - 1),
        };
        let result = self.bin(op, x, word(n));
        (result, want_c.then(|| self.bit(x, carry_bit as u16)))
    }
    pub(crate) fn shift_reg(
        &mut self,
        kind: ShiftOp,
        x: Val,
        amount: Val,
        want_c: bool,
    ) -> (Val, Option<Val>) {
        let n = self.bin(Binary::And, amount, word(255));
        let op = match kind {
            ShiftOp::Lsl => Binary::Shl,
            ShiftOp::Lsr => Binary::LShr,
            ShiftOp::Asr => Binary::AShr,
            ShiftOp::Ror => Binary::Ror,
        };
        let result = self.bin(op, x, n);
        if !want_c {
            return (result, None);
        }
        let shifted = match kind {
            ShiftOp::Ror => self.bit(result, 31),
            ShiftOp::Lsl => {
                let shift = self.bin(Binary::Sub, word(32), n);
                let bit = self.bin(Binary::LShr, x, shift);
                self.bit(bit, 0)
            }
            ShiftOp::Lsr | ShiftOp::Asr => {
                let shift = self.bin(Binary::Sub, n, word(1));
                let bit = self.bin(op, x, shift);
                self.bit(bit, 0)
            }
        };
        let zero = self.bin(Binary::Eq, n, word(0));
        let old = self.flag(C);
        (result, Some(self.select(zero, old, shifted)))
    }
}
