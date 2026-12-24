//! Near stack transfers in flat long mode (no CET shadow stack or segment changes).
use crate::build::{Builder, Val, lit};
use crate::{AF, CF, DF, OF, PF, RSP, SF, SS, ZF};
use iced_x86::{Code, Instruction, OpKind, Register};
use ir_core::ast::*;

fn stack_access(b: &mut Builder, addr: Val, width: Width) -> Access {
    b.check_access(addr, width, SS);
    Access {
        width,
        endian: Endian::Little,
        align: 1,
    }
}

fn push(b: &mut Builder, value: Val, call_target: Option<Val>) {
    let sp = b.read(RSP, Width::B64);
    let next = b.bin(
        Binary::Sub,
        sp,
        lit(Width::B64, u64::from(value.width().bits() / 8)),
    );
    let access = stack_access(b, next, value.width());
    if let Some(target) = call_target {
        // Check the stack slot before the control-transfer target, but commit
        // neither the return address nor RSP on a canonical-address fault.
        b.jump(target);
    }
    b.write_mem(next, access, value);
    b.write(RSP, next);
}

fn pop(b: &mut Builder, width: Width, discard: u16) -> (Val, Val) {
    let sp = b.read(RSP, Width::B64);
    pop_at(b, sp, width, discard)
}

fn pop_at(b: &mut Builder, sp: Val, width: Width, discard: u16) -> (Val, Val) {
    let access = stack_access(b, sp, width);
    let value = b.emit(Op::ReadMem(access), width, &[sp]);
    let amount = u64::from(width.bits() / 8) + u64::from(discard);
    (value, b.bin(Binary::Add, sp, lit(Width::B64, amount)))
}

pub(crate) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    let code = i.code();
    if matches!(
        code,
        Code::Push_r16
            | Code::Push_rm16
            | Code::Pushw_imm8
            | Code::Push_imm16
            | Code::Push_r64
            | Code::Push_rm64
            | Code::Pushq_imm8
            | Code::Pushq_imm32
    ) {
        let w = if i.stack_pointer_increment() == -8 {
            Width::B64
        } else {
            Width::B16
        };
        // PUSH RSP and PUSH [RSP+disp] both use the original SP.
        let value = b.operand(i, 0, w)?;
        push(b, value, None);
    } else if matches!(
        code,
        Code::Pop_r16 | Code::Pop_rm16 | Code::Pop_r64 | Code::Pop_rm64
    ) {
        let w = if i.stack_pointer_increment() == 8 {
            Width::B64
        } else {
            Width::B16
        };
        let (value, next) = pop(b, w, 0);
        if i.op0_kind() == OpKind::Memory {
            let (addr, access) = b.memory_with_rsp(i, w, Some(next))?;
            b.write_mem(addr, access, value);
            b.write(RSP, next);
        } else {
            // POP RSP replaces (does not add to) the old SP. POP SP replaces
            // only the low 16 bits of the incremented SP.
            if i.op0_register() != Register::RSP {
                b.write(RSP, next);
            }
            b.store(i, 0, value)?;
        }
    } else if code == Code::Pushfq {
        // User-mode Linux RFLAGS: bit 1 (reserved) = 1, bit 9 (IF) = 1,
        // plus the seven modeled status/direction flags.
        let mut rflags = lit(Width::B64, 0x0202);
        for (flag, bit) in [
            (CF, 0u64),
            (PF, 2),
            (AF, 4),
            (ZF, 6),
            (SF, 7),
            (DF, 10),
            (OF, 11),
        ] {
            let v = b.read(flag, Width::B1);
            let shifted = b.emit(Op::Select, Width::B64, &[v, lit(Width::B64, 1u64 << bit), lit(Width::B64, 0)]);
            rflags = b.bin(Binary::Or, rflags, shifted);
        }
        push(b, rflags, None);
    } else if code == Code::Popfq {
        let (rflags, next) = pop(b, Width::B64, 0);
        // Refuse unmodeled user-writable RFLAGS bits (TF=8, NT=14, AC=18, ID=21) before
        // committing RSP or status flags so we never silently drop a CPL3 flag write.
        let unmodeled = b.bin(Binary::And, rflags, lit(Width::B64, 0x0024_4100));
        let ok = b.bin(Binary::Eq, unmodeled, lit(Width::B64, 0));
        b.require(ok, TrapReason::Unimplemented);
        // Commit RSP and user-modifiable status/direction flags (ignoring privileged/reserved bits).
        b.write(RSP, next);
        for (flag, bit) in [
            (CF, 0u16),
            (PF, 2),
            (AF, 4),
            (ZF, 6),
            (SF, 7),
            (DF, 10),
            (OF, 11),
        ] {
            let v = b.extract(rflags, bit, Width::B1);
            b.write(flag, v);
        }
    } else if code == Code::Leaveq {
        let frame = b.gpr(Register::RBP)?;
        let (value, next) = pop_at(b, frame, Width::B64, 0);
        b.write(RSP, next);
        b.write(RegId(Register::RBP.number() as u16), value);
    } else if matches!(code, Code::Call_rel32_64 | Code::Call_rm64) {
        let target = if i.code() == Code::Call_rel32_64 {
            lit(Width::B64, i.near_branch_target())
        } else {
            b.operand(i, 0, Width::B64)?
        };
        push(b, lit(Width::B64, i.next_ip()), Some(target));
    } else if matches!(code, Code::Retnq | Code::Retnq_imm16) {
        let discard = if i.code() == Code::Retnq_imm16 {
            i.immediate16()
        } else {
            0
        };
        let (target, next) = pop(b, Width::B64, discard);
        b.jump(target);
        b.write(RSP, next);
    } else {
        return Ok(false);
    }
    Ok(true)
}
