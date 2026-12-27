//! Machine-return anchors. Use the actual lossless lifters and interpreter, not
//! return classification, an inlined body or a receipt. No guest files needed.
use arch_common::registers::gba::{ARM, LR, THUMB};
use arch_common::registers::mips::{MIPS, MIPS_FR1};
use arch_common::registers::x86::{LONG, RSP};
use arch_common::{Lifter, Window};
use arch_gba::Gba;
use arch_mips::Vr4300;
use arch_x86::X86;
use ir_core::{
    ast::{Bits, ContextId, RegId, TrapReason, Width},
    provenance::Address,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};

fn at(context: ContextId, pc: u64) -> Address {
    Address { context, pc }
}

fn word(value: u64) -> Bits {
    Bits::from_u64(Width::B64, value)
}

// A notification precedes the architectural trap exit. Let the interpreter
// reach the exit rather than mistaking a host's rejection for a guest trap.
struct Cpu(Ram);

impl MachineEnv for Cpu {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        if matches!(event, Event::Trap(_)) {
            Ok(None)
        } else {
            self.0.event(event)
        }
    }
}

impl Cpu {
    fn execute(
        &mut self,
        isa: &impl Lifter,
        address: Address,
        bytes: &[u8],
    ) -> Result<Exit, String> {
        let lifted = isa.lift(Window { address, bytes })?;
        Executable::new(&lifted.function)?
            .start(&[])?
            .run(self, 128)
    }
}

#[test]
fn x86_ret_requires_the_entry_token_and_exact_eight_byte_pop() -> Result<(), String> {
    let target = at(LONG, 0x401020);
    let resume = at(LONG, 0x401005);
    let mut cpu = Cpu(Ram {
        base: 0x1ff8,
        bytes: vec![0; 8],
        regs: [(RSP, word(0x2000))].into(),
    });
    let call = cpu.execute(&X86, at(LONG, 0x401000), &[0xe8, 0x1b, 0, 0, 0])?;
    assert_eq!(call, Exit::IndirectJump(target));
    let sp = cpu.0.regs[&RSP].low_u64();
    assert_eq!(sp, 0x1ff8);
    assert_eq!(cpu.0.bytes, resume.pc.to_le_bytes());

    let ret = |mut copy: Cpu, bytes: &[u8]| -> Result<_, String> {
        Ok((
            copy.execute(&X86, target, bytes)?,
            copy.0.regs[&RSP].low_u64(),
        ))
    };
    let ordinary = (Exit::IndirectJump(resume), sp + 8);
    assert_eq!(ret(Cpu(cpu.0.clone()), &[0xc3])?, ordinary);
    // RET imm16 reaches the same PC but is not the ordinary ABI return.
    assert_eq!(
        ret(Cpu(cpu.0.clone()), &[0xc2, 8, 0])?,
        (ordinary.0, sp + 16)
    );
    cpu.0.bytes[0] ^= 1;
    assert_eq!(
        ret(cpu, &[0xc3])?,
        (Exit::IndirectJump(at(LONG, resume.pc ^ 1)), sp + 8)
    );
    Ok(())
}

#[test]
fn gba_bx_lr_selects_both_return_mode_and_pc() -> Result<(), String> {
    for (mode, bx_lr) in [(ARM, &[0x1e, 0xff, 0x2f, 0xe1][..]), (THUMB, &[0x70, 0x47])] {
        // ARM clears both low bits; Thumb retains bit 1. Bit 0 can change
        // the context without changing the execution PC.
        for (lr, expected) in [
            (0x0800_0100, at(ARM, 0x0800_0100)),
            (0x0800_0101, at(THUMB, 0x0800_0100)),
            (0x0800_0102, at(ARM, 0x0800_0100)),
            (0x0800_0103, at(THUMB, 0x0800_0102)),
        ] {
            let mut cpu = Cpu(Ram::default());
            cpu.0.regs.insert(LR, Bits::from_u64(Width::B32, lr));
            assert_eq!(
                cpu.execute(&Gba, at(mode, 0x0800_0200), bx_lr)?,
                Exit::IndirectJump(expected)
            );
            assert_eq!(
                cpu.0.regs[&arch_common::registers::gba::T].low_u64(),
                lr & 1
            );
        }
    }
    Ok(())
}

#[test]
fn o32_target_precedes_the_slot_but_entry_and_return_include_its_effects() -> Result<(), String> {
    const RA: RegId = RegId(31);
    const A0: RegId = RegId(4);
    const T9: RegId = RegId(25);
    for context in [MIPS, MIPS_FR1] {
        let caller = at(context, 0xffff_ffff_8000_1000);
        let callee = at(context, caller.pc + 0x100);
        let resume = at(context, caller.pc + 8);
        let mut cpu = Cpu(Ram {
            base: 0x2000,
            bytes: vec![0; 4],
            regs: [(T9, word(callee.pc)), (RegId(29), word(0x2000))].into(),
        });
        // jalr $t9; addiu $t9,$zero,7
        let call = [0x03, 0x20, 0xf8, 0x09, 0x24, 0x19, 0, 7];
        assert_eq!(
            cpu.execute(&Vr4300, caller, &call)?,
            Exit::IndirectJump(callee)
        );
        assert_eq!(cpu.0.regs[&T9], word(7));
        assert_eq!(cpu.0.regs[&RA], word(resume.pc));
        // sw $ra,0($sp); lw $ra,0($sp) recovers the sign-extended link.
        let reload = at(context, callee.pc + 4);
        let ret = at(context, callee.pc + 8);
        assert_eq!(
            cpu.execute(&Vr4300, callee, &[0xaf, 0xbf, 0, 0])?,
            Exit::IndirectJump(reload)
        );
        assert_eq!(cpu.0.bytes, [0x80, 0, 0x10, 8]);
        cpu.0.regs.insert(RA, word(0));
        assert_eq!(
            cpu.execute(&Vr4300, reload, &[0x8f, 0xbf, 0, 0])?,
            Exit::IndirectJump(ret)
        );
        assert_eq!(cpu.0.regs[&RA], word(resume.pc));
        // jr $ra; addiu $a0,$t9,1 versus jr $ra; lw $a0,1($sp).
        let jr = [0x03, 0xe0, 0, 8, 0x27, 0x24, 0, 1];
        assert_eq!(cpu.execute(&Vr4300, ret, &jr)?, Exit::IndirectJump(resume));
        assert_eq!(cpu.0.regs[&A0], word(8));
        let fault = [0x03, 0xe0, 0, 8, 0x8f, 0xa4, 0, 1];
        assert_eq!(
            cpu.execute(&Vr4300, ret, &fault)?,
            Exit::Trap(TrapReason::Arch(4))
        );
        assert_eq!(cpu.0.regs[&A0], word(8));
    }
    Ok(())
}
