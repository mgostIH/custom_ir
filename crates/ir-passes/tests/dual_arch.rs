use std::collections::BTreeMap;

use arch_common::{Lifter, Window};
use arch_common::registers::gba::{ARM, PC, T};
use arch_gba::Gba;
use arch_common::registers::x86::{LONG, RIP};
use arch_x86::X86;
use ir_core::{
    ast::{Binary, Bits, Function, Op, RegId, Width},
    provenance::Address,
};
use ir_eval::{Executable, Exit, memory::Ram};
use ir_passes::{canonical_body, cfg::link, optimize};

fn pipeline(
    lifter: &impl Lifter,
    entry: Address,
    instructions: &[u8],
    eliminated: impl Fn(&Op) -> bool,
) -> Result<[Function; 3], String> {
    let mut units = BTreeMap::new();
    let mut offset = 0;
    while offset < instructions.len() {
        let address = Address {
            pc: entry.pc + offset as u64,
            ..entry
        };
        let unit = lifter.lift(Window {
            address,
            bytes: &instructions[offset..],
        })?;
        assert!((1..=instructions.len() - offset).contains(&unit.len));
        offset += unit.len;
        units.insert(address, unit);
    }
    let l0 = link(entry, &units)?;
    let l1 = canonical_body(&l0, &ir_passes::CANONICAL)?;
    let saturated = optimize(&l0)?;
    let count = |function: &Function| {
        function
            .blocks
            .iter()
            .flat_map(|block| &block.insts)
            .filter(|inst| eliminated(&inst.op))
            .count()
    };
    assert!(
        count(&l0) > 0,
        "missing rewrite witness in the lifted function"
    );
    assert_eq!(count(&saturated), 0, "optimized IR retained the witness");
    Ok([l0, l1, saturated])
}

fn replay(stages: &[Function; 3], initial: Ram, expected_exit: Address) -> Result<Ram, String> {
    let mut baseline: Option<Ram> = None;
    for (stage, function) in ["L0", "canonical L1", "saturated L1"]
        .into_iter()
        .zip(stages)
    {
        let mut ram = initial.clone();
        let exit = Executable::new(function)?.start(&[])?.run(&mut ram, 256)?;
        assert_eq!(exit, Exit::IndirectJump(expected_exit), "{stage}");
        if let Some(l0) = &baseline {
            assert_eq!(ram.regs, l0.regs, "{stage}: register state");
            assert_eq!(ram.bytes, l0.bytes, "{stage}: memory state");
        } else {
            baseline = Some(ram);
        }
    }
    baseline.ok_or_else(|| "missing L0 replay".into())
}

#[test]
fn arm_wrapping_affine_cancellation() -> Result<(), String> {
    let entry = Address {
        context: ARM,
        pc: 0x0800_0000,
    };
    // add r0, r0, #7; sub r0, r0, #7 (both leave NZCV unchanged).
    let instructions = [0x07, 0x00, 0x80, 0xe2, 0x07, 0x00, 0x40, 0xe2];
    let stages = pipeline(&Gba, entry, &instructions, |op| {
        matches!(op, Op::Binary(Binary::Add | Binary::Sub))
    })?;
    let next = Address {
        pc: entry.pc + instructions.len() as u64,
        ..entry
    };
    let r0 = RegId(0);
    for input in [0, 0x8123_4567, u64::from(u32::MAX)] {
        let mut ram = Ram::default();
        ram.regs.insert(r0, Bits::from_u64(Width::B32, input));
        ram.regs.insert(PC, Bits::from_u64(Width::B32, entry.pc));
        ram.regs.insert(T, Bits::from_u64(Width::B1, 0));
        let result = replay(&stages, ram, next)?;
        assert_eq!(result.regs[&r0], Bits::from_u64(Width::B32, input));
        assert_eq!(result.regs[&PC], Bits::from_u64(Width::B32, next.pc));
    }
    Ok(())
}

#[test]
fn x86_subregister_extension_cancellation() -> Result<(), String> {
    let entry = Address {
        context: LONG,
        pc: 0x0040_0000,
    };
    // movsx rax, bl; movzx eax, al (writing EAX also clears the upper half of RAX).
    let instructions = [0x48, 0x0f, 0xbe, 0xc3, 0x0f, 0xb6, 0xc0];
    let stages = pipeline(&X86, entry, &instructions, |op| matches!(op, Op::SExt(_)))?;
    let next = Address {
        pc: entry.pc + instructions.len() as u64,
        ..entry
    };
    let (rax, rbx) = (RegId(0), RegId(3));
    for input in [0, 0x8123_4567_aaaa_bb80, u64::MAX] {
        let mut ram = Ram::default();
        ram.regs.insert(rax, Bits::from_u64(Width::B64, u64::MAX));
        ram.regs.insert(rbx, Bits::from_u64(Width::B64, input));
        ram.regs.insert(RIP, Bits::from_u64(Width::B64, entry.pc));
        let result = replay(&stages, ram, next)?;
        assert_eq!(result.regs[&rax], Bits::from_u64(Width::B64, input & 0xff));
        assert_eq!(result.regs[&rbx], Bits::from_u64(Width::B64, input));
        assert_eq!(result.regs[&RIP], Bits::from_u64(Width::B64, next.pc));
    }
    Ok(())
}
