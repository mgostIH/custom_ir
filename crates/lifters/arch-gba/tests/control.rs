mod common;
use arch_common::{Lifter, Window};
use arch_common::registers::gba::*;
use arch_gba::*;
use common::{run, state};
use ir_core::{ast::*, provenance::*};
use ir_eval::Exit;

fn at(context: ContextId, pc: u32) -> Address {
    Address {
        context,
        pc: pc.into(),
    }
}
#[test]
fn interior_facts_distinguish_link_overwrite_from_a_plain_write() -> Result<(), String> {
    use arch_common::InteriorFacts::*;
    let decode = |bytes: &[u8]| Gba.lift(Window { address: at(THUMB, 0x1000), bytes });
    let facts = |word: u16| decode(&word.to_le_bytes()).map(|unit| unit.facts.interior);
    assert_eq!(decode(&[0, 0xf0, 0, 0xf8])?.facts.interior,
        DirectLink { resume: at(THUMB, 0x1004), overwrites_before_read: true });
    assert_eq!(facts(0x469e)?, Ordinary { reads_incoming_link: false, popped: None });
    assert_eq!(facts(0x4770)?, Ordinary { reads_incoming_link: true, popped: None });
    assert_eq!(facts(0xbc02)?, Ordinary { reads_incoming_link: false, popped: Some(RegId(1)) });
    assert_eq!(facts(0x4708)?, RegisterExit { reg: RegId(1) });
    assert_eq!(facts(0xdf01)?, Unsupported);
    assert!(decode(&[1, 0xdf])?.facts.traps.is_empty());
    assert!(Gba.lift(Window { address: at(ARM, 0x1000), bytes: &[0, 0, 0, 0xef] })?.facts.traps.is_empty());
    Ok(())
}

#[test]
fn invalid_windows_do_not_lift() {
    for (ctx, pc, bytes) in [
        (ARM, 0, &[0; 3][..]),
        (THUMB, 0, &[0][..]),
        (ARM, 2, &[0; 4]),
        (THUMB, 1, &[0; 2]),
        (ContextId(99), 0, &[0; 4]),
    ] {
        assert!(
            Gba.lift(Window {
                address: at(ctx, pc),
                bytes
            })
            .is_err()
        );
    }
    assert!(
        Gba.lift(Window {
            address: Address {
                context: ARM,
                pc: 1u64 << 32
            },
            bytes: &[0; 4]
        })
        .is_err()
    );
}
#[test]
fn every_arm_condition_selects_or_suppresses_an_unmapped_store() -> Result<(), String> {
    let mut ram = state();
    for f in 0..16u8 {
        let n = f & 8 != 0;
        let z = f & 4 != 0;
        let c = f & 2 != 0;
        let v = f & 1 != 0;
        for (reg, value) in [(N, n), (Z, z), (C, c), (V, v)] {
            ram.regs
                .insert(reg, Bits::from_u64(Width::B1, value.into()));
        }
        let conditions = [
            z,
            !z,
            c,
            !c,
            n,
            !n,
            v,
            !v,
            c && !z,
            !c || z,
            n == v,
            n != v,
            !z && (n == v),
            z || (n != v),
            true,
        ];
        for (i, taken) in conditions.iter().enumerate() {
            // STR{cond} r0,[r1]. r1=0 is unmapped, so even a speculative store would be detected.
            let code = ((i as u32) << 28 | 0x0581_0000).to_le_bytes();
            let result = run(&code, ARM, 0x1000, &mut ram);
            if *taken {
                assert!(result.is_err(), "pred {i} NZCV={f}");
            } else {
                assert_eq!(result?, Exit::IndirectJump(at(ARM, 0x1004)));
            }
        }
    }
    Ok(())
}
#[test]
fn bx_exchanges_mode_and_aligns_pc() -> Result<(), String> {
    let mut ram = state();
    for (ctx, code) in [
        (ARM, 0xe12f_ff10u32.to_le_bytes().to_vec()),
        (THUMB, 0x4700u16.to_le_bytes().to_vec()),
    ] {
        for (input, dest, mode) in [(0x103, 0x102, THUMB), (0x200, 0x200, ARM)] {
            ram.regs.insert(RegId(0), Bits::from_u64(Width::B32, input));
            assert_eq!(
                run(&code, ctx, 0x4000, &mut ram)?,
                Exit::IndirectJump(at(mode, dest))
            );
            assert_eq!(ram.regs[&RegId(15)].low_u64(), u64::from(dest));
            assert_eq!(ram.regs[&T].low_u64(), u64::from(mode == THUMB));
        }
    }
    Ok(())
}
#[test]
fn branch_link_replays_bundled_or_separate_halves() -> Result<(), String> {
    let pc = 0x0800_0100;
    for (prefix, suffix, delta) in [(0xf000u16, 0xf810u16, 32i32), (0xf7ff, 0xffff, -2)] {
        let bytes = [prefix.to_le_bytes(), suffix.to_le_bytes()].concat();
        let lifted = Gba.lift(Window {
            address: at(THUMB, pc),
            bytes: &bytes,
        })?;
        assert_eq!(lifted.len, 4);
        let call = lifted.exits.direct_call().ok_or("missing fused Thumb BL")?;
        assert_eq!(call.block, BlockId(0));
        assert_eq!(call.target, at(THUMB, (pc + 4).wrapping_add_signed(delta)));
        assert_eq!(call.resume, at(THUMB, pc + 4));
        let bundle = &lifted.provenance[&Site::Term(BlockId(0))];
        assert_eq!(bundle.len(), 2);
        for (i, src) in bundle.iter().enumerate() {
            assert_eq!(src.address, at(THUMB, pc + 2 * i as u32));
            assert_eq!(&*src.bytes, &bytes[2 * i..2 * i + 2]);
        }
        let mut fused = state();
        let mut split = state();
        let result = run(&bytes, THUMB, pc, &mut fused)?;
        assert_eq!(
            run(&bytes[..2], THUMB, pc, &mut split)?,
            Exit::IndirectJump(at(THUMB, pc + 2))
        );
        assert_eq!(result, run(&bytes[2..], THUMB, pc + 2, &mut split)?);
        assert_eq!(
            result,
            Exit::IndirectJump(at(THUMB, (pc + 4).wrapping_add_signed(delta)))
        );
        assert_eq!(fused.regs, split.regs);
        assert_eq!(fused.regs[&RegId(14)].low_u64(), u64::from(pc + 5));
    }
    let mut ram = state();
    let bl = 0xebff_fffeu32.to_le_bytes();
    assert_eq!(
        run(&bl, ARM, pc, &mut ram)?,
        Exit::IndirectJump(at(ARM, pc))
    );
    assert_eq!(ram.regs[&RegId(14)].low_u64(), u64::from(pc + 4));
    let lifted = Gba.lift(Window {
        address: at(ARM, pc),
        bytes: &bl,
    })?;
    let call = lifted.exits.direct_call().ok_or("missing ARM BL")?;
    assert_eq!(call.block, BlockId(0));
    assert_eq!(call.target, at(ARM, pc));
    assert_eq!(call.resume, at(ARM, pc + 4));
    for src in lifted.provenance.values() {
        assert_eq!(src.len(), 1);
        assert_eq!(src[0].address, at(ARM, pc));
        assert_eq!(&*src[0].bytes, &bl);
    }
    Ok(())
}

#[test]
fn conditional_arm_bl_leaves_lr_untouched_when_skipped() -> Result<(), String> {
    let pc = 0x0800_0100;
    let bytes = 0x0b00_0002u32.to_le_bytes(); // bleq pc + 16
    let saved_lr = 0x1234;
    for z in [false, true] {
        let mut ram = state();
        ram.regs.insert(Z, Bits::from_u64(Width::B1, z.into()));
        ram.regs.insert(LR, Bits::from_u64(Width::B32, saved_lr));
        let (target, link) = if z {
            (pc + 16, u64::from(pc + 4))
        } else {
            (pc + 4, saved_lr)
        };
        assert_eq!(
            run(&bytes, ARM, pc, &mut ram)?,
            Exit::IndirectJump(at(ARM, target))
        );
        assert_eq!(ram.regs[&LR].low_u64(), link);
    }
    Ok(())
}

#[test]
fn privileged_and_coprocessor_traps_are_predicated() -> Result<(), String> {
    for code in [
        0xe10f_0000u32,
        0xe129_f000,
        0xee10_0f10,
        0xee00_0f10,
    ] {
        let mut ram = state();
        assert_eq!(
            run(&code.to_le_bytes(), ARM, 0x4000, &mut ram)?,
            Exit::Trap(TrapReason::Unimplemented)
        );
        let eq = code & 0x0fff_ffff;
        assert_eq!(
            run(&eq.to_le_bytes(), ARM, 0x4000, &mut ram)?,
            Exit::IndirectJump(at(ARM, 0x4004))
        );
    }
    let mut ram = state();
    assert_eq!(
        run(&0xde00u16.to_le_bytes(), THUMB, 0x4000, &mut ram)?,
        Exit::Trap(TrapReason::Unimplemented)
    );
    Ok(())
}

#[test]
fn swi_lifts_as_arch_barrier_and_respects_arm_predicates() -> Result<(), String> {
    use ir_eval::{Event, Executable, MachineEnv};
    struct Record {
        ram: ir_eval::memory::Ram,
        barriers: Vec<BarrierReason>,
    }
    impl MachineEnv for Record {
        fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
            if let Event::Barrier(reason) = e {
                self.barriers.push(reason);
                Ok(None)
            } else {
                self.ram.event(e)
            }
        }
    }
    let exec = |code: &[u8], ctx: ContextId, z: bool| -> Result<(Exit, Vec<BarrierReason>), String> {
        let mut rec = Record { ram: state(), barriers: Vec::new() };
        rec.ram.regs.insert(RegId(15), Bits::from_u64(Width::B32, 0x4000));
        rec.ram.regs.insert(T, Bits::from_u64(Width::B1, u64::from(ctx == THUMB)));
        rec.ram.regs.insert(Z, Bits::from_u64(Width::B1, u64::from(z)));
        let lifted = Gba.lift(Window { address: at(ctx, 0x4000), bytes: code })?;
        let exit = Executable::new(&lifted.function)?.start(&[])?.run(&mut rec, 64)?;
        Ok((exit, rec.barriers))
    };
    // Thumb `svc #0x42`
    assert_eq!(
        exec(&0xdf42u16.to_le_bytes(), THUMB, false)?,
        (Exit::IndirectJump(at(THUMB, 0x4002)), vec![BarrierReason::Arch(0x42)])
    );
    // ARM `svc #0x0b0000` (BIOS CpuSet encoding)
    assert_eq!(
        exec(&0xef0b_0000u32.to_le_bytes(), ARM, false)?,
        (Exit::IndirectJump(at(ARM, 0x4004)), vec![BarrierReason::Arch(0x0b_0000)])
    );
    // Conditional ARM `svceq #0x42`: suppressed when Z=0, fired when Z=1
    assert_eq!(
        exec(&0x0f00_0042u32.to_le_bytes(), ARM, false)?,
        (Exit::IndirectJump(at(ARM, 0x4004)), vec![])
    );
    assert_eq!(
        exec(&0x0f00_0042u32.to_le_bytes(), ARM, true)?,
        (Exit::IndirectJump(at(ARM, 0x4004)), vec![BarrierReason::Arch(0x42)])
    );
    Ok(())
}
