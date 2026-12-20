mod common;
use arch_common::{Lifted, Lifter, Window};
use arch_common::registers::mips::{FCSR, FPR0, MIPS, MIPS_FR1, PC};
use arch_mips::Vr4300;
use common::{run, run_observed_in_context};
use ir_core::{
    MemoryContract,
    ast::*,
    provenance::{Address, Site},
};
use ir_eval::{Event, Exit};

#[test]
fn slot_syscall_is_attributed_to_the_slot() -> Result<(), String> {
    use arch_common::{InstructionPhases, TrapClass};
    let unit = lift(0x1000, &[0x03e0_0008, 0x0000_004c])?;
    assert_eq!(unit.facts.instruction_phases, InstructionPhases::Delayed);
    let mut traps = unit.facts.traps.iter().filter(|(_, class)| **class == TrapClass::Syscall);
    let (&site, _) = traps.next().expect("slot syscall");
    assert_eq!(unit.provenance[&site][0].address, at(0x1004));
    let breakpoint = lift(0x1000, &[0x0000_000d])?;
    assert!(breakpoint.facts.traps.values().any(|&class| class == TrapClass::Architectural));
    Ok(())
}

fn i(op: u32, rs: u32, rt: u32, k: i16) -> u32 {
    op << 26 | rs << 21 | rt << 16 | u32::from(k as u16)
}
fn at(pc: u64) -> Address {
    Address { pc, context: MIPS }
}
fn lift(pc: u64, words: &[u32]) -> Result<Lifted, String> {
    Vr4300.lift(Window {
        address: at(pc),
        bytes: &words
            .iter()
            .flat_map(|x| x.to_be_bytes())
            .collect::<Vec<_>>(),
    })
}

#[test]
fn predicates_snapshot_before_normal_or_annulled_slot() -> Result<(), String> {
    let delay = i(9, 0, 4, 0);
    for (op, a, b, taken, likely) in [
        (4, 9, 9, true, false),
        (4, 9, 8, false, false),
        (5, 9, 8, true, false),
        (20, 9, 9, true, true),
        (20, 9, 8, false, true),
        (21, 9, 8, true, true),
        (21, 9, 9, false, true),
        (6, u64::MAX, 0, true, false),
        (7, 1, 0, true, false),
        (22, 1, 0, false, true),
        (23, 1, 0, true, true),
    ] {
        let rt = if matches!(op, 6 | 7 | 22 | 23) { 0 } else { 5 };
        let (exit, ram) = run(&[i(op, 4, rt, 7), delay], &[(4, a), (5, b)], &[])?;
        let pc = if taken { 0x1020 } else { 0x1008 };
        assert_eq!(exit, Exit::IndirectJump(at(pc)));
        assert_eq!(ram.regs[&PC].low_u64(), pc);
        assert_eq!(
            ram.regs[&RegId(4)].low_u64(),
            if likely && !taken { a } else { 0 }
        );
    }
    Ok(())
}

#[test]
fn cop1_branch_snapshots_condition_before_the_delay_slot() -> Result<(), String> {
    const CONDITION: u64 = 1 << 23;
    let ctc1 = (0x11 << 26) | (6 << 21) | (2 << 16) | (31 << 11);
    for context in [MIPS, MIPS_FR1] {
        for variant in 0..4 {
            for condition in [false, true] {
                let old = if condition { CONDITION } else { 0 };
                let new = (old ^ CONDITION) | 4;
                let branch = i(0x11, 8, variant, 7);
                let taken = condition == (variant & 1 != 0);
                let executes = taken || variant & 2 == 0;
                let mut slot_read = false;
                let (exit, ram) = run_observed_in_context(
                    context,
                    &[branch, ctc1],
                    &[(FCSR.0, old), (2, new)],
                    &[],
                    |event| slot_read |= matches!(event, Event::ReadReg(RegId(2), _)),
                )?;
                let pc = if taken { 0x1020 } else { 0x1008 };
                assert_eq!(exit, Exit::IndirectJump(Address { context, pc }));
                assert_eq!(ram.regs[&PC].low_u64(), pc);
                assert_eq!(ram.regs[&FCSR].low_u64(), if executes { new } else { old });
                assert_eq!(slot_read, executes);
            }
        }
    }
    Ok(())
}

#[test]
fn cop1_exception_in_delay_slot_preempts_transfer_unless_annulled() -> Result<(), String> {
    const CONDITION: u64 = 1 << 23;
    const ENABLE_INVALID: u64 = 1 << 11;
    const CAUSE_INVALID: u64 = 1 << 16;
    let src = FPR0.0 + 4;
    let dst = FPR0.0 + 6;
    let sqrt_s = (0x11 << 26) | (16 << 21) | (4 << 11) | (6 << 6) | 4;
    for (variant, condition, executes) in [
        (1, 0, true),         // Not taken, ordinary BC1T.
        (3, CONDITION, true), // Taken BC1TL.
        (3, 0, false),        // Not taken BC1TL: no floating-point work.
    ] {
        let status = condition | ENABLE_INVALID | 4;
        let (exit, ram) = run(
            &[i(0x11, 8, variant, 7), sqrt_s],
            &[(FCSR.0, status), (src, 0xbf80_0000), (dst, 0xdead_beef)],
            &[],
        )?;
        assert_eq!(ram.regs[&RegId(dst)].low_u64(), 0xdead_beef);
        if executes {
            assert_eq!(exit, Exit::Trap(TrapReason::Arch(15)));
            assert_eq!(ram.regs[&PC].low_u64(), 0x1004);
            assert_eq!(ram.regs[&FCSR].low_u64(), status | CAUSE_INVALID);
        } else {
            assert_eq!(exit, Exit::IndirectJump(at(0x1008)));
            assert_eq!(ram.regs[&PC].low_u64(), 0x1008);
            assert_eq!(ram.regs[&FCSR].low_u64(), status);
        }
    }
    Ok(())
}
#[test]
fn link_is_visible_in_slot_even_when_target_register_is_overwritten() -> Result<(), String> {
    let (exit, r) = run(
        &[(5 << 21) | (5 << 11) | 9, i(9, 5, 6, 1)],
        &[(5, 0x7654)],
        &[],
    )?;
    assert_eq!(exit, Exit::IndirectJump(at(0x7654)));
    assert_eq!(r.regs[&RegId(5)].low_u64(), 0x1008);
    assert_eq!(r.regs[&RegId(6)].low_u64(), 0x1009);
    for rt in [0, 1, 2, 3, 16, 17, 18, 19] {
        for rs in [9, u64::MAX] {
            let take = (rs == u64::MAX) == (rt & 1 == 0);
            let link = rt & 16 != 0;
            let (exit, r) = run(&[i(1, 4, rt, -2), i(9, 31, 2, 3)], &[(4, rs), (31, 9)], &[])?;
            assert_eq!(
                exit,
                Exit::IndirectJump(at(if take { 0xffc } else { 0x1008 }))
            );
            let ra = if link { 0x1008 } else { 9 };
            assert_eq!(r.regs[&RegId(31)].low_u64(), ra);
            assert_eq!(
                r.regs[&RegId(2)].low_u64(),
                if rt & 2 != 0 && !take { 0 } else { ra + 3 }
            );
        }
    }
    Ok(())
}
#[test]
fn jump_in_slot_traps_only_on_executing_paths() -> Result<(), String> {
    let nested = 2 << 26;
    for (op, a, exit) in [
        (20, 1, Exit::IndirectJump(at(0x1008))),
        (20, 0, Exit::Trap(TrapReason::Unimplemented)),
        (4, 1, Exit::Trap(TrapReason::Unimplemented)),
    ] {
        assert_eq!(run(&[i(op, 4, 0, 4), nested], &[(4, a)], &[])?.0, exit);
    }
    assert!(lift(0x1000, &[nested]).is_err());
    Ok(())
}
#[test]
fn real_pc_bytes_and_typed_call_metadata_survive_a_bundle() -> Result<(), String> {
    let base = 0xffff_ffff_8fff_fffcu64;
    let words = [3 << 26 | 0x80, i(9, 31, 2, 7)];
    let u = lift(base, &words)?;
    assert_eq!(u.len, 8);
    let call = u.exits.direct_call().expect("direct jal");
    assert_eq!(call.target, at(0xffff_ffff_9000_0200));
    assert_eq!(call.resume, at(base + 8));
    let f = &u.function;
    for (n, block) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        for (j, inst) in block.insts.iter().enumerate() {
            let source = &u.provenance[&Site::Inst(id, j)][0];
            let delay = source.address == at(base + 4);
            assert_eq!(
                source.bytes.as_ref(),
                words[usize::from(delay)].to_be_bytes()
            );
            if matches!(inst.op, Op::WriteReg(RegId(31), _)) {
                assert!(!delay);
            }
            if matches!(
                inst.op,
                Op::WriteReg(RegId(2), _) | Op::ReadReg(RegId(31), _)
            ) {
                assert!(delay);
            }
        }
        assert_eq!(u.provenance[&Site::Term(id)][0].address, at(base));
    }
    Ok(())
}
/// `jalr ra, rs` is a computed call resuming after its delay slot; a link to another
/// register or none (`jr`) is not an ABI call; the L0 exit stays the register jump.
#[test]
fn jalr_linking_ra_carries_computed_call_metadata() -> Result<(), String> {
    let base = 0xffff_ffff_8000_0400u64;
    let jalr = |rd: u32| 25 << 21 | rd << 11 | 9; // jalr rd, t9
    let slot = i(9, 25, 0, 0); // addiu t9, zero, 0
    let u = lift(base, &[jalr(31), slot])?;
    let arch_common::Transfer::ComputedCall(call) = u.exits.transfer else {
        return Err("jalr ra is a computed call".into());
    };
    assert_eq!(call.resume, at(base + 8));
    assert!(matches!(u.function.blocks[call.block.0 as usize].term, Term::IndirectJump { .. }));
    for other in [jalr(2), 25 << 21 | 8] {
        let u = lift(base, &[other, slot])?;
        assert!(u.exits.call_site().is_none(), "{other:#x}");
    }
    // Review regression: a delay slot that rewrites `$ra` (`addiu ra, ra, 4`) passes
    // another return address, so neither `jalr` nor `jal` is modeled as a call.
    let bump = i(9, 31, 31, 4);
    for call in [jalr(31), 3 << 26 | 0x80] {
        let u = lift(base, &[call, bump])?;
        assert!(u.exits.call_site().is_none(), "{call:#x}");
    }
    Ok(())
}

fn miter() -> Result<(Function, Function, Function), String> {
    let f = lift(0x1000, &[i(20, 4, 0, 7), i(9, 31, 2, 3)])?.function;
    let l1 = ir_passes::optimize_with_contract(&f, MemoryContract::PreciseFaults)?;
    let wrong = lift(0x1000, &[i(4, 4, 0, 7), i(9, 31, 2, 3)])?.function;
    Ok((f, l1, wrong))
}
#[test]
fn delay_slot_miter_accepts_optimization_and_rejects_lost_annulment() -> Result<(), String> {
    let (f, l1, wrong) = miter()?;
    for (other, same) in [(&l1, true), (&wrong, false)] {
        assert_eq!(
            ir_sat::equiv::equivalence_with_contract(&f, other, MemoryContract::PreciseFaults)?
                .is_none(),
            same
        );
    }
    Ok(())
}
#[test]
fn native_smt_delay_slot_controls() -> Result<(), String> {
    // The exported SMT-LIB2 miter, solved offline by `sat-smt`.
    let (f, l1, wrong) = miter()?;
    for (other, want) in [(&l1, "unsat"), (&wrong, "sat")] {
        let query =
            ir_core::smt::equivalence_with_contract(&f, other, MemoryContract::PreciseFaults)?;
        let answers = ir_sat::smtlib::solve(&query)?;
        assert_eq!(answers.iter().map(|a| a.word()).collect::<Vec<_>>(), [want]);
    }
    Ok(())
}
#[test]
#[ignore = "optional external Z3 executable"]
fn z3_delay_slot_controls() -> Result<(), String> {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let (f, l1, wrong) = miter()?;
    for (other, want) in [(&l1, "unsat"), (&wrong, "sat")] {
        let query =
            ir_core::smt::equivalence_with_contract(&f, other, MemoryContract::PreciseFaults)?;
        let mut child = Command::new("z3")
            .args(["-in", "-smt2"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| e.to_string())?;
        child
            .stdin
            .take()
            .expect("piped stdin")
            .write_all(query.as_bytes())
            .map_err(|e| e.to_string())?;
        let out = child.wait_with_output().map_err(|e| e.to_string())?;
        assert!(out.status.success());
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), want);
    }
    Ok(())
}
