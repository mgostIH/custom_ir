//! Prologue spill isolation under `FrameContract::AbiPrivateLocals`: passing a
//! lower local's address to a callee (`CalculateMonStats` → `SetMonData(&local)`)
//! must not taint the entry return-address and callee-saved spills.
use std::collections::BTreeMap;

use arch_common::abi::AAPCS;
use arch_common::registers::gba::THUMB;
use ir_analysis::{
    analyze,
    effects::summarize,
    frame::{FrameContract, SlotLifetime, recover_with_contract},
    mem2reg,
};
use ir_core::{
    ast::{BlockId, Function, Op, RegId, Width},
    provenance::{Address, Provenance},
    text::parse,
};

/// Thumb-shaped `push {r4, lr}; sub sp, #8; ...; bl callee; ...; pop {r4}; pop {r0}; bx r0`.
/// `prologue` runs after the spills; `argument` is the r0 passed to the call.
fn caller(prologue: &str, argument: &str) -> Result<Function, String> {
    parse(&format!(
        "fn @calc(%mon: bv32) -> () {{
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %lr: bv32 = read_reg[14, bv32]
            %r4: bv32 = read_reg[4, bv32]
            %lr_slot: bv32 = sub %sp, 4:bv32
            write_mem[bv32, le, align=4] %lr_slot, %lr
            %r4_slot: bv32 = sub %sp, 8:bv32
            write_mem[bv32, le, align=4] %r4_slot, %r4
            %frame: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %frame
            %local: bv32 = add %frame, 4:bv32
            write_mem[bv32, le, align=4] %local, 7:bv32
            {prologue}
            write_reg[0, bv32] {argument}
            write_reg[4, bv32] %mon
            call 1:bv32, 0x2000:bv32, resume
        resume:
            %value: bv32 = read_mem[bv32, le, align=4] %local
            write_mem[bv32, le, align=4] %mon, %value
            %saved: bv32 = read_mem[bv32, le, align=4] %r4_slot
            write_reg[4, bv32] %saved
            write_reg[13, bv32] %sp
            %raw: bv32 = read_mem[bv32, le, align=4] %lr_slot
            write_reg[0, bv32] %raw
            %bit: bv1 = extract[0, bv1] %raw
            %ctx: bv32 = zext[bv32] %bit
            %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
            %target: bv32 = and %raw, %mask
            indirect_jump %ctx, %target
        }}"
    ))
}

const SPILLS: [(i64, Width); 2] = [(-4, Width::B32), (-8, Width::B32)];
const LOCAL: (i64, Width) = (-12, Width::B32);

#[test]
fn a_lower_local_argument_keeps_prologue_spills_private() -> Result<(), String> {
    let f = caller("", "%local")?;
    let frame = recover_with_contract(&f, &AAPCS, FrameContract::AbiPrivateLocals)?;
    for spill in SPILLS {
        assert_eq!(frame.slots[&spill].lifetime, SlotLifetime::NonEscaping, "{spill:?}");
    }
    // The local itself escapes to the callee.
    assert_eq!(frame.slots[&LOCAL].lifetime, SlotLifetime::Escaping);
    assert!(frame.machine_returns.contains_key(&BlockId(1)));
    assert!(frame.preserved_registers.contains(&RegId(4)));

    // Effects prove r4 restored even though the body writes it; the
    // unknown callee keeps it from proving the call-free preservation.
    let addr = Address { context: THUMB, pc: 0x1000 };
    let fs = BTreeMap::from([(addr, f.clone())]);
    let analysis = analyze(&fs, &AAPCS)?;
    let effects = &summarize(&fs, &analysis, &AAPCS)?[&addr];
    assert!(effects.preserved_registers.contains(&RegId(4)));
    assert!(effects.register_outputs.contains(&RegId(4)));
    assert!(!effects.unresolved_indirect);
    assert!(effects.unknown_call && !effects.preserves(RegId(4)));

    // Mem2Reg promotes the private spill webs (the saves and restores) but
    // leaves the escaping local's memory events in place.
    let mut promoted = f.clone();
    promoted = mem2reg::promote(ir_passes::VerifiedBody::canonical(promoted, Provenance::new())?, &AAPCS)?.body.into_parts().0;
    let memory = |f: &Function| {
        f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(i.op, Op::ReadMem(_) | Op::WriteMem(_))).count()
    };
    assert_eq!(memory(&f), 7);
    assert_eq!(memory(&promoted), 3, "{promoted}");
    Ok(())
}

#[test]
fn spills_escape_when_the_argument_reaches_the_spill_region() -> Result<(), String> {
    for argument in ["%r4_slot", "%lr_slot", "%sp"] {
        let f = caller("", argument)?;
        let frame = recover_with_contract(&f, &AAPCS, FrameContract::AbiPrivateLocals)?;
        assert!(frame.slots.values().all(|s| s.lifetime == SlotLifetime::Escaping), "{argument}");
        assert!(frame.machine_returns.is_empty(), "{argument}");
    }
    Ok(())
}

#[test]
fn spills_escape_after_unclassified_or_overlapping_local_stores() -> Result<(), String> {
    for prologue in [
        // An inexact stack-derived address can reach any slot.
        "%unknown: bv32 = add %frame, %mon
         write_mem[bv32, le, align=4] %unknown, 0:bv32",
        // An overlapping store means the slot is not a pure save.
        "write_mem[bv8, le, align=1] %lr_slot, 1:bv8",
        // A stack address stored to memory is published, not just passed.
        "write_mem[bv32, le, align=4] %mon, %local",
    ] {
        let f = caller(prologue, "%local")?;
        let frame = recover_with_contract(&f, &AAPCS, FrameContract::AbiPrivateLocals)?;
        for spill in SPILLS {
            assert_eq!(frame.slots[&spill].lifetime, SlotLifetime::Escaping, "{prologue} {spill:?}");
        }
        assert!(frame.machine_returns.is_empty(), "{prologue}");
    }
    Ok(())
}

/// A second write makes the r4 slot an ordinary local; the return-address
/// spill above it still forms a private region.
#[test]
fn a_rewritten_save_slot_is_not_a_spill() -> Result<(), String> {
    let f = caller("write_mem[bv32, le, align=4] %r4_slot, 5:bv32", "%local")?;
    let frame = recover_with_contract(&f, &AAPCS, FrameContract::AbiPrivateLocals)?;
    assert_eq!(frame.slots[&SPILLS[0]].lifetime, SlotLifetime::NonEscaping);
    assert_eq!(frame.slots[&SPILLS[1]].lifetime, SlotLifetime::Escaping);
    assert!(frame.machine_returns.contains_key(&BlockId(1)));
    assert!(!frame.preserved_registers.contains(&RegId(4)));
    Ok(())
}

#[test]
fn strict_flat_memory_lets_any_argument_taint_every_slot() -> Result<(), String> {
    let f = caller("", "%local")?;
    let frame = recover_with_contract(&f, &AAPCS, FrameContract::StrictFlatMemory)?;
    assert!(frame.slots.values().all(|s| s.lifetime == SlotLifetime::Escaping));
    assert!(frame.machine_returns.is_empty());
    assert!(frame.preserved_registers.is_empty());
    Ok(())
}

/// The r4 restore proof keeps SP and callee-saved values across the call, as
/// the ABI promises. A callee that breaks that promise for any of them (here r8)
/// voids the caller's restore claims; one that only writes a scratch register does not.
#[test]
fn a_nested_callee_saved_clobber_voids_restore_proofs() -> Result<(), String> {
    let (caller_at, callee_at) = (Address { context: THUMB, pc: 0x1000 }, Address { context: THUMB, pc: 0x2000 });
    for (clobbered, preserved) in [(0, true), (8, false)] {
        let callee = parse(&format!("fn @leaf() -> () {{
            entry:
                write_reg[{clobbered}, bv32] 0:bv32
                ret
        }}"))?;
        let fs = BTreeMap::from([(caller_at, caller("", "%mon")?), (callee_at, callee)]);
        let analysis = analyze(&fs, &AAPCS)?;
        let effects = &summarize(&fs, &analysis, &AAPCS)?[&caller_at];
        assert!(effects.preserved_registers.contains(&RegId(4)) && !effects.unknown_call, "r{clobbered}");
        assert_eq!(effects.nested_saved_clobber, !preserved, "r{clobbered}");
        assert_eq!(effects.preserves(RegId(4)), preserved, "r{clobbered}");
    }
    Ok(())
}

/// The only r4 write copies entry r4 back from r8 after a call, a restoration
/// only if the callee keeps r8. A callee that clobbers r8 turns it into a real
/// write: the function no longer preserves r4, and its caller sees the clobber.
#[test]
fn a_voided_restoration_becomes_a_may_write_for_callers() -> Result<(), String> {
    let at = |pc| Address { context: THUMB, pc };
    let body = "fn @copy() -> () {
        entry:
            %r4: bv32 = read_reg[4, bv32]
            write_reg[8, bv32] %r4
            call 1:bv32, 0x2000:bv32, resume
        resume:
            %back: bv32 = read_reg[8, bv32]
            write_reg[4, bv32] %back
            ret
    }";
    let outer = "fn @outer() -> () {
        entry:
            call 1:bv32, 0x1000:bv32, done
        done:
            ret
    }";
    for (clobbered, kept) in [(0, true), (8, false)] {
        let leaf = parse(&format!("fn @leaf() -> () {{
            entry:
                write_reg[{clobbered}, bv32] 0:bv32
                ret
        }}"))?;
        let fs = BTreeMap::from([(at(0x1000), parse(body)?), (at(0x2000), leaf), (at(0x3000), parse(outer)?)]);
        let analysis = analyze(&fs, &AAPCS)?;
        let effects = summarize(&fs, &analysis, &AAPCS)?;
        let copy = &effects[&at(0x1000)];
        assert_eq!(copy.preserves(RegId(4)), kept, "r{clobbered}");
        assert_eq!(copy.register_outputs.contains(&RegId(4)), !kept, "r{clobbered}");
        assert_eq!(effects[&at(0x3000)].nested_clobbers.contains(&RegId(4)), !kept, "r{clobbered}");
    }
    Ok(())
}
