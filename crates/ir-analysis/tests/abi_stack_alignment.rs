use std::collections::BTreeMap;

use arch_common::{Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::THUMB;
use arch_gba::Gba;
use ir_analysis::{AccessKind, Field, analyze_with_provenance, discover::{Limits, discover}, view::IrView, frame::FrameContract, view::prepare};
use ir_core::{
    ast::{BarrierReason, Binary, Function, Inst, Op, Operand, RegId, Term, ValueId, Width},
    provenance::{Address, Provenance, Site},
};
use ir_passes::saturate::RulePacks;

const ENTRY: Address = Address { context: THUMB, pc: 0x0800_0000 };

fn at(offset: u64) -> Address {
    Address { pc: ENTRY.pc + offset, ..ENTRY }
}

fn word_read(f: &Function, source: &Provenance, offset: u64) -> Option<ValueId> {
    source.iter().find_map(|(&site, bundle)| {
        let Site::Inst(block, index) = site else { return None };
        let inst = &f.blocks[block.0 as usize].insts[index];
        (matches!(inst.op, Op::ReadMem(access) if access.width == Width::B32)
            && bundle.iter().any(|i| i.address == at(offset)))
            .then(|| inst.results[0].id)
    })
}

fn rotated(f: &Function, raw: ValueId) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| {
        i.op == Op::Binary(Binary::Ror) && i.args[0] == Operand::Value(raw)
    })
}

#[test]
fn thumb_clean_uses_post_call_alignment_for_a_promoted_defender_spill() -> Result<(), String> {
    let discovered = discover(&[ENTRY], &AAPCS, &[], Limits::default(), |address| {
        let bytes: &[u8] = match address.pc - ENTRY.pc {
            0x00 => &[0x10, 0xb5], // push {r4, lr}
            0x02 => &[0x82, 0xb0], // sub sp, #8
            0x04 => &[0x01, 0x91], // str r1, [sp, #4] (spill defender)
            0x06 => &[0x08, 0x68], // ldr r0, [r1, #0] (argument to callee)
            0x08 => &[0x00, 0xf0, 0x0a, 0xf8], // bl +0x20
            0x0c => &[0x01, 0x99], // ldr r1, [sp, #4] (reload defender)
            0x0e => &[0x48, 0x68], // ldr r0, [r1, #4] (result)
            0x10 => &[0x02, 0xb0], // add sp, #8
            0x12 => &[0x10, 0xbd], // pop {r4, pc}
            0x20 => return Ok(None),
            _ => panic!("unexpected Thumb decode {address:?}"),
        };
        Gba.lift(Window { address, bytes }).map(Some)
    }, None)?;
    let canonical = discovered.bodies[&ENTRY].function();
    let origin = discovered.bodies[&ENTRY].provenance();
    let clean = |f, frame, private_stack| prepare(f, origin, &AAPCS, frame, IrView::Clean {
        packs: RulePacks::for_gba(), private_stack,
    });
    let abi_private = FrameContract::AbiPrivateLocals;
    let (strict, strict_src) = clean(canonical, FrameContract::StrictFlatMemory, false)?;
    let (aligned, aligned_src) = clean(canonical, abi_private, false)?;
    let (promoted, promoted_src) = clean(canonical, abi_private, true)?;
    assert!(rotated(&strict, word_read(&strict, &strict_src, 0x0c).ok_or("strict spill reload missing")?));
    assert!(!rotated(&aligned, word_read(&aligned, &aligned_src, 0x0c).ok_or("aligned spill reload missing")?));
    assert!(word_read(&promoted, &promoted_src, 0x0c).is_none());
    let has_spill_store = |f: &Function, source: &Provenance| {
        source.iter().any(|(&site, bundle)| {
            let Site::Inst(block, index) = site else { return false };
            matches!(f.blocks[block.0 as usize].insts[index].op, Op::WriteMem(_))
                && bundle.iter().any(|i| i.address == at(4))
        })
    };
    assert!(has_spill_store(&aligned, &aligned_src));
    assert!(!has_spill_store(&promoted, &promoted_src));
    for offset in [0x06, 0x0e] {
        let raw = word_read(&promoted, &promoted_src, offset).ok_or("nonstack load missing")?;
        assert!(rotated(&promoted, raw), "nonstack rotation at {offset:#x} disappeared");
    }

    let analysis = analyze_with_provenance(
        &BTreeMap::from([(ENTRY, promoted)]), &AAPCS, &BTreeMap::from([(ENTRY, promoted_src)]),
    )?;
    let defender = &analysis.types[analysis.signatures[&ENTRY].inputs[&RegId(1)].0];
    for (offset, pc) in [(0, 0x06), (4, 0x0e)] {
        let field = Field { offset, width: Width::B32, access: AccessKind::Load, big_endian: false };
        assert!(defender.field(&field).into_iter().flatten().any(|&target| {
            defender.field_origins(field, target).is_some_and(|origins| {
                origins.iter().any(|origin| origin.address == Some(at(pc)))
            })
        }), "defender input lost field +{offset} from {pc:#x}");
    }

    // An opaque event on the call path may replace SP. The original source map
    // remains valid because this event is appended before the call terminator.
    let mut opaque = canonical.clone();
    let call = opaque.blocks.iter_mut().find(|b| matches!(b.term, Term::Call { .. })).ok_or("missing call")?;
    call.insts.push(Inst { op: Op::Barrier(BarrierReason::Fence), results: Vec::new(), args: Vec::new() });
    let (opaque, opaque_src) = clean(&opaque, abi_private, true)?;
    assert!(rotated(&opaque, word_read(&opaque, &opaque_src, 0x0c).ok_or("opaque spill reload missing")?));
    Ok(())
}
