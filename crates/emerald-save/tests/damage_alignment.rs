use std::{collections::BTreeMap, path::PathBuf};

use arch_gba::{AAPCS, Gba, THUMB};
use emerald_save::cartridge::{ExecutableRom, parse_elf, read_images};
use ir_analysis::{
    AccessKind, Field, analyze_with_readonly,
    discover::{Limits, discover},
    dossier::IrView,
    frame::FrameContract,
    view::prepare,
};
use ir_core::{
    ast::{Binary, Function, Op, Operand, RegId, Term, ValueId, Width},
    provenance::{Address, Provenance, Site},
};
use ir_passes::saturate::RulePacks;

fn word_read(f: &Function, source: &Provenance, address: Address) -> Option<ValueId> {
    source.iter().find_map(|(&site, bundle)| {
        let Site::Inst(block, index) = site else { return None };
        let inst = &f.blocks[block.0 as usize].insts[index];
        (matches!(inst.op, Op::ReadMem(access) if access.width == Width::B32)
            && bundle.iter().any(|i| i.address == address))
            .then(|| inst.results[0].id)
    })
}

fn rotated(f: &Function, raw: ValueId) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| {
        i.op == Op::Binary(Binary::Ror) && i.args[0] == Operand::Value(raw)
    })
}

#[test]
#[ignore = "requires the matched pokeemerald ELF and ROM"]
fn calculate_base_damage_unifies_defender_across_calls() -> Result<(), String> {
    let configured = std::env::var_os("POKEEMERALD_DIR").map(PathBuf::from);
    let default = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../Github/pokeemerald"));
    let dir = configured.as_ref().unwrap_or(&default);
    let Some(images) = read_images(dir)? else {
        let missing = format!("missing pokeemerald.elf or pokeemerald.gba in {}", dir.display());
        if configured.is_some() { return Err(missing); }
        eprintln!("SKIP: {missing}");
        return Ok(());
    };
    let elf = parse_elf(&images.elf)?;
    let cartridge = ExecutableRom::new(&elf, &images.rom)?;
    let entry = cartridge.select(&["CalculateBaseDamage".into()], &[], Some(THUMB))?.roots[0];
    let addr = |offset| Address { pc: entry.pc + offset, ..entry };
    let discovery = discover(
        &[entry], &AAPCS, cartridge.readonly(), Limits { max_functions: 1, ..Limits::default() },
        |address| cartridge.decode(address, &Gba), None,
    )?;
    let original = &discovery.functions[&entry];
    let source = &discovery.provenance[&entry];
    assert!(original.blocks.iter().any(|b| matches!(b.term, Term::Call { .. })));
    let frame = FrameContract::AbiPrivateLocals;
    let clean = |private_stack| prepare(original, source, &AAPCS, frame, IrView::Clean {
        packs: RulePacks::for_gba(), private_stack,
    });
    let (aligned, aligned_src) = clean(false)?;
    let (promoted, promoted_src) = clean(true)?;

    let spill = addr(0xd0); // ldr r1,[sp,#4] after the attacker held-item calls.
    let raw = word_read(original, source, spill).ok_or("original defender reload missing")?;
    assert!(rotated(original, raw));
    let raw = word_read(&aligned, &aligned_src, spill).ok_or("clean defender reload missing")?;
    assert!(!rotated(&aligned, raw), "aligned defender spill still rotates");
    assert!(word_read(&promoted, &promoted_src, spill).is_none());
    for offset in [0x384, 0x3a2] { // attacker/defender status1 pointer reads
        let raw = word_read(&promoted, &promoted_src, addr(offset)).ok_or("status1 load missing")?;
        assert!(rotated(&promoted, raw), "nonstack rotation at {offset:#x} disappeared");
    }

    let analysis = analyze_with_readonly(
        &BTreeMap::from([(entry, promoted)]), &AAPCS, 100_000,
        &BTreeMap::from([(entry, promoted_src)]), frame, cartridge.readonly(),
    )?;
    let defender = &analysis.types[analysis.signatures[&entry].inputs[&RegId(1)].0];
    for (offset, width, pc) in [
        (4, Width::B16, 0x8a),   // defense, before the held-item calls
        (10, Width::B16, 0x94),  // spDefense, before those calls
        (46, Width::B16, 0xd2),  // item, via the promoted post-call defender reload
        (76, Width::B32, 0x3a2), // status1, via another promoted defender reload
    ] {
        let field = Field { offset, width, access: AccessKind::Load };
        assert!(defender.field(&field).into_iter().flatten().any(|&target| {
            defender.field_origins(field, target).is_some_and(|origins| {
                origins.iter().any(|origin| origin.address == Some(addr(pc)))
            })
        }), "defender input lost field +{offset} from {pc:#x}");
    }
    Ok(())
}
