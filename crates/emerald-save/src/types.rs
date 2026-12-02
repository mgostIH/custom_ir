use crate::image::{Image, Pipeline};
use arch_gba::{AAPCS, THUMB};
use ir_analysis::{AccessKind, Analysis, Field, Inferred, Node, analyze};
use ir_core::{
    ast::{BlockId, Function, Op, RegId, Width},
    provenance::{Address, Site},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Phase {
    Before,
    After,
    Either,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Load {
    phase: Phase,
    site: Site,
    width: Width,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Witness {
    load: Load,
    cell: Load,
    field: Field,
    payload: Node,
}

const CELL_LOAD: Field = Field {
    offset: 0,
    width: Width::B32,
    access: AccessKind::Load,
};

fn thumb(pc: u64) -> Address {
    Address { context: THUMB, pc }
}

fn phases(f: &Function, call: BlockId) -> Vec<[bool; 2]> {
    let mut reached = vec![[false; 2]; f.blocks.len()];
    let mut pending = vec![(BlockId(0), false)];
    while let Some((block, after)) = pending.pop() {
        let index = block.0 as usize;
        let seen = &mut reached[index][usize::from(after)];
        if *seen {
            continue;
        }
        *seen = true;
        let after = after || block == call;
        pending.extend(f.blocks[index].term.edges().map(|edge| (edge.block, after)));
    }
    reached
}

fn sector_witnesses(a: &Analysis, validator: Address, f: &Function, call: BlockId) -> Vec<Witness> {
    let mut cells = BTreeSet::new();
    let mut loads = BTreeMap::new();
    for (block, (bb, paths)) in f.blocks.iter().zip(phases(f, call)).enumerate() {
        let phase = match paths {
            [true, false] => Phase::Before,
            [false, true] => Phase::After,
            [true, true] => Phase::Either,
            [false, false] => continue,
        };
        for (index, inst) in bb.insts.iter().enumerate() {
            // Only these two producers can anchor a sector-field witness.
            if matches!(inst.op, Op::ReadReg(RegId(7), Width::B32)) {
                // r7 is slice context, not an AAPCS argument. Start at its SSA reads.
                let r7 = a.values[&(validator, inst.results[0].id)];
                if let Some(payloads) = a.types[r7.0].fields.get(&CELL_LOAD) {
                    cells.extend(payloads.iter().copied());
                }
            } else if let Op::ReadMem(access) = inst.op {
                let payload = a.values[&(validator, inst.results[0].id)];
                loads.insert(
                    payload,
                    Load {
                        phase,
                        site: Site::Inst(BlockId(block as u32), index),
                        width: access.width,
                    },
                );
            }
        }
    }

    let mut witnesses = Vec::new();
    for cell in cells {
        let Some(&cell_load) = loads
            .get(&cell)
            .filter(|load| load.width == CELL_LOAD.width)
        else {
            continue;
        };
        for (&field, payloads) in &a.types[cell.0].fields {
            if field.access != AccessKind::Load {
                continue;
            }
            for &payload in payloads {
                // Count only local loads, not witnesses imported from a callee summary.
                let Some(&load) = loads.get(&payload) else {
                    continue;
                };
                // The predicate reloads [r7] after BL. Do not mix the two pointer paths.
                if load.width == field.width && load.phase == cell_load.phase {
                    witnesses.push(Witness {
                        load,
                        cell: cell_load,
                        field,
                        payload,
                    });
                }
            }
        }
    }
    witnesses.sort_unstable();
    witnesses
}

fn inspect(image: &Image, p: &Pipeline) -> Result<(Analysis, Vec<Witness>), String> {
    let validator = thumb(image.validator);
    let checksum = thumb(image.checksum);
    let functions = BTreeMap::from([
        (checksum, p.checksum.clone()),
        (validator, p.analysis_validator.clone()),
    ]);
    let a = analyze(&functions, &AAPCS)?;
    let mut calls = a.calls.iter().filter(|((entry, _), _)| *entry == validator);
    let Some((&(_, block), call)) = calls.next() else {
        return Err("L2 validator slice has no checksum call".into());
    };
    if call.target != Some(checksum) || calls.next().is_some() {
        return Err("L2 validator slice does not have exactly one direct call to checksum".into());
    }
    let witnesses = sector_witnesses(&a, validator, &p.analysis_validator, block);
    Ok((a, witnesses))
}

fn layout_label(field: Field) -> &'static str {
    match (field.offset, field.width) {
        (4084, Width::B16) => "id",
        (4086, Width::B16) => "checksum",
        (4088, Width::B32) => "signature",
        (4092, Width::B32) => "counter",
        _ => "unknown",
    }
}

fn no_tags(ty: &Inferred) -> &'static str {
    if ty.tags.is_empty() {
        " (unclassified)"
    } else {
        ""
    }
}

fn show_frame(a: &Analysis, entry: Address, label: &str) {
    let slots = &a.frames[&entry].slots;
    println!("  {label} stack slots (relative to its entry SP):");
    if slots.is_empty() {
        println!("    none recovered");
    }
    for slot in slots.values() {
        println!(
            "    SP{:+}, {} bits, {:?}: {} read(s), {} write(s)",
            slot.offset,
            slot.width.bits(),
            slot.kind,
            slot.reads.len(),
            slot.writes.len(),
        );
    }
}

pub fn report(image: &Image, p: &Pipeline) -> Result<(), String> {
    let (a, witnesses) = inspect(image, p)?;
    let checksum = thumb(image.checksum);
    let validator = thumb(image.validator);
    println!(
        "L2 Retypd (AAPCS): Thumb validator slice {:#010x} calls checksum {:#010x}",
        validator.pc, checksum.pc,
    );
    for (&reg, &node) in &a.signatures[&checksum].inputs {
        let ty = &a.types[node.0];
        println!("  checksum input r{}: {:?}{}", reg.0, ty.tags, no_tags(ty));
    }
    println!(
        "  Sector loads via r7 -> [r7] -> sector; sites are optimized validator IR, not machine PCs."
    );
    println!("  Loaded tags are evidence, not C types; layout labels are not inferred names.");
    for (phase, label) in [
        (Phase::Before, "before checksum call"),
        (Phase::After, "after checksum call"),
        (
            Phase::Either,
            "reachable either before or after checksum call",
        ),
    ] {
        let mut fields = witnesses
            .iter()
            .filter(|w| w.load.phase == phase)
            .peekable();
        if phase == Phase::Either && fields.peek().is_none() {
            continue;
        }
        println!("  {label}:");
        if fields.peek().is_none() {
            println!("    no sector fields recovered");
        }
        for w in fields {
            let ty = &a.types[w.payload.0];
            let offset = w.field.offset;
            println!(
                "    sector{}{:#x}, {} bits: {:?}{}; layout label {}; cell {:?}, load {:?}",
                if offset < 0 { '-' } else { '+' },
                offset.unsigned_abs(),
                w.field.width.bits(),
                ty.tags,
                no_tags(ty),
                layout_label(w.field),
                w.cell.site,
                w.load.site,
            );
        }
    }
    show_frame(&a, checksum, "checksum");
    show_frame(&a, validator, "validator slice");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixture_recovers_both_sector_load_paths() -> Result<(), String> {
        let image = Image::fixture()?;
        let p = image.pipeline()?;
        let (a, witnesses) = inspect(&image, &p)?;
        let observed: BTreeSet<_> = witnesses
            .iter()
            .map(|w| (w.load.phase, w.field.offset, w.field.width))
            .collect();
        assert_eq!(
            observed,
            BTreeSet::from([
                (Phase::Before, 4084, Width::B16),
                (Phase::Before, 4088, Width::B32),
                (Phase::After, 4084, Width::B16),
                (Phase::After, 4086, Width::B16),
                (Phase::After, 4092, Width::B32),
            ]),
            "validator field witnesses: {witnesses:?}",
        );
        for witness in witnesses.iter().filter(|w| w.field.width == Width::B16) {
            assert!(
                a.types[witness.payload.0]
                    .tags
                    .contains(&ir_analysis::Tag::Unsigned),
                "expected zero-extended halfword evidence at {witness:?}",
            );
        }
        Ok(())
    }
}
