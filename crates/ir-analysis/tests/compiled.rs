use std::collections::BTreeMap;

use arch_common::{Lifter, Window};
use arch_gba::{AAPCS, ARM, Gba, THUMB};
use ir_analysis::{
    analyze,
    frame::SlotKind,
    model::{AccessKind, Field, Inferred, Tag},
};
use ir_core::{
    ast::{ContextId, Op, RegId, Width},
    provenance::{Address, Site},
};
use ir_passes::{canonicalize, cfg::link};

fn loaded_field_types<'a>(
    types: &'a [Inferred],
    base: &'a Inferred,
    offset: i64,
    width: Width,
) -> impl Iterator<Item = &'a Inferred> {
    let field = Field {
        offset,
        width,
        access: AccessKind::Load,
    };
    base.fields
        .get(&field)
        .into_iter()
        .flatten()
        .map(|node| &types[node.0])
}

fn recovered_list_and_spill(context: ContextId, hex: &str) -> Result<(), String> {
    let entry = Address {
        context,
        pc: 0x0800_0000,
    };
    let bytes = hex
        .split_ascii_whitespace()
        .map(|pair| u8::from_str_radix(pair, 16).map_err(|error| error.to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let mut units = BTreeMap::new();
    let mut offset = 0;
    while offset < bytes.len() {
        let address = Address {
            pc: entry.pc + offset as u64,
            ..entry
        };
        let unit = Gba.lift(Window {
            address,
            bytes: &bytes[offset..],
        })?;
        assert!((1..=bytes.len() - offset).contains(&unit.len));
        offset += unit.len;
        units.insert(address, unit);
    }

    let l1 = canonicalize(&link(entry, &units)?)?;
    let functions = BTreeMap::from([(entry, l1)]);
    let analysis = analyze(&functions, &AAPCS)?;
    let signature = &analysis.signatures[&entry];
    assert!(signature.inputs.keys().copied().eq([RegId(0), RegId(1)]));

    let p = &analysis.types[signature.inputs[&RegId(0)].0];
    let bias = &analysis.types[signature.inputs[&RegId(1)].0];
    assert!(p.tags.contains(&Tag::Pointer), "r0: {p:?}");
    assert!(bias.tags.contains(&Tag::Integer), "r1: {bias:?}");
    assert!(!bias.tags.contains(&Tag::Pointer), "r1: {bias:?}");

    let result = &analysis.types[signature.outputs[&RegId(0)].0];
    assert!(result.tags.contains(&Tag::Integer), "result: {result:?}");
    assert!(!result.tags.contains(&Tag::Pointer), "result: {result:?}");

    let types = &analysis.types;
    let signed =
        |ty: &Inferred| ty.tags.contains(&Tag::Signed) && !ty.tags.contains(&Tag::Unsigned);
    assert!(
        loaded_field_types(types, p, 4, Width::B8).any(signed),
        "p->delta is a signed byte at offset 4: {p:?}"
    );
    assert!(
        loaded_field_types(types, p, 5, Width::B8)
            .any(|ty| ty.tags.contains(&Tag::Unsigned) && !ty.tags.contains(&Tag::Signed)),
        "p->weight is an unsigned byte at offset 5: {p:?}"
    );
    assert!(
        loaded_field_types(types, p, 0, Width::B32).any(|next| {
            next.tags.contains(&Tag::Pointer)
                && loaded_field_types(types, next, 4, Width::B8).any(signed)
        }),
        "p->next is a pointer at offset 0 with its own signed byte at offset 4: {p:?}"
    );
    assert!(
        p.fields
            .keys()
            .filter(|f| f.width == Width::B8)
            .all(|f| matches!(
                f,
                Field {
                    offset: 4 | 5,
                    access: AccessKind::Load,
                    ..
                }
            )),
        "p->next is only loaded as a word; no phantom byte field: {p:?}"
    );
    assert!(
        loaded_field_types(types, p, 0, Width::B32).all(|next| {
            next.fields
                .keys()
                .filter(|f| f.width == Width::B8)
                .all(|f| {
                    matches!(
                        f,
                        Field {
                            offset: 4,
                            access: AccessKind::Load,
                            ..
                        }
                    )
                })
        }),
        "p->next has only its real byte load"
    );

    // GCC subtracts 8 from SP and uses [SP,#4] for the volatile local.
    assert!(
        analysis.frames[&entry]
            .slots
            .keys()
            .all(|(_, width)| *width != Width::B8),
        "word stack accesses must not infer byte slots: {:?}",
        analysis.frames[&entry].slots
    );
    let slot = &analysis.frames[&entry].slots[&(-4, Width::B32)];
    assert_eq!(slot.kind, SlotKind::Local);
    let [Site::Inst(load_block, load_index)] = slot.reads.as_slice() else {
        panic!("expected one word reload, found {:?}", slot.reads);
    };
    let [Site::Inst(store_block, store_index)] = slot.writes.as_slice() else {
        panic!("expected one word spill, found {:?}", slot.writes);
    };
    let function = &functions[&entry];
    let load = &function.blocks[load_block.0 as usize].insts[*load_index];
    let store = &function.blocks[store_block.0 as usize].insts[*store_index];
    assert!(matches!(load.op, Op::ReadMem(access) if access.width == Width::B32));
    assert!(matches!(store.op, Op::WriteMem(access) if access.width == Width::B32));
    let reload = &analysis.types[analysis.values[&(entry, load.results[0].id)].0];
    assert!(
        reload.tags.contains(&Tag::Integer),
        "stack reload: {reload:?}"
    );
    assert!(
        !reload.tags.contains(&Tag::Pointer),
        "stack reload: {reload:?}"
    );
    Ok(())
}

#[test]
fn arm_recovers_compiled_list_and_spill() -> Result<(), String> {
    recovered_list_and_spill(ARM, include_str!("fixtures/recover-arm.hex"))
}

#[test]
fn thumb_recovers_compiled_list_and_spill() -> Result<(), String> {
    recovered_list_and_spill(THUMB, include_str!("fixtures/recover-thumb.hex"))
}
