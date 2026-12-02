use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Lifted, Lifter, Window};
use arch_gba::{AAPCS, ARM, Gba, THUMB};
use arch_x86::{LONG, SYSV, X86};
use ir_analysis::{
    Analysis, analyze,
    frame::{SlotKind, recover},
    model::{AccessKind, Field, Inferred, Tag},
    view::link_calls,
};
use ir_core::{
    ast::{ContextId, Function, Op, RegId, Term, Width},
    provenance::{Address, Site},
};
use ir_passes::{
    canonicalize,
    cfg::{link, link_with_origins},
    optimize,
};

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

fn lift_fixture(
    lifter: impl Lifter,
    context: ContextId,
    hex: &str,
) -> Result<(Address, BTreeMap<Address, Lifted>), String> {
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
        let unit = lifter
            .lift(Window {
                address,
                bytes: &bytes[offset..],
            })
            .map_err(|error| format!("lifting {:#x}: {error}", address.pc))?;
        assert!((1..=bytes.len() - offset).contains(&unit.len));
        offset += unit.len;
        units.insert(address, unit);
    }

    Ok((entry, units))
}

fn assert_recovered_list_and_spill(
    analysis: &Analysis,
    function: &Function,
    entry: Address,
    [pointer_reg, bias_reg]: [RegId; 2],
    pointer_width: Width,
) {
    let signature = &analysis.signatures[&entry];
    assert_eq!(signature.inputs.len(), 2, "{signature:?}");

    let p = &analysis.types[signature.inputs[&pointer_reg].0];
    let bias = &analysis.types[signature.inputs[&bias_reg].0];
    assert!(p.tags.contains(&Tag::Pointer), "pointer argument: {p:?}");
    assert!(
        bias.tags.contains(&Tag::Integer),
        "integer argument: {bias:?}"
    );
    assert!(
        !bias.tags.contains(&Tag::Pointer),
        "integer argument: {bias:?}"
    );

    let result = &analysis.types[signature.outputs[&RegId(0)].0];
    assert!(result.tags.contains(&Tag::Integer), "result: {result:?}");
    assert!(!result.tags.contains(&Tag::Pointer), "result: {result:?}");

    let types = &analysis.types;
    let delta = i64::from(pointer_width.bits() / 8);
    let weight = delta + 1;
    let signed =
        |ty: &Inferred| ty.tags.contains(&Tag::Signed) && !ty.tags.contains(&Tag::Unsigned);
    assert!(
        loaded_field_types(types, p, delta, Width::B8).any(signed),
        "p->delta is a signed byte at offset {delta}: {p:?}"
    );
    assert!(
        loaded_field_types(types, p, weight, Width::B8)
            .any(|ty| ty.tags.contains(&Tag::Unsigned) && !ty.tags.contains(&Tag::Signed)),
        "p->weight is an unsigned byte at offset {weight}: {p:?}"
    );
    assert!(
        loaded_field_types(types, p, 0, pointer_width).any(|next| {
            next.tags.contains(&Tag::Pointer)
                && loaded_field_types(types, next, delta, Width::B8).any(signed)
        }),
        "p->next is a {pointer_width} pointer at offset 0 with a signed byte at offset {delta}: {p:?}"
    );
    assert!(
        p.fields
            .keys()
            .filter(|f| f.width == Width::B8)
            .all(|f| f.access == AccessKind::Load && [delta, weight].contains(&f.offset)),
        "p->next is only loaded as a pointer; no phantom byte field: {p:?}"
    );
    assert!(
        loaded_field_types(types, p, 0, pointer_width).all(|next| {
            next.fields
                .keys()
                .filter(|f| f.width == Width::B8)
                .all(|f| f.access == AccessKind::Load && f.offset == delta)
        }),
        "p->next has only its real byte load"
    );

    // ARM/Thumb use [adjusted SP + 4]; SysV AMD64 uses its red zone at [entry SP - 4].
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
}

fn recovered_list_and_spill(context: ContextId, hex: &str) -> Result<(), String> {
    let (entry, units) = lift_fixture(Gba, context, hex)?;
    let l1 = canonicalize(&link(entry, &units)?)?;
    let functions = BTreeMap::from([(entry, l1)]);
    let analysis = analyze(&functions, &AAPCS)?;
    assert_recovered_list_and_spill(
        &analysis,
        &functions[&entry],
        entry,
        [RegId(0), RegId(1)],
        Width::B32,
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

#[test]
fn x86_sysv_recovers_compiled_list_and_spill() -> Result<(), String> {
    let (entry, units) = lift_fixture(X86, LONG, include_str!("fixtures/recover-x86.hex"))?;
    let (l0, origins) = link_with_origins(entry, &units)?;
    let reached: BTreeSet<_> = origins.into_iter().collect();
    assert!(
        reached.iter().eq(units.keys()),
        "the entire function through RET must link: reached {reached:?}"
    );

    let l1 = optimize(&l0)?;
    assert_eq!(
        l1.blocks
            .iter()
            .filter(|block| matches!(block.term, Term::IndirectJump { .. }))
            .count(),
        1,
        "RET must have a successful indirect exit"
    );
    let memory: Vec<_> = l1
        .blocks
        .iter()
        .flat_map(|block| &block.insts)
        .filter_map(|inst| {
            if let Op::ReadMem(access) = inst.op {
                Some((AccessKind::Load, access.width))
            } else if let Op::WriteMem(access) = inst.op {
                Some((AccessKind::Store, access.width))
            } else {
                None
            }
        })
        .collect();
    assert_eq!(
        memory,
        [
            (AccessKind::Load, Width::B8),   // p->weight
            (AccessKind::Load, Width::B8),   // p->delta
            (AccessKind::Store, Width::B32), // spill
            (AccessKind::Load, Width::B64),  // p->next
            (AccessKind::Load, Width::B8),   // p->next->delta
            (AccessKind::Load, Width::B32),  // reload
            (AccessKind::Load, Width::B64),  // return address
        ]
    );

    let functions = BTreeMap::from([(entry, l1)]);
    let analysis = analyze(&functions, &SYSV)?;
    assert_recovered_list_and_spill(
        &analysis,
        &functions[&entry],
        entry,
        [RegId(7), RegId(6)], // RDI, RSI
        Width::B64,
    );
    let address = &analysis.frames[&entry].slots[&(0, Width::B64)];
    assert_eq!(address.kind, SlotKind::Incoming);
    assert_eq!(address.reads.len(), 1);
    assert!(address.writes.is_empty());
    Ok(())
}

#[test]
fn x86_sysv_recovers_stack_slots_across_direct_call() -> Result<(), String> {
    let (entry, units) = lift_fixture(
        X86,
        LONG,
        concat!(
            "48 83 ec 08 ",    // sub rsp, 8
            "89 34 24 ",       // mov [rsp], esi
            "e8 08 00 00 00 ", // call callee
            "8b 04 24 ",       // mov eax, [rsp]
            "48 83 c4 08 ",    // add rsp, 8
            "c3 ",             // ret
            "c3",              // callee: ret
        ),
    )?;
    let caller = link_calls(entry, units, &SYSV)?;
    assert_eq!(
        caller
            .blocks
            .iter()
            .filter(|block| matches!(block.term, Term::Call { .. }))
            .count(),
        1,
        "the callee must not be inlined in the caller's frame"
    );
    let frame = recover(&caller, &SYSV)?;
    let accesses: Vec<_> = frame
        .slots
        .iter()
        .map(|(&slot, access)| (slot, (access.writes.len(), access.reads.len())))
        .collect();
    assert_eq!(
        accesses,
        [
            ((-16, Width::B64), (1, 0)), // CALL pushes its return address
            ((-8, Width::B32), (1, 1)),  // spill and reload
            ((0, Width::B64), (0, 1)),   // caller's own RET
        ]
    );
    Ok(())
}
