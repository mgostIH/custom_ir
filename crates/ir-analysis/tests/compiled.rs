use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Lifted, Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use arch_common::registers::x86::LONG;
use arch_common::abi::SYSV;
use arch_x86::{X86, assume_canonical_memory_and_control_targets};
use ir_analysis::{
    Analysis, analyze, analyze_with_readonly,
    frame::{FrameContract, SlotKind, SlotLifetime, recover, recover_with_contract},
    model::{AccessKind, Field, Inferred, Tag},
    view::link_calls,
};
use ir_core::{
    ast::{BlockId, ContextId, Function, Inst, Op, RegId, Term, Width},
    provenance::{Address, Site},
};
use ir_passes::{
    canonical_body,
    cfg::{link, link_with_origins, link_with_provenance},
    fold_readonly_memory, optimize,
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
        big_endian: false,
    };
    base.field(&field)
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

#[test]
fn proven_alignment_removes_load_rotation_in_lifted_arm_and_thumb() -> Result<(), String> {
    // ARM: bic r1,r0,#3; ldr r2,[r1]; bx lr.
    // Thumb: lsrs r0,#2; lsls r0,#2; ldr r2,[r0]; bx lr.
    // No assumption on incoming r0, SP or RAM contents.
    for (mode, hex) in [
        (ARM, "03 10 c0 e3 00 20 91 e5 1e ff 2f e1"),
        (THUMB, "80 08 80 00 02 68 70 47"),
    ] {
        let (entry, units) = lift_fixture(Gba, mode, hex)?;
        let f = canonical_body(&link(entry, &units)?, &ir_passes::CANONICAL)?;
        let rotates = |f: &Function| {
            f.blocks.iter().flat_map(|b| &b.insts)
                .filter(|i| i.op == Op::Binary(ir_core::ast::Binary::Ror)).count()
        };
        assert!(rotates(&f) > 0, "missing load rotation in fixture: {f}");
        let optimized = ir_analysis::value::optimize_with_facts(f)?;
        assert_eq!(rotates(&optimized), 0, "{optimized}");
        assert!(optimized.blocks.iter().flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::ReadMem(_))));
    }
    Ok(())
}

#[test]
fn mask_mips_fact_guided_profile() -> Result<(), String> {
    let (entry, units) = lift_fixture(arch_mips::Vr4300, arch_common::registers::mips::MIPS,
        include_str!("fixtures/mask-mips.hex"))?;
    let f = canonical_body(&link(entry, &units)?, &ir_passes::CANONICAL)?;
    let counts = ir_analysis::value::compare_saturation(&f)?;
    println!("mask-mips: {counts}");
    let optimized = ir_analysis::value::optimize_with_facts(f)?;
    let executable = ir_eval::Executable::new(&optimized)?;
    let bits = |v| ir_core::ast::Bits::from_u64(Width::B64, v);
    for word in [0x8000_0000u32, 0xffff_ffff, 0xff12_3456] {
        let mut ram = ir_eval::memory::Ram {
            base: 0,
            bytes: word.to_be_bytes().into(),
            regs: BTreeMap::from([(RegId(4), bits(0)), (RegId(31), bits(0x1000))]),
        };
        assert_eq!(executable.start(&[])?.run(&mut ram, 100)?,
            ir_eval::Exit::IndirectJump(Address { context: arch_common::registers::mips::MIPS, pc: 0x1000 }));
        assert_eq!(ram.regs[&RegId(2)].low_u64(), u64::from((word & 0x00ff_ffff) + 1));
    }
    Ok(())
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
        p.fields().filter(|(f, _)| f.width == Width::B8)
            .all(|(f, _)| f.access == AccessKind::Load && [delta, weight].contains(&f.offset)),
        "p->next is only loaded as a pointer; no phantom byte field: {p:?}"
    );
    assert!(
        loaded_field_types(types, p, 0, pointer_width).all(|next| {
            next.fields().filter(|(f, _)| f.width == Width::B8)
                .all(|(f, _)| f.access == AccessKind::Load && f.offset == delta)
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
    let l1 = canonical_body(&link(entry, &units)?, &ir_passes::CANONICAL)?;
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
fn compiled_arm_and_thumb_promote_private_spill_without_touching_list_reads() -> Result<(), String> {
    use ir_core::ast::Bits;
    use ir_eval::{Executable, Exit, memory::Ram};
    use ir_passes::{ReadOnlyImage};
    use std::sync::Arc;

    for (mode, hex) in [
        (ARM, include_str!("fixtures/recover-arm.hex")),
        (THUMB, include_str!("fixtures/recover-thumb.hex")),
    ] {
        let (entry, units) = lift_fixture(Gba, mode, hex)?;
        let (original, source) = link_with_provenance(entry, &units)?;
        let (original, source) = ir_passes::canonicalize(ir_passes::VerifiedBody::canonical(original, source)?, &ReadOnlyImage::new(&[])?)?.transformed.body.into_parts();
        let frame = recover(&original, &AAPCS)?;
        let spill = &frame.slots[&(-4, Width::B32)];
        let kept: Vec<_> = memory_sites(&original)
            .filter(|(site, _)| !spill.reads.contains(site) && !spill.writes.contains(site))
            .map(|(site, _)| &source[&site])
            .collect();
        let promoted = original.clone();
        let (promoted, promoted_source) = ir_analysis::mem2reg::promote(ir_passes::VerifiedBody::canonical(promoted, source.clone())?, &AAPCS)?.body.into_parts();
        let remaining: Vec<_> = memory_sites(&promoted).map(|(site, _)| &promoted_source[&site]).collect();
        assert_eq!(remaining.len(), 4);
        assert_eq!(memory_sites(&original).count(), remaining.len() + 2);
        assert!(remaining.iter().zip(kept).all(|(after, before)| Arc::ptr_eq(after, before)));

        let word = |n| Bits::from_u64(Width::B32, n);
        let expected = Address { context: mode, pc: 0x0800_0100 };
        let return_pc = expected.pc | u64::from(mode == THUMB);
        for bias in [0, 1, 0x7fff_ffff] {
            let mut env = Ram { base: 0x1000, bytes: vec![0; 0x200], regs: BTreeMap::new() };
            for reg in 0..=15 {
                env.regs.insert(RegId(reg), word(0));
            }
            for reg in 16..=20 {
                env.regs.insert(RegId(reg), Bits::from_u64(Width::B1, 0));
            }
            env.regs.extend([(RegId(0), word(0x1000)), (RegId(1), word(bias)),
                (RegId(13), word(0x1100)), (RegId(14), word(return_pc))]);
            env.bytes[..4].copy_from_slice(&0x1010u32.to_le_bytes());
            env.bytes[4] = (-5i8) as u8;
            env.bytes[5] = 31;
            env.bytes[0x14] = (-9i8) as u8;
            let mut other = env.clone();
            assert_eq!(Executable::new(&original)?.start(&[])?.run(&mut env, 256)?, Exit::IndirectJump(expected));
            assert_eq!(Executable::new(&promoted)?.start(&[])?.run(&mut other, 256)?, Exit::IndirectJump(expected));
            assert_eq!(other.regs[&RegId(0)], word(17 ^ bias));
            assert_eq!(env.regs, other.regs);
            assert_eq!(&env.bytes[..0xfc], &other.bytes[..0xfc]);
            assert_eq!(&env.bytes[0x100..], &other.bytes[0x100..]);
        }
    }
    Ok(())
}

#[test]
fn compiled_thumb_nonleaf_reuses_private_spill_around_struct_mutations() -> Result<(), String> {
    // arm-none-eabi-gcc -O2 -mcpu=arm7tdmi -mthumb:
    // mutate(object) increments object->state. reuse(object, value) spills object->pointer
    // to a volatile union, writes object->state, calls mutate, loads a byte via the spill,
    // then reuses that slot for value. The union address is never passed to mutate.
    let (callee, units) = lift_fixture(
        Gba,
        THUMB,
        "03 68 07 33 03 60 70 47 10 b5 43 68 82 b0 01 93
         04 23 0c 00 03 60 ff f7 f3 ff 01 9b 01 94 01 98
         1b 79 c0 0f c0 18 02 b0 10 bc 02 bc 08 47",
    )?;
    let caller = Address {
        pc: callee.pc + 8,
        ..callee
    };
    let functions = BTreeMap::from([
        (callee, link_calls(callee, units.clone(), &AAPCS)?),
        (caller, link_calls(caller, units, &AAPCS)?),
    ]);
    let analysis = analyze(&functions, &AAPCS)?;
    assert!(
        analysis
            .calls
            .values()
            .any(|call| call.target == Some(callee))
    );
    let frame = &analysis.frames[&caller];
    let slot = &frame.slots[&(-12, Width::B32)];
    assert_eq!(
        slot.lifetime,
        SlotLifetime::NonEscaping,
        "{}",
        functions[&caller]
    );
    assert_eq!(slot.writes.len(), 2);
    assert_eq!(slot.reads.len(), 2);
    let mut webs = frame
        .scoped
        .iter()
        .filter(|web| web.offset == slot.offset && web.width == slot.width);
    let (Some(pointer), Some(integer), None) = (webs.next(), webs.next(), webs.next()) else {
        panic!(
            "volatile union should have two disjoint webs: {:?}",
            frame.scoped
        );
    };
    for (index, web) in [pointer, integer].into_iter().enumerate() {
        assert_eq!(web.writes, [slot.writes[index]]);
        assert_eq!(web.reads, [slot.reads[index]]);
    }
    let ty = |web| &analysis.types[analysis.scoped_nodes[&(caller, web)].0];
    assert_eq!(
        loaded_field_types(&analysis.types, ty(pointer.web_id), 4, Width::B8).count(),
        1
    );
    assert!(ty(pointer.web_id).tags.contains(&Tag::Pointer));
    assert!(!ty(integer.web_id).tags.contains(&Tag::Pointer));
    let strict =
        recover_with_contract(&functions[&caller], &AAPCS, FrameContract::StrictFlatMemory)?;
    assert_eq!(
        strict.slots[&(-12, Width::B32)].lifetime,
        SlotLifetime::Escaping
    );
    assert_eq!(strict.slots[&(-12, Width::B32)].writes, slot.writes);
    assert!(strict.scoped.is_empty());
    Ok(())
}

fn memory_sites(f: &Function) -> impl Iterator<Item = (Site, &Inst)> {
    f.blocks.iter().enumerate().flat_map(|(block, b)| {
        b.insts.iter().enumerate().filter_map(move |(index, i)| {
            matches!(i.op, Op::ReadMem(_) | Op::WriteMem(_))
                .then_some((Site::Inst(BlockId(block as u32), index), i))
        })
    })
}

#[test]
fn thumb_rom_literal_exposes_global_pointer_and_its_struct_fields() -> Result<(), String> {
    let (entry, units) = lift_fixture(
        Gba,
        THUMB,
        concat!(
            "03 4b ", // ldr r3, [pc, #12]: literal at entry + 0x10
            "1b 68 ", // ldr r3, [r3]: mutable global containing a struct pointer
            "18 88 ", // ldrh r0, [r3]
            "59 88 ", // ldrh r1, [r3, #2]
            "58 80 ", // strh r0, [r3, #2]
            "70 47 ", // bx lr
            "1a 88",  // detached ldrh r2, [r3]: not part of the linked function
        ),
    )?;
    let (l0, provenance) = link_with_provenance(entry, &units)?;
    let reached: BTreeSet<_> = provenance
        .values()
        .flat_map(|bundle| bundle.iter().map(|source| source.address.pc))
        .collect();
    assert_eq!(
        reached,
        (0..12).step_by(2).map(|offset| entry.pc + offset).collect(),
    );
    for (offset, (site, _)) in memory_sites(&l0).enumerate() {
        let bundle = &provenance[&site];
        let [source] = bundle.as_ref() else {
            panic!("expected the original Thumb instruction at {site:?}");
        };
        assert_eq!(source.address.pc, entry.pc + 2 * offset as u64);
        assert!(
            units[&source.address]
                .provenance
                .values()
                .any(|original| std::sync::Arc::ptr_eq(original, bundle))
        );
    }

    let before_funcs = BTreeMap::from([(entry, canonical_body(&l0, &ir_passes::CANONICAL)?)]);
    let l1 = &before_funcs[&entry];
    let literal = entry.pc + 0x10;
    let global = 0x0200_1000u32;
    let after_funcs = BTreeMap::from([(
        entry,
        fold_readonly_memory(l1, &[(literal, &global.to_le_bytes())])?,
    )]);
    let folded = &after_funcs[&entry];
    let before_sites: Vec<_> = memory_sites(l1).collect();
    let after_sites: Vec<_> = memory_sites(folded).collect();
    assert_eq!(after_sites.len(), 5);
    assert!(
        before_sites
            .iter()
            .map(|(_, i)| &i.op)
            .eq(after_sites.iter().map(|(_, i)| &i.op))
    );
    for f in [l1, folded] {
        assert_eq!(
            f.blocks
                .iter()
                .filter(|b| matches!(b.term, Term::IndirectJump { .. }))
                .count(),
            1,
        );
    }

    let before = analyze(&before_funcs, &AAPCS)?;
    assert_eq!(before.constant_accesses.len(), 1);
    let original_literal = &before.constant_accesses[&(entry, before_sites[0].0)];
    assert_eq!(original_literal.address, literal);
    let before_pointer = before.values[&(entry, before_sites[1].1.results[0].id)];
    assert!(
        before.types[original_literal.payload.0][&Field {
            offset: 0,
            width: Width::B32,
            access: AccessKind::Load,
            big_endian: false,
        }]
            .contains(&before_pointer)
    );
    let after = analyze_with_readonly(
        &after_funcs, &AAPCS, 100_000, &BTreeMap::new(), FrameContract::default(),
        &[(literal, &global.to_le_bytes())],
    )?;
    assert_eq!(after.constant_accesses.len(), 1);
    let observed = &after.immutable_literals[&(entry, after_sites[0].0)];
    assert_eq!(observed.address, literal);
    assert_eq!(observed.value.low_u64(), u64::from(global));
    let (site, load) = after_sites[1];
    let access = &after.constant_accesses[&(entry, site)];
    assert_eq!(access.address, u64::from(global));
    assert_eq!(
        access.field,
        Field {
            offset: 0,
            width: Width::B32,
            access: AccessKind::Load,
            big_endian: false,
        }
    );
    assert_eq!(access.payload, after.values[&(entry, load.results[0].id)]);
    let address_ty = &after.types[access.address_node.0];
    assert!(address_ty.tags.contains(&Tag::Pointer));
    assert!(address_ty[&access.field].contains(&access.payload));
    for payload_ty in [
        &before.types[before_pointer.0],
        &after.types[access.payload.0],
    ] {
        assert!(payload_ty.tags.contains(&Tag::Pointer));
        for (offset, kind) in [
            (0, AccessKind::Load),
            (2, AccessKind::Load),
            (2, AccessKind::Store),
        ] {
            assert!(
                payload_ty.field(&Field {
                    offset,
                    width: Width::B16,
                    access: kind,
                    big_endian: false,
                }).is_some(),
                "{payload_ty:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn x86_sysv_recovers_compiled_list_and_spill() -> Result<(), String> {
    check_x86_list_and_spill(X86, false)
}

#[test]
fn x86_sysv_recovers_single_block_under_canonical_address_contract() -> Result<(), String> {
    check_x86_list_and_spill(assume_canonical_memory_and_control_targets(), true)
}

fn check_x86_list_and_spill(lifter: impl Lifter, specialized: bool) -> Result<(), String> {
    let (entry, units) = lift_fixture(lifter, LONG, include_str!("fixtures/recover-x86.hex"))?;
    let (l0, origins) = link_with_origins(entry, &units)?;
    let reached: BTreeSet<_> = origins.into_iter().collect();
    assert!(
        reached.iter().eq(units.keys()),
        "the entire function through RET must link: reached {reached:?}"
    );

    let l1 = optimize(&l0)?;
    if specialized {
        assert_eq!(
            l1.blocks.len(),
            1,
            "no address guards under the host contract"
        );
    }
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
