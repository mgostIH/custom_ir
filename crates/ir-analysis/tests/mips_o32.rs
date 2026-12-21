use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Lifter, Window};
use arch_common::registers::mips::MIPS;
use arch_common::abi::O32;
use arch_mips::Vr4300;
use ir_analysis::{
    AccessKind, Field, Tag, analyze,
    effects::{MemoryRegion, RegionBase, Stride, summarize},
    frame::{FrameContract, SlotKind, SlotLifetime, recover, recover_with_contract},
    model::AffineKind,
    stride::AddressArithmetic,
    view::link_calls,
};
use ir_core::{
    ast::{Function, Op, RegId, ValueId, Width},
    provenance::{Address, Provenance},
    text::parse,
};

const ENTRY: Address = Address {
    context: MIPS,
    pc: 0x1000,
};

fn lift(words: &[u32]) -> Result<Function, String> {
    let bytes: Vec<_> = words.iter().flat_map(|w| w.to_be_bytes()).collect();
    let mut units = BTreeMap::new();
    let mut offset = 0;
    while offset < bytes.len() {
        let address = Address {
            pc: ENTRY.pc + offset as u64,
            ..ENTRY
        };
        let unit = Vr4300.lift(Window {
            address,
            bytes: &bytes[offset..],
        })?;
        offset += unit.len;
        units.insert(address, unit);
    }
    link_calls(ENTRY, units, &O32)
}

#[test]
fn o32_fp_cells_are_argument_and_return_lanes() -> Result<(), String> {
    let f0 = arch_common::registers::mips::FPR0;
    let f2 = RegId(f0.0 + 2);
    let f12 = RegId(f0.0 + 12);
    let f14 = RegId(f0.0 + 14);
    let a0 = RegId(4);
    for (words, inputs, result) in [
        // swc1 f14,0(a0); mov.d f0,f12; jr ra; nop
        ([0xe48e_0000, 0x4620_6006, 0x03e0_0008, 0], [a0, f12, f14].as_slice(), f0),
        // mov.d f2,f12; nop; jr ra; nop
        ([0x4620_6086, 0, 0x03e0_0008, 0], [f12].as_slice(), f2),
        // addu v0,a0,a1; nop; jr ra; nop
        ([0x0085_1021, 0, 0x03e0_0008, 0], [a0, RegId(5)].as_slice(), RegId(2)),
    ] {
        let mut body = lift(&words)?;
        let a = analyze(&BTreeMap::from([(ENTRY, body.clone())]), &O32)?;
        let sig = &a.signatures[&ENTRY];
        assert_eq!(sig.inputs.keys().copied().filter(|&r| O32.is_arg_register(r)).collect::<Vec<_>>(), inputs);
        assert_eq!(sig.outputs.keys().copied().filter(|&r| O32.is_result_register(r)).collect::<Vec<_>>(), [result]);
        ir_analysis::l3::cleanup_private(&mut body, &mut Provenance::new(), &O32, &Default::default())?;
        assert!(body.blocks.iter().flat_map(|b| &b.insts)
            .any(|i| matches!(i.op, Op::WriteReg(r, _) if r == result)), "{body}");
    }
    Ok(())
}

#[test]
fn cop1_payload_crosses_a_known_call_without_integer_abi_bindings() -> Result<(), String> {
    let leaf = Address { pc: 8192, ..ENTRY };
    let f12 = RegId(arch_common::registers::mips::FPR0.0 + 12);
    let f0 = arch_common::registers::mips::FPR0;
    let callee = parse(&format!("fn @leaf() -> () {{
        entry:
            %x: bv64 = read_reg[{}, bv64]
            write_reg[{}, bv64] %x
            ret
    }}", f12.0, f0.0))?;
    let caller = parse("fn @caller() -> () {
        entry:
            call 0:bv32, 8192:bv64, resume
        resume:
            ret
    }")?;
    let a = analyze(&BTreeMap::from([(ENTRY, caller), (leaf, callee)]), &O32)?;
    for ports in [&a.signatures[&leaf], &a.signatures[&ENTRY],
        &a.calls[&(ENTRY, ir_core::ast::BlockId(0))].signature] {
        assert_eq!(ports.inputs.keys().copied().collect::<Vec<_>>(), [f12]);
        assert_eq!(ports.outputs.keys().copied().collect::<Vec<_>>(), [f0]);
    }
    Ok(())
}

#[test]
fn cop1_word_transfers_only_demand_retained_bits_when_consumed() -> Result<(), String> {
    let f4 = RegId(arch_common::registers::mips::FPR0.0 + 4);
    let cop = |sub: u32, rt: u32, fs: u32| (0x11 << 26) | (sub << 21) | (rt << 16) | (fs << 11);
    let mtc1_even = cop(4, 4, 4);
    let mtc1_odd = cop(4, 5, 5);
    let lwc1_even = (0x31 << 26) | (4 << 21) | (4 << 16);
    for (writes, read, needs_entry_pair) in [
        (&[mtc1_even][..], cop(0, 2, 4), false),
        (&[mtc1_even][..], cop(0, 2, 5), true),
        (&[mtc1_odd][..], cop(0, 2, 5), false),
        (&[mtc1_odd][..], cop(0, 2, 4), true),
        (&[lwc1_even][..], cop(0, 2, 4), false),
        (&[lwc1_even][..], cop(1, 2, 4), true),
        (&[lwc1_even, mtc1_odd][..], cop(1, 2, 4), false),
    ] {
        let words: Vec<_> = writes.iter().copied().chain([read, 0x03e0_0008, 0]).collect();
        let f = lift(&words)?;
        let fs = BTreeMap::from([(ENTRY, f)]);
        let a = analyze(&fs, &O32)?;
        let signature = &a.signatures[&ENTRY];
        assert_eq!(signature.inputs.contains_key(&f4), needs_entry_pair, "{words:x?}\n{}", fs[&ENTRY]);
        assert!(signature.inputs.contains_key(&RegId(if writes[0] == mtc1_odd { 5 } else { 4 })));
        assert!(signature.outputs.contains_key(&f4));
    }
    Ok(())
}

#[test]
fn cop1_word_transfer_flushed_after_alignment_branch_is_not_an_input() -> Result<(), String> {
    let f = lift(&[
        0xc4a4_0000, // lwc1 f4, 0(a1)
        0xe484_0000, // swc1 f4, 0(a0)
        0x03e0_0008, // jr ra
        0,
    ])?;
    let fs = BTreeMap::from([(ENTRY, f)]);
    let analysis = analyze(&fs, &O32)?;
    let f4 = RegId(arch_common::registers::mips::FPR0.0 + 4);
    assert!(!analysis.signatures[&ENTRY].inputs.contains_key(&f4), "{}", fs[&ENTRY]);
    assert!(analysis.closed_writes[&ENTRY].contains(&f4));
    let effects = summarize(&fs, &analysis, &O32)?;
    assert!(effects[&ENTRY].raw_register_inputs.contains(&f4));
    assert!(effects[&ENTRY].trap);
    Ok(())
}

#[test]
fn cross_block_splice_requires_an_unchanged_snapshot_on_every_path() -> Result<(), String> {
    for (intervening, expected) in [
        ("", false),
        ("write_reg[39, bv64] %cell", false),
        ("write_reg[39, bv64] 0:bv64", true),
        ("barrier[fence]", true),
    ] {
        let f = parse(&format!("fn @snapshot(%cond: bv1) -> () {{
            entry:
                %old: bv64 = read_reg[39, bv64]
                %hi: bv32 = extract[32, bv32] %old
                %cell: bv64 = concat %hi, 1:bv32
                br_if %cond, bypass, other
            bypass:
                jump commit
            other:
                {intervening}
                jump commit
            commit:
                write_reg[39, bv64] %cell
                ret
        }}"))?;
        let a = analyze(&BTreeMap::from([(ENTRY, f)]), &O32)?;
        assert_eq!(a.signatures[&ENTRY].inputs.contains_key(&RegId(39)), expected, "{intervening}");
    }
    Ok(())
}

#[test]
fn cop1_join_demands_only_the_bits_consumed_after_the_join() -> Result<(), String> {
    for (lo, expected) in [(0, false), (32, true)] {
        let f = parse(&format!("fn @snapshot(%cond: bv1) -> (bv32) {{
            entry:
                %old: bv64 = read_reg[39, bv64]
                %hi: bv32 = extract[32, bv32] %old
                %cell: bv64 = concat %hi, 1:bv32
                write_reg[39, bv64] %cell
                br_if %cond, join(%cell), join(0:bv64)
            join(%arg: bv64):
                %word: bv32 = extract[{lo}, bv32] %arg
                ret %word
        }}"))?;
        let a = analyze(&BTreeMap::from([(ENTRY, f)]), &O32)?;
        assert_eq!(a.signatures[&ENTRY].inputs.contains_key(&RegId(39)), expected, "extract at {lo}");
    }
    Ok(())
}

#[test]
fn cop1_splice_does_not_hide_a_reused_snapshot() -> Result<(), String> {
    for (between, observe) in [
        ("write_reg[39, bv64] 0:bv64", ""),
        ("", "write_reg[2, bv64] %old"),
    ] {
        let f = parse(&format!("fn @snapshot() -> () {{
            entry:
                %old: bv64 = read_reg[39, bv64]
                %hi: bv32 = extract[32, bv32] %old
                {between}
                %cell: bv64 = concat %hi, 1:bv32
                write_reg[39, bv64] %cell
                {observe}
                ret
        }}"))?;
        let a = analyze(&BTreeMap::from([(ENTRY, f)]), &O32)?;
        assert!(a.signatures[&ENTRY].inputs.contains_key(&RegId(39)));
    }
    Ok(())
}

#[test]
fn o32_word_restore_is_not_full_register_preservation() -> Result<(), String> {
    for (store, load, full_restore) in [
        (0xafb0_0008, 0x8fb0_0008, false), // sw/lw s0, 8(sp)
        (0xffb0_0008, 0xdfb0_0008, true),  // sd/ld s0, 8(sp)
    ] {
        let f = lift(&[
            0x27bd_fff0, // addiu sp, sp, -16
            store,
            0x2410_0001, // addiu s0, zero, 1
            load,
            0x03e0_0008, // jr ra
            0x27bd_0010, // addiu sp, sp, 16 (delay slot)
        ])?;
        let a = analyze(&BTreeMap::from([(ENTRY, f)]), &O32)?;
        let s0 = RegId(16);
        assert!(!a.frames[&ENTRY].machine_returns.is_empty());
        assert_eq!(a.frames[&ENTRY].preserved_registers.contains(&s0), full_restore);
        assert_eq!(a.signatures[&ENTRY].outputs.contains_key(&s0), !full_restore);
    }
    Ok(())
}

#[test]
fn callee_word_write_is_not_a_full_pair_kill() -> Result<(), String> {
    let f4 = RegId(39);
    let leaf = Address { pc: 8192, ..ENTRY };
    let callee = parse("fn @callee() -> () {
        entry:
            %old: bv64 = read_reg[39, bv64]
            %high: bv32 = extract[32, bv32] %old
            %new: bv64 = concat %high, 0:bv32
            write_reg[39, bv64] %new
            ret
    }")?;
    let caller = parse("fn @caller() -> (bv32) {
        entry:
            call 0:bv32, 8192:bv64, next
        next:
            %cell: bv64 = read_reg[39, bv64]
            %high: bv32 = extract[32, bv32] %cell
            ret %high
    }")?;
    let a = analyze(&BTreeMap::from([(ENTRY, caller), (leaf, callee)]), &O32)?;
    assert!(!a.signatures[&leaf].inputs.contains_key(&f4));
    assert!(a.closed_writes[&leaf].contains(&f4));
    assert!(a.signatures[&ENTRY].inputs.contains_key(&f4));
    Ok(())
}

fn word_region(base: RegionBase, offset: i64, outer_offset: i64) -> MemoryRegion {
    MemoryRegion {
        base,
        offset,
        arithmetic: AddressArithmetic::SignExtended {
            word: Width::B32,
            outer_offset,
        },
        address_width: Width::B64,
        width: Width::B32,
        stride: None,
    }
}

#[test]
fn lifted_addiu_recovers_frame_pointer_and_argument_field() -> Result<(), String> {
    let f = lift(&[
        0x27bd_ffe0, // addiu sp, sp, -32
        0x27be_0000, // addiu fp, sp, 0
        0xafc5_0018, // sw a1, 24(fp)
        0x8fa2_0018, // lw v0, 24(sp)
        0x2488_000c, // addiu t0, a0, 12
        0x8d03_0004, // lw v1, 4(t0)
        0x27bd_0020, // addiu sp, sp, 32
        0x03e0_0008, // jr ra
        0,
    ])?;
    let strict = recover_with_contract(&f, &O32, FrameContract::StrictFlatMemory)?;
    assert!(strict.slots.is_empty());

    let functions = BTreeMap::from([(ENTRY, f)]);
    let a = analyze(&functions, &O32)?;
    let frame = &a.frames[&ENTRY];
    let slot = &frame.slots[&(-8, Width::B32)];
    assert_eq!(frame.slots.len(), 1);
    assert_eq!(slot.kind, SlotKind::Local);
    assert_eq!(slot.lifetime, SlotLifetime::NonEscaping);
    assert_eq!(frame.scoped.len(), 1);
    assert_eq!(frame.scoped[0].writes, slot.writes);
    assert_eq!(frame.scoped[0].reads, slot.reads);

    let a0 = a.signatures[&ENTRY].inputs[&RegId(4)];
    let field = Field {
        access: AccessKind::Load,
        offset: 16,
        width: Width::B32,
        big_endian: true,
    };
    use ir_analysis::solve::{FieldView, solve_view};
    assert!(a.types[a0.0].field(&field).is_none());
    assert!(solve_view(&a.constraints, FieldView::Observed)?[a0.0].field(&field).is_none());
    assert!(solve_view(&a.constraints, FieldView::RelatedCandidate)?[a0.0].field(&field).is_some());
    assert!(
        a.constraints
            .affines
            .iter()
            .any(|a| { a.kind == AffineKind::AbiWord && a.delta == 12 && a.width == Width::B32 })
    );

    let effects = summarize(&functions, &a, &O32)?;
    let summary = &effects[&ENTRY];
    let stack = word_region(RegionBase::Stack, -32, 24);
    assert_eq!(
        summary.memory_reads,
        BTreeSet::from([stack, word_region(RegionBase::Register(RegId(4)), 12, 4)])
    );
    assert_eq!(summary.memory_writes, BTreeSet::from([stack]));
    assert!(!summary.unknown_memory_read && !summary.unknown_memory_write);
    Ok(())
}

#[test]
fn outgoing_o32_home_area_is_not_a_private_local() -> Result<(), String> {
    let f = parse(
        "fn @home() -> () {
        entry:
            %sp: bv64 = read_reg[29, bv64]
            %low: bv32 = trunc[bv32] %sp
            %allocated: bv32 = sub %low, 32:bv32
            %base: bv64 = sext[bv64] %allocated
            write_reg[29, bv64] %base
            %partial: bv64 = add %base, 12:bv64
            %local: bv64 = add %base, 16:bv64
            write_mem[bv32, be, align=4] %base, 1:bv32
            write_mem[bv32, be, align=4] %partial, 2:bv32
            write_mem[bv32, be, align=4] %local, 3:bv32
            call 0:bv32, 8192:bv64, resume
        resume:
            %a: bv32 = read_mem[bv32, be, align=4] %base
            %b: bv32 = read_mem[bv32, be, align=4] %partial
            %c: bv32 = read_mem[bv32, be, align=4] %local
            ret
        }",
    )?;
    let frame = recover(&f, &O32)?;
    for offset in [-32, -20] {
        assert_eq!(
            frame.slots[&(offset, Width::B32)].lifetime,
            SlotLifetime::Escaping
        );
    }
    assert_eq!(
        frame.slots[&(-16, Width::B32)].lifetime,
        SlotLifetime::NonEscaping
    );
    assert_eq!(frame.scoped.len(), 1);
    assert_eq!(frame.scoped[0].offset, -16);
    Ok(())
}

#[test]
fn lifted_scaled_index_preserves_the_outer_memory_displacement() -> Result<(), String> {
    let f = lift(&[
        0x0005_4080, // sll t0, a1, 2
        0x0088_4821, // addu t1, a0, t0
        0x8d22_000c, // lw v0, 12(t1)
        0x03e0_0008, // jr ra
        0,
    ])?;
    let functions = BTreeMap::from([(ENTRY, f)]);
    let a = analyze(&functions, &O32)?;
    assert_eq!(a.strided.len(), 1, "{:?}", a.strided);
    let access = a.strided.values().next().expect("one indexed access");
    assert_eq!(access.stride, 4);
    assert_eq!(access.offset, 0);
    assert_eq!(access.field.offset, 12);
    assert_eq!(
        access.arithmetic,
        AddressArithmetic::SignExtended {
            word: Width::B32,
            outer_offset: 12,
        }
    );
    assert!(a.types[access.base.0].tags.contains(&Tag::Pointer));

    let effects = summarize(&functions, &a, &O32)?;
    assert!(!effects[&ENTRY].unknown_memory_read);
    assert_eq!(
        effects[&ENTRY].memory_reads,
        BTreeSet::from([MemoryRegion {
            stride: Some(Stride {
                step: 4,
                index_bounds: None,
            }),
            ..word_region(RegionBase::Register(RegId(4)), 0, 12)
        }])
    );
    Ok(())
}

#[test]
fn native_and_word_addresses_distinguish_the_word_sign_boundary() -> Result<(), String> {
    let f = parse(
        "fn @boundary() -> () {
        entry:
            %word: bv32 = add 0x7ffffffc:bv32, 4:bv32
            %word_address: bv64 = sext[bv64] %word
            %native_address: bv64 = add 0x7ffffffc:bv64, 4:bv64
            %a: bv8 = read_mem[bv8, be, align=1] %word_address
            %b: bv8 = read_mem[bv8, be, align=1] %native_address
            ret
        }",
    )?;
    let functions = BTreeMap::from([(ENTRY, f)]);
    let a = analyze(&functions, &O32)?;
    let effects = summarize(&functions, &a, &O32)?;
    let reads = &effects[&ENTRY].memory_reads;
    assert!(!effects[&ENTRY].unknown_memory_read);
    assert_eq!(
        reads
            .iter()
            .map(|region| region.base)
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([
            RegionBase::Global(0x0000_0000_8000_0000),
            RegionBase::Global(0xffff_ffff_8000_0000),
        ])
    );
    Ok(())
}

#[test]
fn tagged_b64_root_does_not_inherit_the_low_word_pointer_shape() -> Result<(), String> {
    let f = parse(
        "fn @tagged(%0: bv64) -> () {
        entry:
            %1: bv64 = and %0, 0xffffffff:bv64
            %2: bv64 = or %1, 0x100000000:bv64
            %3: bv32 = trunc[bv32] %2
            %4: bv32 = add %3, 8:bv32
            %5: bv64 = sext[bv64] %4
            %6: bv8 = read_mem[bv8, be, align=1] %5
            ret
        }",
    )?;
    let a = analyze(&BTreeMap::from([(ENTRY, f)]), &O32)?;
    let tagged = a.values[&(ENTRY, ValueId(2))];
    let word = a.values[&(ENTRY, ValueId(3))];
    assert!(!a.types[tagged.0].tags.contains(&Tag::Pointer));
    assert!(a.types[tagged.0].fields().next().is_none());
    let field = Field {
        access: AccessKind::Load,
        offset: 8,
        width: Width::B8,
        big_endian: false,
    };
    use ir_analysis::solve::{FieldView, solve_view};
    assert!(a.types[word.0].field(&field).is_none());
    for view in [FieldView::Observed, FieldView::RelatedCandidate] {
        let types = solve_view(&a.constraints, view)?;
        assert!(types[tagged.0].fields().next().is_none());
        assert_eq!(types[word.0].field(&field).is_some(), view == FieldView::RelatedCandidate);
    }
    Ok(())
}

#[test]
fn zero_extended_sp_is_not_a_canonical_stack_address() -> Result<(), String> {
    let f = parse(
        "fn @wrong_width() -> () {
        entry:
            %sp: bv64 = read_reg[29, bv64]
            %low: bv32 = trunc[bv32] %sp
            %adjusted: bv32 = sub %low, 8:bv32
            %bad: bv64 = zext[bv64] %adjusted
            %load: bv32 = read_mem[bv32, be, align=4] %bad
            ret
        }",
    )?;
    assert!(recover(&f, &O32)?.slots.is_empty());
    let functions = BTreeMap::from([(ENTRY, f)]);
    let effects = summarize(&functions, &analyze(&functions, &O32)?, &O32)?;
    assert!(effects[&ENTRY].unknown_memory_read);
    assert!(effects[&ENTRY].memory_reads.is_empty());
    Ok(())
}

#[test]
fn wider_native_offset_does_not_wrap_to_a_private_word_slot() -> Result<(), String> {
    let f = parse(
        "fn @shadow() -> () {
        entry:
            %sp: bv64 = read_reg[29, bv64]
            %low: bv32 = trunc[bv32] %sp
            %adjusted: bv32 = sub %low, 8:bv32
            %local: bv64 = sext[bv64] %adjusted
            %shadow: bv64 = add %local, 0x100000000:bv64
            write_mem[bv32, be, align=4] %local, 1:bv32
            write_mem[bv32, be, align=4] %shadow, 2:bv32
            ret
        }",
    )?;
    let frame = recover(&f, &O32)?;
    assert_eq!(frame.slots.len(), 1);
    let local = &frame.slots[&(-8, Width::B32)];
    assert_eq!(local.writes.len(), 1);
    assert_eq!(local.lifetime, SlotLifetime::Escaping);
    assert!(frame.scoped.is_empty());

    let functions = BTreeMap::from([(ENTRY, f)]);
    let effects = summarize(&functions, &analyze(&functions, &O32)?, &O32)?;
    assert!(!effects[&ENTRY].unknown_memory_write);
    assert_eq!(
        effects[&ENTRY].memory_writes,
        BTreeSet::from([
            word_region(RegionBase::Stack, -8, 0),
            word_region(RegionBase::Stack, -8, 0x1_0000_0000),
        ])
    );
    Ok(())
}

#[test]
fn entry_sp_alignment_proves_the_lifted_word_access_always_traps() -> Result<(), String> {
    let f = lift(&[
        0x27a8_fffa, // addiu t0, sp, -6
        0x8d02_0000, // lw v0, 0(t0)
        0x03e0_0008, // jr ra
        0,
    ])?;
    assert!(recover(&f, &O32)?.slots.is_empty());
    Ok(())
}

/// Review regression: a `jalr ra` through a bounded read-only table is a computed call
/// whose statically proved targets are discovered as independent callees (not local
/// branches), each with exhaustive table evidence at the call.
#[test]
fn computed_call_table_targets_are_discovered_as_callees() -> Result<(), String> {
    use ir_analysis::discover::{DiagnosticKind, EdgeEvidence, Limits, discover};

    let entry = Address { context: MIPS, pc: 0xffff_ffff_8000_0400 };
    let callees = [0xffff_ffff_8000_0600u64, 0xffff_ffff_8000_0700];
    let words = |words: &[u32]| words.iter().flat_map(|w| w.to_be_bytes()).collect::<Vec<u8>>();
    let caller = words(&[
        0x3084_0001, // andi a0, a0, 1
        0x0004_2080, // sll a0, a0, 2
        0x3c09_8000, // lui t1, 0x8000
        0x0124_4821, // addu t1, t1, a0
        0x8d39_1028, // lw t9, 0x1028(t1)
        0x0320_f809, // jalr ra, t9
        0x2419_0000, // addiu t9, zero, 0 (delay slot)
        0x03e0_0008, // jr ra
        0,
    ]);
    let leaf = words(&[0x03e0_0008, 0]); // jr ra; nop
    let table = words(&[0x8000_0600, 0x8000_0700]);
    let image: Vec<(u64, &[u8])> = vec![(entry.pc, &caller), (callees[0], &leaf), (callees[1], &leaf), (0xffff_ffff_8000_1028, &table)];
    let decode = |at: Address| -> Result<Option<arch_common::Lifted>, String> {
        let Some(&(base, bytes)) = image.iter().find(|(base, bytes)| at.pc >= *base && at.pc < base + bytes.len() as u64) else {
            return Ok(None);
        };
        Vr4300.lift(Window { address: at, bytes: &bytes[(at.pc - base) as usize..] }).map(Some)
    };
    let found = discover(&[entry], &O32, &image, Limits::default(), decode, None)?;
    for &callee in &callees {
        let callee = Address { context: MIPS, pc: callee };
        assert!(found.bodies.contains_key(&callee), "callee {callee:?} discovered");
        assert!(found.edges().iter().any(|e| e.function == entry && e.target == callee
            && e.evidence == EdgeEvidence::RomStatic { exhaustive: true }), "{:?}", found.edges());
    }
    let caller_body = found.bodies[&entry].function();
    assert!(!caller_body.blocks.iter().any(|b| matches!(b.term, ir_core::ast::Term::IndirectJump { target: ir_core::ast::Operand::Imm(ref t), .. } if callees.contains(&t.low_u64()))), "no local branch to a callee");
    // The call (at +0x14) is closed; the caller's own `jr ra` after it is not a proved
    // return, since the link overwrote `ra`.
    let call = Address { pc: entry.pc + 0x14, ..entry };
    assert!(!found.graph.diagnostics.iter().any(|d| d.source == call && d.kind == DiagnosticKind::ResidualIndirect), "{:?}", found.graph.diagnostics);
    // M5 review regression: an observed callee at the resume address (the call's own
    // source PC also labels the synthetic resume) does not unlink the resume.
    let source = found.edges().iter().find(|e| e.evidence == EdgeEvidence::RomStatic { exhaustive: true })
        .map(|e| e.source).ok_or("no static call edge")?;
    let resume = Address { pc: entry.pc + 0x1c, ..entry };
    let mut observed = ir_analysis::discover::ObservedTargets::default();
    observed.insert(source, resume, ir_analysis::discover::ObservedTargetKind::ExternalEntry);
    let found = ir_analysis::discover::discover_with_observed(&[entry], &O32, &image, Limits::default(), decode, None, &observed)?;
    assert!(!found.graph.diagnostics.iter().any(|d| d.source == source && d.kind == DiagnosticKind::ResidualIndirect), "{:?}", found.graph.diagnostics);
    let unlinked = found.bodies[&entry].function().blocks.iter().any(|b| matches!(&b.term,
        ir_core::ast::Term::IndirectJump { target: ir_core::ast::Operand::Imm(t), .. } if t.low_u64() == resume.pc));
    assert!(!unlinked, "the resume stays linked locally");
    Ok(())
}
