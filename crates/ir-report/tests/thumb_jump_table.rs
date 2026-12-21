//! A Thumb switch table seen through the analysis and its rendered brief.
use arch_common::{Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use ir_analysis::{
    Analysis, Tag, analyze_with_readonly,
    discover::{Discovery, Limits},
    effects::summarize,
    frame::FrameContract,
    globals::{Globals, StrideKey, aggregate},
    view::IrView,
};
use ir_core::{
    ast::{Binary, BlockId, Function, Op, Operand, Width},
    memory::MemoryContract,
    provenance::{Address, Site},
    text::parse,
};
use ir_passes::{canonical_body, cfg::link, fold_readonly_memory};
use ir_report::{brief, dossier::{Image, Input, Supplements}};
use std::collections::BTreeMap;

fn arm(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn aggregate_aapcs(
    analysis: &Analysis,
    functions: &dyn ir_analysis::body::BodyTable<Function>,
) -> Result<Globals, String> {
    let effects = summarize(functions, analysis, &AAPCS)?;
    Ok(aggregate(analysis, functions, &effects))
}

fn thumb_function(entry: Address, words: &[u16]) -> Result<Function, String> {
    let mut units = BTreeMap::new();
    for (i, &word) in words.iter().enumerate() {
        let address = Address {
            pc: entry.pc + 2 * i as u64,
            ..entry
        };
        let bytes = word.to_le_bytes();
        units.insert(
            address,
            Gba.lift(Window {
                address,
                bytes: &bytes,
            })?,
        );
    }
    canonical_body(&link(entry, &units)?, &ir_passes::CANONICAL)
}

#[test]
fn thumb_jump_table_keeps_the_bounded_biased_selector_and_true_origin() -> Result<(), String> {
    const TABLE: u32 = 0x0806_a538;
    let entry = Address { context: THUMB, pc: 0x0806_a518 };
    let f = thumb_function(entry, &[
        0x3937, // subs r1, #55
        0x2921, // cmp r1, #33
        0xd803, // bhi fallback
        0x0089, // lsls r1, r1, #2
        0x4a01, // ldr r2, [pc, #4]: literal at entry + 16
        0x5850, // ldr r0, [r2, r1]
        0x4700, // bx r0
        0x4770, // fallback: bx lr
    ])?;
    let literal = TABLE.to_le_bytes();
    let readonly: &[(u64, &[u8])] = &[(entry.pc + 16, &literal)];
    let f = fold_readonly_memory(&f, readonly)?;
    let (selector, scaled) = f.blocks.iter().flat_map(|b| &b.insts).find_map(|i| {
        let [Operand::Value(index), Operand::Imm(count)] = i.args.as_slice() else { return None };
        (i.op == Op::Binary(Binary::Shl) && count.low_u64() == 2).then(|| (*index, i.results[0].id))
    }).expect("Thumb scale of the biased selector");
    let (site, load) = f.blocks.iter().enumerate().find_map(|(b, block)| {
        block.insts.iter().enumerate().find_map(|(i, inst)| {
            (matches!(inst.op, Op::ReadMem(_)) && matches!(inst.args[0], Operand::Value(_)))
                .then(|| ((entry, Site::Inst(BlockId(b as u32), i)), inst.results[0].id))
        })
    }).expect("indexed target load");

    // Exercise the printed zero-anchor case as well as the negative selector bias.
    let zero = arm(0x1000);
    let identity = parse("fn @zero_anchor(%index: bv32) -> () {
        entry:
            %ok: bv1 = ule %index, 33:bv32
            br_if %ok, lookup, fallback
        lookup:
            %identity: bv32 = add 0:bv32, %index
            %address: bv32 = add %identity, 0x30050e9:bv32
            %value: bv8 = read_mem[bv8, le, align=1] %address
            ret
        fallback:
            ret
    }")?;
    let mut discovery = Discovery::default();
    for (address, function) in [(entry, f), (zero, identity)] {
        discovery.insert_standalone(address, function, Default::default()).expect("verified fixture");
    }
    let frame = FrameContract::AbiPrivateLocals;
    let analysis = analyze_with_readonly(
        &discovery, &AAPCS, 100_000, &discovery, frame, readonly,
    )?;
    let access = analysis.strided[&site];
    assert_eq!((access.constant_base, access.offset, access.stride), (Some(TABLE.into()), 0, 4));
    assert_eq!(
        (access.index_kind, access.index, access.count_bound),
        (ir_analysis::stride::IndexKind::Value, selector, Some((0, 33)))
    );
    assert_eq!(access.payload, analysis.values[&(entry, load)]);
    for id in [selector, scaled] {
        let ty = &analysis.types[analysis.values[&(entry, id)].0];
        assert!(ty.fields().next().is_none());
        assert!(!ty.tags.contains(&Tag::Pointer));
    }

    let globals = aggregate_aapcs(&analysis, &discovery)?;
    let key = StrideKey { base: TABLE.into(), stride: 4 };
    let table = globals.clusters.iter().find_map(|cluster| cluster.strided.get(&key)).expect("true Thumb table origin");
    let read = &table[&(0, Width::B32)].reads[&site];
    assert_eq!(read.observation, access);
    assert_eq!(read.byte_envelope, Some(u128::from(TABLE)..u128::from(TABLE) + 34 * 4));

    let mut text = Vec::new();
    brief::write(&mut text, &Input {
        module: "Thumb switch regression",
        isa: "gba",
        abi_name: "AAPCS",
        abi: &AAPCS,
        image: Image { readonly_contract: Default::default(), placement: ir_index::ImagePlacement::Unmapped, origin: "offline fixture", digest: None, mappings: &[], readonly },
        discovery: &discovery,
        view: IrView::Canonical,
        functions: &discovery,
        provenance: &discovery,
        analysis: &analysis,
        memory: MemoryContract::Normal,
        frame,
        limits: Limits::default(),
        supplements: Supplements::default(),
    }).map_err(|e| e.to_string())?;
    let text = std::str::from_utf8(&text).map_err(|e| e.to_string())?;
    assert!(text.contains("table origin=0x806a538 stride=+4B"));
    assert!(text.contains("address:bv32 = 0x30050e9+0x0+1*"));
    assert!(!text.contains("address:bv32 = 0x0+"));
    Ok(())
}
