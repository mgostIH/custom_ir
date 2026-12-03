use arch_common::{Lifter, Window};
use arch_gba::{AAPCS, ARM, Gba, THUMB};
use ir_analysis::{
    Analysis, Tag, analyze, analyze_with_readonly, brief,
    discover::{Discovery, Limits},
    dossier::{Image, Input, IrView, Supplements},
    effects::summarize,
    frame::FrameContract,
    globals::{CellKey, Globals, Payload, StrideKey, aggregate},
};
use ir_core::{
    ast::{Binary, BlockId, Function, Op, Operand, Width},
    memory::MemoryContract,
    provenance::{Address, Site},
    text::parse,
};
use ir_passes::{canonicalize, cfg::link, fold_readonly_memory};
use std::collections::BTreeMap;

fn arm(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn site(function: Address, index: usize) -> (Address, Site) {
    (function, Site::Inst(BlockId(0), index))
}

fn aggregate_aapcs(
    analysis: &Analysis,
    functions: &BTreeMap<Address, Function>,
) -> Result<Globals, String> {
    let effects = summarize(functions, analysis, &AAPCS)?;
    Ok(aggregate(analysis, functions, &effects))
}

#[test]
fn direct_accesses_cluster_across_functions_without_claiming_gap_bytes() -> Result<(), String> {
    let (a, b, c) = (arm(0x1000), arm(0x1100), arm(0x1200));
    let functions = BTreeMap::from([
        (
            a,
            parse(
                "fn @first() -> bv32 {
            entry:
                %word: bv32 = read_mem[bv32, le, align=4] 8192:bv32
                ret %word
        }",
            )?,
        ),
        (
            b,
            parse(
                "fn @second(%word: bv32) -> bv16 {
            entry:
                %base: bv32 = const 8192
                %adjacent: bv32 = add %base, 4:bv32
                write_mem[bv32, le, align=4] %adjacent, %word
                %distance: bv32 = shl 1:bv32, 5:bv32
                %far: bv32 = add %base, %distance
                %half: bv16 = read_mem[bv16, le, align=2] %far
                ret %half
        }",
            )?,
        ),
        (
            c,
            parse(
                "fn @in_the_gap() -> bv32 {
            entry:
                %word: bv32 = read_mem[bv32, le, align=4] 8208:bv32
                ret %word
        }",
            )?,
        ),
    ]);
    let analysis = analyze(&functions, &AAPCS)?;
    let globals = aggregate_aapcs(&analysis, &functions)?;
    assert_eq!(globals.clusters.len(), 2);
    let first = &globals.clusters[0];
    assert_eq!(first.direct_bytes, [8192..8200, 8224..8226]);
    let direct = &first.direct[&(8192, Width::B32)].reads[&site(a, 0)];
    assert_eq!(direct.anchor, None);
    let store = &first.direct[&(8196, Width::B32)].writes[&site(b, 2)];
    assert_eq!(store.anchor, Some(8192));
    assert_eq!(
        store.payload,
        Payload::Node(analysis.signatures[&b].params[0])
    );
    assert_eq!(
        first.direct[&(8224, Width::B16)].reads[&site(b, 5)].anchor,
        Some(8192)
    );
    assert_eq!(
        globals.clusters[1].direct_bytes.as_slice(),
        std::slice::from_ref(&(8208..8212))
    );
    assert!(globals.pointer_cells.is_empty());
    Ok(())
}

#[test]
fn constant_strides_preserve_site_bounds_without_joining_the_envelope() -> Result<(), String> {
    let (a, b, c) = (arm(0x1000), arm(0x1100), arm(0x1200));
    let functions = BTreeMap::from([
        (
            a,
            parse(
                "fn @read_table(%i: bv32) -> () {
            entry:
                %in: bv1 = ult %i, 4:bv32
                br_if %in, inside, outside
            inside:
                %step: bv32 = shl %i, 3:bv32
                %addr: bv32 = add 8192:bv32, %step
                %byte: bv8 = read_mem[bv8, le, align=1] %addr
                ret
            outside:
                ret
        }",
            )?,
        ),
        (
            b,
            parse(
                "fn @write_table(%j: bv32) -> () {
            entry:
                %in: bv1 = ult %j, 2:bv32
                br_if %in, inside, outside
            inside:
                %step: bv32 = shl %j, 3:bv32
                %addr: bv32 = add 8192:bv32, %step
                write_mem[bv8, le, align=1] %addr, 42:bv8
                ret
            outside:
                ret
        }",
            )?,
        ),
        (
            c,
            parse(
                "fn @fixed() -> () {
            entry:
                %base: bv8 = read_mem[bv8, le, align=1] 8192:bv32
                %gap: bv8 = read_mem[bv8, le, align=1] 8196:bv32
                ret
        }",
            )?,
        ),
    ]);
    let analysis = analyze(&functions, &AAPCS)?;
    let globals = aggregate_aapcs(&analysis, &functions)?;
    assert_eq!(globals.clusters.len(), 2);
    let table = &globals.clusters[0];
    let key = StrideKey {
        base: 8192,
        stride: 8,
    };
    let accesses = &table.strided[&key][&(0, Width::B8)];
    let load_site = (a, Site::Inst(BlockId(1), 2));
    let write_site = (b, Site::Inst(BlockId(1), 2));
    let load = &accesses.reads[&load_site];
    let store = &accesses.writes[&write_site];
    assert_eq!(load.observation, analysis.strided[&load_site]);
    assert_eq!(load.observation.count_bound, Some((0, 3)));
    assert_eq!(load.byte_envelope, Some(8192..8217));
    assert_eq!(store.observation, analysis.strided[&write_site]);
    assert_eq!(store.observation.count_bound, Some((0, 1)));
    assert_eq!(store.byte_envelope, Some(8192..8201));
    assert_eq!(
        table.direct_bytes.as_slice(),
        std::slice::from_ref(&(8192..8193))
    );
    assert_eq!(
        globals.clusters[1].direct_bytes.as_slice(),
        std::slice::from_ref(&(8196..8197))
    );
    Ok(())
}

#[test]
fn unit_stride_requires_an_absolute_base_and_leaves_pointer_offsets_intact() -> Result<(), String> {
    let a = arm(0x1000);
    let f = parse("fn @battler_and_container() -> () {
        entry:
            %battler: bv8 = read_mem[bv8, le, align=1] 0x02000000:bv32
            %index: bv32 = zext[bv32] %battler
            %cursor: bv32 = add 0x02000101:bv32, %index
            %adjust: bv32 = sub %cursor, 1:bv32
            %selected: bv8 = read_mem[bv8, le, align=1] %adjust
            %p: bv32 = read_mem[bv32, le, align=4] 0x03000000:bv32
            %shifted: bv32 = add %p, 0x2000000:bv32
            %other: bv8 = read_mem[bv8, le, align=1] %shifted
            %low: bv1 = ult %p, 4:bv32
            br_if %low, inside, outside
        inside:
            %container: bv32 = sub %p, 8:bv32
            %field: bv16 = read_mem[bv16, le, align=2] %container
            ret
        outside:
            ret
    }")?;
    let index = f.blocks[0].insts[1].results[0].id;
    let functions = BTreeMap::from([(a, f)]);
    let analysis = analyze(&functions, &AAPCS)?;
    let indexed = analysis.strided[&site(a, 4)];
    assert_eq!(indexed.index, index);
    assert_eq!((indexed.constant_base, indexed.offset, indexed.stride), (Some(0x02000101), -1, 1));
    assert_eq!(indexed.count_bound, Some((0, 255)));
    assert_eq!(analysis.strided.len(), 1);
    let scalar = analysis.values[&(a, index)];
    assert!(!analysis.types[scalar.0].tags.contains(&Tag::Pointer));
    assert!(!analysis.constraints.affines.iter().any(|edge| edge.base == scalar));

    let globals = aggregate_aapcs(&analysis, &functions)?;
    let key = StrideKey { base: 0x02000100, stride: 1 };
    let table = globals.clusters.iter().find_map(|cluster| cluster.strided.get(&key)).expect("byte table");
    let read = &table[&(0, Width::B8)].reads[&site(a, 4)];
    assert_eq!(read.observation, indexed);
    assert_eq!(read.byte_envelope, Some(0x02000100..0x02000200));
    let cell = &globals.pointer_cells[&CellKey { address: 0x03000000, width: Width::B32 }];
    assert!(cell.fields[&(-8, Width::B16)].reads.contains_key(&(a, Site::Inst(BlockId(1), 1))));
    assert!(cell.fields[&(0x02000000, Width::B8)].reads.contains_key(&site(a, 7)));
    assert!(cell.strided.is_empty());
    Ok(())
}

#[test]
fn pointer_cells_do_not_inherit_ambiguous_shape_evidence_or_cap_sites() -> Result<(), String> {
    let a = arm(0x1000);
    let functions = BTreeMap::from([(
        a,
        parse(
            "fn @mixed(%choice: bv1, %byte: bv8) -> () {
        entry:
            %p: bv32 = read_mem[bv32, le, align=4] 8192:bv32
            %q: bv32 = read_mem[bv32, le, align=4] 8196:bv32
            %p2: bv32 = read_mem[bv32, le, align=4] 8192:bv32
            %same: bv32 = select %choice, %p, %p2
            %p_field: bv32 = add %same, 8:bv32
            write_mem[bv8, le, align=1] %p_field, %byte
            write_mem[bv8, le, align=1] %p_field, %byte
            write_mem[bv8, le, align=1] %p_field, %byte
            write_mem[bv8, le, align=1] %p_field, %byte
            write_mem[bv8, le, align=1] %p_field, %byte
            write_mem[bv8, le, align=1] %p_field, 1:bv8
            %q_field: bv32 = sub %q, 2:bv32
            %half: bv16 = read_mem[bv16, le, align=2] %q_field
            %either: bv32 = select %choice, %p, %q
            %ambiguous: bv32 = read_mem[bv32, le, align=4] %either
            ret
    }",
        )?,
    )]);
    let analysis = analyze(&functions, &AAPCS)?;
    let globals = aggregate_aapcs(&analysis, &functions)?;
    assert_eq!(
        globals.clusters.len(),
        1,
        "adjacent cell bytes may share a cluster"
    );
    assert_eq!(
        globals.pointer_cells.len(),
        2,
        "cell targets remain separate"
    );
    let p = &globals.pointer_cells[&CellKey {
        address: 8192,
        width: Width::B32,
    }];
    let q = &globals.pointer_cells[&CellKey {
        address: 8196,
        width: Width::B32,
    }];
    assert_eq!(
        p.loads.keys().copied().collect::<Vec<_>>(),
        [site(a, 0), site(a, 2)]
    );
    assert_eq!(q.loads.keys().copied().collect::<Vec<_>>(), [site(a, 1)]);
    assert_eq!(p.fields.len(), 1);
    let writes = &p.fields[&(8, Width::B8)].writes;
    assert_eq!(writes.len(), 6);
    let expected = Payload::Node(analysis.signatures[&a].params[1]);
    for i in 5..10 {
        assert_eq!(writes[&site(a, i)], expected);
    }
    let Payload::Immediate(bits) = &writes[&site(a, 10)] else {
        panic!("expected a literal write payload");
    };
    assert_eq!((bits.width(), bits.low_u64()), (Width::B8, 1));
    assert_eq!(q.fields.len(), 1);
    assert!(q.fields[&(-2, Width::B16)].reads.contains_key(&site(a, 12)));
    Ok(())
}

#[test]
fn indexed_pointer_fields_keep_both_the_cell_offset_and_local_expression() -> Result<(), String> {
    let a = arm(0x1000);
    let f = parse(
        "fn @indexed(%i: bv32, %choice: bv1) -> () {
            entry:
                %p: bv32 = read_mem[bv32, le, align=4] 8192:bv32
                %adjusted: bv32 = add %p, 12:bv32
                %base: bv32 = select %choice, %adjusted, %adjusted
                %scale: bv32 = shl %i, 3:bv32
                %addr: bv32 = add %base, %scale
                %field: bv32 = add %addr, 2:bv32
                write_mem[bv16, le, align=2] %field, 5:bv16
                ret
        }",
    )?;
    let functions = BTreeMap::from([(a, f)]);
    let analysis = analyze(&functions, &AAPCS)?;
    let globals = aggregate_aapcs(&analysis, &functions)?;
    let key = CellKey {
        address: 8192,
        width: Width::B32,
    };
    let cell = &globals.pointer_cells[&key];
    let write = cell.strided[&8][&(14, Width::B16)].writes[&site(a, 6)];
    assert_eq!(write.offset, 2);
    assert_eq!(write, analysis.strided[&site(a, 6)]);
    assert!(cell.fields.is_empty());
    Ok(())
}

#[test]
fn scoped_stack_web_is_not_a_proven_pointer_copy() -> Result<(), String> {
    let a = arm(0x1000);
    let f = parse(
        "fn @maybe_spill(%condition: bv1) -> (bv1, bv8) {
            entry:
                %pointer: bv32 = read_mem[bv32, le, align=4] 8192:bv32
                %sp: bv32 = read_reg[13, bv32]
                %slot: bv32 = sub %sp, 16:bv32
                write_reg[13, bv32] %slot
                %before: bv32 = read_mem[bv32, le, align=4] %slot
                %negative: bv1 = slt %before, 0:bv32
                br_if %condition, spill, skip
            spill:
                write_mem[bv32, be, align=4] %slot, %pointer
                jump join
            skip:
                jump join
            join:
                %joined: bv32 = read_mem[bv32, le, align=4] %slot
                %byte: bv8 = read_mem[bv8, le, align=1] %joined
                ret %negative, %byte
        }",
    )?;
    let functions = BTreeMap::from([(a, f)]);
    let analysis = analyze(&functions, &AAPCS)?;
    assert_eq!(analysis.scoped_nodes.len(), 1);
    let globals = aggregate_aapcs(&analysis, &functions)?;
    assert!(globals.pointer_cells.is_empty());
    Ok(())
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
    canonicalize(&link(entry, &units)?)
}

#[test]
fn thumb_byte_index_can_use_a_readonly_base_without_rewriting_the_read() -> Result<(), String> {
    let entry = Address { context: THUMB, pc: 0x0800_1000 };
    let f = thumb_function(entry, &[
        0x7808, // ldrb r0, [r1]
        0x4a02, // ldr r2, [pc, #8] at 0x08001002, literal at 0x0800100c
        0x1810, // adds r0, r2, r0
        0x7800, // ldrb r0, [r0]
        0x4770, // bx lr
    ])?;
    let functions = BTreeMap::from([(entry, f)]);
    let base = 0x0200_4100u32;
    let bytes = base.to_le_bytes();
    let readonly: &[(u64, &[u8])] = &[(entry.pc + 12, &bytes)];
    let plain = analyze(&functions, &AAPCS)?;
    assert!(plain.strided.is_empty(), "the literal read must actually supply an exact value");
    let analysis = analyze_with_readonly(
        &functions, &AAPCS, 100_000, &BTreeMap::new(), FrameContract::AbiPrivateLocals, readonly,
    )?;
    assert_eq!(analysis.immutable_literals.len(), 1);
    let globals = aggregate_aapcs(&analysis, &functions)?;
    let key = StrideKey { base: u64::from(base), stride: 1 };
    let table = globals.clusters.iter().find_map(|cluster| cluster.strided.get(&key)).expect("absolute byte table");
    let (location, read) = table[&(0, Width::B8)].reads.first_key_value().expect("byte lookup");
    assert_eq!(read.observation, analysis.strided[location]);
    assert_eq!(read.observation.count_bound, Some((0, 255)));
    assert_eq!(read.byte_envelope, Some(u128::from(base)..u128::from(base) + 256));
    Ok(())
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
    discovery.functions = BTreeMap::from([(entry, f), (zero, identity)]);
    let frame = FrameContract::AbiPrivateLocals;
    let analysis = analyze_with_readonly(
        &discovery.functions, &AAPCS, 100_000, &discovery.provenance, frame, readonly,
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

    let globals = aggregate_aapcs(&analysis, &discovery.functions)?;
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
        image: Image { origin: "offline fixture", digest: None, mappings: &[], readonly },
        discovery: &discovery,
        view: IrView::Canonical,
        functions: &discovery.functions,
        provenance: &discovery.provenance,
        analysis: &analysis,
        memory: MemoryContract::Normal,
        frame,
        limits: Limits::default(),
        supplements: Supplements::default(),
    }).map_err(|e| e.to_string())?;
    let text = std::str::from_utf8(&text).map_err(|e| e.to_string())?;
    assert!(text.contains("table origin=0x806a538 stride=+4B"));
    assert!(text.contains("address:bv32 = 0x30050e9+0+1*"));
    assert!(!text.contains("0x0+"));
    Ok(())
}

#[test]
fn actual_thumb_loads_share_emerald_sector_pointer_layout() -> Result<(), String> {
    const CELL: u32 = 0x0300_6204;
    let first = Address {
        context: THUMB,
        pc: 0x0800_1000,
    };
    let second = Address {
        pc: 0x0800_1100,
        ..first
    };
    // The same load instructions and field offsets as the sector check, split into
    // two independent routines with their own PC-relative literal pools.
    let mut functions = BTreeMap::from([
        (
            first,
            thumb_function(
                first,
                &[
                    0x4f03, 0x683a, // ldr r7, =cell; ldr r2, [r7]
                    0x4b03, 0x5ad0, // ldr r3, =0xff4; ldrh r0, [r2, r3]
                    0x4b03, 0x18d0, 0x6801, // ldr r3, =0xff8; adds r0, r2, r3; ldr r1, [r0]
                    0x4770, // bx lr
                ],
            )?,
        ),
        (
            second,
            thumb_function(
                second,
                &[
                    0x4f03, 0x6839, // ldr r7, =cell; ldr r1, [r7]
                    0x4b03, 0x5aca, // ldr r3, =0xff6; ldrh r2, [r1, r3]
                    0x4a03, 0x5888, // ldr r2, =0xffc; ldr r0, [r1, r2]
                    0x4770, // bx lr
                ],
            )?,
        ),
    ]);
    let cell = CellKey {
        address: CELL.into(),
        width: Width::B32,
    };
    let before = aggregate_aapcs(&analyze(&functions, &AAPCS)?, &functions)?;
    assert!(
        !before.pointer_cells.contains_key(&cell),
        "unfolded ROM does not ground a RAM address"
    );
    for (function, offsets) in [(first, [0xff4_u32, 0xff8]), (second, [0xff6, 0xffc])] {
        let [a, b] = offsets.map(u32::to_le_bytes);
        let literals: [(u64, &[u8]); 3] = [
            (function.pc + 16, &CELL.to_le_bytes()),
            (function.pc + 20, &a),
            (function.pc + 24, &b),
        ];
        let f = functions.get_mut(&function).expect("fixture function");
        *f = fold_readonly_memory(f, &literals)?;
    }
    let analysis = analyze(&functions, &AAPCS)?;
    let globals = aggregate_aapcs(&analysis, &functions)?;
    assert_eq!(globals.pointer_cells.len(), 1);
    let sector = &globals.pointer_cells[&cell];
    assert_eq!(sector.loads.len(), 2);
    assert_eq!(sector.fields.len(), 4);
    for (entry, offset, width) in [
        (first, 0xff4, Width::B16),
        (first, 0xff8, Width::B32),
        (second, 0xff6, Width::B16),
        (second, 0xffc, Width::B32),
    ] {
        let reads = &sector.fields[&(offset, width)].reads;
        assert_eq!(reads.len(), 1);
        let (&(function, site), payload) = reads.first_key_value().expect("cell read witness");
        assert_eq!(function, entry);
        let Site::Inst(block, index) = site else {
            panic!("expected an instruction site")
        };
        let load = &functions[&entry].blocks[block.0 as usize].insts[index];
        assert!(matches!(load.op, Op::ReadMem(access) if access.width == width));
        assert_eq!(
            *payload,
            Payload::Node(analysis.values[&(entry, load.results[0].id)])
        );
    }
    for entry in [first, second] {
        assert!(
            globals
                .clusters
                .iter()
                .any(|c| c.direct.contains_key(&(entry.pc + 16, Width::B32)))
        );
    }
    Ok(())
}

#[test]
fn thumb_branch_proves_when_the_word_load_rotation_is_identity() -> Result<(), String> {
    let entry = Address {
        context: THUMB,
        pc: 0x0800_2000,
    };
    let f = thumb_function(
        entry,
        &[
            0x4e03, // ldr r6, [pc, #12]: literal at entry + 16
            0x42b7, // cmp r7, r6
            0xd101, // bne return
            0x683a, // ldr r2, [r7]
            0x8810, // ldrh r0, [r2]
            0x4770, // return: bx lr
        ],
    )?;
    for (address, aligned) in [(0x0300_6204u32, true), (0x0300_6205, false)] {
        let folded = fold_readonly_memory(&f, &[(entry.pc + 16, &address.to_le_bytes())])?;
        let functions = BTreeMap::from([(entry, folded)]);
        let analysis = analyze(&functions, &AAPCS)?;
        let globals = aggregate_aapcs(&analysis, &functions)?;
        let key = CellKey {
            address: address.into(),
            width: Width::B32,
        };
        let observed_cell = globals
            .clusters
            .iter()
            .find_map(|cluster| cluster.direct.get(&(key.address, key.width)))
            .expect("equality guard proves the effective address")
            .reads
            .first_key_value()
            .expect("guarded load")
            .1;
        let Payload::Node(raw_word) = observed_cell.payload else {
            panic!("expected the raw word loaded by Thumb LDR");
        };
        assert!(
            functions[&entry]
                .blocks
                .iter()
                .flat_map(|block| &block.insts)
                .any(|ins| matches!(
                    (&ins.op, ins.args.first()),
                    (Op::Binary(Binary::Ror), Some(Operand::Value(id)))
                        if analysis.values[&(entry, *id)] == raw_word
                )),
            "the word-load rotate must survive simplification"
        );
        if aligned {
            assert!(
                globals.pointer_cells[&key]
                    .fields
                    .contains_key(&(0, Width::B16))
            );
        } else {
            assert!(!globals.pointer_cells.contains_key(&key));
        }
    }
    Ok(())
}

#[test]
fn callee_saved_cell_address_survives_a_call_and_loop() -> Result<(), String> {
    let (caller, reader, helper) = (arm(0x1000), arm(0x1100), arm(0x1200));
    let functions = BTreeMap::from([
        (
            caller,
            parse(
                "fn @looping_reader(%count: bv32) -> () {
            entry:
                write_reg[7, bv32] 8192:bv32
                write_reg[0, bv32] 8192:bv32
                jump loop(%count)
            loop(%left: bv32):
                call 0:bv32, 0x1200:bv32, resume(%left)
            resume(%left_after_call: bv32):
                %cell: bv32 = read_reg[7, bv32]
                %raw: bv32 = read_mem[bv32, le, align=1] %cell
                %low: bv32 = and %cell, 3:bv32
                %bits: bv32 = shl %low, 3:bv32
                %pointer: bv32 = ror %raw, %bits
                %sig: bv32 = add %pointer, 4088:bv32
                %signature: bv32 = read_mem[bv32, le, align=1] %sig
                %id: bv32 = add %pointer, 4084:bv32
                %sector: bv16 = read_mem[bv16, le, align=1] %id
                %unaligned: bv32 = add %cell, 1:bv32
                %other_raw: bv32 = read_mem[bv32, le, align=1] %unaligned
                %other_low: bv32 = and %unaligned, 3:bv32
                %other_bits: bv32 = shl %other_low, 3:bv32
                %other_pointer: bv32 = ror %other_raw, %other_bits
                %misaligned_byte: bv8 = read_mem[bv8, le, align=1] %other_pointer
                %volatile: bv32 = read_reg[0, bv32]
                %unproven: bv32 = read_mem[bv32, le, align=1] %volatile
                %unproven_byte: bv8 = read_mem[bv8, le, align=1] %unproven
                %more: bv1 = ne %left_after_call, 0:bv32
                %next: bv32 = sub %left_after_call, 1:bv32
                br_if %more, loop(%next), done
            done:
                ret
        }",
            )?,
        ),
        (
            reader,
            parse(
                "fn @other_reader() -> () {
            entry:
                %pointer: bv32 = read_mem[bv32, le, align=1] 8192:bv32
                %checksum: bv32 = add %pointer, 4086:bv32
                %half: bv16 = read_mem[bv16, le, align=1] %checksum
                %counter: bv32 = add %pointer, 4092:bv32
                %word: bv32 = read_mem[bv32, le, align=1] %counter
                ret
        }",
            )?,
        ),
        (
            helper,
            parse(
                "fn @clobber_volatile(%next: bv32) -> () {
            entry:
                write_reg[0, bv32] %next
                ret
        }",
            )?,
        ),
    ]);
    let analysis = analyze(&functions, &AAPCS)?;
    let resume = BlockId(2);
    let address_arg = &functions[&caller].blocks[2].insts[1].args[0];
    assert_ne!(
        analysis.ranges[&caller]
            .operand(resume, address_arg)
            .and_then(|fact| fact.unsigned()),
        Some((8192, 8192)),
        "the cell address requires an ABI-backed register proof"
    );
    let globals = aggregate_aapcs(&analysis, &functions)?;
    assert_eq!(globals.pointer_cells.len(), 1);
    let sector = &globals.pointer_cells[&CellKey {
        address: 8192,
        width: Width::B32,
    }];
    let at = |i| (caller, Site::Inst(resume, i));
    assert_eq!(
        sector.loads.keys().copied().collect::<Vec<_>>(),
        [at(1), site(reader, 0)]
    );
    assert_eq!(sector.fields.len(), 4);
    for (offset, width, expected) in [
        (0xff4, Width::B16, at(8)),
        (0xff6, Width::B16, site(reader, 2)),
        (0xff8, Width::B32, at(6)),
        (0xffc, Width::B32, site(reader, 4)),
    ] {
        let field = &sector.fields[&(offset, width)];
        assert_eq!(field.reads.keys().copied().collect::<Vec<_>>(), [expected]);
        assert!(field.writes.is_empty());
    }
    assert!(sector.strided.is_empty());
    let direct = globals
        .clusters
        .iter()
        .find_map(|cluster| cluster.direct.get(&(8193, Width::B32)))
        .expect("the unaligned raw load is still an exact absolute access");
    assert_eq!(direct.reads.keys().copied().collect::<Vec<_>>(), [at(10)]);
    Ok(())
}
