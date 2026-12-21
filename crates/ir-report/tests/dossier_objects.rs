use arch_common::{Abi, Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use arch_common::registers::mips::MIPS;
use arch_common::abi::O32;
use ir_analysis::{analyze_with_readonly, discover::{Discovery, Limits, discover}, view::IrView, frame::FrameContract};
use ir_report::{dossier, dossier::Image, dossier::Input, dossier::Supplements};
use ir_index::HardwareLookup;
use ir_core::{
    ast::{BlockId, Width},
    memory::MemoryContract,
    provenance::{Address, Site, SourceInst},
    text::parse,
};
use serde_json::{Value, json};
use std::{collections::BTreeMap, error::Error, fmt::Write};

type TestResult<T = ()> = Result<T, Box<dyn Error>>;
const ENTRY: Address = Address { context: ARM, pc: 0x1000 };
const OTHER: Address = Address { context: ARM, pc: 0x1100 };

fn emit(
    discovery: &Discovery,
    readonly: &[(u64, &[u8])],
    hardware: Option<&HardwareLookup<'_>>,
) -> TestResult<Vec<u8>> {
    emit_with_abi(discovery, readonly, hardware, ("gba", "aapcs", &AAPCS))
}

fn emit_with_abi(
    discovery: &Discovery,
    readonly: &[(u64, &[u8])],
    hardware: Option<&HardwareLookup<'_>>,
    (isa, abi_name, abi): (&str, &str, &Abi<'_>),
) -> TestResult<Vec<u8>> {
    let analysis = analyze_with_readonly(
        discovery, abi, 100_000, discovery,
        FrameContract::AbiPrivateLocals, readonly,
    )?;
    let mut out = Vec::new();
    dossier::write(&mut out, &Input {
        module: "object-evidence",
        isa,
        abi_name,
        abi,
        image: Image { readonly_contract: Default::default(), placement: ir_index::ImagePlacement::Unmapped, origin: "offline test", digest: None, mappings: &[], readonly },
        discovery,
        view: IrView::Canonical,
        functions: discovery,
        provenance: discovery,
        analysis: &analysis,
        memory: MemoryContract::Normal,
        frame: FrameContract::AbiPrivateLocals,
        limits: Limits::default(),
        supplements: Supplements { hardware, ..Supplements::default() },
    })?;
    Ok(out)
}

fn parse_lines(out: Vec<u8>) -> TestResult<Vec<Value>> {
    assert!(out.ends_with(b"\n"));
    Ok(std::str::from_utf8(&out)?.lines().map(serde_json::from_str).collect::<Result<_, _>>()?)
}

fn rows<'a>(rows: &'a [Value], kind: &'a str) -> impl Iterator<Item = &'a Value> {
    rows.iter().filter(move |row| row["kind"] == kind)
}

fn items(sample: &Value) -> &[Value] {
    sample["items"].as_array().expect("bounded evidence list")
}

#[test]
fn shapes_keep_recursion_interior_offsets_overlaps_and_directional_witnesses() -> TestResult {
    let mut discovery = Discovery::default();
    let mut functions = BTreeMap::from([
        (ENTRY, parse("fn @list(%head: bv32) -> () {
            entry:
                jump loop(%head)
            loop(%current: bv32):
                %done: bv1 = eq %current, 0:bv32
                br_if %done, exit, step
            step:
                %next: bv32 = read_mem[bv32, le, align=4] %current
                jump loop(%next)
            exit:
                ret
        }")?),
        (OTHER, parse("fn @views(%base: bv32, %replacement: bv32) -> (bv1, bv16) {
            entry:
                %word: bv32 = read_mem[bv32, le, align=4] %base
                write_mem[bv32, le, align=4] %base, %replacement
                %interior: bv32 = add %base, 2:bv32
                %half: bv16 = read_mem[bv16, le, align=2] %interior
                %negative: bv1 = slt %word, 0:bv32
                ret %negative, %half
        }")?),
    ]);
    let body = functions.remove(&OTHER).expect("source owner");
    discovery.insert_standalone(OTHER, body, [0x1110, 0x1128, 0x1134, 0x1150, 0x1150]
        .into_iter().enumerate().map(|(index, pc)| (
            Site::Inst(BlockId(0), index),
            vec![SourceInst { address: Address { pc, ..OTHER }, bytes: Box::new([]) }].into(),
        )).collect())?;
    for (address, function) in functions {
        discovery.insert_standalone(address, function, Default::default())?;
    }
    let rows = parse_lines(emit(&discovery, &[], None)?)?;
    let recursive = self::rows(&rows, "shape").find(|s| s["recursive"] == true).expect("list shape");
    let field = &items(&recursive["field_groups"])[0]["field"];
    let read = &items(&field["reads"])[0];
    assert_eq!(read["payload"]["view"]["shape_id"], recursive["shape_id"]);
    let origin = &items(&read["witnesses"])[0];
    assert_eq!(origin["function"]["pc"], "0x1000");
    assert_eq!(origin["site"], json!({"kind":"inst","block":2,"inst":0}));
    assert!(origin["pc"].is_null(), "L1 without provenance has no machine PC");

    let interior = self::rows(&rows, "interior_view").find(|s| s["offset_bytes"] == 2).expect("interior view");
    let root = self::rows(&rows, "shape").find(|s| s["shape_id"] == interior["root_shape_id"]).expect("view root");
    let overlap = &items(&root["field_groups"])[0];
    assert_eq!(overlap["kind"], "overlap");
    assert_eq!(overlap["offsets_half_open"], json!(["0", "4"]));
    let [word, halfword] = items(&overlap["fields"]) else { panic!("expected word and halfword") };
    assert_eq!(word["access"], "read_write");
    assert_eq!(halfword["offset_bytes"], 2);
    assert_eq!(halfword["access"], "read_only");
    assert!(items(&halfword["reads"]).iter().any(|entry| {
        items(&entry["witnesses"]).iter().any(|witness| witness["pc"]["pc"] == "0x1150")
    }));
    let load = &items(&word["reads"])[0];
    let store = &items(&word["writes"])[0];
    assert_eq!(items(&load["witnesses"])[0]["pc"]["pc"], "0x1110");
    assert_eq!(items(&store["witnesses"])[0]["pc"]["pc"], "0x1128");
    let signed = load["payload"]["scalar"]["claims"].as_array().expect("type claims").iter()
        .find(|c| c["tag"] == "signed" && c["direction"] == "requires" && c["strength"] == "strong")
        .expect("signed comparison evidence");
    let origin = &items(&signed["witnesses"])[0];
    assert_eq!(origin["site"]["inst"], 4);
    assert_eq!(origin["pc"]["pc"], "0x1150");
    Ok(())
}

#[test]
fn absolute_clusters_and_loaded_pointer_offsets_keep_distinct_site_bounds() -> TestResult {
    let mut discovery = Discovery::default();
    for (address, function) in [
        (ENTRY, parse("fn @absolute(%i: bv32) -> () {
            entry:
                %base: bv32 = const 8192
                %byte: bv8 = read_mem[bv8, le, align=1] %base
                %distance: bv32 = shl 1:bv32, 5:bv32
                %far: bv32 = add %base, %distance
                %half: bv16 = read_mem[bv16, le, align=2] %far
                %in: bv1 = ult %i, 4:bv32
                br_if %in, inside, outside
            inside:
                %step: bv32 = shl %i, 3:bv32
                %address: bv32 = add 8192:bv32, %step
                %element: bv8 = read_mem[bv8, le, align=1] %address
                ret
            outside:
                ret
        }")?),
        (OTHER, parse("fn @pointer(%i: bv32, %n: bv32, %choice: bv1, %byte: bv8) -> () {
            entry:
                %p: bv32 = read_mem[bv32, le, align=4] 12288:bv32
                %field: bv32 = sub %p, 2:bv32
                write_mem[bv8, le, align=1] %field, 5:bv8
                write_mem[bv8, le, align=1] %field, %byte
                write_mem[bv8, le, align=1] %field, %byte
                write_mem[bv8, le, align=1] %field, %byte
                write_mem[bv8, le, align=1] %field, %byte
                write_mem[bv8, le, align=1] %field, %byte
                write_mem[bv8, le, align=1] %field, %byte
                write_mem[bv8, le, align=1] %field, %byte
                write_mem[bv8, le, align=1] %field, %byte
                write_mem[bv8, le, align=1] %field, %byte
                %in: bv1 = ult %i, %n
                br_if %in, inside, outside
            inside:
                %adjusted: bv32 = add %p, 12:bv32
                %base: bv32 = select %choice, %adjusted, %adjusted
                %scale: bv32 = shl %i, 3:bv32
                %addr: bv32 = add %base, %scale
                %offset: bv32 = add %addr, 2:bv32
                write_mem[bv16, le, align=2] %offset, 5:bv16
                ret
            outside:
                ret
        }")?),
    ] {
        discovery.insert_standalone(address, function, Default::default()).expect("verified fixture");
    }
    let bound_rhs = discovery.bodies[&OTHER].function().params[1].id.0;
    let rows = parse_lines(emit(&discovery, &[], None)?)?;
    let cluster = self::rows(&rows, "global_cluster").find(|r| !items(&r["strided"]).is_empty())
        .expect("indexed constant base and its direct accesses share a cluster");
    assert_eq!(items(&cluster["direct_bytes_half_open"]), [json!(["0x2000","0x2001"]), json!(["0x2020","0x2022"])]);
    let far = &items(&items(&cluster["direct"])[1]["reads"])[0];
    assert_eq!(far["evidence"]["arithmetic_base"], "0x2000");
    assert_eq!(far["at"]["location"]["site"]["inst"], 4);
    let indexed = &items(&cluster["strided"])[0];
    assert_eq!(indexed["base"], "0x2000");
    let indexed_read = &items(&items(&indexed["fields"])[0]["reads"])[0];
    assert_eq!(indexed_read["evidence"]["byte_envelope_half_open"], json!(["0x2000","0x2019"]));
    let absolute = self::rows(&rows, "strided_region").find(|r| r["constant_base"] == "0x2000").expect("constant region");
    let access = &items(&absolute["accesses"])[0];
    assert_eq!(access["index_bound_inclusive"], json!([0, 3]));
    assert_eq!(access["location"], indexed_read["at"]["location"]);
    assert_eq!(access["direction"], "read");

    let cell = self::rows(&rows, "pointer_cell").find(|r| r["address"] == "0x3000").expect("pointer cell");
    assert_eq!(items(&cell["loads"])[0]["at"]["location"]["site"]["inst"], 0);
    let relative = &items(&cell["referent_fields"])[0];
    assert_eq!(relative["coordinate"]["offset_bytes"], -2);
    let writes = &relative["writes"];
    assert_eq!(items(writes).len(), 8);
    assert_eq!(writes["omitted"], 2);
    assert_eq!(items(writes)[0]["evidence"], json!({"kind":"immediate","width_bits":8,"unsigned_decimal":"5"}));
    let indexed_field = &items(&items(&cell["referent_strided"])[0]["fields"])[0];
    assert_eq!(indexed_field["coordinate"]["offset_bytes"], 14);
    let indexed_write = &items(&indexed_field["writes"])[0];
    assert_eq!(indexed_write["evidence"]["arithmetic_offset_bytes"], 2);
    let symbolic = self::rows(&rows, "strided_region").find(|r| r["constant_base"].is_null()).expect("symbolic region");
    let access = &items(&symbolic["accesses"])[0];
    assert_eq!(access["symbolic_bound"], json!({"relation":"ult","rhs_value":bound_rhs}));
    assert_eq!(access["location"], indexed_write["at"]["location"]);
    assert_eq!(access["direction"], "write");
    assert_eq!(access["field_offset_bytes"], 2);
    assert_eq!(rows.iter().find(|r| r["kind"] == "object_counts").expect("counts")["mmio_touch"], Value::Null);
    Ok(())
}

#[test]
fn folded_table_fields_share_one_element_without_chaining_across_it() -> TestResult {
    let third = Address { pc: 0x1200, ..ENTRY };
    let mut discovery = Discovery::default();
    let mut functions = BTreeMap::from([
        (ENTRY, parse("fn @load_record(%i: bv32) -> () {
            entry:
                %ok: bv1 = ult %i, 4:bv32
                br_if %ok, lookup, fail
            lookup:
                %step: bv32 = shl %i, 3:bv32
                %addr: bv32 = add 8194:bv32, %step
                %record: bv32 = sub %addr, 2:bv32
                %word: bv32 = read_mem[bv32, le, align=1] %record
                ret
            fail:
                ret
        }")?),
        (OTHER, parse("fn @store_field(%j: bv32) -> () {
            entry:
                %ok: bv1 = ult %j, 2:bv32
                br_if %ok, lookup, fail
            lookup:
                %step: bv32 = shl %j, 3:bv32
                %addr: bv32 = add %step, 8195:bv32
                write_mem[bv16, le, align=1] %addr, 5:bv16
                ret
            fail:
                ret
        }")?),
        (third, parse("fn @another_table(%k: bv32) -> () {
            entry:
                %step: bv32 = shl %k, 3:bv32
                %addr: bv32 = add 8200:bv32, %step
                %byte: bv8 = read_mem[bv8, le, align=1] %addr
                ret
        }")?),
    ]);
    let body = functions.remove(&OTHER).expect("source owner");
    discovery.insert_standalone(OTHER, body, [(
        Site::Inst(BlockId(1), 2),
        vec![SourceInst { address: Address { pc: 0x1128, ..OTHER }, bytes: Box::new([]) }].into(),
    )].into())?;
    for (address, function) in functions {
        discovery.insert_standalone(address, function, Default::default())?;
    }

    let rows = parse_lines(emit(&discovery, &[], None)?)?;
    let tables: Vec<_> = self::rows(&rows, "global_cluster")
        .flat_map(|cluster| items(&cluster["strided"])).collect();
    let [first, second] = tables.as_slice() else { panic!("distinct table windows: {tables:?}") };
    assert_eq!(first["base"], "0x2000");
    assert_eq!(first["stride_bytes"], 8);
    assert_eq!(second["base"], "0x2008");
    assert_eq!(items(&second["fields"]).len(), 1);
    assert_eq!(items(&first["coordinate_overlaps_half_open"]), [json!(["0", "5"])]);
    let [word, halfword] = items(&first["fields"]) else { panic!("two distinct widths and sites") };
    assert_eq!(word["coordinate"]["offset_bytes"], 0);
    assert_eq!(word["width_bits"], 32);
    assert_eq!(halfword["coordinate"]["offset_bytes"], 3);
    assert_eq!(halfword["width_bits"], 16);
    let read = &items(&word["reads"])[0];
    let write = &items(&halfword["writes"])[0];
    assert_eq!(read["at"]["function"]["pc"], "0x1000");
    assert_eq!(write["at"]["function"]["pc"], "0x1100");
    assert_eq!(write["at"]["location"]["pcs"][0]["pc"], "0x1128");
    assert_eq!(read["evidence"]["constant_base"], "0x2002");
    assert_eq!(read["evidence"]["arithmetic_offset_bytes"], -2);
    assert_eq!(read["evidence"]["index_bound_inclusive"], json!([0, 3]));
    assert_eq!(read["evidence"]["byte_envelope_half_open"], json!(["0x2000", "0x201c"]));
    assert_eq!(write["evidence"]["constant_base"], "0x2003");
    assert_eq!(write["evidence"]["arithmetic_offset_bytes"], 0);
    assert_eq!(write["evidence"]["index_bound_inclusive"], json!([0, 1]));
    assert_eq!(write["evidence"]["byte_envelope_half_open"], json!(["0x2003", "0x200d"]));
    Ok(())
}

#[test]
fn sign_extended_arrays_distinguish_the_word_and_effective_address_widths() -> TestResult {
    let mut discovery = Discovery::default();
    discovery.insert_standalone(Address { context: MIPS, ..ENTRY }, parse(
        "fn @word_table(%index: bv32) -> () {
            entry:
                %ok: bv1 = ult %index, 3:bv32
                br_if %ok, lookup, fallback
            lookup:
                %scaled: bv32 = shl %index, 2:bv32
                %sum: bv32 = add 0x80001234:bv32, %scaled
                %word_address: bv64 = sext[bv64] %sum
                %address: bv64 = add %word_address, 4:bv64
                %table: bv32 = read_mem[bv32, be, align=4] %address
                ret
            fallback:
                ret
        }",
    )?, Default::default())?;
    let rows = parse_lines(emit_with_abi(&discovery, &[], None, ("mips", "o32", &O32))?)?;
    let region = self::rows(&rows, "strided_region").next().expect("signed-word array");
    assert_eq!(region["constant_base"], "0xffffffff80001234");
    let access = &items(&region["accesses"])[0];
    assert_eq!(access["address_width_bits"], 64);
    assert_eq!(access["field_offset_bytes"], 4);
    assert_eq!(access["arithmetic_offset_bytes"], 0);
    assert_eq!(access["arithmetic"], json!({
        "kind":"sign_extended_word_modulo", "outer_offset_bytes":4, "word_bits":32,
    }));
    let table = self::rows(&rows, "global_cluster").flat_map(|c| items(&c["strided"]))
        .next().expect("signed-word global table");
    assert_eq!(table["base"], "0xffffffff80001238");
    let read = &items(&items(&table["fields"])[0]["reads"])[0]["evidence"];
    assert_eq!(read["constant_base"], "0xffffffff80001234");
    assert_eq!(read["arithmetic"], access["arithmetic"]);
    assert_eq!(read["address_width_bits"], 64);
    assert!(read["byte_envelope_half_open"].is_null());
    Ok(())
}

#[test]
fn o32_pointer_cells_report_storage_and_referent_widths_separately() -> TestResult {
    let mut discovery = Discovery::default();
    discovery.insert_standalone(Address { context: MIPS, ..ENTRY }, parse(
        "fn @word_cell(%index: bv64) -> () {
            entry:
                %word: bv32 = read_mem[bv32, be, align=4] 8192:bv64
                %base: bv64 = sext[bv64] %word
                %scaled: bv64 = shl %index, 3:bv64
                %address: bv64 = add %base, %scaled
                %item: bv8 = read_mem[bv8, be, align=1] %address
                ret
        }",
    )?, Default::default())?;
    let rows = parse_lines(emit_with_abi(&discovery, &[], None, ("mips", "o32", &O32))?)?;
    let cell = self::rows(&rows, "pointer_cell").next().expect("O32 pointer cell");
    assert_eq!(cell["width_bits"], 32);
    let field = &items(&items(&cell["referent_strided"])[0]["fields"])[0];
    assert_eq!(items(&field["reads"])[0]["evidence"]["address_width_bits"], 64);

    let analysis = ir_analysis::analyze(&discovery, &O32)?;
    let mut brief = Vec::new();
    ir_report::brief::write(&mut brief, &Input {
        module: "object-evidence", isa: "mips", abi_name: "o32", abi: &O32,
        image: Image { readonly_contract: Default::default(), placement: ir_index::ImagePlacement::Unmapped, origin: "offline test", digest: None, mappings: &[], readonly: &[] },
        discovery: &discovery, view: IrView::Canonical, functions: &discovery,
        provenance: &discovery, analysis: &analysis, memory: MemoryContract::Normal,
        frame: FrameContract::AbiPrivateLocals, limits: Limits::default(),
        supplements: Supplements::default(),
    })?;
    let brief = String::from_utf8(brief)?;
    assert!(brief.contains("pointer-cell 0x2000:bv32"), "{brief}");
    let (_, referent) = brief.split_once("referent stride=").ok_or("missing referent stride")?;
    assert!(referent.lines().nth(1).is_some_and(|field| field.contains("address:bv64")), "{brief}");
    Ok(())
}

#[test]
fn endpoints_are_exact_past_signed_offset_and_unsigned_address_limits() -> TestResult {
    let mut discovery = Discovery::default();
    discovery.insert_standalone(Address { context: MIPS, ..ENTRY }, parse(
        "fn @endpoints(%base: bv64) -> () {
            entry:
                %head: bv8 = read_mem[bv8, be, align=1] %base
                %prior: bv64 = add %base, 0x7ffffffffffffffe:bv64
                %last: bv64 = add %base, 0x7fffffffffffffff:bv64
                %half: bv16 = read_mem[bv16, be, align=1] %prior
                %byte: bv8 = read_mem[bv8, be, align=1] %last
                %physical: bv8 = read_mem[bv8, be, align=1] 0xffffffffffffffff:bv64
                ret
        }",
    )?, Default::default())?;
    let rows = parse_lines(emit_with_abi(&discovery, &[], None, ("mips", "o32", &O32))?)?;
    let overlap = self::rows(&rows, "shape").flat_map(|shape| items(&shape["field_groups"]))
        .find(|group| group["kind"] == "overlap").expect("overlap at the last signed offset");
    assert_eq!(overlap["offsets_half_open"], json!(["9223372036854775806", "9223372036854775808"]));
    let cluster = self::rows(&rows, "global_cluster").next().expect("last byte in the address space");
    assert_eq!(items(&cluster["direct_bytes_half_open"]), [json!(["0xffffffffffffffff", "0x10000000000000000"])]);
    Ok(())
}

#[test]
fn narrow_address_does_not_truncate_a_physical_byte_span() -> TestResult {
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, parse(
        "fn @narrow_span() -> () {
            entry:
                %physical: bv16 = read_mem[bv16, le, align=1] 0xffffffff:bv32
                ret
        }",
    )?, Default::default())?;
    let rows = parse_lines(emit(&discovery, &[], None)?)?;
    let cluster = self::rows(&rows, "global_cluster").next().expect("physical bytes");
    assert_eq!(items(&cluster["direct_bytes_half_open"]), [json!(["0xffffffff", "0x100000001"])]);
    Ok(())
}

#[test]
fn omitted_object_rows_are_counted_after_mmio_mapping() -> TestResult {
    let seen = 150;
    let mapped = 135;
    let mut source = String::from("fn @many_accesses() -> () {\nentry:\n");
    for i in 0..seen {
        // Distinct non-adjacent byte accesses, not one connected cluster.
        let address = 0x0400_0000 + i * 4;
        writeln!(source, "%v{i}: bv8 = read_mem[bv8, le, align=1] {address}:bv32")?;
    }
    source.push_str("ret\n}");
    let mut discovery = Discovery::default();
    discovery.insert_standalone(ENTRY, parse(&source)?, Default::default())?;
    let mapper = |address, width| {
        (address < 0x0400_0000 + mapped * 4 && width == Width::B8).then(|| "IO".to_owned())
    };
    let rows = parse_lines(emit(&discovery, &[], Some(&mapper))?)?;
    let counts = self::rows(&rows, "object_counts").next().expect("bounded row counts");
    for (kind, total) in [("global_cluster", seen), ("mmio_touch", mapped)] {
        let emitted = self::rows(&rows, kind).count() as u64;
        assert!(emitted > 0 && emitted < total);
        assert_eq!(counts[kind], json!({"emitted":emitted, "omitted":total-emitted}));
    }
    Ok(())
}

#[test]
fn exact_mmio_touches_have_lifted_thumb_sites_and_machine_pcs() -> TestResult {
    const ENTRY: Address = Address { context: THUMB, pc: 0x0800_0000 };
    const BASE: u64 = 0x0400_0000;
    let code: [u16; 5] = [
        0x4902, // ldr r1, =0x04000000 (literal at entry+12)
        0x8808, // ldrh r0, [r1]
        0x8048, // strh r0, [r1, #2]
        0x5288, // strh r0, [r1, r2] (not an exact address)
        0x4770, // bx lr
    ];
    let literal = (BASE as u32).to_le_bytes();
    let readonly = [(ENTRY.pc + 12, literal.as_slice())];
    let discovery = discover(&[ENTRY], &AAPCS, &readonly, Limits::default(), |address| {
        if address.context != THUMB || address.pc < ENTRY.pc || !address.pc.is_multiple_of(2) {
            return Ok(None);
        }
        let Some(word) = code.get(((address.pc - ENTRY.pc) / 2) as usize) else { return Ok(None) };
        Gba.lift(Window { address, bytes: &word.to_le_bytes() }).map(Some)
    }, None)?;
    let device = |address, width| match (address, width) {
        (BASE, Width::B16) => Some("DISPCNT".to_owned()),
        (0x0400_0002, Width::B16) => Some("GREEN_SWAP".to_owned()),
        _ => None,
    };
    let out = emit(&discovery, &readonly, Some(&device))?;
    assert_eq!(out, emit(&discovery, &readonly, Some(&device))?);
    let rows = parse_lines(out)?;
    let literals: Vec<_> = self::rows(&rows, "immutable_literal").collect();
    assert_eq!(literals.len(), 1);
    let literal = literals[0];
    assert_eq!(literal["address"], "0x800000c");
    assert_eq!(literal["pc"], json!({"context": THUMB.0, "pc": "0x8000000"}));
    assert_eq!(literal["value"], "0x4000000");
    assert_eq!(literal["width_bits"], 32);
    assert_eq!(literal["endian"], "little");
    let function = self::rows(&rows, "function").next().expect("function");
    assert_eq!(function["effects"]["immutable_read_count"], 1);
    let immutable_site = &function["effects"]["immutable_read_sites"][0];
    assert_eq!(immutable_site["site"], literal["at"]["location"]["site"]);
    let touches: Vec<_> = self::rows(&rows, "mmio_touch").collect();
    assert_eq!(touches.len(), 2);
    for (row, label, addr, direction, pc) in [
        (touches[0], "DISPCNT", "0x4000000", "read", ENTRY.pc + 2),
        (touches[1], "GREEN_SWAP", "0x4000002", "write", ENTRY.pc + 4),
    ] {
        assert_eq!(row["label"], label);
        assert_eq!(row["address"], addr);
        assert_eq!(row["direction"], direction);
        assert_eq!(row["width_bits"], 16);
        assert_eq!(row["certainty"], "exact_static_address");
        let location = &row["at"]["location"];
        let block = location["site"]["block"].as_u64().expect("block") as u32;
        let inst = location["site"]["inst"].as_u64().expect("instruction") as usize;
        let site = Site::Inst(BlockId(block), inst);
        assert!(discovery.bodies[&ENTRY].provenance()[&site].iter().any(|source| source.address.pc == pc));
        assert_eq!(location["pcs"], json!([{"context":THUMB.0,"pc":format!("0x{pc:x}")} ]));
    }
    Ok(())
}
