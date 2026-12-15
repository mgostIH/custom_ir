use super::*;
use crate::{GlobalRegion, GlobalSpan};
use ir_analysis::memory::Preservation;

#[test]
fn confined_publications_preserve_only_disjoint_words() -> Result<(), String> {
    use flow::fresh::{analyze, Environment, Source};
    let abi = &arch_x86::WIN64;
    let function = |text: &str| parse(&format!("fn @local() -> () {{ entry: {text} }}"));
    let program = "write_reg[1, bv64] 32:bv64
        call 0:bv32, 1:bv64, allocated
      allocated:
        %p: bv64 = read_reg[0, bv64]
        write_mem[bv64, le, align=1] %p, 0x4000:bv64
        %secondary: bv64 = add %p, 24:bv64
        write_mem[bv64, le, align=1] %secondary, 0x4100:bv64
        write_reg[1, bv64] %p
        call 0:bv32, 2:bv64, registered
      registered:
        write_reg[0, bv64] 0:bv64
        write_reg[1, bv64] 0:bv64
        call 0:bv32, 3:bv64, done
      done:
        %v: bv64 = read_mem[bv64, le, align=1] %secondary
        ret";
    let caller = local_abi(at(10), program, abi)?.flow.expect("caller");
    let regions = [GlobalRegion { start: 0x5000, end: 0x6000 }];
    let checked = Some(Preservation::CheckedElementUses);
    for (count, cell, action, expected) in [
        (1, 0x5100, "write_reg[0, bv64] %q\nret", Some(Preservation::DisjointGlobals)),
        (4, 0x5000, "%x: bv64 = add %q, 8:bv64\nwrite_mem[bv32, le, align=1] %x, 1:bv32\nret", checked),
        (1, 0x5000, "%sp: bv64 = read_reg[4, bv64]\n%ra: bv64 = read_mem[bv64, le, align=1] %sp
            write_reg[0, bv64] %ra\n%x: bv64 = add %q, 8:bv64\nwrite_mem[bv32, le, align=1] %x, 1:bv32\nret", checked),
        (1, 0x5000, "write_mem[bv64, le, align=1] %q, 0:bv64\nret", checked),
        (1, 0x5000, "%x: bv64 = add %q, 25:bv64\nwrite_mem[bv8, le, align=1] %x, 1:bv8\nret", None),
        (1, 0x5000, "write_reg[1, bv64] %q\ncall 0:bv32, 4:bv64, done\ndone: ret", None),
        (1, 0x5000, "write_mem[bv64, le, align=1] 0x5000:bv64, 0:bv64\nret", None),
        (1, 0x5000, "%u: bv64 = read_reg[8, bv64]\nwrite_mem[bv8, le, align=1] %u, 1:bv8\nret", None),
        (5, 0x5100, "ret", None),
    ] {
        let mut register = String::from("%p: bv64 = read_reg[1, bv64]\n");
        for n in 0..count {
            register.push_str(&format!("write_mem[bv64, le, align=1] {}:bv64, %p\n", 0x5000 + 8*n));
        }
        register.push_str("ret");
        let registrar = local_abi(at(2), &register, abi)?.flow.expect("registrar");
        let use_cell = format!("%q: bv64 = read_mem[bv64, le, align=1] {cell}:bv64\n{action}");
        let helper = local_abi(at(3), &use_cell, abi)?.flow.expect("helper");
        // Use production discovery, effect recording and P1 closure. A
        // pointer-cell write must still be global top for ordinary clients.
        use ir_analysis::discover::{discover, Limits};
        let limits = Limits { max_functions: 1, ..Default::default() };
        let (rows, _) = crate::whole::build_with_options(&BTreeMap::from([(at(3), "helper".into())]), abi, &[], limits,
            crate::whole::BuildOptions { memory_regions: &regions, ..Default::default() }, |entry| {
                discover(&[entry], abi, &[], limits, |a| {
                    if a != entry { return Ok(None); }
                    Ok(Some(arch_common::Lifted::new(function(&use_cell)?, Provenance::new(), 1)))
                }, None)
            })?;
        let row = &rows[0];
        if expected == checked {
            assert!(row.accesses.iter().any(|a| a.cell && a.write && a.base == 0x5000), "{row:?}");
            assert!(row.transitive_globals.writes.contains(&GlobalSpan::UnknownGlobal));
            if action.contains("%sp") { assert_ne!(row.unlisted.frame[0], 0); }
        }
        let source = ir_analysis::project::Allocation::Allocate { bytes: 1, count: None, result: 0,
            nullable: false, zeroed: false, exclusive: true };
        let result = analyze(at(10), &function(program)?, &caller, abi, FrameContract::AbiPrivateLocals,
            &Environment { regions: &regions, method: &|_, _| None, buffer: &|_| false, preservation: &|a, cells| {
                if a != at(3) { return None; }
                row.preservation(cells, &regions, FrameContract::AbiPrivateLocals)
            }},
            |a| (a == at(1)).then_some(Source::Declared(source)), |_, _| false, |a| {
                if a == at(2) { Ok((&registrar, function(&register).map_err(|_| "parse")?)) }
                else if a == at(3) && cell != 0x5100 { Ok((&helper, function(&use_cell).map_err(|_| "parse")?)) }
                else { Err("load_failed") }
            });
        let read = result.reads.values().next();
        assert_eq!(read.is_some(), expected.is_some(), "{count} {action} {row:?}");
        if let Some(obj) = read {
            let cert = obj.origin.fresh_except_escaped_to.as_ref().expect("publication");
            assert_eq!(cert.publications.len(), count);
            assert_eq!(cert.publications[0].writer, at(2).into());
            assert_eq!(Some(cert.calls[0].basis), expected);
            assert!(cert.slots_preserved.contains(&24));
            assert_eq!((obj.stamps[0].0.offset, obj.stamps[0].0.table), (24, 0x4100));
        }
    }
    Ok(())
}

#[test]
fn paired_argument_requires_both_lanes_and_the_forwarded_data() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    for (lane, data, expected) in [
        ("%t: bv64 = read_reg[2, bv64]", "%p", Some(crate::PairSource::Registers { data: 1, table: 2 })),
        ("%v: bv64 = read_reg[2, bv64]\n%sp: bv64 = read_reg[4, bv64]\n%cell: bv64 = sub %sp, 16:bv64\nwrite_mem[bv64, le, align=1] %cell, %v\n%t: bv64 = read_mem[bv64, le, align=1] %cell", "%p", Some(crate::PairSource::Registers { data: 1, table: 2 })),
        ("%d: bv64 = read_mem[bv64, le, align=1] %p\n%next: bv64 = add %p, 8:bv64\n%t: bv64 = read_mem[bv64, le, align=1] %next", "%d", Some(crate::PairSource::Fields { data: 0, table: 8 })),
        ("%d: bv64 = read_mem[bv64, le, align=1] %p\n%next: bv64 = add %p, 16:bv64\n%t: bv64 = read_mem[bv64, le, align=1] %next", "%d", None),
        ("%d: bv64 = read_mem[bv64, le, align=1] %p\n%next: bv64 = add %p, 8:bv64
            write_mem[bv64, le, align=1] %next, 7:bv64\n%t: bv64 = read_mem[bv64, le, align=1] %next", "%d", None),
        ("%d: bv64 = read_mem[bv64, le, align=1] %p\n%next: bv64 = add %p, 8:bv64
            write_mem[bv8, le, align=1] %p, 7:bv8\n%t: bv64 = read_mem[bv64, le, align=1] %next", "%d", None),
        ("%next: bv64 = add %p, 8:bv64\n%t: bv64 = read_mem[bv64, le, align=1] %next
            %d: bv64 = read_mem[bv64, le, align=1] %p", "%d", None),
        ("%d: bv64 = read_mem[bv64, le, align=1] %p\n%next: bv64 = add %p, 8:bv64
            %t: bv64 = read_mem[bv64, le, align=1] %next\nwrite_reg[2, bv64] %d", "%p", None),
        ("%d: bv64 = read_mem[bv64, le, align=1] %p\ncall 0:bv32, 0x500:bv64, middle
            middle: %next: bv64 = add %p, 8:bv64\n%t: bv64 = read_mem[bv64, le, align=1] %next", "%d", None),
        ("%t: bv64 = read_reg[2, bv64]", "0:bv64", None),
    ] {
        let text = format!("%p: bv64 = read_reg[1, bv64]\n{lane}
            %entry: bv64 = add %t, 24:bv64
            %callee: bv64 = read_mem[bv64, le, align=1] %entry
            write_reg[1, bv64] {data}
            call 0:bv32, %callee, done
          done: ret");
        let mut body = local_abi(at(0x100), &text, abi)?.flow.expect("pair");
        let block = BlockId((body.blocks.len()-2) as u32);
        let proof = pairs::pair(&body, block, abi);
        assert_eq!(proof.map(|p| (p.source, p.slot)), expected.map(|e| (e, 24)), "{lane}");
        if matches!(expected, Some(crate::PairSource::Fields { .. })) {
            // Exercise the fallback SSA path independently of data_lane.
            let raw = body.dispatches.remove(&block).expect("raw dispatch");
            let data = At { block, index: 1 };
            body.reads.insert(data, (Path::new(Base::Entry(abi.args[0])), raw.access));
            body.blocks[0].arguments.push((abi.args[0], Path::new(Base::Load(data))));
            assert_eq!(pairs::pair(&body, block, abi).map(|p| p.source), expected);
            body.blocks[0].clobber = Some(2);
            assert!(pairs::pair(&body, block, abi).is_none());
            body.blocks[0].clobber = None;
            let mut store = local_abi(at(1), "write_mem[bv8, le, align=1] 8:bv64, 0:bv8\nret", abi)?
                .flow.expect("writer").blocks[0].stores.remove(0);
            store.index = 2;
            body.blocks[0].stores.push(store);
            assert!(pairs::pair(&body, block, abi).is_none());
        }
    }
    Ok(())
}

#[test]
fn spilled_table_gets_the_actual_callers_metadata_word_only() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let bytes = [0u64, 32, 8, 0x400, 0x500].map(u64::to_le_bytes).concat();
    let spans = [(0x4000, bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let owner = at(0x100);
    let mut reader = collected();
    reader.sources.insert(BlockId(0), owner.into());
    reader.facts.sites.push(IndirectSite { block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: None });
    let items = BTreeMap::from([(owner, reader), (at(0x200), collected()), (at(0x400), collected()), (at(0x500), collected())]);
    for overwrite in ["", "write_mem[bv8, le, align=1] %cell, 0:bv8"] {
        let text = format!("%p: bv64 = read_reg[1, bv64]
            %v: bv64 = read_reg[2, bv64]
            %sp: bv64 = read_reg[4, bv64]
            %cell: bv64 = sub %sp, 16:bv64
            write_mem[bv64, le, align=1] %cell, %v
            {overwrite}
            %t: bv64 = read_mem[bv64, le, align=1] %cell
            %entry: bv64 = add %t, 24:bv64
            %callee: bv64 = read_mem[bv64, le, align=1] %entry
            write_reg[1, bv64] %p
            call 0:bv32, %callee, done
          done: ret");
        let catalog = [local_abi(owner, &text, abi)?, local_abi(at(0x200),
            "write_reg[1, bv64] 0x6000:bv64\nwrite_reg[2, bv64] 0x4000:bv64\ncall 0:bv32, 0x100:bv64, done\ndone: ret", abi)?];
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        resolve(&catalog, &items, &mut joined, abi, &image, None, None, &|_| Default::default(), Transport::default());
        let row = &joined.records[&owner][0];
        if overwrite.is_empty() {
            assert_eq!(row.targets, [at(0x400).into()]);
            assert_eq!(row.completeness, Completeness::Corroborated);
            assert_eq!(row.evidence.fat_pointer.expect("pair").slot, 24);
            let row = &mut joined.records.get_mut(&owner).expect("reader")[0];
            row.evidence.fat_pointer = None;
            row.evidence.slot = None;
            row.evidence.parameter_table = Some(crate::ParameterTable { register: 2, offset: 24, stride: 0,
                base_conversion: None, sign_extended_sum: None });
            row.evidence.conditions.stack_frame = false;
            resolve(&catalog, &items, &mut joined, abi, &image, None, None, &|_| Default::default(), Transport::default());
            let row = &joined.records[&owner][0];
            assert!(row.evidence.conditions.stack_frame);
            let header = ownership_header();
            row.validate_ownership(&header)?;
            for mutation in 0..3 {
                let mut changed = row.clone();
                let parameter = changed.evidence.parameter_table.as_mut().expect("table");
                match mutation {
                    0 => changed.evidence.conditions.stack_frame = false,
                    1 => parameter.register = 8,
                    _ => {
                        parameter.offset = MAX_DISPATCH_WORDS as i64 * 8;
                        changed.evidence.fat_pointer.as_mut().expect("pair").slot = parameter.offset;
                    }
                }
                assert!(changed.validate_ownership(&header).is_err());
            }
        } else { assert_eq!(row.completeness, Completeness::Open); }
    }
    Ok(())
}

#[test]
fn returned_constructor_across_virtual_init_is_conditional_not_fresh() -> Result<(), String> {
    returned_constructors(&[
        (true, 16, 8, "", true), (true, 16, 7, "", false), (true, 0, 8, "", false),
        (true, 8, 8, "", false), (false, 16, 8, "", false), (true, 16, 8, "rebind", false),
        (true, 16, 8, "other field", false), (true, 16, 8, "wrong guard", false),
        (true, 16, 8, "zero", false), (true, 16, 8, "partial", false),
        (true, 16, 8, "alias", false), (true, 16, 8, "alias counter", false),
        (true, 16, 8, "wrong receiver", false), (true, 16, 8, "loop", false),
        (true, 16, 8, "different tail", false), (true, 16, 8, "same tail", true),
        (true, 16, 8, "nullable credit", false),
        (true, 16, 8, "exact wrapper", true), (true, 16, 8, "nullable wrapper", false),
        (true, 16, 8, "merged wrapper", false), (true, 16, 8, "constructor counter", false),
        (true, 16, 8, "constructor table", false), (true, 16, 8, "unknown parameter", false),
        (true, 16, 8, "constructor helper", false),
        (true, 16, 8, "mutation wrapper", false),
        (true, 16, 8, "missing membership", false),
        (true, 16, 8, "concrete slots", true), (true, 16, 8, "GOT aliases", false),
    ])
}

#[test]
fn literal_constructor_aliases_block_installation_and_counter_initialization() -> Result<(), String> {
    returned_constructors(&[
        (true, 16, 8, "static clean", true),
        (true, 16, 8, "static installation", false),
        (true, 16, 8, "static counter", false),
        (true, 16, 8, "unknown installation", false),
        (true, 16, 8, "unknown publication", false),
    ])
}

fn returned_constructors(cases: &[(bool, u64, u64, &str, bool)]) -> Result<(), String> {
    use crate::whole::{BuildOptions, build_exporting};
    use ir_analysis::discover::{Discovery, Limits};
    let abi = &arch_x86::WIN64;
    let entries = [1, 2, 3, 4, 5, 6, 7, 8].map(|pc| (at(pc), format!("f{pc}"))).into();
    let bytes = [4u64, 5, 3, 5].map(u64::to_le_bytes).concat();
    for &(enabled, slot, offset, change, allowed) in cases {
        // The ordinary out-write exports four words, but only the first
        // three have method memberships, as after a shared target is capped.
        let missing = change == "missing membership";
        let mut exports = BTreeSet::from([at(1), at(2)]);
        if missing { exports.insert(at(8)); }
        let compares = matches!(change, "concrete slots" | "GOT aliases");
        let got = [0x600000u64, 0x600010].map(u64::to_le_bytes).concat();
        let image = [(0x4000, &bytes[..if missing { 32 } else { 24 }]), (0x5000, got.as_slice())];
        let image = &image[..if compares { 2 } else { 1 }];
        let numeric_readonly = (change == "GOT aliases").then_some(&image[..1]);
        let options = BuildOptions { exports: Some(&exports), immutable_vtables: if enabled { &[0x4000] } else { &[] },
            numeric_readonly,
            dispatch_data: if missing { &[(0x4000,0x4020)] } else { &[] },
            layout_loader: Some(leaf::LeafVtables { word: &|slot| match slot {
                0x4000 => Some(at(4)), 0x4008 => Some(at(5)), 0x4010 => Some(at(3)), _ => None,
            }, leaf_end: &|_| None }), frame_contract: FrameContract::AbiPrivateLocals, ..Default::default() };
        let (rows, _, products) = build_exporting(&entries, abi, image, Limits::default(), options, |entry| {
            let text = match entry.pc {
                1 if change.ends_with("tail") => format!("%which: bv1 = read_reg[19, bv1]
                    br_if %which, normal, tail
                  normal: call 0:bv32, 2:bv64, out
                  out: ret
                  tail: indirect_jump 0:bv32, {}:bv64", if change == "same tail" { 2 } else { 6 }),
                1 if change == "loop" => "jump again(0:bv64)
                  again(%old: bv64): call 0:bv32, 2:bv64, made
                  made:
                    %now: bv64 = read_reg[0, bv64]
                    %empty: bv1 = eq %old, 0:bv64
                    br_if %empty, back, done
                  back:
                    write_mem[bv64, le, align=1] %now, 0x4010:bv64
                    jump again(%now)
                  done: write_reg[0, bv64] %old
                    ret".into(),
                1 => format!("%before: bv64 = read_reg[1, bv64]
                    %allocated: bv1 = read_reg[19, bv1]
                    br_if %allocated, ctor, merge(0:bv64)
                  ctor: {}
                    call 0:bv32, 2:bv64, made
                  made:
                    %made: bv64 = read_reg[0, bv64]
                    {}
                    %link: bv64 = add %made, 48:bv64
                    write_mem[bv64, le, align=1] {}, %made
                    jump merge(%made)
                  merge(%p: bv64):
                    %null: bv1 = eq %p, 0:bv64
                    br_if %null, error(%p), init
                  init:
                    %v: bv64 = read_mem[bv64, le, align=1] %p
                    %slot: bv64 = add %v, {slot}:bv64
                    %init: bv64 = read_mem[bv64, le, align=1] %slot
                    write_reg[1, bv64] {}
                    write_reg[3, bv64] %p
                    call 0:bv32, %init, check
                  check:
                    %ok: bv1 = read_reg[19, bv1]
                    br_if %ok, publish, cleanup
                  cleanup:
                    %v2: bv64 = read_mem[bv64, le, align=1] %p
                    %d: bv64 = read_mem[bv64, le, align=1] %v2
                    write_reg[1, bv64] %p
                    call 0:bv32, %d, failed
                  failed: jump error(0:bv64)
                  error(%none: bv64):
                    write_reg[0, bv64] %none
                    ret
                  publish:
                    write_reg[1, bv64] %p
                    call 0:bv32, 0x1000:bv64, done
                  done:
                    %saved: bv64 = read_reg[3, bv64]
                    {}
                    call 0:bv32, 6:bv64, release
                  release:
                    write_reg[1, bv64] %saved
                    call 0:bv32, 7:bv64, returned
                  returned:
                    write_reg[0, bv64] %saved
                    ret", if change.starts_with("constructor") { "write_reg[2, bv64] %before" }
                    else if change.starts_with("static") { "write_reg[1, bv64] 0x6008:bv64" } else { "" }, match change {
                        "alias" => "write_mem[bv64, le, align=1] %before, 0x5000:bv64",
                        "alias counter" => "%count: bv64 = add %before, 24:bv64\nwrite_mem[bv32, le, align=1] %count, 0:bv32",
                        _ => "",
                    }, if change == "unknown publication" || change.starts_with("static") { "0x9000:bv64" } else { "%link" },
                    if change == "wrong receiver" { "0x9900:bv64" } else { "%p" }, if change == "nullable credit" {
                        "%flag: bv1 = read_reg[19, bv1]\n br_if %flag, bump(%saved), bump(0:bv64)\n bump(%nullable: bv64): write_reg[1, bv64] %nullable"
                    } else if change == "mutation wrapper" {
                        "write_reg[1, bv64] %saved\ncall 0:bv32, 8:bv64, bump\nbump:
                         %maybe: bv64 = read_reg[0, bv64]\nwrite_mem[bv8, le, align=1] %maybe, 0:bv8
                         write_reg[1, bv64] %saved"
                    } else if change.ends_with("wrapper") {
                        "write_reg[1, bv64] %saved\ncall 0:bv32, 8:bv64, bump\nbump:
                         %maybe: bv64 = read_reg[0, bv64]\nwrite_reg[1, bv64] %maybe"
                    } else { "write_reg[1, bv64] %saved" }),
                8 if missing => "%p: bv64 = read_reg[1, bv64]\nwrite_mem[bv64, le, align=1] %p, 0x4000:bv64\nret".into(),
                8 if matches!(change,"nullable wrapper" | "mutation wrapper") => "%flag: bv1 = read_reg[19, bv1]
                    %p: bv64 = read_reg[1, bv64]
                    br_if %flag, yes, no
                  yes: write_reg[0, bv64] %p
                    ret
                  no: write_reg[0, bv64] 0:bv64
                    ret".into(),
                8 if change == "merged wrapper" => "%flag: bv1 = read_reg[19, bv1]
                    %p: bv64 = read_reg[1, bv64]
                    br_if %flag, out(%p), out(0:bv64)
                  out(%maybe: bv64): write_reg[0, bv64] %maybe
                    ret".into(),
                8 => "%p: bv64 = read_reg[1, bv64]\nwrite_reg[0, bv64] %p\nret".into(),
                2 => format!("%p: bv64 = read_reg[1, bv64]
                    %other: bv64 = read_reg[2, bv64]
                    %field: bv64 = add %p, 24:bv64
                    write_mem[bv32, le, align=1] %field, {}:bv32
                    {}
                    write_mem[bv64, le, align=1] %p, 0x4000:bv64
                    {}
                    write_reg[1, bv64] %field
                    call 0:bv32, 0x1000:bv64, members
                  members:
                    %member: bv64 = read_mem[bv64, le, align=1] 0x9010:bv64
                    write_mem[bv8, le, align=1] {}, 1:bv8
                    write_reg[0, bv64] %p
                    ret", u8::from(change != "zero"),
                    if change == "constructor counter" {
                        "%alias: bv64 = add %other, 24:bv64\nwrite_mem[bv32, le, align=1] %alias, 0:bv32"
                    } else if change == "static counter" {
                        "%pick: bv1 = read_reg[19, bv1]
                         %chosen: bv64 = select %pick, 0x6008:bv64, 0x7000:bv64
                         %alias: bv64 = add %chosen, 24:bv64
                         write_mem[bv32, le, align=1] %alias, 0:bv32"
                    } else { "" },
                    if matches!(change,"constructor table" | "unknown parameter") {
                        "write_mem[bv8, le, align=1] %other, 0:bv8"
                    } else if matches!(change,"static installation" | "unknown installation") {
                        "%pick: bv1 = read_reg[19, bv1]
                         %alias: bv64 = select %pick, 0x6008:bv64, 0x7000:bv64
                         write_mem[bv8, le, align=1] %alias, 0:bv8"
                    } else { "" },
                    if change == "rebind" { "%p" } else { "%member" }),
                0x1000 if change == "constructor helper" => "%arg: bv64 = read_reg[2, bv64]
                    write_mem[bv8, le, align=1] %arg, 0:bv8
                    ret".into(),
                6 if change == "wrong receiver" => "ret".into(),
                3 if change == "wrong receiver" => "%p: bv64 = read_reg[1, bv64]
                    %q: bv64 = add %p, 24:bv64
                    %n: bv32 = read_mem[bv32, le, align=1] %q
                    %next: bv32 = add %n, 1:bv32
                    write_mem[bv32, le, align=1] %q, %next
                    ret".into(),
                6 => format!("%p: bv64 = read_reg[1, bv64]
                    %q: bv64 = add %p, {}:bv64
                    %n: bv32 = read_mem[bv32, le, align=1] %q
                    %next: bv32 = add %n, 1:bv32
                    write_mem[bv32, le, align=1] %q, %next
                    {}
                    ret", if change == "other field" { 28 } else { 24 },
                    if change == "partial" { "write_mem[bv8, le, align=1] %q, 0:bv8" } else { "" }),
                7 => format!("%p: bv64 = read_reg[1, bv64]
                    %q: bv64 = add %p, 24:bv64
                    %n: bv32 = read_mem[bv32, le, align=1] %q
                    %next: bv32 = sub %n, 1:bv32
                    write_mem[bv32, le, align=1] %q, %next
                    %z: bv1 = {} %next, 0:bv32
                    br_if %z, retire, return
                  retire:
                    %t: bv64 = read_mem[bv64, le, align=1] %p
                    %d: bv64 = read_mem[bv64, le, align=1] %t
                    call 0:bv32, %d, return
                  return: ret", if change == "wrong guard" { "ne" } else { "eq" }),
                3 => format!("%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, {offset}:bv64\nwrite_mem[bv8, le, align=1] %q, 1:bv8\nret"),
                4 => "%p: bv64 = read_reg[1, bv64]
                    %v: bv64 = read_mem[bv64, le, align=1] %p
                    %ptr: bv64 = read_mem[bv64, le, align=1] %v
                    call 0:bv32, %ptr, end
                  end: ret".into(),
                _ => "ret".into(),
            };
            // The identical static words prune a competing constructor.
            // Only concrete words can justify that pruning at runtime.
            let compare = compares && entry.pc == 1;
            let text = if compare { format!("%f: bv64 = read_mem[bv64, le, align=1] 0x5000:bv64
                %g: bv64 = read_mem[bv64, le, align=1] 0x5008:bv64
                %alias: bv1 = eq %f, %g
                br_if %alias, other, normal
              other: call 0:bv32, 6:bv64, return_other
              return_other: ret
              normal: {text}") } else { text };
            let f = parse(&format!("fn @body() -> () {{ entry: {text} }}"))?;
            let mut found = Discovery::default();
            let mut sources = Provenance::new();
            for (n, b) in f.blocks.iter().enumerate() {
                let id = BlockId(n as u32);
                for site in (0..b.insts.len()).map(|i| Site::Inst(id, i)).chain([Site::Term(id)]) {
                    sources.insert(site, vec![SourceInst { address: entry, bytes: Box::new([0]) }].into());
                }
            }
            if compare {
                use ir_analysis::discover::{Tails, discover_scoped};
                let mut code = Some(arch_common::Lifted::new(f, sources, 1));
                let limits = Limits { max_functions: 1, ..Default::default() };
                return discover_scoped(&[entry], abi, image, limits, |_, a| Ok(if a == entry { code.take() } else { None }),
                    None, Tails { starts:&|_| false, enabled:false, contract:FrameContract::AbiPrivateLocals,
                        local_tables:None, numeric_readonly });
            }
            found.functions.insert(entry, f);
            found.provenance.insert(entry, sources);
            Ok(found)
        })?;
        if compares {
            assert_eq!(rows[0].static_only_reads(), !allowed);
            assert_eq!(rows[0].factory_check.is_some(), allowed);
            if !allowed { assert!(products.exports[&at(1)].is_dispatch_only(abi)); }
        }
        if missing {
            assert_eq!(products.dispatch_tables[0].targets, [4,5,3,5].map(|p| at(p).into()));
            assert!(!rows.iter().any(|r| r.method_slots.contains(&(0x4000,3))));
            assert!(products.exports.contains_key(&at(8)));
        }
        let flow = products.exports[&at(1)].flow.as_deref();
        assert_eq!(flow.is_some_and(|f| f.vptr_immutable_post_ctor), allowed, "{enabled} {slot} {offset} {change} {flow:?} {:?} {:?}",
            (&rows[1].input_types, &rows[1].receiver_stamps), products.dispatch_tables);
        if let Some(flow) = flow.filter(|f| f.vptr_immutable_post_ctor) {
            assert!(flow.fresh.is_none());
            assert!(matches!(flow.stamps.as_slice(), [s] if s.returned && s.writer == at(2).into() && s.table == 0x4000));
        }
    }
    Ok(())
}

#[test]
fn immutable_requires_opt_in_rtti_and_no_receiver_rebinding() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let owner = at(0x100);
    let ctor = at(0x200);
    let method = at(0x400);
    let text = "%p: bv64 = read_reg[1, bv64]
        call 0:bv32, 0x200:bv64, next
      next:
        write_reg[1, bv64] %p
        call 0:bv32, 0x300:bv64, last
      last:
        %base: bv64 = add %p, 24:bv64
        %v: bv64 = read_mem[bv64, le, align=1] %base
        %ptr: bv64 = read_mem[bv64, le, align=1] %v
        call 0:bv32, %ptr, end
      end: ret";
    for (enabled, reg, offset, change, allowed) in [
        (false, None, 0, "", false), (true, None, 0, "", true), (true, Some(1), 24, "", false),
        (true, Some(3), 24, "", true), (true, Some(2), 8, "", true), (true, Some(1), 8, "frame", true),
        (true, Some(1), 8, "saved", true), (true, None, 0, "receiver", true),
        (true, None, 0, "saved vptr", true), (true, None, 0, "spilled vptr", true),
        (true, None, 0, "exit", false), (true, None, 0, "tail", false),
        (true, None, 0, "call", false), (true, None, 0, "indirect", false),
        (true, None, 0, "destroy", false), (true, None, 0, "indexed", false),
        (true, None, 0, "static-only owner", false),
    ] {
        let mut constructor = local_abi(ctor, "%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 24:bv64\nwrite_mem[bv64, le, align=1] %q, 0x4000:bv64\nret", abi)?;
        constructor.wire.receiver_stamps.push(flow::Stamp { returned: false, register: 1, offset: 24, table: 0x4000,
            writer: ctor.into(), store: at(0x202).into(), stack_frame: false, open_call_preservation: false });
        let mut target = local_abi(method, "ret", abi)?;
        target.wire.method_slots.push((0x4000, 0));
        let barrier = reg.map_or_else(|| "ret".to_owned(), |reg| format!(
            "%p: bv64 = read_reg[{reg}, bv64]\n%q: bv64 = add %p, {offset}:bv64\nwrite_mem[bv8, le, align=1] %q, 0:bv8\nret"));
        let barrier = if change == "indexed" { "%p: bv64 = read_reg[1, bv64]
            %x: bv64 = read_reg[2, bv64]
            %q: bv64 = add %p, %x
            write_mem[bv8, le, align=1] %q, 0:bv8
            ret".to_owned() } else { barrier };
        let mut catalog = [local_abi(owner, text, abi)?, constructor, local_abi(at(0x300), &barrier, abi)?, target];
        let body = catalog[0].flow.as_mut().expect("reader");
        match change {
            "frame" | "saved" => {
                let arg = &mut body.blocks[1].arguments.iter_mut().find(|(r, _)| r.0 == 1).expect("binding").1;
                arg.conditions.open_call_preservation = change == "saved";
                arg.conditions.stack_frame = change == "frame";
            }
            "receiver" => body.reads.get_mut(&At { block: BlockId(2), index: 1 }).expect("receiver").0
                .conditions.open_call_preservation = true,
            "saved vptr" | "spilled vptr" => {
                let vptr = &mut body.reads.get_mut(&At { block: BlockId(2), index: 2 }).expect("slot").0;
                vptr.conditions.open_call_preservation = change == "saved vptr";
                vptr.conditions.stack_frame = change == "spilled vptr";
            }
            "static-only owner" => catalog[0].wire.diagnostics.push(crate::STATIC_ONLY_READS.into()),
            "destroy" => catalog[2].wire.method_slots.push((0x4100, 0)),
            "exit" => catalog[1].flow.as_mut().expect("ctor").exits.clear(),
            "tail" => catalog[1].flow.as_mut().expect("ctor").blocks[0].unresolved_tail = true,
            "call" => catalog[1].flow.as_mut().expect("ctor").blocks[0].callee = Some(method),
            "indirect" => catalog[1].flow.as_mut().expect("ctor").blocks[0].indirect_call = true,
            _ => {}
        }
        let indices = catalog.iter().enumerate().map(|(i,f)| (Address::from(f.wire.entry),i)).collect();
        let mut call = collected();
        call.sources.insert(BlockId(2), owner.into());
        call.facts.sites.push(IndirectSite { block: BlockId(2), transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        let items = BTreeMap::from([(owner, call)]);
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|_| true, &|_| false, None, &|_| Default::default(), &BTreeMap::new(), None, None);
        for (reason, tag) in [("target_budget_capped", "target_edge_cap"), ("join_budget_capped", "join_work")] {
            joined.records.get_mut(&owner).expect("row")[0].reason = Some(reason.into());
            immutable::apply(&catalog, &indices, &[0x4000], &mut joined, &items, abi, &Default::default(), &BTreeMap::new());
            let refused = &joined.records[&owner][0];
            assert_eq!(refused.reason.as_deref(), Some(reason));
            assert_eq!(admission_limit(refused), Some(tag));
            assert!(refused.targets.is_empty() && refused.completeness == Completeness::Open);
            assert_eq!((joined.profile.open, joined.profile.uncorroborated), (1, 0));
        }
        joined.records.get_mut(&owner).expect("row")[0].reason = None;
        immutable::apply(&catalog, &indices, if enabled { &[0x4000] } else { &[] }, &mut joined, &items, abi, &Default::default(), &BTreeMap::new());
        let row = &joined.records[&owner][0];
        if allowed {
            assert_eq!(row.targets, [method.into()]);
            assert_eq!(row.completeness, Completeness::Corroborated);
            assert_eq!(row.evidence.vptr_immutable_post_ctor.expect("premise").installation.offset, 24);
            if matches!(change, "frame" | "spilled vptr") {
                assert!(row.evidence.conditions.stack_frame && row.evidence.writers[0].conditions.stack_frame);
                assert_eq!(joined.edges[&owner][0].kind, EdgeKind::IndirectAbi);
            }
            else if !change.is_empty() { assert!(row.evidence.conditions.open_call_preservation); }
            else { immutable_archive(row)?; }
        } else { assert_eq!(row.completeness, Completeness::Open); }
    }
    Ok(())
}

#[test]
fn final_derived_stamp_must_dominate_every_exit_and_survive_nested_barriers() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let owner = at(0x100);
    let ctor = at(0x200);
    let program = "%p: bv64 = read_reg[1, bv64]
        call 0:bv32, 0x200:bv64, fork
      fork:
        %c: bv1 = read_reg[19, bv1]
        br_if %c, left, right
      left:
        write_reg[1, bv64] %p
        call 0:bv32, 0x300:bv64, use
      right:
        %q: bv64 = add %p, 16:bv64
        write_mem[bv32, le, align=1] %q, 1:bv32
        jump use
      use:
        %v: bv64 = read_mem[bv64, le, align=1] %p
        %f: bv64 = read_mem[bv64, le, align=1] %v
        call 0:bv32, %f, done
      done: ret";
    for (conflict, delta, expected) in [(false, 8, true), (true, 8, false), (false, 7, false)] {
        let other = if conflict { "write_mem[bv64, le, align=1] %p, 0x5000:bv64" } else { "" };
        let mut constructor = local_abi(ctor, &format!("%p: bv64 = read_reg[1, bv64]
            call 0:bv32, 0x600:bv64, derived
          derived:
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            %c: bv1 = read_reg[19, bv1]
            br_if %c, first, second
          first: ret
          second: {other}
            ret"), abi)?;
        for table in [0x4000, 0x5000] {
            constructor.wire.receiver_stamps.push(flow::Stamp { returned: false, register: 1, offset: 0, table,
                writer: ctor.into(), store: ctor.into(), stack_frame: false, open_call_preservation: false });
        }
        let mut method = local_abi(at(0x400), "ret", abi)?;
        method.wire.method_slots.push((0x4000, 0));
        let catalog = [
            local_abi(owner, program, abi)?, constructor,
            local_abi(at(0x300), "call 0:bv32, 0x500:bv64, next\nnext: ret", abi)?, method,
            local_abi(at(0x500), &format!("%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, {delta}:bv64
                write_mem[bv8, le, align=1] %q, 1:bv8\nret"), abi)?,
            local_abi(at(0x600), "%p: bv64 = read_reg[1, bv64]\nwrite_mem[bv64, le, align=1] %p, 0x5000:bv64\nret", abi)?,
        ];
        let indices = catalog.iter().enumerate().map(|(i,f)| (Address::from(f.wire.entry),i)).collect();
        let mut call = collected();
        call.sources.insert(BlockId(4), owner.into());
        call.facts.sites.push(IndirectSite { block: BlockId(4), transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        let items = BTreeMap::from([(owner, call)]);
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|_| true, &|_| false, None, &|_| Default::default(), &BTreeMap::new(), None, None);
        immutable::apply(&catalog, &indices, &[0x4000, 0x5000], &mut joined, &items, abi, &Default::default(), &BTreeMap::new());
        let row = &joined.records[&owner][0];
        assert_eq!(row.evidence.vptr_immutable_post_ctor.map(|p| p.installation.table), expected.then_some(0x4000));
        assert_eq!(row.completeness, if expected { Completeness::Corroborated } else { Completeness::Open });
    }
    Ok(())
}

#[test]
fn local_factory_result_survives_only_non_retiring_virtual_calls() -> Result<(), String> {
    let abi = &arch_x86::WIN64;
    let (owner, ctor, factory, target) = (at(0x100), at(0x200), at(0x300), at(0x400));
    for (enabled, slot, destination, accepted) in [
        (true, 16, "%field", true), (true, 8, "%field", false), (true, 0, "%field", false),
        (true, 16, "%saved", false), (false, 16, "%field", false), (true, 16, "0x9000:bv64", false),
        (true, 24, "%field", false), (true, 32, "%field", false),
    ] {
        let caller = local_abi(owner, &format!("call 0:bv32, 0x300:bv64, init
          init:
            %p: bv64 = read_reg[0, bv64]
            write_reg[3, bv64] %p
            write_reg[1, bv64] %p
            %t: bv64 = read_mem[bv64, le, align=1] %p
            %first: bv64 = add %t, {slot}:bv64
            %init: bv64 = read_mem[bv64, le, align=1] %first
            call 0:bv32, %init, use
          use:
            %saved: bv64 = read_reg[3, bv64]
            %field: bv64 = add %saved, 32:bv64
            write_mem[bv64, le, align=1] {destination}, 0x5000:bv64
            %v: bv64 = read_mem[bv64, le, align=1] %saved
            %last: bv64 = add %v, 24:bv64
            %method: bv64 = read_mem[bv64, le, align=1] %last
            call 0:bv32, %method, end
          end: ret"), abi)?;
        let mut constructor = local_abi(ctor, "%p: bv64 = read_reg[1, bv64]
            write_mem[bv64, le, align=1] %p, 0x4000:bv64
            write_reg[0, bv64] %p
            ret", abi)?;
        constructor.wire.receiver_stamps.push(flow::Stamp { returned: false, register: 1, offset: 0, table: 0x4000,
            writer: ctor.into(), store: at(0x201).into(), stack_frame: false, open_call_preservation: false });
        let mut make = local_abi(factory, "call 0:bv32, 0x200:bv64, made
          made: ret", abi)?;
        make.direct.push((BlockId(0), ctor));
        if slot == 32 {
            make.flow.as_mut().expect("body").blocks[1].clobber = Some(0);
            make.wire.effects.host_observer = true;
            make.wire.effects.barrier = true;
        }
        let mut method = local_abi(target, "ret", abi)?;
        method.wire.method_slots.extend([(0x4000, 2), (0x4000, 3)]);
        if slot == 24 {
            method.wire.effects.arch_host_observer = true;
            method.wire.effects.host_observer = true;
            method.wire.effects.barrier = true;
        }
        let catalog = [caller, constructor, make, method];
        let indices = catalog.iter().enumerate().map(|(i,f)| (Address::from(f.wire.entry),i)).collect();
        let mut call = collected();
        call.sources.insert(BlockId(2), owner.into());
        call.facts.sites.push(IndirectSite { block: BlockId(2), transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        let items = BTreeMap::from([(owner, call)]);
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|_| true, &|_| false, None, &|_| Default::default(), &BTreeMap::new(), None, None);
        immutable::apply(&catalog, &indices, if enabled { &[0x4000] } else { &[] }, &mut joined, &items, abi, &Default::default(), &BTreeMap::new());
        let row = &joined.records[&owner][0];
        if slot == 24 {
            assert!(joined.leaf_relays[&owner].iter().any(|d| d.contains("constructor_host_observer")
                && d.contains("callee=0x400 observer=barrier")), "{:?}", joined.leaf_relays);
        } else if slot == 32 {
            assert!(joined.leaf_relays[&owner].iter().any(|d| d.contains("constructor_host_observer")
                && d.contains("observer=barrier") && !d.contains("callee=")), "{:?}", joined.leaf_relays);
        }
        if accepted {
            assert_eq!(row.targets, [target.into()]);
            assert_eq!(row.completeness, Completeness::Corroborated);
            assert!(row.evidence.conditions.open_call_preservation && row.evidence.fresh.is_none());
            let proof = row.evidence.vptr_immutable_post_ctor.expect("local factory");
            assert_eq!(proof.factory, Some(factory.into()));
            assert_eq!(proof.installation.writer, ctor.into());
        } else {
            assert_eq!(row.completeness, Completeness::Open);
            assert!(row.targets.is_empty());
        }
    }
    Ok(())
}

#[test]
fn installed_receiver_requires_matching_generation_and_all_argument_lanes() -> Result<(),String> {
    installations(&[("clean",true),("overwrite",false),("select",false),("other",false),
        ("secondary",false),("unused secondary",false),("unused receiver",false),
        ("literal store",false),("literal call",false),("literal clean",true),("indirect tail",false),
        ("constructor alias",false),("old table",false),("new table",true),("alignment",false)])
}

#[test]
fn unused_inputs_cannot_hide_forwarded_destructors_or_tails() -> Result<(),String> {
    installations(&[("forward destructor",false),("forward tail",false),("leaf",true)])
}

#[test]
fn unresolved_return_can_alias_a_literal_receiver_without_arguments() -> Result<(),String> {
    installations(&[("literal result",false)])
}

#[test]
fn null_arm_plus_displacement_can_alias_a_literal_receiver() -> Result<(),String> {
    installations(&[("literal nullable",false)])
}

fn installations(cases: &[(&str,bool)]) -> Result<(),String> {
    let abi = &arch_x86::WIN64;
    let owner = at(1);
    for &(case,expected) in cases {
        let barrier = match case {
            "overwrite" => "write_mem[bv64, le, align=1] %original, 0x5000:bv64\n jump use",
            "select" => "%flag: bv1 = read_reg[19, bv1]
                %arg: bv64 = select %flag, %original, 0x7000:bv64
                write_reg[2, bv64] %arg
                call 0:bv32, 5:bv64, use",
            "other" => "%old: bv64 = read_mem[bv64, le, align=1] %other
                %word: bv64 = add %old, 16:bv64
                %method: bv64 = read_mem[bv64, le, align=1] %word
                write_reg[1, bv64] %other
                write_reg[2, bv64] %original
                call 0:bv32, %method, use",
            "literal call" => "%flag: bv1 = read_reg[19, bv1]
                %arg: bv64 = select %flag, 0x6008:bv64, 0x7000:bv64
                write_reg[2, bv64] %arg
                call 0:bv32, 5:bv64, use",
            "literal store" => "%flag: bv1 = read_reg[19, bv1]
                %arg: bv64 = select %flag, 0x6008:bv64, 0x7000:bv64
                write_mem[bv64, le, align=1] %arg, 0:bv64
                jump use",
            "forward destructor" | "forward tail" | "leaf" => "write_reg[1, bv64] %q\ncall 0:bv32, 8:bv64, use",
            "literal result" => "call 0:bv32, 8:bv64, store
              store: %addr: bv64 = read_reg[0, bv64]
                write_mem[bv8, le, align=1] %addr, 0:bv8
                jump use",
            "literal nullable" => "write_reg[1, bv64] %other
                call 0:bv32, 8:bv64, store
              store: %maybe: bv64 = read_reg[0, bv64]
                %addr: bv64 = add %maybe, 0x6008:bv64
                write_mem[bv8, le, align=1] %addr, 0:bv8
                jump use",
            "indirect tail" => "write_reg[1, bv64] %q\ncall 0:bv32, 7:bv64, use",
            "unused receiver" => "write_reg[1, bv64] %q\ncall 0:bv32, 6:bv64, use",
            "secondary" | "unused secondary" => "%base: bv64 = add %q, 24:bv64
                write_reg[1, bv64] %base
                call 0:bv32, 6:bv64, use",
            _ => "jump use",
        };
        let align = if case == "alignment" { 32 } else { 1 };
        let setup = if case.starts_with("literal") { "write_reg[1, bv64] 0x6000:bv64" } else { "" };
        let reader = local_abi(owner,&format!("%p: bv64 = read_reg[1, bv64]
            %other: bv64 = read_reg[2, bv64]
            %original: bv64 = add %p, 8:bv64
            {setup}
            call 0:bv32, 2:bv64, after
          after: %q: bv64 = read_reg[0, bv64]
            {barrier}
          use: %t: bv64 = read_mem[bv64, le, align=1] %q
            %slot: bv64 = add %t, 16:bv64
            %f: bv64 = read_mem[bv64, le, align={align}] %slot
            call 0:bv32, %f, done
          done: ret"),abi)?;
        let wrapper = local_abi(at(2),&format!("%p: bv64 = read_reg[1, bv64]
            %arg: bv64 = add %p, 8:bv64
            write_reg[1, bv64] %arg
            {}
            call 0:bv32, 3:bv64, done
          done: ret", if case == "constructor alias" { "write_reg[2, bv64] %arg" } else { "" }),abi)?;
        let store = "write_mem[bv64, le, align=1] %p, 0x4000:bv64";
        let load = "%t: bv64 = read_mem[bv64, le, align=1] %p
            %slot: bv64 = add %t, 16:bv64
            %f: bv64 = read_mem[bv64, le, align=1] %slot";
        let body = match case {
            "old table" => format!("{load}\n{store}\ncall 0:bv32, %f, done\ndone:"),
            "new table" => format!("{store}\n{load}\ncall 0:bv32, %f, done\ndone:"),
            "constructor alias" => format!("{store}\n%second: bv64 = read_reg[2, bv64]\nwrite_mem[bv64, le, align=1] %second, 0:bv64"),
            _ => store.into(),
        };
        let mut ctor = local_abi(at(3),&format!("%p: bv64 = read_reg[1, bv64]\n{body}\nwrite_reg[0, bv64] %p\nret"),abi)?;
        ctor.wire.receiver_stamps.push(flow::Stamp { returned:false,register:1,offset:0,table:0x4000,writer:at(3).into(),
            store:at(if case == "old table" { 7 } else { 4 }).into(),stack_frame:false,open_call_preservation:false });
        let mut method = local_abi(at(4),"ret",abi)?;
        method.wire.method_slots.push((0x4000,2));
        let clobber = local_abi(at(5),"%arg: bv64 = read_reg[2, bv64]\nwrite_mem[bv64, le, align=1] %arg, 0:bv64\nret",abi)?;
        let mut dtor = local_abi(at(6),"%arg: bv64 = read_reg[2, bv64]\nwrite_reg[0, bv64] %arg\nret",abi)?;
        dtor.wire.method_slots.push((0x4100,0));
        if case.starts_with("unused") {
            dtor.wire.inputs.push(2);
            dtor.wire.direct_inputs.push(2);
        }
        let mut tail = local_abi(at(7),"%p: bv64 = read_reg[1, bv64]
            %target: bv64 = read_reg[8, bv64]
            write_reg[1, bv64] 0:bv64
            write_reg[2, bv64] %p
            indirect_jump 0:bv32, %target",abi)?;
        tail.verify_flow_exits();
        let mut helper = local_abi(at(8),match case {
            "literal result" => "%flag: bv1 = read_reg[19, bv1]
                %result: bv64 = select %flag, 0x6008:bv64, 0x7000:bv64
                write_reg[0, bv64] %result
                ret",
            "literal nullable" => "%flag: bv1 = read_reg[19, bv1]
                %x: bv64 = read_reg[1, bv64]
                br_if %flag, yes, no
              yes: write_reg[0, bv64] %x
                ret
              no: write_reg[0, bv64] 0:bv64
                ret",
            "forward destructor" => "%x: bv64 = read_reg[2, bv64]
                write_reg[0, bv64] %x
                call 0:bv32, 6:bv64, out
              out: ret",
            "forward tail" => "%x: bv64 = read_reg[2, bv64]\nindirect_jump 0:bv32, %x",
            _ => "%x: bv64 = read_reg[2, bv64]\nwrite_reg[0, bv64] %x\nret",
        },abi)?;
        if case.starts_with("forward") || case == "leaf" {
            helper.wire.inputs.push(2);
            helper.wire.direct_inputs.push(2);
        }
        helper.verify_flow_exits();
        let site = BlockId(if matches!(case,"literal result" | "literal nullable") { 3 } else { 2 });
        let catalog = [reader,wrapper,ctor,method,clobber,dtor,tail,helper];
        let indices = catalog.iter().enumerate().map(|(i,f)| (Address::from(f.wire.entry),i)).collect();
        let mut item = collected();
        item.sources.insert(site,owner.into());
        item.facts.sites.push(IndirectSite { block:site,transfer:Some(Transfer::Context(owner.context)),
            conditions:Default::default(),extension:None,origin:None });
        let items = BTreeMap::from([(owner,item)]);
        let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
            &|_| true,&|_| false,None,&|_| Default::default(),&BTreeMap::new(),None,None);
        immutable::apply(&catalog,&indices,&[0x4000],&mut joined,&items,abi,&Default::default(),&BTreeMap::new());
        assert_eq!(joined.records[&owner][0].targets == [at(4).into()],expected,"{case}");
    }
    Ok(())
}

#[test]
fn loop_carried_nullable_result_is_not_a_counter_operand() -> Result<(),String> {
    let abi = &arch_x86::WIN64;
    for repeating in [false,true] {
        let edge = if repeating { "jump allocate" } else { "ret" };
        let f = local_abi(at(1),&format!("jump allocate
          allocate: call 0:bv32, 2:bv64, next
          next: %p: bv64 = read_reg[0, bv64]
            %flag: bv1 = read_reg[19, bv1]
            br_if %flag, lookup(%p), lookup(0:bv64)
          lookup(%arg: bv64): %nonzero: bv1 = ne %arg, 0:bv64
            br_if %nonzero, credit, done
          credit: write_reg[1, bv64] %arg
            call 0:bv32, 3:bv64, done
          done: {edge}"),abi)?;
        let body = f.flow.as_ref().expect("flow");
        let credit = &body.blocks[4];
        assert_eq!(credit.exact(RegId(1)).map(|p| p.base),(!repeating).then_some(Base::Result(BlockId(1),RegId(0))));
        if repeating { assert!(credit.projected.iter().any(|(r,p)| *r == RegId(1) && matches!(p,flow::Projection::Unresolved(_)))); }
    }
    Ok(())
}

#[test]
fn recursive_register_callbacks_follow_only_the_forwarded_formal() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let abi = &arch_x86::WIN64;
    let runs = BTreeMap::new();
    let catalog = [
        local(at(1), "write_reg[1, bv64] 0x400:bv64\nwrite_reg[2, bv64] 0x500:bv64
            call 0:bv32, 2:bv64, next\nnext: ret", &image)?,
        local(at(2), "%p: bv64 = read_reg[1, bv64]\nwrite_reg[2, bv64] %p
            call 0:bv32, 3:bv64, next\nnext: write_reg[1, bv64] %p
            call 0:bv32, 2:bv64, end\nend: ret", &image)?,
        local(at(3), "%p: bv64 = read_reg[2, bv64]\ncall 0:bv32, %p, next\nnext: ret", &image)?,
    ];
    let world = test_world(&catalog, &image, &runs);
    let site = IndirectSite { block: BlockId(0), transfer: Some(Transfer::Context(at(3).context)),
        conditions: Default::default(), extension: None, origin: Some(Origin::Parameter(RegId(2))) };
    let mut budget = MAX_SITE_WORK;
    let (targets, _, actuals) = world.forwarded_callback(at(3), &site, abi, &|_| true, &mut budget).expect("argument");
    assert!(actuals.iter().any(|a| a.caller == at(1).into() && a.formal == 1));
    assert_eq!(targets, BTreeSet::from([at(0x400)]));
    Ok(())
}

#[test]
fn stack_argument_callbacks_are_callee_relative_and_not_shadow_space() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let abi = &arch_x86::WIN64;
    let runs = BTreeMap::new();
    for (offset, write, overwrite, expected) in [(48, "", "", true), (32, "", "", false),
        (48, "write_mem[bv8, le, align=1] %q, 0:bv8", "", false),
        (48, "", "write_mem[bv64, le, align=1] %q, 0x500:bv64", false),
        (48, "", "write_mem[bv8, le, align=1] %q, 0:bv8", false),
        (48, "", "call 0:bv32, 3:bv64, after\nafter:", false),
    ] {
        let catalog = [
            local(at(1), &format!("%sp: bv64 = read_reg[4, bv64]
                %top: bv64 = sub %sp, 64:bv64
                %q: bv64 = add %top, {offset}:bv64
                write_mem[bv64, le, align=1] %q, 0x400:bv64
                {write}
                write_reg[4, bv64] %top
                call 0:bv32, 2:bv64, next
              next: ret"), &image)?,
            local(at(2), &format!("%sp: bv64 = read_reg[4, bv64]
                %q: bv64 = add %sp, {offset}:bv64
                {overwrite}
                %p: bv64 = read_mem[bv64, le, align=1] %q
                call 0:bv32, %p, next
              next: ret"), &image)?,
        ];
        let world = test_world(&catalog, &image, &runs);
        let observed = writers::Observed::build(&world, abi, &|a| a == at(0x400));
        let site = IndirectSite { block: BlockId(u32::from(overwrite.starts_with("call"))), transfer: Some(Transfer::Context(at(2).context)),
            conditions: Default::default(), extension: None, origin: None };
        let result = observed.lookup(&world, at(2), &site);
        assert_eq!(result.is_some(), expected);
        if let Some((cell, accounting, proof,_)) = result {
            assert_eq!(accounting.coverage, crate::WriterCoverage::OpaqueOrExternal);
            assert_eq!(accounting.field.byte_offset, offset);
            assert_eq!(cell.writers[0].source, Some(at(4).into()));
            assert_eq!(cell.writers[0].target, at(0x400).into());
            assert!(proof.stack_frame);
        }
    }
    Ok(())
}

#[test]
fn parameter_callback_requires_shared_object_not_same_offset() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let abi = &arch_x86::WIN64;
    let owner = at(3);
    let runs = BTreeMap::new();
    for reg in [1, 2] {
        let catalog = [
            local(at(1), &format!("%p: bv64 = read_reg[{reg}, bv64]
                call 0:bv32, 2:bv64, next
              next:
                write_reg[1, bv64] %p
                call 0:bv32, 3:bv64, end
              end: ret"), &image)?,
            local(at(2), "%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64
                write_mem[bv64, le, align=1] %q, 0x400:bv64\nret", &image)?,
            local(owner, "%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64
                %fn: bv64 = read_mem[bv64, le, align=1] %q\ncall 0:bv32, %fn, end\nend: ret", &image)?,
        ];
        let world = test_world(&catalog, &image, &runs);
        let observed = writers::Observed::build(&world, abi, &|a| a == at(0x400));
        let site = IndirectSite { block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None };
        let result = observed.lookup(&world, owner, &site);
        assert_eq!(result.is_some(), reg == 1);
        if let Some((cell, accounting, _,_)) = result {
            assert_eq!(accounting.coverage, crate::WriterCoverage::OpaqueOrExternal);
            assert_eq!(accounting.field.base, crate::FieldBase::Object(owner.into()));
            assert_eq!(cell.writers[0].source, Some(at(4).into()));
            assert_eq!(cell.writers[0].target, at(0x400).into());
        }
    }
    Ok(())
}

#[test]
fn physical_join_rebases_both_field_and_writer_on_the_reader() -> Result<(),String> {
    let image = ReadOnlyImage::new(&[])?;
    let owner = at(3);
    let catalog = [
        local(at(1),"write_reg[1, bv64] 0x6000:bv64
            write_reg[2, bv64] 0x400:bv64
            call 0:bv32, 2:bv64, next
          next: write_reg[1, bv64] 0x6000:bv64
            call 0:bv32, 3:bv64, end
          end: ret",&image)?,
        local(at(2),"%p: bv64 = read_reg[1, bv64]
            %f: bv64 = read_reg[2, bv64]
            %q: bv64 = add %p, 32:bv64
            write_mem[bv64, le, align=1] %q, %f
            ret",&image)?,
        local(owner,"%p: bv64 = read_reg[1, bv64]
            %q: bv64 = add %p, 32:bv64
            %f: bv64 = read_mem[bv64, le, align=1] %q
            call 0:bv32, %f, done
          done: ret",&image)?,
        local(at(0x400),"ret",&image)?,
    ];
    let mut items: BTreeMap<_,_> = catalog.iter().map(|e| (Address::from(e.wire.entry),collected())).collect();
    let call = items.get_mut(&owner).expect("reader");
    call.sources.insert(BlockId(0),owner.into());
    call.facts.sites.push(IndirectSite { block:BlockId(0),transfer:Some(Transfer::Context(owner.context)),
        extension:None,conditions:Default::default(),origin:None });
    let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
        &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
    resolve(&catalog,&items,&mut joined,&arch_x86::WIN64,&image,None,None,&|_| Default::default(),
        Transport { all_image_roots:true,..Default::default() });
    let row = &joined.records[&owner][0];
    assert_eq!(row.targets,[at(0x400).into()]);
    assert_eq!(row.evidence.writer_accounting.expect("joined").field,
        crate::FieldKey { base:crate::FieldBase::Object(owner.into()),byte_offset:32 });
    assert_eq!(row.evidence.writers[0].base,32);
    assert_eq!(row.evidence.writers[0].parameter,Some(2));
    Ok(())
}

#[test]
fn linked_only_rtti_requires_opt_in_not_a_local_table() -> Result<(), String> {
    use ir_analysis::effects::{ExportSummary, Placement};
    let abi = &arch_x86::WIN64;
    let (owner,binding,target) = (at(1),at(0x200),at(0x8300));
    let stamp = flow::Stamp { returned:true, register:0, offset:0, table:0x4000, writer:at(0x200).into(), store:at(0x208).into(),
        stack_frame:false, open_call_preservation:true };
    let (_,scheme) = ExportSummary::opaque_declared(abi).import(&[])?;
    let mut summary = ExportSummary::new(&Default::default(), &scheme);
    summary.flow = Some(Box::new(flow::ExportFlow { entry:at(0x100).into(), vptr_immutable_post_ctor:true,
        stamps:vec![stamp], extents:vec![], fresh:None }));
    let imports = BTreeMap::from([(binding,(summary,vec![Placement { start:0,end:0x5000,window:0x8000 }]))]);
    let sources = BTreeMap::from([(binding,"library".into())]);
    let tables = BTreeMap::from([(0xc000,crate::DispatchTable { base:0xc000,bits:64,big_endian:false,targets:vec![target.into()] })]);
    let transport = Transport { imports:Some(&imports),sources:Some(&sources),..Default::default() };
    let helper = at(0x300);
    let method = at(0x400);
    let mut catalog = [local_abi(owner,"call 0:bv32, 0x200:bv64, next
      next: %p: bv64 = read_reg[0, bv64]
        write_reg[1, bv64] %p
        call 0:bv32, 0x300:bv64, use
      use: %v: bv64 = read_mem[bv64, le, align=1] %p
        %ptr: bv64 = read_mem[bv64, le, align=1] %v
        call 0:bv32, %ptr, end
      end: ret",abi)?,local_abi(helper,"indirect_jump 0:bv32, 0x400:bv64",abi)?,local_abi(method,"ret",abi)?];
    let mut item = collected();
    item.sources.insert(BlockId(2),owner.into());
    item.facts.sites.push(IndirectSite { block:BlockId(2), transfer:Some(Transfer::Context(owner.context)),
        conditions:Default::default(), extension:None, origin:None });
    let items = BTreeMap::from([(owner,item)]);
    let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
        &|_| true,&|_| false,None,&|_| Default::default(),&BTreeMap::new(),None,None);
    for (enabled, tainted) in [(false,false),(true,true),(true,false)] {
        if tainted { catalog[0].wire.diagnostics.push(crate::STATIC_ONLY_READS.into()); }
        let links = immutable::Links::new(&transport,&tables,abi,enabled);
        immutable::apply(&catalog,&BTreeMap::from([(owner,0),(helper,1),(method,2)]),&[],&mut joined,&items,abi,&links,&BTreeMap::new());
        let row = &joined.records[&owner][0];
        let allowed = enabled && !tainted;
        assert_eq!(row.targets == [target.into()],allowed);
        assert_eq!(row.evidence.linked_exports.iter().any(|l| l.vptr_immutable_post_ctor),allowed);
        assert_eq!(joined.vptr_checks.contains_key(&owner),allowed);
        if tainted { catalog[0].wire.diagnostics.pop(); }
    }
    let forwarding = &mut catalog[1];
    forwarding.wire.record_returning_tails(forwarding.flow.as_ref().expect("body"));
    assert_eq!(forwarding.wire.returning_tails,[(0,helper.into(),method.into())]);
    Ok(())
}

#[test]
fn callback_cursor_discloses_the_premise_of_a_disjoint_store() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let runs = BTreeMap::new();
    let owner = at(1);
    let site = IndirectSite { block: BlockId(1), transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: None };
    for (slot, conditional) in [("%spill", false), ("%fp", true)] {
        let catalog = [local(owner, &format!("
            %sp: bv64 = read_reg[4, bv64]
            %spill: bv64 = sub %sp, 16:bv64
            %push: bv64 = sub %sp, 80:bv64
            write_reg[4, bv64] %push
            write_reg[5, bv64] %spill
            write_mem[bv64, le, align=1] %spill, 0x5000:bv64
            call 0:bv32, 2:bv64, next
          next:
            %fp: bv64 = read_reg[5, bv64]
            %other: bv64 = read_mem[bv64, le, align=1] {slot}
            %before: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64
            write_mem[bv64, le, align=1] %before, 0x400:bv64
            write_mem[bv64, le, align=1] %other, 0:bv64
            %after: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64
            %f: bv64 = read_mem[bv64, le, align=1] %after
            call 0:bv32, %f, done
          done: ret"), &image)?];
        let world = test_world(&catalog, &image, &runs);
        let observed = writers::Observed::build(&world, &arch_x86::WIN64, &|t| t == at(0x400));
        let (cell, _, conditions, _) = observed.lookup(&world, owner, &site).expect("intact cursor");
        assert!(cell.targets.contains_key(&at(0x400)));
        assert_eq!(conditions.open_call_preservation, conditional);
    }
    Ok(())
}

#[test]
fn known_replacement_separates_callback_pointer_fields() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let runs = BTreeMap::new();
    let site = IndirectSite { block:BlockId(0), transfer:Some(Transfer::Context(at(1).context)),
        conditions:Default::default(), extension:None, origin:None };
    for cell in ["%receiver", "0x4000:bv64"] {
        for replaced in [false,true] {
            let overwrite = if replaced { format!("write_mem[bv8, le, align=1] {cell}, 0:bv8") } else { String::new() };
            let catalog = [local(at(1),&format!("%receiver: bv64 = read_reg[1, bv64]
                %before: bv64 = read_mem[bv64, le, align=1] {cell}
                write_mem[bv64, le, align=1] %before, 0x400:bv64
                {overwrite}
                %after: bv64 = read_mem[bv64, le, align=1] {cell}
                %f: bv64 = read_mem[bv64, le, align=1] %after
                call 0:bv32, %f, done
              done: ret"), &image)?];
            let world = test_world(&catalog,&image,&runs);
            let observed = writers::Observed::build(&world,&arch_x86::WIN64,&|t| t == at(0x400));
            assert_eq!(observed.lookup(&world,at(1),&site).is_some(),!replaced,"{cell}");
        }
    }
    Ok(())
}

#[test]
fn grounded_coordinates_beat_shape_and_distant_conflicts_veto_it() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let runs = BTreeMap::new();
    let site = IndirectSite { block:BlockId(0), transfer:Some(Transfer::Context(at(3).context)),
        conditions:Default::default(), extension:None, origin:None };
    let field = |offset,width| crate::ParamField { site:(0,0), register:1, offset, width, write:false,
        source:None, type_hint:Some(crate::FieldType::Ptr), guarded:false, guards:vec![], arithmetic:crate::AddressArithmetic::Native };
    for (connected, conflict) in [(true,false),(false,false),(false,true)] {
        let mut catalog = vec![
            local(at(2),"%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64\nwrite_mem[bv64, le, align=1] %q, 0x400:bv64\nret",&image)?,
            local(at(3),"%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64\n%t: bv64 = read_mem[bv64, le, align=1] %q\ncall 0:bv32, %t, out\nout: ret",&image)?,
            local(at(4),"%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64\nwrite_mem[bv64, le, align=1] %q, 0x500:bv64\nret",&image)?,
        ];
        for f in &mut catalog { f.wire.param_fields = [8,16,24,128].map(|off| field(off,64)).to_vec(); }
        if conflict { catalog[1].wire.param_fields[3].width = 32; }
        if connected {
            catalog.push(local(at(1),"%p: bv64 = read_reg[1, bv64]\ncall 0:bv32, 2:bv64, next
                next: write_reg[1, bv64] %p\ncall 0:bv32, 3:bv64, out\nout: ret",&image)?);
        }
        let world = test_world(&catalog,&image,&runs);
        let observed = writers::Observed::build(&world,&arch_x86::WIN64,&|t| t == at(0x400) || t == at(0x500));
        let result = observed.lookup(&world,at(3),&site);
        if conflict { assert!(result.is_none()); } else {
            let (cell,_,_,_) = result.expect("callback");
            assert!(cell.targets.contains_key(&at(0x400)));
            assert_eq!(cell.targets.contains_key(&at(0x500)),!connected);
        }
    }
    Ok(())
}

fn ownership_header() -> crate::Header {
    crate::Header { semantic_contract: crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default()),
        ..Default::default() }
}

fn immutable_archive(site: &IndirectRecord) -> Result<(), String> {
    let proof = site.evidence.vptr_immutable_post_ctor.expect("premise");
    let stamp = proof.installation;
    let mut index = crate::Index { header: ownership_header(), ..Default::default() };
    index.header.semantic_contract.assumptions.vptr_immutable_post_ctor = true;
    index.header.semantic_contract.immutable_vtables.push(stamp.table);
    index.objects.push(crate::ObjectName { base: stamp.table, size: 0, name: "class".into(),
        provenance: Some(crate::ObjectProvenance::Rtti) });
    let mut caller = FunctionSummary { entry: at(0x100).into(), blocks: 4, ops: 5, name: "caller".into(),
        transitive_globals: crate::GlobalFootprint::unknown(), indirect_sites: Some(vec![site.clone()]), ..Default::default() };
    let barrier = proof.barrier.expect("direct helper");
    caller.vptr_checks.push(crate::VptrCheck::new(caller.entry, site, proof.origin_call, crate::VptrTrace::direct(caller.entry,barrier)));
    for ((block, source), target) in [(proof.origin_call, stamp.writer), barrier] {
        caller.calls.push(CallEdge { target, source, kind: EdgeKind::Direct, location: None, reads: None, args: Vec::new() });
        caller.call_facts.direct.push((block, target, Some(source)));
    }
    let mut ctor = FunctionSummary { entry: stamp.writer, name: "constructor".into(), blocks: 1, ops: 3,
        receiver_stamps: vec![stamp], inputs: vec![1], ..Default::default() };
    let w = site.evidence.writers[0];
    ctor.receiver_stores.push(crate::FreshStore { block: w.block, instruction: w.instruction, source: stamp.store,
        table: stamp.table, receiver_offset: stamp.offset });
    ctor.input_types.insert(1, "ptr -> S0".into());
    let barrier = FunctionSummary { entry: barrier.1, name: "leaf".into(), blocks: 1, ..Default::default() };
    let method = FunctionSummary { entry: site.targets[0], blocks: 1,
        method_slots: (0..32).map(|i| (stamp.table, i)).collect(), ..Default::default() };
    index.functions = vec![caller, ctor, barrier, method];
    index.validate(1)?;
    for mutation in 0..5 {
        let mut bad = index.clone();
        let e = &mut bad.functions[0].indirect_sites.as_mut().expect("sites")[0].evidence;
        let p = e.vptr_immutable_post_ctor.as_mut().expect("proof");
        match mutation {
            0 => p.origin_call.0 = 3,
            1 => p.barrier.as_mut().expect("direct helper").0.1.1 += 1,
            2 => e.writers[0].block = 1,
            3 => e.writers[0].instruction = 3,
            _ => {
                p.installation.open_call_preservation = true;
                bad.functions[1].receiver_stamps[0].open_call_preservation = true;
            }
        }
        assert!(bad.validate(1).is_err(), "immutable mutation {mutation}");
    }
    let method = &mut index.functions[3];
    method.name = "x".repeat(crate::MAX_RECORD_BYTES - crate::record_bytes(method).expect("row"));
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let read = crate::Index::read(bytes.as_slice())?;
    assert_eq!(read.functions[3].method_slots, [(stamp.table, 0)]);
    assert!(read.functions[3].method_slots_truncated);
    Ok(())
}

fn method_prefix() -> leaf::Runs {
    let mut stores = collected();
    let site = Site::Inst(BlockId(0), 1);
    stores.facts.table_stores.push((site, 0x4000));
    stores.facts.table_store_offsets.push((site, 0));
    let items = BTreeMap::from([(at(1), stores)]);
    let word = |slot| match slot { 0x4000 => Some(at(2)), 0x4008 => Some(at(3)), _ => None };
    leaf::Runs::recover(leaf::LeafVtables { word: &word, leaf_end: &|_| None }, &items,
        &|_| true, &|_| Default::default(), None)
}

#[test]
fn secondary_anchor_overflow_refuses_primary_membership_and_leaf_inference() -> Result<(), String> {
    let runs = method_prefix();
    let image = ReadOnlyImage::new(&[])?;
    for (count, primary_first) in [(1, true), (MAX_SITE_WORK, true), (MAX_SITE_WORK, false)] {
        let primary = "write_mem[bv64, le, align=1] %p, 0x4000:bv64\n";
        let secondary = "write_mem[bv64, le, align=1] %q, 0x4000:bv64\n".repeat(count);
        let text = if primary_first { format!("{primary}{secondary}") } else { format!("{secondary}{primary}") };
        let ctor = local(at(1), &format!("%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 24:bv64\n{text}ret"), &image)?;
        let catalog = [ctor, local(at(2), "ret", &image)?];
        let mut world = test_world(&catalog, &image, &runs.tables);
        assert_eq!(world.members[&at(2)].is_some(), count == 1);
        world.loader = Some(leaf::LeafVtables { word: &|slot| (slot == 0x4008).then_some(at(3)), leaf_end: &|_| Some(4) });
        let mut leaves = BTreeMap::new();
        let shapes = BTreeMap::from([((at(2), Base::Entry(world.this), 0), Default::default())]);
        world.structural_leaves(&shapes, &mut leaves, &|a| a == at(2), 1);
        assert_eq!(leaves.contains_key(&at(3)), count == 1);
    }
    Ok(())
}

#[test]
fn class_callback_requires_complete_membership_and_discloses_installation_conditions() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let owner = at(3);
    let mut call = collected();
    call.sources.insert(BlockId(0), owner.into());
    call.facts.sites.push(IndirectSite { block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: None });
    let items = BTreeMap::from([(owner, call), (at(0x100), collected())]);
    for (competitor, saved, frame) in [(0, false, false), (0, true, false), (0, false, true),
        (0x3000, false, false), (0x5000, false, false)] {
        let mut ctor = local(at(1), "%p: bv64 = read_reg[1, bv64]\nwrite_mem[bv64, le, align=1] %p, 0x4000:bv64\nret", &image)?;
        let addr = ctor.flow.as_mut().expect("ctor").blocks[0].stores[0].address.as_mut().expect("receiver");
        addr.conditions.open_call_preservation = saved;
        addr.conditions.stack_frame = frame;
        let mut catalog = vec![ctor,
            local(at(2), "%p: bv64 = read_reg[1, bv64]\n%f: bv64 = add %p, 16:bv64
                write_mem[bv64, le, align=1] %f, 0x100:bv64\nret", &image)?,
            local(owner, "%p: bv64 = read_reg[1, bv64]\n%f: bv64 = add %p, 16:bv64
                %fn: bv64 = read_mem[bv64, le, align=1] %f\ncall 0:bv32, %fn, end\nend: ret", &image)?];
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        joined.prefixes = method_prefix().tables;
        if competitor != 0 {
            // Only the reader is shared. The surviving table still has an
            // independently witnessed writer for this field.
            let mut other = method_prefix().tables.remove(&0x4000).expect("other class");
            other.words[0] = at(4);
            joined.prefixes.insert(competitor, other);
            let stores = format!("write_mem[bv64, le, align=1] %p, {competitor}:bv64\n").repeat(MAX_SITE_WORK + 1);
            catalog.push(local(at(4), &format!("%p: bv64 = read_reg[1, bv64]\n{stores}ret"), &image)?);
        }
        resolve(&catalog, &items, &mut joined, &arch_x86::WIN64, &image, None, None,
            &|_| Default::default(), Transport { all_image_roots: true, ..Default::default() });
        let row = &joined.records[&owner][0];
        if competitor != 0 {
            assert!(row.targets.is_empty() && row.completeness == Completeness::Open);
        } else {
            assert_eq!(row.targets, [at(0x100).into()]);
            assert_eq!(row.reason.as_deref(), Some("observed_mutable_callback_writers"));
            for conditions in [row.evidence.conditions, row.evidence.writers[0].conditions] {
                assert_eq!((conditions.open_call_preservation, conditions.stack_frame), (saved, frame));
            }
            assert_eq!(joined.edges[&owner][0].kind, if saved || frame { EdgeKind::IndirectAbi } else { EdgeKind::IndirectField });
        }
    }
    Ok(())
}

#[test]
fn exhausted_alternative_walk_poisons_the_current_and_later_stores() -> Result<(), String> {
    let mut text = String::from("%flag: bv1 = read_reg[19, bv1]\n");
    for i in 0..160 {
        text.push_str(&format!("%arg{i}: bv64 = read_reg[2, bv64]\n%sel{i}: bv64 = select %flag, %arg{i}, 16:bv64
            write_mem[bv64, le, align=1] 0x4000:bv64, %sel{i}\n"));
    }
    text.push_str("write_mem[bv64, le, align=1] 0x4100:bv64, 32:bv64\nret");
    let body = local_abi(at(1), &text, &arch_x86::WIN64)?.flow.expect("writer");
    let last = body.blocks[0].stores.last().expect("last store").index;
    for index in [last - 1, last] {
        assert!(matches!(body.alternatives.get(&At { block: BlockId(0), index }), Some(flow::Alternatives::Overflow)));
    }
    Ok(())
}

#[test]
fn wide_callbacks_keep_distinct_lanes_and_require_bound_store_facts() -> Result<(), String> {
    use crate::{FieldBase, FieldKey, ownership::CallbackStore};
    let runs = method_prefix();
    let image = ReadOnlyImage::new(&[])?;
    let abi = &arch_x86::WIN64;
    let known = |a| [at(0x100), at(0x200), at(0x300)].contains(&a);
    for global in [false, true] {
        let prefix = "%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 16:bv64\n";
        let dst = if global { "0x5000:bv64" } else { "%q" };
        let writer = format!("{prefix}write_mem[bv128, le, align=1] {dst}, 0x2000000000000000100:bv128\nret");
        let mut catalog = vec![
            local(at(1), "%p: bv64 = read_reg[1, bv64]\nwrite_mem[bv64, le, align=1] %p, 0x4000:bv64\nret", &image)?,
            local(at(2), &writer, &image)?,
        ];
        for offset in [0, 8] {
            let addr = if global { format!("{}:bv64", 0x5000 + offset) } else { "%cell".into() };
            catalog.push(local(at(3 + offset), &format!("{prefix}%cell: bv64 = add %q, {offset}:bv64
                %fn: bv64 = read_mem[bv64, le, align=1] {addr}\ncall 0:bv32, %fn, end\nend: ret"), &image)?);
        }
        let body = catalog[1].flow.as_mut().expect("writer");
        let store = &mut body.blocks[0].stores[0];
        let index = store.index;
        // A scalar slice of the source must not count as another lane.
        store.value = Some(Path::new(Base::Static(0x300)));
        if global {
            let addr = store.address.as_mut().expect("address");
            addr.base = Base::Static(0x4ff8);
            addr.offset = 8;
        }
        for overflow in [false, true] {
            if overflow {
                catalog[1].flow.as_mut().expect("writer").alternatives
                    .insert(At { block: BlockId(0), index }, flow::Alternatives::Overflow);
            }
            let mut world = test_world(&catalog, &image, &runs.tables);
            let member = world.members[&at(3)].clone();
            world.members.insert(at(11), member);
            let observed = writers::Observed::build(&world, abi, &known);
            for (offset, expected) in [(0, at(0x100)), (8, at(0x200))] {
                let owner = at(3 + offset);
                let site = IndirectSite { block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
                    conditions: Default::default(), extension: None, origin: global.then(||
                        Origin::Field(ir_analysis::codeptr::Location::cell(0x5000 + offset, 8, false))) };
                let result = observed.lookup(&world, owner, &site);
                if overflow { assert!(result.is_none()); continue; }
                let (cell, accounting, _,_) = result.expect("observed field");
                let field = if global { FieldKey { base: FieldBase::GlobalBase(0x5000 + offset), byte_offset: 0 } }
                    else { FieldKey { base: FieldBase::Vtable(0x4000), byte_offset: 16 + offset as i64 } };
                assert_eq!(accounting.field, field);
                assert_eq!(cell.writers.iter().map(|w| w.target).collect::<Vec<_>>(), [expected.into()]);
                let mut record = IndirectRecord { block: Some(0), source: Some(owner.into()), kind: SiteKind::ComputedCall,
                    origin: if global { crate::SiteOrigin::Field } else { crate::SiteOrigin::Unclassified },
                    completeness: Completeness::Corroborated, location: global.then_some(0x5000 + offset),
                    targets: vec![expected.into()], reason: Some("observed_mutable_callback_writers".into()),
                    evidence: crate::IndirectEvidence { writer_accounting: Some(accounting), writers: cell.writers.clone(), ..Default::default() } };
                let header = ownership_header();
                record.validate_ownership(&header)?;
                let mut installer = FunctionSummary { entry: at(1).into(), blocks: 1, ops: 2, ..Default::default() };
                if let Some((_, store)) = accounting.installation { installer.callback_stores.push(CallbackStore::Installation(store)); }
                let writer = FunctionSummary { entry: at(2).into(), blocks: 1, ops: 5,
                    callback_stores: vec![CallbackStore::write(field, &cell.writers[0])], ..Default::default() };
                let refs = |r: &IndirectRecord| r.validate_ownership_refs(&header, &catalog[2].wire,
                    |pc| if pc == writer.entry { Some(&writer) } else { Some(&installer) });
                refs(&record)?;
                record.evidence.writers[0].instruction = 0;
                assert!(refs(&record).is_err());
                record.evidence.writers[0] = cell.writers[0];
                let key = &mut record.evidence.writer_accounting.as_mut().expect("accounting").field;
                if global {
                    key.base = FieldBase::GlobalBase(0x4ff8 + offset);
                    key.byte_offset = 8;
                } else { key.base = FieldBase::Vtable(0x4100); }
                assert!(record.validate_ownership(&header).is_err());
            }
        }
    }
    Ok(())
}

#[test]
fn literal_corroboration_keeps_select_alternatives_and_their_store_sites() -> Result<(),String> {
    let image = ReadOnlyImage::new(&[])?;
    let owner = at(0x100);
    let installer = at(0x500);
    let catalog = [
        local(owner, "%t: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64\ncall 0:bv32, %t, done\ndone: ret", &image)?,
        local(at(0x200), "ret", &image)?, local(at(0x300), "ret", &image)?,
        local(installer, "write_mem[bv64, le, align=1] 0x4000:bv64, 512:bv64
            %flag: bv1 = read_reg[19, bv1]
            %choice: bv64 = select %flag, 512:bv64, 768:bv64
            write_mem[bv64, le, align=1] 0x4000:bv64, %choice
            ret", &image)?,
    ];
    let mut items: BTreeMap<_,_> = catalog.iter().map(|e| (Address::from(e.wire.entry),collected())).collect();
    let location = ir_analysis::codeptr::Location::cell(0x4000,8,false);
    let call = items.get_mut(&owner).expect("reader");
    call.sources.insert(BlockId(0),owner.into());
    call.facts.sites.push(IndirectSite { block:BlockId(0), transfer:Some(Transfer::Context(owner.context)),
        extension:None, conditions:Default::default(), origin:Some(Origin::Field(location)) });
    let writer = items.get_mut(&installer).expect("writer");
    let point = Site::Inst(BlockId(0),0);
    writer.facts.stores.push((point,location,0x200));
    writer.writer_sources.insert(point,installer.into());
    let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
        &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
    assert_eq!(joined.records[&owner][0].targets, [at(0x200).into()]);
    resolve(&catalog,&items,&mut joined,&arch_x86::WIN64,&image,None,None,&|_| Default::default(),
        Transport { all_image_roots:true,..Default::default() });
    let row = &joined.records[&owner][0];
    assert_eq!(row.targets,[at(0x200).into(),at(0x300).into()]);
    assert_eq!(row.evidence.writers.len(),3);
    assert_eq!(joined.edges[&owner].len(),2);
    assert_eq!(row.evidence.writer_accounting.expect("positive writers").coverage,crate::WriterCoverage::OpaqueOrExternal);
    callback_roundtrip(&catalog,owner,row,&joined.callback_checks[&owner][0])
}

#[test]
fn third_pointer_in_256_bit_copy_survives_archive_and_query_cache() -> Result<(),String> {
    let words = [0u64, 0, 0x200, 0].map(u64::to_le_bytes).concat();
    let spans = [(0x6000,words.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let owner = at(0x100);
    let catalog = [
        local(owner,"%f: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64\ncall 0:bv32, %f, out\nout: ret",&image)?,
        local(at(0x200),"ret",&image)?,
        local(at(0x500),"%v: bv256 = read_mem[bv256, le, align=1] 0x6000:bv64
            write_mem[bv256, le, align=1] 0x3ff0:bv64, %v\nret",&image)?,
    ];
    let mut items: BTreeMap<_,_> = catalog.iter().map(|e| (Address::from(e.wire.entry),collected())).collect();
    let call = items.get_mut(&owner).expect("reader");
    call.sources.insert(BlockId(0),owner.into());
    call.facts.sites.push(IndirectSite { block:BlockId(0),transfer:Some(Transfer::Context(owner.context)),
        extension:None, conditions:Default::default(),origin:Some(Origin::Field(ir_analysis::codeptr::Location::cell(0x4000,8,false))) });
    let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
        &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
    resolve(&catalog,&items,&mut joined,&arch_x86::WIN64,&image,None,None,&|_| Default::default(),
        Transport { all_image_roots:true,..Default::default() });
    let row = &joined.records[&owner][0];
    assert_eq!(row.targets,[at(0x200).into()]);
    callback_roundtrip(&catalog,owner,row,&joined.callback_checks[&owner][0])
}

fn callback_roundtrip(catalog: &[CatalogEntry], owner: Address, row: &IndirectRecord,
    check: &crate::ownership::CallbackCheck) -> Result<(),String> {
    let mut index = crate::Index { header:ownership_header(), ..Default::default() };
    for item in catalog {
        let entry = item.wire.entry;
        let mut function = FunctionSummary { entry, name:format!("f{}",entry.1), blocks:2, ops:4, ..Default::default() };
        if entry == owner.into() {
            function.indirect_sites = Some(vec![row.clone()]);
            function.transitive_globals = crate::GlobalFootprint::unknown();
            function.callback_checks.push(check.clone());
        }
        if entry == row.evidence.writers[0].function {
            let field = row.evidence.writer_accounting.expect("field").field;
            function.callback_stores = row.evidence.writers.iter().map(|w| crate::ownership::CallbackStore::write(field,w)).collect();
            function.callback_stores.sort_unstable();
        }
        check.bindings(owner.into(),row,|b| if b.owner() == entry { function.callback_bindings.push(b.clone()); });
        function.callback_bindings.sort_unstable();
        function.callback_bindings.dedup();
        index.functions.push(function);
    }
    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let source = dir.path().join("source");
    let cache = dir.path().join("cache");
    index.write(std::fs::File::create(&source).map_err(|e| e.to_string())?)?;
    let decoded = crate::Index::read(std::io::BufReader::new(std::fs::File::open(&source).map_err(|e| e.to_string())?))?;
    crate::WorkspaceSession::write_query_cache(&source,&cache)?;
    let mut session = crate::WorkspaceSession::open_with_cache(&source,&cache)?;
    let mut actual = Vec::new();
    let mut expected = Vec::new();
    session.query("--function",Some("f256"),&mut actual)?;
    decoded.query("--function",Some("f256"),&mut expected)?;
    assert_eq!(actual,expected);
    Ok(())
}

#[test]
fn observed_callback_cap_never_truncates_to_a_plausible_subset() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    for (n, single) in [(2,false), (MAX_ALTERNATIVES,false), (MAX_ALTERNATIVES+1,false),
        (MAX_ALTERNATIVES,true), (MAX_ALTERNATIVES+1,true)] {
        let mut stores = String::new();
        let mut catalog = Vec::new();
        for i in 0..n {
            let pc = 0x200 + i as u64 * 8;
            if !single || i == 0 {
                stores.push_str(&format!("write_mem[bv64, le, align=1] 0x4000:bv64, {pc}:bv64\n"));
            } else {
                let previous = if i == 1 { "512:bv64".into() } else { format!("%alt{}", i-1) };
                stores.push_str(&format!("%cond{i}: bv1 = read_reg[{}, bv1]\n%alt{i}: bv64 = select %cond{i}, {previous}, {pc}:bv64\n", 18+i));
                if i+1 == n { stores.push_str(&format!("write_mem[bv64, le, align=1] 0x4000:bv64, %alt{i}\n")); }
            }
            catalog.push(local(at(pc), "ret", &image)?);
        }
        stores.push_str("ret");
        catalog.push(local(at(0x500), &stores, &image)?);
        let site = callback_site(catalog, &image)?;
        if n <= MAX_ALTERNATIVES {
            assert_eq!(site.completeness, Completeness::Corroborated);
            assert_eq!(site.targets.len(), n);
            assert_eq!(site.evidence.writers.len(), n + usize::from(single));
            assert_eq!(site.evidence.writer_accounting.expect("accounting").coverage, crate::WriterCoverage::OpaqueOrExternal);
        } else { assert_eq!(site.completeness, Completeness::Open); assert!(site.targets.is_empty()); }
    }
    Ok(())
}
