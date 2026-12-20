use super::*;
use crate::PublishedSummary;

fn summarize(fs: &BTreeMap<Address, Function>, sources: &BTreeMap<Address, Provenance>, analysis: &Analysis,
    region: &RegionEffects, abi: &Abi<'_>, numeric: bool) -> Result<BTreeMap<Address, PublishedSummary>, String> {
    assert!(numeric);
    super::summarize(fs, sources, analysis, region, abi, |_| crate::ReadAuthority::Numeric)?.into_iter().map(|(entry, draft)| {
        let component = crate::ComponentSummary::success(draft, crate::ReadAuthority::Numeric)?;
        let row = crate::summary::publish(PublishedSummary::begin_join(std::sync::Arc::new(component)))?;
        Ok((entry, row))
    }).collect()
}
use ir_analysis::{analyze, analyze_with_provenance, effects};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use arch_common::registers::mips::MIPS;
use arch_common::abi::O32;
use ir_core::{provenance::SourceInst, text::parse};

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn inst(block: u32, i: usize) -> Site {
    Site::Inst(BlockId(block), i)
}

fn witness(address: Address) -> SourceInst {
    SourceInst { address, bytes: [0; 4].into() }
}

fn access_at(record: &PublishedSummary, pc: u64) -> &Access {
    record.local().accesses.iter().find(|acc| acc.source == Some(at(pc).into())).expect("mapped access at expected guest PC")
}

#[test]
fn global_witnesses_stay_with_the_memory_operation_across_calls() -> Result<(), String> {
    let (a, b) = (at(0x1000), at(0x1100));
    let fs = BTreeMap::from([
        (a, parse("fn @first(%i: bv32) -> () {
            entry:
                %p: bv32 = read_mem[bv32, le, align=4] 8192:bv32
                %field: bv32 = add %p, 4:bv32
                %byte: bv8 = read_mem[bv8, le, align=1] %field
                %direct: bv8 = read_mem[bv8, le, align=1] 20486:bv32
                %inside: bv1 = ult %i, 4:bv32
                br_if %inside, table, next
            table:
                %step: bv32 = shl %i, 3:bv32
                %address: bv32 = add 16384:bv32, %step
                %half: bv16 = read_mem[bv16, le, align=2] %address
                jump next
            next:
                call 0:bv32, 4352:bv32, done
            done:
                ret
        }")?),
        (b, parse("fn @second(%i: bv32, %choose: bv1) -> () {
            entry:
                %p: bv32 = read_mem[bv32, le, align=4] 8192:bv32
                %adjusted: bv32 = add %p, 12:bv32
                %root: bv32 = select %choose, %adjusted, %adjusted
                %step: bv32 = shl %i, 3:bv32
                %address: bv32 = add %root, %step
                %field: bv32 = add %address, 2:bv32
                write_mem[bv16, le, align=2] %field, 5:bv16
                %table: bv32 = add 16384:bv32, %step
                write_mem[bv16, le, align=2] %table, 6:bv16
                %base: bv32 = const 20480
                %direct: bv32 = add %base, 6:bv32
                write_mem[bv8, le, align=1] %direct, 7:bv8
                barrier[fence]
                call 0:bv32, 4096:bv32, done
            done:
                ret
        }")?),
    ]);
    let sources = BTreeMap::from([
        (a, Provenance::from([
            (inst(0, 0), [witness(at(0x1004))].into()),
            (inst(0, 2), [witness(at(0x1008))].into()),
            // No unique guest witness for this read, despite provenance being present.
            (inst(0, 3), [witness(at(0x100c)), witness(at(0x1010))].into()),
            (inst(1, 2), [witness(at(0x1018))].into()),
        ])),
        (b, Provenance::from([
            (inst(0, 0), [witness(at(0x1104))].into()),
            (inst(0, 6), [witness(at(0x1108))].into()),
            (inst(0, 8), [witness(at(0x110c))].into()),
            (inst(0, 11), [witness(at(0x1110))].into()),
        ])),
    ]);
    let analysis = analyze_with_provenance(&fs, &AAPCS, &sources)?;
    let region = effects::summarize_region(&fs, &analysis, &AAPCS, &BTreeMap::new(), &effects::Transfers::default(), &sources, Default::default())?;
    let records = summarize(&fs, &sources, &analysis, &region, &AAPCS, true)?;
    let [first, second] = [&records[&a], &records[&b]];
    assert_eq!(first.local().accesses.len(), 4);
    assert_eq!(second.local().accesses.len(), 4);
    assert!(first.local().accesses.iter().all(|acc| !acc.write));
    assert_eq!(second.local().accesses.iter().filter(|acc| acc.write).count(), 3);
    for (record, pc) in [(first, 0x1004), (second, 0x1104)] {
        let load = access_at(record, pc);
        assert_eq!((load.base, load.offset, load.width, load.cell), (8192, 0, 32, false));
    }
    let cell_read = access_at(first, 0x1008);
    assert_eq!((cell_read.base, cell_read.offset, cell_read.stride, cell_read.width, cell_read.cell_width),
        (8192, 4, 0, 8, Some(32)));
    let cell_write = access_at(second, 0x1108);
    assert_eq!((cell_write.base, cell_write.offset, cell_write.stride, cell_write.width, cell_write.cell_width),
        (8192, 14, 8, 16, Some(32)));
    let table_read = access_at(first, 0x1018);
    assert_eq!((table_read.base, table_read.stride, table_read.bounds), (16384, 8, Some((0, 3))));
    assert_eq!(table_read.index_kind, Some(AccessIndexKind::Value));
    let table_write = access_at(second, 0x110c);
    assert_eq!((table_write.base, table_write.stride, table_write.address_bits), (16384, 8, 32));
    assert!(first.local().accesses.iter().any(|acc| acc.base == 20486 && acc.source.is_none()));
    let direct = access_at(second, 0x1110);
    assert_eq!((direct.base, direct.offset, direct.width), (20480, 6, 8));
    assert!(first.machine().effects.barrier && second.machine().effects.barrier, "transitive effects aren't duplicate sites");
    assert!(!first.machine().effects.unknown_call && !second.machine().effects.unknown_call);
    Ok(())
}

#[test]
fn payload_effects_and_bidirectional_shortest_paths() -> Result<(), String> {
    use crate::Mutation::*;
    let fs = BTreeMap::from([
        (at(0x1000),parse("fn @a() -> () { entry:
            %x: bv32 = read_mem[bv32, le, align=4] 8192:bv32
            %y: bv32 = add %x, 2:bv32
            write_mem[bv32, le, align=4] 8196:bv32, %y
            write_mem[bv32, le, align=4] 8204:bv32, %x
            write_mem[bv32, le, align=4] 8208:bv32, 0:bv32
            write_mem[bv32, le, align=4] 8212:bv32, 42:bv32
            %small: bv1 = ult %x, 5:bv32
            %sat: bv32 = select %small, %x, 5:bv32
            write_mem[bv32, le, align=4] 8216:bv32, %sat
            %z: bv32 = mul %x, %x
            write_mem[bv32, le, align=4] 8220:bv32, %z
            ret }")?),
        (at(0x1100),parse("fn @b() -> () { entry:
            %x: bv32 = read_mem[bv32, le, align=4] 8196:bv32
            %y: bv32 = sub %x, 1:bv32
            write_mem[bv32, le, align=4] 8200:bv32, %y
            ret }")?),
        (at(0x1200),parse("fn @cycle() -> () { entry:
            %x: bv32 = read_mem[bv32, le, align=4] 8200:bv32
            write_mem[bv32, le, align=4] 8192:bv32, %x
            ret }")?),
    ]);
    let analysis = analyze(&fs,&AAPCS)?;
    let sources = BTreeMap::new();
    let region = effects::summarize_region(&fs,&analysis,&AAPCS,&BTreeMap::new(),&effects::Transfers::default(),&sources,Default::default())?;
    let records = summarize(&fs,&sources,&analysis,&region,&AAPCS, true)?;
    let mut index = crate::Index { functions:records.into_values().collect(),..Default::default() };
    index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40),"gba",AAPCS.name,Default::default());
    for row in &mut index.functions {
        row.edit_identity().name = format!("fn{}",row.entry.1);
        row.edit_joined().direct_globals = crate::GlobalFootprint::unknown();
        row.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
        row.component().validate_dependencies()?;
    }
    let effects: BTreeSet<_> = index.functions.iter().flat_map(|f| f.local().field_deps.iter().map(|d| d.effect)).collect();
    assert_eq!(effects,BTreeSet::from([Zero,ConstWrite,DirectCopy,AffineInc,AffineDec,Clamp,Computed]));
    let query = |target,direction,effect,hops| -> Result<serde_json::Value,String> {
        let mut out = Vec::new();
        index.query_with_options("--field-deps",Some(target),&mut out,None,None,crate::query::QueryOptions {
            dep_direction: Some(direction), dep_effect: Some(effect), hops:Some(hops),json:true,..Default::default()
        })?;
        serde_json::from_slice(&out).map_err(|e|e.to_string())
    };
    let forward = query("0x2000","forward","decrease",2)?;
    assert_eq!(forward["hops"][0]["effect"],"AffineInc");
    assert_eq!(forward["hops"][1]["effect"],"AffineDec");
    assert_eq!(forward["hops"][1]["may_wrap"],true);
    assert_eq!(forward["depth_truncated"],true);
    assert_eq!(forward["work_truncated"],false);
    assert_eq!(forward["hops"][1]["parent"],forward["hops"][0]["id"]);
    let backward = query("0x2008","backward","increase",2)?;
    assert_eq!(backward["hops"][0]["effect"],"AffineDec");
    assert_eq!(backward["hops"][1]["effect"],"AffineInc");
    assert_eq!(query("0x2010","backward","zero",1)?["hops"][0]["effect"],"Zero");
    assert_eq!(query("0x2000","forward","decrease",1)?["hops"],serde_json::json!([]));
    assert_eq!(query("0x2000","forward","any",16)?["hops"].as_array().expect("bounded cycle").len(),6);
    Ok(())
}

#[test]
fn store_inventory_overflow_has_a_validated_marker() -> Result<(), String> {
    let count = crate::MAX_FIELD_DEPS + 1;
    let body = format!("fn @many() -> () {{ entry:\n{} ret }}",
        "write_mem[bv8, le, align=1] 8192:bv32, 0:bv8\n".repeat(count));
    let f = parse(&body)?;
    let owner = at(0x1000);
    let fs = BTreeMap::from([(owner,f)]);
    let analysis = analyze(&fs,&AAPCS)?;
    let mut row = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().blocks = 1;
        fixture.edit_identity().ops = count as u32;
        fixture.edit_local().accesses = (0..count).map(|i| Access {
        write:true,width:8,site:Some((0,i as u32)),..Default::default()
    }).collect();
        fixture
    };
    crate::field_deps::collect(row.edit_local(),&fs[&owner],&analysis.ranges[&owner]);
    assert!(row.local().field_deps_truncated);
    assert_eq!(row.local().field_deps.len(),crate::MAX_FIELD_DEPS);
    row.component().validate_dependencies()?;
    row.edit_local().field_deps.push(crate::FieldDep { write:crate::FieldRef::Global(crate::MAX_FIELD_DEPS as u32),
        read:None,effect:crate::Mutation::Zero,amount:0 });
    assert!(row.component().validate_dependencies().is_err());
    Ok(())
}

#[test]
fn affine_requires_the_exact_indexed_base_and_calls_keep_payload_gaps_visible() -> Result<(),String> {
    use crate::Mutation::*;
    let owner = at(0x1000);
    let fs = BTreeMap::from([(owner,parse("fn @mixed() -> () { entry:
        %sp: bv32 = read_reg[13, bv32]
        %stack: bv32 = read_mem[bv32, le, align=4] %sp
        %h: bv32 = read_mem[bv32, le, align=4] 8192:bv32
        %step: bv32 = and %h, 7:bv32
        %v: bv32 = sub %stack, %step
        write_mem[bv32, le, align=4] 8200:bv32, %v
        write_mem[bv32, le, align=4] 8204:bv32, %step
        call 0:bv32, 4352:bv32, done
        done:
        %returned: bv32 = read_reg[0, bv32]
        write_mem[bv32, le, align=4] 8208:bv32, %returned
        ret }")?), (at(4352),parse("fn @getter() -> () { entry:
        %a: bv32 = read_mem[bv32, le, align=4] 8212:bv32
        write_reg[0, bv32] %a
        ret }")?)]);
    let analysis = analyze(&fs,&AAPCS)?;
    let sources = BTreeMap::new();
    let region = effects::summarize_region(&fs,&analysis,&AAPCS,&BTreeMap::new(),&effects::Transfers::default(),&sources,Default::default())?;
    let records = summarize(&fs,&sources,&analysis,&region,&AAPCS, true)?;
    let row = &records[&owner];
    let effect = |base| row.local().field_deps.iter().find(|d| matches!(d.write,crate::FieldRef::Global(i) if row.local().accesses[i as usize].direct_addr() == Some(base))).expect("store");
    assert_eq!(effect(8200).effect,Computed);
    assert!(effect(8200).read.is_some() && Computed.may_wrap());
    assert_eq!(effect(8204).effect,Masked);
    assert!(row.local().field_payload_incomplete && effect(8208).read.is_none());
    Ok(())
}

#[test]
fn wrapping_and_narrowed_minima_are_not_clamps() -> Result<(),String> {
    let owner = at(0x1000);
    let fs = BTreeMap::from([(owner,parse("fn @minimum() -> () { entry:
        %x: bv8 = read_mem[bv8, le, align=1] 8192:bv32
        %n: bv8 = add %x, 1:bv8
        %small: bv1 = ult %n, 10:bv8
        %sat: bv8 = select %small, %n, 10:bv8
        write_mem[bv8, le, align=1] 8193:bv32, %sat
        %wide: bv32 = read_mem[bv32, le, align=4] 8196:bv32
        %lt: bv1 = ult %wide, 300:bv32
        %min: bv32 = select %lt, %wide, 300:bv32
        %byte: bv8 = trunc[bv8] %min
        write_mem[bv8, le, align=1] 8194:bv32, %byte
        ret }")?)]);
    let analysis = analyze(&fs,&AAPCS)?;
    let sources = BTreeMap::new();
    let region = effects::summarize_region(&fs,&analysis,&AAPCS,&BTreeMap::new(),&effects::Transfers::default(),&sources,Default::default())?;
    let records = summarize(&fs,&sources,&analysis,&region,&AAPCS, true)?;
    let deps = &records[&owner].local().field_deps;
    assert_eq!(deps.len(),2);
    assert!(deps.iter().all(|d| d.read.is_some() && d.effect == crate::Mutation::Computed && d.effect.may_wrap()));
    Ok(())
}

#[test]
fn payload_and_catalog_gaps_survive_empty_forward_queries() -> Result<(),String> {
    let owner = at(0x1000);
    for payload in [
        "%x: bv32 = read_reg[0, bv32]",
        "barrier[fence]\n %x: bv32 = read_reg[0, bv32]",
        "%p: bv32 = read_reg[1, bv32]\n %q: bv32 = read_reg[2, bv32]\n %ptr: bv32 = xor %p, %q\n \
         %x: bv32 = read_mem[bv32, le, align=4] %ptr",
    ] {
        let fs = BTreeMap::from([(owner,parse(&format!("fn @callee() -> () {{ entry:
            {payload}
            write_mem[bv32, le, align=4] 8196:bv32, %x
            ret }}"))?),
            (at(0x1100),parse("fn @caller() -> () { entry:
            %a: bv32 = read_mem[bv32, le, align=4] 8192:bv32
            write_reg[0, bv32] %a
            call 0:bv32, 4096:bv32, done
            done: ret }")?)]);
        let analysis = analyze(&fs,&AAPCS)?;
        let sources = BTreeMap::new();
        let region = effects::summarize_region(&fs,&analysis,&AAPCS,&BTreeMap::new(),&effects::Transfers::default(),&sources,Default::default())?;
        let records = summarize(&fs,&sources,&analysis,&region,&AAPCS, true)?;
        assert!(records[&owner].local().field_payload_incomplete);
        let mut index = crate::Index { functions:records.into_values().collect(),..Default::default() };
        index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40),"gba",AAPCS.name,Default::default());
        let query = |index:&crate::Index,direction,target| -> Result<serde_json::Value,String> {
            let mut out = Vec::new();
            index.query_with_options("--field-deps",Some(target),&mut out,None,None,crate::query::QueryOptions {
                dep_direction:Some(direction),json:true,..Default::default()
            })?;
            serde_json::from_slice(&out).map_err(|e|e.to_string())
        };
        for (dir,addr) in [("forward","0x2000"),("backward","0x2004")] {
            let report = query(&index,dir,addr)?;
            assert_eq!(report["payload_incomplete"],true,"{report}");
            assert_eq!(report["truncated"],true);
        }
        if payload.contains("read_mem") {
            assert!(index.functions[0].machine().effects.unknown_read);
            assert!(index.functions[0].local().field_deps.iter().any(|d| d.read.is_none()));
        }
        for gap in 0..3 {
            index.functions[0] = {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = owner.into();
                fixture
            };
            match gap {
                0 => index.functions[0].fixture_failure("unavailable".into()),
                1 => index.functions[0].edit_machine().effects.unknown_read = true,
                _ => index.functions[0].edit_local().unlisted.other[0] = 1,
            }
            let report = query(&index,"forward","0x2000")?;
            assert_eq!(report["catalog_incomplete"],true,"{report}");
            assert_eq!(report["truncated"],true);
        }
    }
    Ok(())
}

#[test]
fn mutation_validation_shares_sites_and_checks_step_geometry() -> Result<(),String> {
    let access = |b,i,write| Access { width:8,site:Some((b,i)),write,..Default::default() };
    let mut row = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().blocks = 2;
        fixture.edit_identity().ops = 3;
        fixture.edit_local().accesses = vec![access(0,0,false),access(1,1,true),access(1,0,false)];
        fixture.edit_local().field_deps = vec![crate::FieldDep { write:crate::FieldRef::Global(1),read:Some(crate::FieldRef::Global(0)),
            effect:crate::Mutation::AffineDec,amount:1 }];
        fixture
    };
    row.component().validate_dependencies()?;
    for case in 0..4 {
        let mut bad = row.clone();
        match case {
            0 => bad.edit_local().field_deps[0].amount = 255,
            1 => bad.edit_local().accesses[0].width = 16,
            2 => bad.edit_local().accesses[0].site = Some((0,1)),
            _ => { let deps = &mut bad.edit_local().field_deps; deps.push(crate::FieldDep { read:Some(crate::FieldRef::Global(2)),..deps[0] }); }
        }
        assert!(bad.component().validate_dependencies().is_err(),"case {case}");
    }
    row.edit_local().accesses[0].site = Some((1,1));
    assert!(row.component().validate_dependencies().is_err());
    Ok(())
}

#[test]
fn direct_site_arguments_keep_exact_frame_loaded_word_and_forwarded_register_origins() -> Result<(), String> {
    use crate::{CallArgValue, CallSiteArg};
    let (a, b) = (at(0x1000), at(0x1100));
    let fs = BTreeMap::from([
        (a, parse("fn @caller() -> () {
            entry:
                %sp: bv32 = read_reg[13, bv32]
                %entry: bv32 = read_reg[3, bv32]
                %word: bv32 = read_mem[bv32, le, align=4] 8192:bv32
                %frame: bv32 = add %sp, 16:bv32
                %global: bv32 = add %word, 8:bv32
                %param: bv32 = add %entry, 4:bv32
                write_reg[0, bv32] %frame
                write_reg[1, bv32] %global
                write_reg[2, bv32] %param
                write_reg[3, bv32] 17:bv32
                call 0:bv32, 4352:bv32, done
            done:
                ret
        }")?),
        (b, parse("fn @callee() -> () {
            entry:
                %a: bv32 = read_reg[0, bv32]
                %b: bv32 = read_reg[1, bv32]
                %c: bv32 = read_reg[2, bv32]
                %d: bv32 = read_reg[3, bv32]
                %byte: bv8 = trunc[bv8] %d
                write_mem[bv8, le, align=1] %a, %byte
                write_mem[bv8, le, align=1] %b, %byte
                write_mem[bv8, le, align=1] %c, %byte
                ret
        }")?),
    ]);
    let analysis = analyze(&fs, &AAPCS)?;
    let region = effects::summarize_region(&fs, &analysis, &AAPCS, &BTreeMap::new(), &effects::Transfers::default(),
        &BTreeMap::new(), Default::default())?;
    let block = BlockId(0);
    let args = call_site_args(&analysis.ranges[&a], block, &region.arguments[&(a, block)], &[], AAPCS.args, &AAPCS);
    assert_eq!(args, [
        CallSiteArg { register: 0, value: CallArgValue::Frame { off: 16 } },
        CallSiteArg { register: 1, value: CallArgValue::GlobalWord { base: 8192, off: 8 } },
        CallSiteArg { register: 2, value: CallArgValue::Param { reg: 3, off: 4, arithmetic: Default::default() } },
        CallSiteArg { register: 3, value: CallArgValue::Const { v: 17 } },
    ]);
    Ok(())
}

#[test]
fn exact_references_use_bounded_sorted_evidence_not_unmapped_constants() -> Result<(), String> {
    let entry = at(0x1000);
    let base = 0x4000;
    let mut body = String::from("fn @many() -> () {\nentry:\n");
    for i in (0..300).rev() {
        writeln!(body, " write_mem[bv8, le, align=1] {}:bv32, 7:bv8", base + i).expect("append operation");
    }
    let fs = BTreeMap::from([(entry, parse(&(body + " ret\n}"))?)]);
    let analysis = analyze(&fs, &AAPCS)?;
    let source = Provenance::from([(inst(0, 299), [witness(at(0x1004))].into())]);
    let (refs, truncated) = data_refs(&fs[&entry], Some(&source), &analysis.ranges[&entry], &|addr, _| (base..base + 300).contains(&addr));
    assert!(truncated);
    assert_eq!(refs, (0..crate::MAX_DATA_REFS).map(|i| crate::DataRef {
        addr: base + i as u64, source: (i == 0).then_some(at(0x1004).into()),
    }).collect::<Vec<_>>());
    Ok(())
}

#[test]
fn address_operand_at_another_pc_survives_direct_access_deduplication() -> Result<(), String> {
    let entry = at(0x1000);
    let body = parse("fn @ref() -> () {
        entry:
            write_mem[bv8, le, align=1] 8192:bv32, 7:bv8
            write_reg[0, bv32] 8192:bv32
            ret
    }")?;
    let fs = BTreeMap::from([(entry, body)]);
    let analysis = analyze(&fs, &AAPCS)?;
    let first = at(0x1004);
    let second = at(0x1008);
    let provenance = Provenance::from([(inst(0, 0), [witness(first)].into()), (inst(0, 1), [witness(second)].into())]);
    let (refs, _) = data_refs(&fs[&entry], Some(&provenance), &analysis.ranges[&entry],
        &|addr, pc| addr == 8192 && pc != Some(first.into()));
    assert_eq!(refs, [crate::DataRef { addr: 8192, source: Some(second.into()) }]);
    Ok(())
}

#[test]
fn fixed_mode_encodings_outlive_a_conditional_or_discarded_link_proof() -> Result<(), String> {
    for (context, raw, native) in [
        (ARM, 0xe1a0_f00eu32, true), (ARM, 0xe49d_f004, true), (ARM, 0xe490_f004, false),
        (arch_common::registers::gba::THUMB, 0x46f7, true), (arch_common::registers::gba::THUMB, 0xbd10, true), (arch_common::registers::gba::THUMB, 0x4708, false),
    ] {
        let entry = Address { context, pc: 0x1000 };
        let mask = if context == ARM { 0xffff_fffcu32 } else { 0xffff_fffe };
        let bytes = raw.to_le_bytes();
        let inst = SourceInst { address: entry, bytes: bytes[..if context == ARM { 4 } else { 2 }].into() };
        for mixed in [true, false] {
            let alt = if mixed { "%other: bv32 = read_reg[1, bv32]\nindirect_jump 0:bv32, %other" } else { "ret" };
            let f = parse(&format!("fn @fixed(%cond: bv1) -> () {{ entry: br_if %cond, saved, other
                saved: %lr: bv32 = read_reg[14, bv32]
                %target: bv32 = and %lr, {mask}:bv32
                indirect_jump {}:bv32, %target
                other: {alt} }}", context.0))?;
            let fs = BTreeMap::from([(entry, f)]);
            let provenance = BTreeMap::from([(entry, Provenance::from([(Site::Term(BlockId(1)), [inst.clone()].into())]))]);
            let analysis = analyze_with_provenance(&fs, &AAPCS, &provenance)?;
            let region = effects::summarize_region(&fs, &analysis, &AAPCS, &BTreeMap::new(), &effects::Transfers::default(), &provenance, Default::default())?;
            let rows = summarize(&fs, &provenance, &analysis, &region, &AAPCS, true)?;
            let notes = rows[&entry].diagnostics();
            let encoding = notes.iter().find(|line| line.starts_with("return-site-encoding "));
            assert_eq!(encoding.is_some(), native, "{notes:?}");
            if let Some(line) = encoding {
                assert!(line.contains(if mixed { "return-reject incomplete_fixed_mode" } else { "conditional_link_bit=" }), "{line}");
            }
        }
    }
    Ok(())
}

#[test]
fn scratch_bx_requires_a_matching_pop_and_entry_link_save() -> Result<(),String> {
    let entry = Address { context:arch_common::registers::gba::THUMB, pc:0x1000 };
    for (saved, pop, bx, expected) in [(true,1,0,true),(true,2,0,false),(true,1,8,false),(false,1,0,false)] {
        let save = if saved { "write_mem[bv32, le, align=1] %slot, %lr" } else { "" };
        let f = parse(&format!("fn @pop(%dest: bv32) -> () {{ entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 4:bv32
            %lr: bv32 = read_reg[14, bv32]
            {save}
            write_mem[bv32, le, align=1] %dest, %slot
            write_mem[bv32, le, align=1] %dest, 0:bv32
            %raw: bv32 = read_mem[bv32, le, align=1] %slot
            %bit: bv1 = extract[0, bv1] %raw
            %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
            %pc: bv32 = and %raw, %mask
            %mode: bv32 = zext[bv32] %bit
            indirect_jump %mode, %pc }}"))?;
        let source = |pc, bytes: [u8;2]| [SourceInst { address: Address { pc, ..entry }, bytes: bytes.into() }].into();
        let provenance = BTreeMap::from([(entry, Provenance::from([
            (inst(0, 3 + usize::from(saved)), source(0x1004, [0x01,0x60])),
            (inst(0, 5 + usize::from(saved)), source(0x1008, [pop,0xbc])),
            (Site::Term(BlockId(0)), source(0x100a, [bx,0x47])),
        ]))]);
        let fs = BTreeMap::from([(entry, f)]);
        let analysis = analyze_with_provenance(&fs, &AAPCS, &provenance)?;
        let region = effects::summarize_region(&fs, &analysis, &AAPCS, &BTreeMap::new(), &effects::Transfers::default(), &provenance, Default::default())?;
        let rows = summarize(&fs, &provenance, &analysis, &region, &AAPCS, true)?;
        let row = &rows[&entry];
        assert!(row.local().machine_return_sites.is_empty());
        assert_eq!(row.diagnostics().iter().any(|d| d.contains("return-reject pointer_store_before_load seed=pointer_store bb0 pc=0x1004/ctx1")), expected, "{:?}", row.diagnostics());
    }
    Ok(())
}

#[test]
fn altered_link_register_is_a_return_encoding_only_with_matching_source_bytes() -> Result<(), String> {
    let entry = Address { context: MIPS, pc: 4096 };
    let f = parse("fn @exit(%other: bv64) -> () { entry:
        write_reg[31, bv64] %other
        %target: bv64 = read_reg[31, bv64]
        indirect_jump 0:bv32, %target }")?;
    let fs = BTreeMap::from([(entry, f)]);
    for (word, native) in [(0x03e00008u32, true), (0x03200008, false)] {
        let inst = SourceInst { address: entry, bytes: word.to_be_bytes().into() };
        let provenance = BTreeMap::from([(entry, Provenance::from([(Site::Term(BlockId(0)), [inst].into())]))]);
        let analysis = analyze_with_provenance(&fs, &O32, &provenance)?;
        let region = effects::summarize_region(&fs, &analysis, &O32, &BTreeMap::new(), &effects::Transfers::default(), &provenance, Default::default())?;
        let rows = summarize(&fs, &provenance, &analysis, &region, &O32, true)?;
        let row = &rows[&entry];
        assert!(row.local().machine_return_sites.is_empty());
        assert_eq!(row.diagnostics().iter().any(|d| d.contains("return-reject no_entry_link_provenance")), native);
    }
    Ok(())
}

#[test]
fn sign_extension_and_logical_field_are_independent_wire_facts() -> Result<(), String> {
    let entry = Address { context: MIPS, pc: 4096 };
    let f = parse("fn @word_table(%index: bv32) -> () {
        entry:
            %ok: bv1 = ult %index, 3:bv32
            br_if %ok, lookup, fallback
        lookup:
            %scaled: bv32 = shl %index, 2:bv32
            %sum: bv32 = add 0x80001234:bv32, %scaled
            %word_address: bv64 = sext[bv64] %sum
            %address: bv64 = add %word_address, 4:bv64
            %table: bv32 = read_mem[bv32, be, align=4] %address
            jump fallback
        fallback:
            %target: bv64 = read_reg[31, bv64]
            indirect_jump 0:bv32, %target
    }")?;
    let ret = Address { pc: 0x1020, ..entry };
    let fs = BTreeMap::from([(entry, f)]);
    let provenance = BTreeMap::from([(entry, Provenance::from([
        (Site::Term(BlockId(2)), [witness(ret)].into()),
    ]))]);
    let analysis = analyze_with_provenance(&fs, &O32, &provenance)?;
    let region = effects::summarize_region(&fs, &analysis, &O32, &BTreeMap::new(), &effects::Transfers::default(), &provenance, Default::default())?;
    let records = summarize(&fs, &provenance, &analysis, &region, &O32, true)?;
    let record = &records[&entry];
    let [table] = record.local().accesses.as_slice() else { panic!("expected one table access") };
    assert_eq!((table.base, table.offset, table.field_offset, table.stride, table.address_bits),
        (0xffff_ffff_8000_1234, 0, Some(4), 4, 64));
    assert_eq!(table.arithmetic, AddressArithmetic::SignExtended { word: Width::B32, outer_offset: 4 });
    assert_eq!(table.bounds, Some((0, 2)));
    assert_eq!(record.local().machine_returns, 1);
    assert_eq!(record.local().machine_return_sites, [Pc::from(ret)]);
    Ok(())
}

#[test]
fn type_ports_export_only_transfer_sources_from_the_current_image_and_owner() {
    let owner = at(0x1000);
    let source = at(0x1030);
    let origin = ir_analysis::Origin { image: None, function: owner, site: Site::Term(BlockId(0)), address: Some(source) };
    assert_eq!(local_transfer_source(owner, &origin), Some(source.into()));
    for other in [
        ir_analysis::Origin { image: Some("a".repeat(40).parse().expect("image digest")), ..origin },
        ir_analysis::Origin { function: at(0x2000), ..origin },
        ir_analysis::Origin { function: Address { context: arch_common::registers::gba::THUMB, ..owner }, ..origin },
        ir_analysis::Origin { address: None, ..origin },
    ] {
        assert_eq!(local_transfer_source(owner, &other), None);
    }
}

#[test]
fn summary_schema_contains_only_interface_reachable_shapes() -> Result<(), String> {
    let entry = at(0x2000);
    let f = parse("fn @typed() -> () {
        entry:
            %p: bv32 = read_reg[0, bv32]
            %field: bv32 = add %p, 4:bv32
            %child: bv32 = read_mem[bv32, le, align=4] %field
            %child_field: bv32 = add %child, 8:bv32
            %value: bv8 = read_mem[bv8, le, align=1] %child_field
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv8, le, align=1] %slot, %value
            %saved: bv8 = read_mem[bv8, le, align=1] %slot
            %reload: bv32 = zext[bv32] %saved
            write_reg[2, bv32] %reload
            write_reg[13, bv32] %sp
            write_reg[0, bv32] %child
            ret
    }")?;
    let mut fs = BTreeMap::from([(entry, f)]);
    let analyze_records = |fs: &BTreeMap<Address, Function>| {
        let a = analyze(fs, &AAPCS)?;
        assert!(!a.frames[&entry].scoped.is_empty(), "fixture includes a real frame web");
        let sources = BTreeMap::new();
        let region = effects::summarize_region(fs, &a, &AAPCS, &BTreeMap::new(), &effects::Transfers::default(), &sources, Default::default())?;
        summarize(fs, &sources, &a, &region, &AAPCS, true)
    };
    let baseline = analyze_records(&fs)?;
    fs.insert(at(0x1000), parse("fn @unrelated() -> () {
        entry:
            %p: bv32 = read_reg[0, bv32]
            %field: bv32 = add %p, 27:bv32
            write_mem[bv8, le, align=1] %field, 13:bv8
            ret
    }")?);
    let padded = analyze_records(&fs)?;
    let a = &baseline[&entry];
    let b = &padded[&entry];
    assert_eq!(a.local().inputs, [0, AAPCS.stack_pointer.0]);
    assert!(!a.local().input_types.contains_key(&AAPCS.stack_pointer.0));
    assert_eq!(a.local().outputs, [0, 2]);
    assert_eq!(a.local().input_types, b.local().input_types);
    assert_eq!(a.local().output_types, b.local().output_types);
    assert_eq!(a.local().shapes, b.local().shapes);
    assert_eq!(a.local().input_types[&0].plain_shape_ref(), Some(ShapeRef(0)));
    assert_eq!(a.local().output_types[&0].plain_shape_ref(), Some(ShapeRef(1)));
    assert_eq!(a.local().input_types[&0].to_string(), "ptr -> S0");
    assert_eq!(a.local().output_types[&0].to_string(), "ptr -> S1");
    assert_eq!(a.local().shapes.len(), 2);
    assert!(a.local().shapes[0].display(ShapeRef(0)).to_string().contains("+4 bv32 R:ptr -> S1"));
    assert!(a.shape_reads().iter().any(|read| read.root == ShapeRef(0) && read.offset == 4
        && read.target == crate::ShapeReadTarget::Shape(ShapeRef(1))));
    assert!(a.local().shapes[1].display(ShapeRef(1)).to_string().contains("+8 bv8 R:"));
    assert!(a.local().accesses.is_empty(), "parameter reads and the stack slot are not globals");
    let json = serde_json::to_string(a).map_err(|e| e.to_string())?;
    for internal in ["scoped", "web#", "Shape#", "%", "Node(", "value_id"] {
        assert!(!json.contains(internal), "found internal representation {internal}");
    }
    Ok(())
}

#[test]
fn recursive_register_pointee_uses_a_back_reference() -> Result<(), String> {
    let entry = at(0x1000);
    let fs = BTreeMap::from([(entry, parse("fn @list() -> () {
        entry:
            %head: bv32 = read_reg[0, bv32]
            jump loop(%head)
        loop(%current: bv32):
            %done: bv1 = eq %current, 0:bv32
            br_if %done, exit, step
        step:
            %next: bv32 = read_mem[bv32, le, align=4] %current
            jump loop(%next)
        exit:
            ret
    }")?)]);
    let analysis = analyze(&fs, &AAPCS)?;
    let sources = BTreeMap::new();
    let region = effects::summarize_region(&fs, &analysis, &AAPCS, &BTreeMap::new(), &effects::Transfers::default(), &sources, Default::default())?;
    let records = summarize(&fs, &sources, &analysis, &region, &AAPCS, true)?;
    let record = &records[&entry];
    assert_eq!(record.local().input_types[&0].plain_shape_ref(), Some(ShapeRef(0)));
    assert_eq!(record.local().input_types[&0].to_string(), "ptr -> S0");
    assert_eq!(record.local().shapes[0].display(ShapeRef(0)).to_string(), "S0 recursive { +0 bv32 R:ptr -> S0; }");
    Ok(())
}

#[test]
fn result_use_crosses_loops_and_distinguishes_known_and_opaque_calls() -> Result<(), String> {
    let (entry, leaf) = (at(0x1000), at(0x2000));
    let fs = BTreeMap::from([
        (entry, parse("fn @caller(%again: bv1) -> () {
            entry:
                call 0:bv32, 8192:bv32, kill
            kill:
                write_reg[0, bv32] 0:bv32
                jump loop
            loop:
                br_if %again, loop, next
            next:
                call 0:bv32, 8192:bv32, forwarding
            forwarding:
                write_reg[1, bv32] 0:bv32
                ret
        }")?),
        (leaf, parse("fn @leaf() -> () {
            entry:
                write_reg[0, bv32] 5:bv32
                write_reg[1, bv32] 6:bv32
                ret
        }")?),
    ]);
    let analysis = analyze(&fs, &AAPCS)?;
    let effects = effects::summarize(&fs, &analysis, &AAPCS)?;
    let known = continuation_reads(&fs[&entry], entry, &analysis, &AAPCS, |a| effects.get(&a));
    let unknown = continuation_reads(&fs[&entry], entry, &analysis, &AAPCS, |_| None);
    assert_eq!(known, BTreeMap::from([(BlockId(0), vec![]), (BlockId(3), vec![0])]));
    assert_eq!(unknown, BTreeMap::from([(BlockId(0), vec![1]), (BlockId(3), vec![0])]));
    Ok(())
}

#[test]
fn fp_continuation_use_requires_a_known_output_or_a_concrete_read() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    let entry = |pc| Address { context: arch_common::registers::x86::LONG, pc };
    let fs = BTreeMap::from([
        (entry(4096), parse("fn @float_wrapper() -> () {
            entry: call 0:bv32, 8192:bv64, done
            done: ret
        }")?),
        (entry(8192), parse("fn @float_getter() -> () {
            entry:
                write_reg[32, bv128] 0:bv128
                ret
        }")?),
        (entry(12288), parse("fn @opaque_integer_consumer() -> () {
            entry: call 0:bv32, 16384:bv64, done
            done:
                %value: bv64 = read_reg[0, bv64]
                write_mem[bv64, le, align=1] 0x10000:bv64, %value
                ret
        }")?),
        (entry(20480), parse("fn @opaque_float_consumer() -> () {
            entry: call 0:bv32, 16384:bv64, done
            done:
                %value: bv128 = read_reg[32, bv128]
                write_mem[bv128, le, align=1] 0x10000:bv64, %value
                ret
        }")?),
    ]);
    let analysis = analyze(&fs, abi)?;
    let effects = effects::summarize(&fs, &analysis, abi)?;
    for (caller, fp_used) in [(entry(4096), true), (entry(12288), false), (entry(20480), true)] {
        let reads = continuation_reads(&fs[&caller], caller, &analysis, abi, |a| effects.get(&a));
        assert_eq!(reads[&BlockId(0)].contains(&32), fp_used, "{reads:?}");
    }
    Ok(())
}

#[test]
fn trapping_continuation_callee_still_observes_concrete_fp_input() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    let entry = |pc| Address { context: arch_common::registers::x86::LONG, pc };
    let mut fs = BTreeMap::from([(entry(12288), parse("fn @observer() -> () {
        entry:
            %value: bv128 = read_reg[32, bv128]
            %zero: bv1 = eq %value, 0:bv128
            br_if %zero, failed, done
        failed:
            trap[4]
            trap_exit[4]
        done: ret
    }")?)]);
    for (caller, observer, overwrite) in [(4096, 12288, "write_reg[32, bv128] 0:bv128"), (8192, 16384, "")] {
        fs.insert(entry(caller), parse(&format!("fn @caller() -> () {{
            entry: call 0:bv32, 20480:bv64, next
            next: call 0:bv32, {observer}:bv64, done
            done:
                {overwrite}
                ret
        }}"))?);
    }
    let analysis = analyze(&fs, abi)?;
    let effects = effects::summarize(&fs, &analysis, abi)?;
    assert!(effects[&entry(12288)].trap);
    for (caller, fp_used) in [(entry(4096), true), (entry(8192), false)] {
        let reads = continuation_reads(&fs[&caller], caller, &analysis, abi, |a| effects.get(&a));
        assert_eq!(reads[&BlockId(0)].contains(&32), fp_used, "{reads:?}");
    }
    assert!(analysis.signatures[&entry(8192)].inputs.keys().all(|&r| !abi.is_fp_arg(r)));
    Ok(())
}

#[test]
fn result_use_includes_non_argument_reads_and_survives_may_clobber() -> Result<(), String> {
    let (entry, producer, observer) = (at(0x1000), at(0x2000), at(0x3000));
    let abi = Abi { args: &[], ..AAPCS };
    let fs = BTreeMap::from([
        (entry, parse("fn @caller() -> () {
            entry:
                call 0:bv32, 8192:bv32, next
            next:
                call 0:bv32, 12288:bv32, forwarding
            forwarding:
                write_reg[0, bv32] 0:bv32
                ret
        }")?),
        (producer, parse("fn @producer() -> () {
            entry:
                write_reg[0, bv32] 5:bv32
                write_reg[1, bv32] 6:bv32
                ret
        }")?),
        (observer, parse("fn @observer() -> () {
            entry:
                %v: bv32 = read_reg[0, bv32]
                write_reg[0, bv32] %v
                write_reg[2, bv32] %v
                ret
        }")?),
    ]);
    let analysis = analyze(&fs, &abi)?;
    assert!(analysis.calls[&(entry, BlockId(1))].signature.inputs.contains_key(&RegId(0)));
    let effects = effects::summarize(&fs, &analysis, &abi)?;
    let used = continuation_reads(&fs[&entry], entry, &analysis, &abi, |a| effects.get(&a));
    assert_eq!(used, BTreeMap::from([(BlockId(0), vec![0, 1]), (BlockId(1), vec![1])]));
    Ok(())
}

#[test]
fn result_use_joins_real_reads_and_host_observation() -> Result<(), String> {
    let entry = at(0x1000);
    let fs = BTreeMap::from([(entry, parse("fn @opaque(%cond: bv1) -> () {
        entry:
            call 0:bv32, 8192:bv32, next
        next:
            br_if %cond, observed, read
        observed:
            write_reg[0, bv32] 0:bv32
            barrier[fence]
            write_reg[1, bv32] 1:bv32
            ret
        read:
            %v: bv32 = read_reg[0, bv32]
            write_reg[0, bv32] %v
            write_reg[1, bv32] 1:bv32
            ret
    }")?)]);
    let analysis = analyze(&fs, &AAPCS)?;
    let used = continuation_reads(&fs[&entry], entry, &analysis, &AAPCS, |_| None);
    assert_eq!(used, BTreeMap::from([(BlockId(0), vec![0, 1])]));
    Ok(())
}

#[test]
fn result_use_does_not_treat_returned_or_trapped_scratch_as_data_consumption() -> Result<(), String> {
    let entry = Address { context: MIPS, pc: 0x1000 };
    let callee = Address { pc: 0x2000, ..entry };
    let fs = BTreeMap::from([
        (entry, parse("fn @caller(%fail: bv1) -> () {
            entry:
                call 0:bv32, 8192:bv64, next
            next:
                br_if %fail, fail, done
            fail:
                trap[4]
                trap_exit[4]
            done:
                %used: bv64 = read_reg[10, bv64]
                write_mem[bv64, be, align=8] 0:bv64, %used
                ret
        }")?),
        (callee, parse("fn @producer() -> () {
            entry:
                write_reg[2, bv64] 0:bv64
                write_reg[3, bv64] 0:bv64
                write_reg[8, bv64] 0:bv64
                write_reg[9, bv64] 0:bv64
                write_reg[10, bv64] 0:bv64
                ret
        }")?),
    ]);
    let analysis = analyze(&fs, &O32)?;
    let effects = effects::summarize(&fs, &analysis, &O32)?;
    let used = continuation_reads(&fs[&entry], entry, &analysis, &O32, |a| effects.get(&a));
    assert_eq!(used, BTreeMap::from([(BlockId(0), vec![2, 3, 10])]));
    Ok(())
}

#[test]
fn result_use_does_not_import_other_producers_lanes() -> Result<(), String> {
    let (entry, first, second) = (at(4096), at(8192), at(12288));
    let fs = BTreeMap::from([
        (entry, parse("fn @caller() -> () {
            entry:
                call 0:bv32, 8192:bv32, next
            next:
                barrier[fence]
                call 0:bv32, 12288:bv32, done
            done:
                %x: bv32 = read_reg[3, bv32]
                write_mem[bv32, le, align=4] 16384:bv32, %x
                ret
        }")?),
        (first, parse("fn @first() -> () {
            entry:
                write_reg[0, bv32] 1:bv32
                ret
        }")?),
        (second, parse("fn @second() -> () {
            entry:
                write_reg[3, bv32] 2:bv32
                ret
        }")?),
    ]);
    let analysis = analyze(&fs, &AAPCS)?;
    let used = continuation_reads(&fs[&entry], entry, &analysis, &AAPCS, |_| None);
    assert!(!used[&BlockId(0)].contains(&3));
    assert!(used[&BlockId(1)].contains(&3));
    Ok(())
}
