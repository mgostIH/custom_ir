use super::*;
use crate::{GlobalRegion, GlobalSpan};
use ir_analysis::memory::Preservation;

#[test]
fn confined_publications_preserve_only_disjoint_words() -> Result<(), String> {
    use flow::fresh::{analyze, Environment, Source};
    let abi = &arch_common::abi::WIN64;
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
            assert!(row.local().accesses.iter().any(|a| a.cell && a.write && a.base == 0x5000), "{row:?}");
            assert!(row.joined().transitive_globals.writes.contains(&GlobalSpan::UnknownGlobal));
            if action.contains("%sp") { assert_ne!(row.local().unlisted.frame[0], 0); }
        }
        let source = ir_analysis::project::Allocation::Allocate { bytes: 1, count: None, result: 0,
            nullable: false, zeroed: false, exclusive: true };
        let result = analyze(at(10), &function(program)?, &caller, abi, FrameContract::AbiPrivateLocals,
            &Environment { regions: &regions, method: &|_, _| None, buffer: &|_| false, preservation: &|a, cells| {
                if a != at(3) { return None; }
                row.preservation(cells, &regions, FrameContract::AbiPrivateLocals)
            }},
            |a| (a == at(1)).then_some(Source::Declared(source)), |_, _| false, |a| {
                if a == at(2) { Ok((&registrar, function(&register).map_err(|_| FactoryRejection::LoadFailed)?)) }
                else if a == at(3) && cell != 0x5100 { Ok((&helper, function(&use_cell).map_err(|_| FactoryRejection::LoadFailed)?)) }
                else { Err(FactoryRejection::LoadFailed) }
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
    let abi = &arch_common::abi::WIN64;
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
    let abi = &arch_common::abi::WIN64;
    let bytes = [0u64, 32, 8, 0x400, 0x500].map(u64::to_le_bytes).concat();
    let spans = [(0x4000, bytes.as_slice())];
    let image = ReadOnlyImage::new(&spans)?;
    let owner = at(0x100);
    let mut reader = collected();
    reader.sources.insert(BlockId(0), owner.into());
    reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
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
fn recursive_register_callbacks_follow_only_the_forwarded_formal() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let abi = &arch_common::abi::WIN64;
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
    let site = IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(at(3).context)),
        conditions: Default::default(), extension: None, origin: Some(Origin::Parameter(RegId(2))) };
    let mut budget = MAX_SITE_WORK;
    let mut evidence = crate::IndirectEvidence::default();
    let (targets, _, actuals) = world.forwarded_callback(at(3), &site, abi, &|_| true, &mut budget, &mut evidence).expect("argument");
    assert!(!evidence.scan_incomplete && !evidence.target_set_incomplete);
    assert!(world.forwarded_callback(at(3), &site, abi, &|_| true, &mut 0, &mut evidence).is_none());
    assert!(evidence.scan_incomplete && !evidence.target_set_incomplete);
    assert!(actuals.iter().any(|a| a.caller == at(1).into() && a.formal == 1));
    assert_eq!(targets, BTreeSet::from([at(0x400)]));
    Ok(())
}

#[test]
fn stack_argument_callbacks_are_callee_relative_and_not_shadow_space() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let abi = &arch_common::abi::WIN64;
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
        let observed = writers::Observed::build(&world, abi, &|a| a == at(0x400), &Default::default());
        let site = IndirectSite { forwarded: false, block: BlockId(u32::from(overwrite.starts_with("call"))), transfer: Some(Transfer::Context(at(2).context)),
            conditions: Default::default(), extension: None, origin: None };
        let result = observed.lookup(&world, at(2), &site, &mut RefusalState::default());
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
fn stack_argument_site_overflow_is_not_an_incomplete_scan() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let owner = at(2);
    let mut catalog = vec![local(owner, "%sp: bv64 = read_reg[4, bv64]
        %q: bv64 = add %sp, 48:bv64
        %p: bv64 = read_mem[bv64, le, align=1] %q
        call 0:bv32, %p, next
      next: ret", &image)?, local(at(0x400), "ret", &image)?];
    for i in 0..=MAX_WRITERS_PER_SITE {
        catalog.push(local(at(0x1000 + i as u64 * 32), "%sp: bv64 = read_reg[4, bv64]
            %top: bv64 = sub %sp, 64:bv64
            %q: bv64 = add %top, 48:bv64
            write_mem[bv64, le, align=1] %q, 0x400:bv64
            write_reg[4, bv64] %top
            call 0:bv32, 2:bv64, next
          next: ret", &image)?);
    }
    let mut items: BTreeMap<_, _> = catalog.iter().map(|e| (Address::from(e.analysis.entry), collected())).collect();
    let reader = items.get_mut(&owner).expect("caller");
    reader.sources.insert(BlockId(0), owner.into());
    reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: None });
    let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
        &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
    resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(),
        Transport { all_image_roots: true, ..Default::default() });
    let row = &joined.records[&owner][0];
    assert_eq!(row.completeness, Completeness::Open);
    assert!(row.targets.is_empty() && row.evidence.writer_accounting.is_none());
    assert_eq!(row.evidence.placement_witnesses_omitted, 1);
    assert!(!row.evidence.scan_incomplete && !row.evidence.target_set_incomplete);
    Ok(())
}

#[test]
fn parameter_callback_requires_shared_object_not_same_offset() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let abi = &arch_common::abi::WIN64;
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
        let observed = writers::Observed::build(&world, abi, &|a| a == at(0x400), &Default::default());
        let site = IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None };
        let result = observed.lookup(&world, owner, &site, &mut RefusalState::default());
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
    let mut items: BTreeMap<_,_> = catalog.iter().map(|e| (Address::from(e.analysis.entry),collected())).collect();
    let call = items.get_mut(&owner).expect("reader");
    call.sources.insert(BlockId(0),owner.into());
    call.facts.sites.push(IndirectSite { forwarded: false, block:BlockId(0),transfer:Some(Transfer::Context(owner.context)),
        extension:None,conditions:Default::default(),origin:None });
    let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
        &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
    resolve(&catalog,&items,&mut joined,&arch_common::abi::WIN64,&image,None,None,&|_| Default::default(),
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
fn callback_cursor_discloses_the_premise_of_a_disjoint_store() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let runs = BTreeMap::new();
    let owner = at(1);
    let site = IndirectSite { forwarded: false, block: BlockId(1), transfer: Some(Transfer::Context(owner.context)),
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
        let observed = writers::Observed::build(&world, &arch_common::abi::WIN64, &|t| t == at(0x400), &Default::default());
        let (cell, _, conditions, _) = observed.lookup(&world, owner, &site, &mut RefusalState::default()).expect("intact cursor");
        assert!(cell.targets.contains_key(&at(0x400)));
        assert_eq!(conditions.open_call_preservation, conditional);
    }
    Ok(())
}

#[test]
fn known_replacement_separates_callback_pointer_fields() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let runs = BTreeMap::new();
    let site = IndirectSite { forwarded: false, block:BlockId(0), transfer:Some(Transfer::Context(at(1).context)),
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
            let observed = writers::Observed::build(&world,&arch_common::abi::WIN64,&|t| t == at(0x400), &Default::default());
            assert_eq!(observed.lookup(&world,at(1),&site,&mut RefusalState::default()).is_some(),!replaced,"{cell}");
        }
    }
    Ok(())
}

#[test]
fn grounded_coordinates_beat_shape_and_distant_conflicts_veto_it() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let runs = BTreeMap::new();
    let site = IndirectSite { forwarded: false, block:BlockId(0), transfer:Some(Transfer::Context(at(3).context)),
        conditions:Default::default(), extension:None, origin:None };
    let field = |offset,width| crate::ParamField { site:(0,0), register:1, offset, width, write:false,
        source:None, type_hint:Some(crate::FieldType::Ptr), guarded:false, guards:vec![], arithmetic:crate::AddressArithmetic::Native };
    for (connected, conflict) in [(true,false),(false,false),(false,true)] {
        let mut catalog = vec![
            local(at(2),"%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64\nwrite_mem[bv64, le, align=1] %q, 0x400:bv64\nret",&image)?,
            local(at(3),"%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64\n%t: bv64 = read_mem[bv64, le, align=1] %q\ncall 0:bv32, %t, out\nout: ret",&image)?,
            local(at(4),"%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64\nwrite_mem[bv64, le, align=1] %q, 0x500:bv64\nret",&image)?,
        ];
        for f in &mut catalog { f.analysis.edit_local().param_fields = [8,16,24,128].map(|off| field(off,64)).to_vec(); }
        if conflict { catalog[1].analysis.edit_local().param_fields[3].width = 32; }
        if connected {
            catalog.push(local(at(1),"%p: bv64 = read_reg[1, bv64]\ncall 0:bv32, 2:bv64, next
                next: write_reg[1, bv64] %p\ncall 0:bv32, 3:bv64, out\nout: ret",&image)?);
        }
        let world = test_world(&catalog,&image,&runs);
        let observed = writers::Observed::build(&world,&arch_common::abi::WIN64,&|t| t == at(0x400) || t == at(0x500), &Default::default());
        let result = observed.lookup(&world,at(3),&site,&mut RefusalState::default());
        if conflict { assert!(result.is_none()); } else {
            let (cell,_,_,_) = result.expect("callback");
            assert!(cell.targets.contains_key(&at(0x400)));
            assert_eq!(cell.targets.contains_key(&at(0x500)),!connected);
        }
    }
    Ok(())
}

#[test]
fn overflowing_shape_and_grounded_alternatives_cannot_hide_one_another() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let owner = at(3);
    let field = |offset| crate::ParamField { site:(0,0), register:1, offset, width:64, write:false,
        source:None, type_hint:Some(crate::FieldType::Ptr), guarded:false, guards:vec![], arithmetic:crate::AddressArithmetic::Native };
    for (shape_count, grounded_count) in [(1, 1), (MAX_ALTERNATIVES + 1, 1), (MAX_ALTERNATIVES + 1, MAX_WRITERS_PER_SITE + 1)] {
        let mut catalog = vec![
            local(at(1), "%p: bv64 = read_reg[1, bv64]\ncall 0:bv32, 2:bv64, next
                next: write_reg[1, bv64] %p\ncall 0:bv32, 3:bv64, out\nout: ret", &image)?,
            local(at(2), &format!("%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64\n{}ret",
                "write_mem[bv64, le, align=1] %q, 0x400:bv64\n".repeat(grounded_count)), &image)?,
            local(owner, "%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64\n%t: bv64 = read_mem[bv64, le, align=1] %q\ncall 0:bv32, %t, out\nout: ret", &image)?,
        ];
        let mut items = BTreeMap::from([(at(0x400), collected())]);
        for i in 0..shape_count as u64 {
            let target = 0x500 + i * 8;
            items.insert(at(target), collected());
            catalog.push(local(at(10 + i), &format!("%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 32:bv64\nwrite_mem[bv64, le, align=1] %q, {target}:bv64\nret"), &image)?);
        }
        // Only the reader and unrelated setters participate in the shape
        // coordinate. The real setter joins through their common caller.
        for item in &mut catalog[2..] { item.analysis.edit_local().param_fields = [8, 16, 24].map(field).to_vec(); }
        let mut reader = collected();
        reader.sources.insert(BlockId(0), owner.into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
            conditions: Default::default(), extension: None, origin: None });
        items.insert(owner, reader);
        let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
            &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(),
            Transport { all_image_roots: true, ..Default::default() });
        let row = &joined.records[&owner][0];
        assert_eq!(row.evidence.target_set_incomplete, shape_count > MAX_ALTERNATIVES, "{row:?}");
        assert_eq!(row.evidence.placement_witnesses_omitted as usize, grounded_count.saturating_sub(MAX_WRITERS_PER_SITE));
        assert_eq!(row.evidence.writer_accounting.is_some(), shape_count == 1);
        if shape_count == 1 { assert_eq!(row.targets, [at(0x400).into()]); }
    }
    Ok(())
}

fn ownership_header() -> crate::Header {
    crate::Header { semantic_contract: crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default()),
        ..Default::default() }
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
    call.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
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
        resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None,
            &|_| Default::default(), Transport { all_image_roots: true, ..Default::default() });
        let row = &joined.records[&owner][0];
        if competitor != 0 {
            assert!(row.targets.is_empty() && row.completeness == Completeness::Open);
        } else {
            assert_eq!(row.targets, [at(0x100).into()]);
            assert_eq!(row.reason, Some(IndirectReason::ObservedMutableCallbackWriters));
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
    let body = local_abi(at(1), &text, &arch_common::abi::WIN64)?.flow.expect("writer");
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
    let abi = &arch_common::abi::WIN64;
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
            let observed = writers::Observed::build(&world, abi, &known, &Default::default());
            for (offset, expected) in [(0, at(0x100)), (8, at(0x200))] {
                let owner = at(3 + offset);
                let site = IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(owner.context)),
                    conditions: Default::default(), extension: None, origin: global.then(||
                        Origin::Field(ir_analysis::codeptr::Location::cell(0x5000 + offset, 8, false))) };
                let result = observed.lookup(&world, owner, &site, &mut RefusalState::default());
                if overflow { assert!(result.is_none()); continue; }
                let (cell, accounting, _,_) = result.expect("observed field");
                let field = if global { FieldKey { base: FieldBase::GlobalBase(0x5000 + offset), byte_offset: 0 } }
                    else { FieldKey { base: FieldBase::Vtable(0x4000), byte_offset: 16 + offset as i64 } };
                assert_eq!(accounting.field, field);
                assert_eq!(cell.writers.iter().map(|w| w.target).collect::<Vec<_>>(), [expected.into()]);
                let mut record = IndirectRecord { block: Some(0), source: Some(owner.into()), kind: SiteKind::ComputedCall,
                    origin: if global { crate::SiteOrigin::Field } else { crate::SiteOrigin::Unclassified },
                    completeness: Completeness::Corroborated, location: global.then_some(0x5000 + offset),
                    targets: vec![expected.into()], reason: Some(IndirectReason::ObservedMutableCallbackWriters),
                    evidence: crate::IndirectEvidence { writer_accounting: Some(accounting), writers: cell.writers.clone(), ..Default::default() } };
                let header = ownership_header();
                record.validate_ownership(&header)?;
                let mut installer = {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = at(1).into();
                    fixture.edit_identity().blocks = 1;
                    fixture.edit_identity().ops = 2;
                    fixture
                };
                if let Some((_, store)) = accounting.installation { installer.edit_joined().callback_stores.push(CallbackStore::Installation(store)); }
                let writer = {
                    let mut fixture = PublishedSummary::fixture();
                    fixture.edit_identity().entry = at(2).into();
                    fixture.edit_identity().blocks = 1;
                    fixture.edit_identity().ops = 5;
                    fixture.edit_joined().callback_stores = vec![CallbackStore::write(field, &cell.writers[0])];
                    fixture
                };
                let refs = |r: &IndirectRecord| r.validate_ownership_refs(&catalog[2].analysis,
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
    let mut items: BTreeMap<_,_> = catalog.iter().map(|e| (Address::from(e.analysis.entry),collected())).collect();
    let location = ir_analysis::codeptr::Location::cell(0x4000,8,false);
    let call = items.get_mut(&owner).expect("reader");
    call.sources.insert(BlockId(0),owner.into());
    call.facts.sites.push(IndirectSite { forwarded: false, block:BlockId(0), transfer:Some(Transfer::Context(owner.context)),
        extension:None, conditions:Default::default(), origin:Some(Origin::Field(location)) });
    let writer = items.get_mut(&installer).expect("writer");
    let point = Site::Inst(BlockId(0),0);
    writer.facts.stores.push((point,location,0x200));
    writer.writer_sources.insert(point,installer.into());
    let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
        &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
    assert_eq!(joined.records[&owner][0].targets, [at(0x200).into()]);
    resolve(&catalog,&items,&mut joined,&arch_common::abi::WIN64,&image,None,None,&|_| Default::default(),
        Transport { all_image_roots:true,..Default::default() });
    let row = &joined.records[&owner][0];
    assert_eq!(row.targets,[at(0x200).into(),at(0x300).into()]);
    assert_eq!(row.evidence.writers.len(),3);
    assert_eq!(joined.edges[&owner].len(),2);
    assert_eq!(row.evidence.writer_accounting.expect("positive writers").coverage,crate::WriterCoverage::OpaqueOrExternal);
    callback_roundtrip(&catalog,owner,row,&joined.callback_checks[&owner][0])
}

#[test]
fn parameter_table_copy_requires_one_intact_home_and_a_complete_immutable_read() -> Result<(),String> {
    let words = [0x100u64,0x100,0x100,0x200].map(u64::to_le_bytes).concat();
    for (addr, end, extra, endian, dst, accepted) in [
        (0x6000,32,"","le",0x3ff8,true),
        (0x6001,32,"","le",0x3ff8,false),
        (0x6000,32,"","be",0x3ff8,false),
        (0x6000,32,"","le",0x3ffc,false),
        (0x6000,32,"write_mem[bv8, le, align=1] %home, 0:bv8","le",0x3ff8,false),
        (0x6000,32,"write_mem[bv64, le, align=1] %arg, 0:bv64","le",0x3ff8,false),
        (0x6000,31,"","le",0x3ff8,false),
    ] {
        let spans = [(0x6000,&words[..end])];
        let image = ReadOnlyImage::new(&spans)?;
        let mut caller = local(at(0x300),&format!("write_reg[2, bv64] {addr}:bv64
            call 0:bv32, 0x500:bv64, out\nout: ret"),&image)?;
        caller.analysis.edit_call_facts().direct.push((0,at(0x500).into(),Some(at(0x301).into())));
        let reader = local(at(0x100),"%t: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64\ncall 0:bv32, %t, done\ndone: ret",&image)?;
        caller.direct.push((BlockId(0),at(0x500)));
        let abi = &arch_common::abi::WIN64;
        let f = parse(&format!("fn @setter() -> () {{ entry:
            %arg: bv64 = read_reg[2, bv64]
            %sp: bv64 = read_reg[4, bv64]
            %home: bv64 = add %sp, 16:bv64
            write_mem[bv64, le, align=1] %home, %arg
            %flag: bv1 = read_reg[19, bv1]
            br_if %flag, left, merge
          left: {extra}
            jump merge
          merge:
            %base: bv64 = read_mem[bv64, le, align=1] %home
            %src: bv64 = add %base, 16:bv64
            %value: bv128 = read_mem[bv128, {endian}, align=1] %src
            write_mem[bv128, le, align=1] {dst}:bv64, %value
            ret }}"))?;
        let catalog = [reader,caller,local_function(at(0x500),&f,abi),local(at(0x200),"ret",&image)?];
        let mut transport = Transport { all_image_roots:true,..Default::default() };
        let indices = BTreeMap::from([(at(0x500),2)]);
        transport.filter_copies(abi,&image,&catalog,&indices,|_| Ok(Some(f.clone())))?;
        let mut items: BTreeMap<_,_> = catalog.iter().map(|e| (Address::from(e.analysis.entry),collected())).collect();
        let reader = items.get_mut(&at(0x100)).expect("reader");
        reader.sources.insert(BlockId(0),at(0x100).into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block:BlockId(0),transfer:Some(Transfer::Context(ContextId(0))),
            extension:None, conditions:Default::default(),origin:Some(Origin::Field(ir_analysis::codeptr::Location::cell(0x4000,8,false))) });
        let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
            &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
        resolve(&catalog,&items,&mut joined,abi,&image,None,None,&|_| Default::default(),transport);
        let row = &joined.records[&at(0x100)][0];
        if accepted {
            assert_eq!(row.targets,[at(0x200).into()]);
            assert_eq!(row.completeness,Completeness::Corroborated);
            assert_eq!(row.evidence.writers[0].parameter,Some(2));
            assert_eq!(row.evidence.writer_accounting.expect("copy").coverage,crate::WriterCoverage::OpaqueOrExternal);
            // A loader may admit only the original full-width read. The
            // unused first lane must not consume the last available leaf.
            use std::sync::atomic::{AtomicUsize,Ordering};
            let reads = AtomicUsize::new(0);
            let one_read = |address,count| (address,count) == (0x6010,16) && reads.fetch_add(1,Ordering::Relaxed) == 0;
            let restricted = ReadOnlyImage::new(&spans)?.restrict_reads(&one_read);
            let runs = BTreeMap::new();
            let mut world = test_world(&catalog,&restricted,&runs);
            world.loader = Some(leaf::LeafVtables {
                word:&|a| match a { 0x6010 => Some(at(0x100)),0x6018 => Some(at(0x200)),_ => None },
                leaf_end:&|a| Some(a.pc + 1),
            });
            let mut filtered = Transport::default();
            filtered.filter_copies(abi,&image,&catalog,&indices,|_| Ok(Some(f.clone())))?;
            let observed = writers::Observed::build(&world,abi,&|_| false,&filtered.excluded_copies);
            let (cell,..) = observed.lookup(&world,at(0x100),&items[&at(0x100)].facts.sites[0],&mut RefusalState::default()).expect("second lane");
            let mut leaves = BTreeMap::new();
            assert!(observed.admit_leaves(cell,&mut leaves,1));
            assert_eq!(leaves.keys().copied().collect::<Vec<_>>(),[at(0x200)]);
            assert_eq!(reads.load(Ordering::Relaxed),1);
        } else {
            assert_eq!(row.completeness,Completeness::Open);
            assert!(row.targets.is_empty());
        }
    }
    Ok(())
}

#[test]
fn object_callback_checks_the_grounded_load_alignment() -> Result<(),String> {
    let image = ReadOnlyImage::new(&[])?;
    let runs = BTreeMap::new();
    let site = IndirectSite { forwarded: false, block:BlockId(0),transfer:Some(Transfer::Context(ContextId(0))),
        extension:None, conditions:Default::default(),origin:None };
    for (base,align,accepted) in [(0x4000,8,true),(0x4000,16,false),(0x4008,16,true)] {
        let catalog = [
            local(at(1),&format!("write_reg[1, bv64] {base}:bv64\ncall 0:bv32, 2:bv64, out\nout: ret"),&image)?,
            local(at(2),&format!("%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 8:bv64
                %t: bv64 = read_mem[bv64, le, align={align}] %q\ncall 0:bv32, %t, out\nout: ret"),&image)?,
            local(at(3),&format!("write_mem[bv64, le, align=8] {}:bv64, 0x200:bv64\nret",base+8),&image)?,
        ];
        let world = test_world(&catalog,&image,&runs);
        let observed = writers::Observed::build(&world,&arch_common::abi::WIN64,&|t| t == at(0x200),&Default::default());
        let result = observed.lookup(&world,at(2),&site,&mut RefusalState::default());
        assert_eq!(result.map(|(_,a,_,_)| a.field),accepted.then_some(crate::FieldKey {
            base:crate::FieldBase::Object(at(2).into()),byte_offset:8 }));
    }
    Ok(())
}

#[test]
fn conditional_copy_needs_a_completed_joint_invocation() -> Result<(),String> {
    let abi = &arch_common::abi::WIN64;
    let bytes = 0x200u64.to_le_bytes();
    let spans = [(0x6000,&bytes[..]),(0x7000,&bytes[..])];
    let image = ReadOnlyImage::new(&spans)?;
    let joint = "%skip: bv1 = and %a, %b\nbr_if %skip, done, copy";
    let independent = "br_if %a, done, next\nnext: br_if %b, done, copy";
    for (guard,base,mode,available,oversized,accepted) in [
        (joint,0x6000,7,true,false,false),(joint,0x6000,8,true,false,true),
        (joint,0x6000,8,false,false,false),(joint,0x6000,8,true,true,false),
        (independent,0x6000,7,true,false,false),(independent,0x7000,8,true,false,true),
    ] {
        let f = parse(&format!("fn @setter() -> () {{
      entry:
        %p: bv64 = read_reg[2, bv64]
        %mode: bv64 = read_reg[1, bv64]
        %a: bv1 = eq %p, 0x6000:bv64
        %b: bv1 = eq %mode, 7:bv64
        {guard}
      copy:
        %v: bv64 = read_mem[bv64, le, align=8] %p
        write_mem[bv64, le, align=8] 0x4000:bv64, %v
        jump done
      done: ret }}"))?;
        let mut caller = local(at(0x300),&format!("write_reg[2, bv64] {base}:bv64
            write_reg[1, bv64] {mode}:bv64
            call 0:bv32, 0x500:bv64, out\nout: ret"),&image)?;
        caller.analysis.edit_call_facts().direct.push((0,at(0x500).into(),Some(at(0x302).into())));
        caller.direct.push((BlockId(0),at(0x500)));
        let mut setter = local_function(at(0x500),&f,abi);
        if oversized { setter.size.items = MAX_IMAGE_WORK; }
        let catalog = [caller,setter,local(at(0x100),"%f: bv64 = read_mem[bv64, le, align=8] 0x4000:bv64
            call 0:bv32, %f, end\nend: ret",&image)?];
        let mut transport = Transport::default();
        transport.filter_copies(abi,&image,&catalog,&BTreeMap::from([(at(0x500),1)]),|_| Ok(available.then(|| f.clone())))?;
        let runs = BTreeMap::new();
        let world = test_world(&catalog,&image,&runs);
        let observed = writers::Observed::build(&world,abi,&|a| a == at(0x200),&transport.excluded_copies);
        let site = IndirectSite { forwarded: false, block:BlockId(0),transfer:Some(Transfer::Context(ContextId(0))),extension:None,
            conditions:Default::default(),origin:Some(Origin::Field(ir_analysis::codeptr::Location::cell(0x4000,8,false))) };
        assert_eq!(observed.lookup(&world,at(0x100),&site,&mut RefusalState::default()).is_some(),accepted,"{mode} {available} {oversized}");
        if mode == 7 {
            // For a conjunction neither key suffices alone. For independent
            // guards the first caller hits both, but the second only lacks
            // mode: the known p must not mask that missing selector.
            let p = if guard == independent { 0x7000 } else { 0x6000 };
            let mut partial = local(at(0x280),&format!("write_reg[2, bv64] {p}:bv64
                call 0:bv32, 0x500:bv64, out\nout: ret"),&image)?;
            partial.analysis.edit_call_facts().direct.push((0,at(0x500).into(),Some(at(0x281).into())));
            partial.direct.push((BlockId(0),at(0x500)));
            let [caller,setter,reader] = catalog;
            let calls = [partial,caller,setter,reader];
            let mut transport = Transport::default();
            transport.filter_copies(abi,&image,&calls,&BTreeMap::from([(at(0x500),2)]),|_| Ok(Some(f.clone())))?;
            let world = test_world(&calls,&image,&runs);
            let observed = writers::Observed::build(&world,abi,&|a| a == at(0x200),&transport.excluded_copies);
            assert!(observed.lookup(&world,at(0x100),&site,&mut RefusalState::default()).is_none());
        }
    }
    Ok(())
}

#[test]
fn rotated_record_copy_is_bound_to_the_actual_trampoline() -> Result<(),String> {
    let abi = &arch_common::abi::AAPCS;
    let thumb = |pc| Address { pc, context:ContextId(1) };
    let bytes = 0x201u32.to_le_bytes();
    let spans = [(0x6004,&bytes[..])];
    let image = ReadOnlyImage::new(&spans)?;
    let site = IndirectSite { forwarded: false, block:BlockId(0), transfer:Some(Transfer::Trampoline(thumb(0x800))),
        extension:None, conditions:Default::default(), origin:Some(Origin::Field(ir_analysis::codeptr::Location::cell(0x4004,4,false))) };
    for (rotated, mask, accepted) in [("%src","0xfffffffe",true),("%p","0xfffffffe",false),("%src","0xfffffc00",false)] {
        let mut reader = local_abi(thumb(0x100),"call 1:bv32, 0x800:bv32, out\nout: ret",abi)?;
        reader.analysis.edit_call_facts().direct.push((0,thumb(0x800).into(),Some(thumb(0x102).into())));
        let mut caller = local_abi(thumb(0x300),"write_reg[1, bv32] 0x6000:bv32\ncall 0:bv32, 0x500:bv32, out\nout: ret",abi)?;
        caller.analysis.edit_call_facts().direct.push((0,at(0x500).into(),Some(thumb(0x302).into())));
        let setter = local_abi(at(0x500),&format!("
            %p: bv32 = read_reg[1, bv32]
            %src: bv32 = add %p, 4:bv32
            %v: bv32 = read_mem[bv32, le, align=1] %src
            %low: bv32 = and {rotated}, 3:bv32
            %shift: bv32 = shl %low, 3:bv32
            %word: bv32 = ror %v, %shift
            write_mem[bv32, le, align=1] 0x4004:bv32, %word
            ret"),abi)?;
        let f = parse(&format!("fn @via() -> () {{ entry:
            %p: bv32 = read_reg[1, bv32]
            %t: bv32 = and %p, {mask}:bv32
            indirect_jump 1:bv32, %t }}"))?;
        let via = ir_analysis::codeptr::Trampoline::recognize(&f,abi).expect("register veneer");
        let map = BTreeMap::from([(thumb(0x800),via)]);
        let catalog = [reader,caller,setter];
        let runs = BTreeMap::new();
        let world = test_world_width(&catalog,&image,&runs,Width::B32);
        let observed = writers::Observed::build(&world,abi,&|a| a == thumb(0x200),&Default::default());
        let eval = Evaluations::new(&map,8);
        assert!(observed.trampoline(&world,thumb(0x100),&site,(thumb(0x100).into(),8),&eval,&mut RefusalState::default()).is_none());
        assert_eq!(observed.trampoline(&world,thumb(0x100),&site,(thumb(0x100).into(),4),&eval,&mut RefusalState::default()).is_some(),accepted);
    }
    Ok(())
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
    let mut items: BTreeMap<_,_> = catalog.iter().map(|e| (Address::from(e.analysis.entry),collected())).collect();
    let call = items.get_mut(&owner).expect("reader");
    call.sources.insert(BlockId(0),owner.into());
    call.facts.sites.push(IndirectSite { forwarded: false, block:BlockId(0),transfer:Some(Transfer::Context(owner.context)),
        extension:None, conditions:Default::default(),origin:Some(Origin::Field(ir_analysis::codeptr::Location::cell(0x4000,8,false))) });
    let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
        &|a| items.contains_key(&a),&|_| false,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
    resolve(&catalog,&items,&mut joined,&arch_common::abi::WIN64,&image,None,None,&|_| Default::default(),
        Transport { all_image_roots:true,..Default::default() });
    let row = &joined.records[&owner][0];
    assert_eq!(row.targets,[at(0x200).into()]);
    callback_roundtrip(&catalog,owner,row,&joined.callback_checks[&owner][0])
}

fn callback_roundtrip(catalog: &[JoinedEntry], owner: Address, row: &IndirectRecord,
    check: &crate::ownership::CallbackCheck) -> Result<(),String> {
    let mut index = crate::Index { header:ownership_header(), ..Default::default() };
    for item in catalog {
        let entry = item.analysis.entry;
        let mut function = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = entry;
            fixture.edit_identity().name = format!("f{}",entry.1);
            fixture.edit_identity().blocks = 2;
            fixture.edit_identity().ops = 4;
            fixture
        };
        if entry == owner.into() {
            function.edit_joined().indirect_sites = Some(vec![row.clone()]);
            function.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
            function.edit_joined().callback_checks.push(check.clone());
        }
        if entry == row.evidence.writers[0].function {
            let field = row.evidence.writer_accounting.expect("field").field;
            function.edit_joined().callback_stores = row.evidence.writers.iter().map(|w| crate::ownership::CallbackStore::write(field,w)).collect();
            function.edit_joined().callback_stores.sort_unstable();
        }
        check.bindings(owner.into(),row,|b| if b.owner() == entry { function.edit_joined().callback_bindings.push(b.clone()); });
        function.edit_joined().callback_bindings.sort_unstable();
        function.edit_joined().callback_bindings.dedup();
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
        assert_eq!(site.evidence.target_set_incomplete, n > MAX_ALTERNATIVES, "{site:?}");
        if n <= MAX_ALTERNATIVES {
            assert_eq!(site.completeness, Completeness::Corroborated);
            assert_eq!(site.targets.len(), n);
            assert_eq!(site.evidence.writers.len(), n + usize::from(single));
            assert_eq!(site.evidence.writer_accounting.expect("accounting").coverage, crate::WriterCoverage::OpaqueOrExternal);
        } else { assert_eq!(site.completeness, Completeness::Open); assert!(site.targets.is_empty()); }
    }
    Ok(())
}
