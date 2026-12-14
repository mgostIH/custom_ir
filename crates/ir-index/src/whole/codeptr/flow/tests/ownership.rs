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
            &Environment { regions: &regions, preservation: &|a, cells| {
                if a != at(3) { return None; }
                row.preservation(cells, &regions, FrameContract::AbiPrivateLocals)
            }},
            |a| (a == at(1)).then_some(Source::Declared(source)), |_, _| false, |a| {
                if a == at(2) { Some((&registrar, function(&register).ok()?)) }
                else if a == at(3) && cell != 0x5100 { Some((&helper, function(&use_cell).ok()?)) } else { None }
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
        (true, Some(3), 24, "", false), (true, Some(2), 8, "", false), (true, Some(1), 8, "frame", true),
        (true, Some(1), 8, "saved", false), (true, None, 0, "receiver", false),
        (true, None, 0, "saved vptr", false), (true, None, 0, "spilled vptr", true),
        (true, None, 0, "exit", false), (true, None, 0, "tail", false),
        (true, None, 0, "call", false), (true, None, 0, "indirect", false),
    ] {
        let mut constructor = local_abi(ctor, "%p: bv64 = read_reg[1, bv64]\n%q: bv64 = add %p, 24:bv64\nwrite_mem[bv64, le, align=1] %q, 0x4000:bv64\nret", abi)?;
        constructor.wire.receiver_stamps.push(flow::Stamp { returned: false, register: 1, offset: 24, table: 0x4000,
            writer: ctor.into(), store: at(0x202).into(), stack_frame: false, open_call_preservation: false });
        let mut target = local_abi(method, "ret", abi)?;
        target.wire.method_slots.push((0x4000, 0));
        let barrier = reg.map_or_else(|| "ret".to_owned(), |reg| format!(
            "%p: bv64 = read_reg[{reg}, bv64]\n%q: bv64 = add %p, {offset}:bv64\nwrite_mem[bv8, le, align=1] %q, 0:bv8\nret"));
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
        for reason in ["target_budget_capped", "join_budget_capped"] {
            joined.records.get_mut(&owner).expect("row")[0].reason = Some(reason.into());
            immutable::apply(&catalog, &indices, &[0x4000], &mut joined, &items, abi);
            let refused = &joined.records[&owner][0];
            assert_eq!(refused.reason.as_deref(), Some(reason));
            assert!(refused.targets.is_empty() && refused.completeness == Completeness::Open);
            assert_eq!((joined.profile.open, joined.profile.uncorroborated), (1, 0));
        }
        joined.records.get_mut(&owner).expect("row")[0].reason = None;
        immutable::apply(&catalog, &indices, if enabled { &[0x4000] } else { &[] }, &mut joined, &items, abi);
        let row = &joined.records[&owner][0];
        if allowed {
            assert_eq!(row.targets, [method.into()]);
            assert_eq!(row.completeness, Completeness::Corroborated);
            assert_eq!(row.evidence.vptr_immutable_post_ctor.expect("premise").installation.offset, 24);
            if matches!(change, "frame" | "spilled vptr") {
                assert!(row.evidence.conditions.stack_frame && row.evidence.writers[0].conditions.stack_frame);
                assert_eq!(joined.edges[&owner][0].kind, EdgeKind::IndirectAbi);
            }
            else { immutable_archive(row)?; }
        } else { assert_eq!(row.completeness, Completeness::Open); }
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
    for ((block, source), target) in [(proof.constructor_call, stamp.writer), (proof.barrier_call, proof.across)] {
        caller.calls.push(CallEdge { target, source, kind: EdgeKind::Direct, location: None, reads: None, args: Vec::new() });
        caller.call_facts.direct.push((block, target, Some(source)));
    }
    let mut ctor = FunctionSummary { entry: stamp.writer, name: "constructor".into(), blocks: 1, ops: 3,
        receiver_stamps: vec![stamp], inputs: vec![1], ..Default::default() };
    ctor.input_types.insert(1, "ptr -> S0".into());
    let barrier = FunctionSummary { entry: proof.across, name: "leaf".into(), blocks: 1, ..Default::default() };
    let method = FunctionSummary { entry: site.targets[0], blocks: 1,
        method_slots: (0..32).map(|i| (stamp.table, i)).collect(), ..Default::default() };
    index.functions = vec![caller, ctor, barrier, method];
    index.validate()?;
    for mutation in 0..5 {
        let mut bad = index.clone();
        let e = &mut bad.functions[0].indirect_sites.as_mut().expect("sites")[0].evidence;
        let p = e.vptr_immutable_post_ctor.as_mut().expect("proof");
        match mutation {
            0 => p.constructor_call.0 = 3,
            1 => p.barrier_call.1.1 += 1,
            2 => e.writers[0].block = 1,
            3 => e.writers[0].instruction = 3,
            _ => {
                p.installation.open_call_preservation = true;
                bad.functions[1].receiver_stamps[0].open_call_preservation = true;
            }
        }
        assert!(bad.validate().is_err(), "immutable mutation {mutation}");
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
                let (cell, accounting, _) = result.expect("observed field");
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
