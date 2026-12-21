use super::*;
use crate::whole::{BuildOptions, build_exporting};
use ir_analysis::discover::{Discovery, Limits};

fn frontier(item: JoinedEntry, block: BlockId, capped: bool) -> Result<(FlowLoss, Vec<String>), String> {
    let image = ReadOnlyImage::new(&[])?;
    let owner = Address::from(item.analysis.entry);
    let mut reader = collected();
    reader.sources.insert(block, owner.into());
    reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: None });
    let items = BTreeMap::from([(owner, reader)]);
    let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
        &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
    if capped { joined.records.get_mut(&owner).expect("owner")[0].evidence.scan_incomplete = true; }
    resolve(&[item], &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(), Transport::default());
    let notes = joined.leaf_relays.remove(&owner).unwrap_or_default();
    let row = &joined.records[&owner][0];
    let loss = FlowLoss::for_site(row, &joined.losses[&owner]).expect("frontier");
    assert_eq!(row.evidence.scan_incomplete, loss.budget.is_some(), "{loss:?}");
    Ok((loss.clone(), notes))
}

#[test]
fn unmapped_big_endian_words_report_origins_without_admitting_targets() {
    let owner = at(0x100);
    let cell = 0xffff_ffff_8000_1000;
    let mut reader = collected();
    for (i,bytes) in [4,8].into_iter().enumerate() {
        let block = BlockId(i as u32);
        reader.sources.insert(block, at(owner.pc + i as u64 * 4).into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer:Some(Transfer::Context(owner.context)),
            conditions:Default::default(), extension:None, origin:Some(Origin::Field(ir_analysis::codeptr::Location::cell(cell,bytes,true))) });
    }
    let items = BTreeMap::from([(owner,reader)]);
    let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(),0),
        &|_| true, &|_| false, None, &|_| Default::default(), &BTreeMap::new(), None, None);
    diagnose_unmapped(&mut joined,&items,&arch_common::abi::O32);
    let losses = &joined.losses[&owner];
    assert_eq!(losses[0].coordinate,Some(cell));
    assert_eq!(losses[0].blocker,Blocker::MutableRegistrationLookup);
    assert_eq!(losses[1].blocker,Blocker::UnsupportedWidth);
    assert!(joined.records[&owner].iter().all(|r| r.completeness == Completeness::Open && r.targets.is_empty()));
}

#[test]
fn writable_only_and_unmapped_dispatch_share_slot_diagnostics() -> Result<(),String> {
    let image = ReadOnlyImage::new(&[])?;
    let owner = at(0x100);
    let mut reader = collected();
    for (i,width) in [Width::B64,Width::B32].into_iter().enumerate() {
        let block = BlockId(i as u32);
        reader.sources.insert(block,at(owner.pc+i as u64).into());
        reader.facts.sites.push(IndirectSite { forwarded: false, block, transfer:Some(Transfer::Context(owner.context)),
            conditions:Default::default(),extension:None,origin:Some(Origin::Slot { offset:24,
                access:Access { width,endian:Endian::Little,align:1 },vptr:None,linked_table:None }) });
    }
    let items = BTreeMap::from([(owner,reader)]);
    let abi = &arch_common::abi::WIN64;
    for mapped in [false,true] {
        let mut joined = super::super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
            &|_| true,&|_| false,mapped.then_some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
        if mapped {
            let body = local(owner,"call 0:bv32, 1:bv64, next\nnext: ret",&image)?;
            resolve(&[body],&items,&mut joined,abi,&image,Some(&image),None,&|_| Default::default(),
                Transport { all_image_roots:true,..Default::default() });
        } else { diagnose_unmapped(&mut joined,&items,abi); }
        let losses = &joined.losses[&owner];
        assert_eq!((losses[0].field,losses[0].blocker),(Some(24),Blocker::UnvalidatedTablePrefix));
        assert_eq!((losses[1].field,losses[1].blocker),(Some(24),Blocker::UnsupportedWidth));
    }
    Ok(())
}

#[test]
fn collection_and_admission_limits_survive_site_encoding() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    let mut f = parse("fn @caller() -> () { entry: write_reg[3, bv64] 0:bv64\ncall 0:bv32, 2:bv64, out\nout: ret }")?;
    let mut large = f.clone();
    large.blocks.resize(4097, f.blocks[1].clone());
    let mut reentered = f.clone();
    reentered.blocks[1].term = ir_core::ast::Term::Jump(ir_core::ast::Edge { block: BlockId(0), args: Vec::new() });
    // Exhaust only the target's register query, not body admission.
    f = parse("fn @caller() -> () { entry: write_reg[3, bv64] 0:bv64
        %x: bv64 = read_reg[1, bv64]
        call 0:bv32, %x, out
      out: ret }")?;
    let read = f.blocks[0].insts.pop().expect("target read");
    let write = f.blocks[0].insts[0].clone();
    f.blocks[0].insts.resize(1 << 15, write);
    f.blocks[0].insts.push(read);
    for (body, reason) in [(&large, BudgetKind::BlocksLimit), (&f, BudgetKind::SliceFuel)] {
        let mut item = JoinedEntry::fixture(at(1), String::new());
        item.set_flow(flow::collect(body, abi, FrameContract::AbiPrivateLocals, &Provenance::new(), &|_, _| None));
        let (loss, _) = frontier(item, BlockId(0), false)?;
        assert_eq!((loss.blocker, loss.budget), (Blocker::BudgetExhausted, Some(reason)));
    }
    let (loss, _) = frontier(JoinedEntry::fixture(at(1), String::new()), BlockId(0), true)?;
    assert_eq!((loss.blocker, loss.budget), (Blocker::BudgetExhausted, Some(BudgetKind::JoinWork)));
    let narrow = Abi { pointer_width: Width::B16, ..*abi };
    for (body, abi, reason) in [(Some(&reentered), abi, Blocker::Reentered), (Some(&f), &narrow, Blocker::UnsupportedWidth),
        (None, abi, Blocker::NoBody)] {
        let mut item = JoinedEntry::fixture(at(1), String::new());
        if let Some(body) = body { item.set_flow(flow::collect(body, abi, FrameContract::AbiPrivateLocals, &Provenance::new(), &|_, _| None)); }
        let (loss, _) = frontier(item, BlockId(0), false)?;
        assert_eq!((loss.blocker, loss.budget), (reason, None));
    }
    Ok(())
}

#[test]
fn operand_depth_and_stack_search_are_distinct() -> Result<(), String> {
    let mut deep = String::from("%v0: bv64 = read_reg[1, bv64]\n");
    let mut search = String::from("%s: bv64 = read_reg[4, bv64]\n%cell: bv64 = sub %s, 8:bv64\n");
    for i in 1..=129 {
        deep.push_str(&format!("%v{i}: bv64 = add %v{}, 8:bv64\n", i-1));
        search.push_str(&format!("jump step{i}\nstep{i}: "));
    }
    deep.push_str("call 0:bv32, %v129, done\ndone: ret");
    search.push_str("%target: bv64 = read_mem[bv64, le, align=1] %cell\ncall 0:bv32, %target, done\ndone: ret");
    for (text, id, reason) in [(deep, 0, BudgetKind::OperandDepth), (search, 129, BudgetKind::StackSearch)] {
        let (loss, _) = frontier(local_abi(at(1), &text, &arch_common::abi::WIN64)?, BlockId(id), false)?;
        assert_eq!((loss.blocker, loss.budget), (Blocker::BudgetExhausted, Some(reason)));
    }
    Ok(())
}

#[test]
fn global_work_and_capacity_failures_never_drop_their_tags() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(at(1), "ret", &image)?];
    let row = IndirectRecord { block: Some(0), source: Some(at(1).into()), kind: SiteKind::ComputedCall,
        origin: crate::SiteOrigin::Unclassified, completeness: Completeness::Open, location: None,
        reason: None, targets: Vec::new(), evidence: Default::default() };
    let query = Query { start: Demand::new(at(1), At::end(BlockId(0)), Path::new(Base::Entry(RegId(1)))),
        offset: 0, access: Access { width: Width::B64, endian: Endian::Little, align: 1 }, dispatch: true, lookup: false };
    let mut work = Work::new(1);
    let unrelated = Demand::new(at(2), At::end(BlockId(3)), Path::new(Base::Static(42)));
    work.stop(unrelated, At { block: BlockId(3), index: 10 }, Blocker::UnknownAddressStore);
    let result = test_world(&catalog, &image, &BTreeMap::new()).providers(query.start, &mut work);
    assert!(result.is_none());
    let loss = work.failure(&row, &query, result.is_none());
    assert_eq!((loss.owner, loss.at_block, loss.instruction, loss.receiver.as_ref(), loss.field),
        (at(1).into(), Some(0), None, Some(&crate::LossReceiver::Entry(1)), Some(query.offset)));
    assert_eq!(FlowLoss::for_site(&row, &[loss]).expect("budget frontier").budget, Some(BudgetKind::Work));
    let catalog = [local(at(2), "call 0:bv32, 3:bv64, out\nout: ret", &image)?, local(at(3), "ret", &image)?];
    let prefixes = BTreeMap::new();
    let world = test_world(&catalog, &image, &prefixes);
    for (tag, expected) in [(BudgetKind::CallDepth, At::end(BlockId(0))), (BudgetKind::ForwardingDepth, At { block: BlockId(1), index: 3 })] {
        let mut work = Work::new(MAX_SITE_WORK);
        work.stop(unrelated, At::end(BlockId(3)), Blocker::UnknownAddressStore);
        let mut demand = Demand::new(at(2), At { block: BlockId(1), index: 3 }, Path::new(Base::Result(BlockId(0), RegId(0))))
            .prepend(16).expect("first field");
        let exhausted = if tag == BudgetKind::CallDepth {
            demand.depth = MAX_CALLS;
            world.enter_result(demand, BlockId(0), RegId(0), &mut work)
        } else {
            demand.hops = 21;
            world.providers(demand, &mut work)
        };
        assert!(exhausted.is_none());
        let loss = work.failure(&row, &query, true);
        assert_eq!((loss.owner, loss.budget, loss.receiver.as_ref(), loss.field),
            (at(2).into(), Some(tag), Some(&crate::LossReceiver::Result { block: 0, reg: 0 }), Some(16)));
        assert_eq!((loss.at_block, loss.instruction), (Some(expected.block.0), (expected.index != usize::MAX).then_some(expected.index)));
    }
    for (edges, writers, leaves, site, expected) in [
        (MAX_FUNCTION_EDGES+1, 0, 0, 0, BudgetKind::EdgeCap), (0, MAX_WRITERS_PER_FUNCTION+1, 0, 0, BudgetKind::WriterCap),
        (0, 0, leaf::MAX_LEAVES+1, 0, BudgetKind::LeafCap), (0, 0, 0, MAX_WRITERS_PER_SITE+1, BudgetKind::SiteWritersCap),
    ] {
        let tag = capacity_limit(edges, writers, leaves, site).expect("limit");
        let loss = FlowLoss::limited(&row, at(1).into(), tag);
        assert_eq!(FlowLoss::for_site(&row, &[loss]).expect("budget frontier").budget, Some(expected));
    }
    Ok(())
}

#[test]
fn stack_rejections_identify_exposure_and_saved_register_roots() -> Result<(), String> {
    for (delta, setup, reason) in [(16, "write_reg[1, bv64] %slot", "exposed"), (0, "", "outside_frame"),
        (16, "%fp: bv64 = read_reg[5, bv64]\nwrite_mem[bv64, le, align=1] %fp, 0:bv64", "fp_untracked")] {
        let text = format!("%sp: bv64 = read_reg[4, bv64]\n%slot: bv64 = sub %sp, {delta}:bv64\n{setup}
            %value: bv64 = read_mem[bv64, le, align=1] %slot
            call 0:bv32, %value, done
          done: ret");
        let (loss, notes) = frontier(local_abi(at(1), &text, &arch_common::abi::WIN64)?, BlockId(0), false)?;
        assert!(notes.iter().any(|d| d.starts_with(&format!("stack-reject bb0 {reason}"))), "{notes:?}");
        if reason == "exposed" { assert_eq!(loss.stack_interval, Some((-16, -8))); }
        if reason == "fp_untracked" { assert_eq!(loss.store, Some(at(4).into())); }
    }
    Ok(())
}

#[test]
fn register_and_parameter_queues_have_distinct_frontiers() -> Result<(), String> {
    let mut registers = String::new();
    let mut params = String::from("%p0: bv64 = read_reg[1, bv64]\n");
    for i in 1..=129 { registers.push_str(&format!("jump step{i}\nstep{i}: ")); }
    for i in 1..=33 { params.push_str(&format!("jump b{i}(%p{})\nb{i}(%p{i}: bv64): ", i-1)); }
    registers.push_str("%target: bv64 = read_reg[1, bv64]\ncall 0:bv32, %target, done\ndone: ret");
    params.push_str("call 0:bv32, %p33, done\ndone: ret");
    for (program, block, tag) in [(registers,129,BudgetKind::RegisterQueue), (params,33,BudgetKind::ParameterQueue)] {
        let (loss, _) = frontier(local_abi(at(1), &program, &arch_common::abi::WIN64)?, BlockId(block), false)?;
        assert_eq!((loss.blocker, loss.budget), (Blocker::BudgetExhausted, Some(tag)));
    }
    Ok(())
}

#[test]
fn exhausted_store_addresses_cannot_supply_fallback_aliases_or_payloads() -> Result<(), String> {
    let mut queue = String::new();
    for i in 1..=129 { queue.push_str(&format!("jump step{i}\nstep{i}: ")); }
    queue.push_str("%address: bv64 = read_reg[1, bv64]");
    let mut depth = String::from("%p0: bv64 = read_reg[1, bv64]\n");
    for i in 1..=24 { depth.push_str(&format!("%p{i}: bv64 = add %p{}, 8:bv64\n", i-1)); }
    depth.push_str("%address: bv64 = add %p24, 8:bv64");
    for (text, id, reason) in [(queue, 129, BudgetKind::RegisterQueue), (depth, 0, BudgetKind::OperandDepth)] {
        let text = format!("{text}\nwrite_mem[bv64, le, align=1] %address, 0x4000:bv64\nret");
        let body = local_abi(at(1), &text, &arch_common::abi::WIN64)?.flow.expect("catalog");
        let store = &body.blocks[id].stores[0];
        let point = At { block: BlockId(id as u32), index: store.index };
        assert!(matches!(store.address_loss, Some((SliceFailure::Budget(tag), _)) if tag == reason));
        assert!(store.address.is_none() && store.value.is_none() && store.local.is_none());
        assert!(!body.conditional.contains_key(&point));
    }
    Ok(())
}

#[test]
fn exhausted_store_path_cannot_certify_the_sibling_installation() -> Result<(), String> {
    let mut text = String::from("%p0: bv64 = read_reg[2, bv64]\n");
    for i in 1..=25 { text.push_str(&format!("%p{i}: bv64 = add %p{}, 8:bv64\n", i-1)); }
    text.push_str("write_mem[bv64, le, align=1] %p25, 0x3000:bv64");
    refused_sibling(&text, BudgetKind::OperandDepth)
}

#[test]
fn indexed_store_limit_cannot_hide_a_competing_installation() -> Result<(), String> {
    let mut text = String::from("write_mem[bv64, le, align=1] %p, 0x3000:bv64
        %n: bv64 = read_reg[2, bv64]
        %bit: bv64 = and %n, 1:bv64
        %stride: bv64 = mul %bit, 8:bv64\n");
    for i in 0..=MAX_ALTERNATIVES {
        text.push_str(&format!("%base{i}: bv64 = add %p, {}:bv64
            %field{i}: bv64 = add %base{i}, %stride
            write_mem[bv64, le, align=1] %field{i}, 0:bv64\n", (i + 1) * 16));
    }
    refused_sibling(&text, BudgetKind::IndexedStores)
}

fn refused_sibling(stores: &str, budget: BudgetKind) -> Result<(), String> {
    let (owner, method) = (at(1), at(2));
    let image = ReadOnlyImage::new(&[])?;
    let text = format!("%p: bv64 = read_reg[1, bv64]
        %condition: bv1 = read_reg[8, bv1]
        br_if %condition, deep, known
      deep:
        {stores}
        jump dispatch
      known:
        write_mem[bv64, le, align=1] %p, 0x2000:bv64
        jump dispatch
      dispatch:
        %table: bv64 = read_mem[bv64, le, align=1] %p
        %slot: bv64 = add %table, 8:bv64
        %ptr: bv64 = read_mem[bv64, le, align=1] %slot
        call 0:bv32, %ptr, end
      end: ret");
    let catalog = [local(owner, &text, &image)?];
    let mut reader = collected();
    reader.sources.insert(BlockId(3), owner.into());
    reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(3), transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: None });
    let items = BTreeMap::from([(owner, reader), (method, collected())]);
    let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
        &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
    joined.prefixes.insert(0x2000, leaf::Run::immutable(vec![owner, method]));
    resolve(&catalog, &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(), Transport::default());
    let row = &joined.records[&owner][0];
    assert!(row.evidence.scan_incomplete && !row.evidence.target_set_incomplete, "{row:?}");
    assert_eq!(row.virtual_word(), None);
    assert_eq!(row.evidence.slot, Some(crate::DispatchSlot { offset: 8, vptr: None }));
    let loss = FlowLoss::for_site(row, &joined.losses[&owner]).expect("refused provider");
    assert_eq!(loss.budget, Some(budget));
    Ok(())
}

#[test]
fn span_probe_exhaustion_marks_the_installed_result_demand() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(at(1), "call 0:bv32, 2:bv64, next
        next: %p: bv64 = read_reg[0, bv64]
        write_reg[1, bv64] %p
        call 0:bv32, 3:bv64, out
        out: ret", &image)?,
        local(at(3), "%p: bv64 = read_reg[1, bv64]
        %q: bv64 = add %p, 8:bv64
        write_mem[bv8, le, align=1] %q, 7:bv8
        ret", &image)?];
    let prefixes = BTreeMap::new();
    let world = test_world(&catalog, &image, &prefixes);
    let demand = Demand::new(at(1), At::end(BlockId(2)), Path::new(Base::Result(BlockId(0), RegId(0))));
    let call = &world.bodies[&at(1)].0.blocks[1];
    assert_eq!(world.preserves_result(call, &demand, BlockId(1), 0, &mut Work::new(MAX_SITE_WORK)), Some(true));
    let mut work = Work::for_site(1);
    assert_eq!(world.preserves_result(call, &demand, BlockId(1), 0, &mut work), None);
    assert_eq!(work.exhausted.and_then(|stop| stop.budget), Some(BudgetKind::ImageWork));
    assert!(work.refusals.scan_incomplete && !work.refusals.target_set_incomplete);
    Ok(())
}

#[test]
fn guarded_jump_factory_notes_use_the_published_block() -> Result<(), String> {
    let owner = at(0x100);
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(owner, "call 0:bv32, 0x200:bv64, guard
      guard:
        %p: bv64 = read_reg[0, bv64]
        %table: bv64 = read_mem[bv64, le, align=1] %p
        %target: bv64 = read_mem[bv64, le, align=1] %table
        %matched: bv1 = eq %target, 0x300:bv64
        br_if %matched, known, rest
      known: ret
      rest: indirect_jump 0:bv32, %target", &image)?];
    let mut reader = collected();
    let residual = BlockId(3);
    reader.facts.tail_sites.push(IndirectSite { forwarded: false, block: residual, transfer: Some(Transfer::Context(owner.context)),
        conditions: Default::default(), extension: None, origin: None });
    reader.discovery.jumps.push(crate::whole::codeptr::DiscoveredJump {
        block: Some(BlockId(1)), residual: Some(residual), source: Some(owner.into()), proof: Default::default(),
        table: None, constant: false, closed: false, targets: BTreeSet::new(), static_targets: BTreeSet::new(),
    });
    let items = BTreeMap::from([(owner, reader)]);
    let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
        &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
    let mut transport = Transport::default();
    transport.facts.rejections.insert((owner, BlockId(0)), "fresh escape".into());
    let abi = &arch_common::abi::WIN64;
    resolve(&catalog, &items, &mut joined, abi, &image, None, None, &|_| Default::default(), transport);
    let site = &joined.records[&owner][0];
    assert_eq!((site.block, site.completeness), (Some(1), Completeness::Open));
    let f = {
        let mut fixture = PublishedSummary::fixture();
        *fixture.edit_diagnostics() = joined.leaf_relays.remove(&owner).expect("notes");
        fixture
    };
    let notes = f.site_rejections(site);
    assert!(notes.iter().any(|d| d.contains("fresh escape")), "{notes:?}");
    Ok(())
}

#[test]
fn work_frontiers_follow_callee_demands_and_distinguish_shared_fuel() -> Result<(), String> {
    let image = ReadOnlyImage::new(&[])?;
    let catalog = [local(at(1), "call 0:bv32, 2:bv64, done\ndone: ret", &image)?,
        local(at(2), "jump out\nout: %p: bv64 = read_reg[1, bv64]\nwrite_reg[0, bv64] %p\nret", &image)?];
    let prefixes = BTreeMap::new();
    let world = test_world(&catalog, &image, &prefixes);
    let row = IndirectRecord { block: Some(1), source: Some(at(1).into()), kind: SiteKind::ComputedCall,
        origin: crate::SiteOrigin::Unclassified, completeness: Completeness::Open, location: None,
        reason: None, targets: Vec::new(), evidence: Default::default() };
    let start = Demand::new(at(1), At::end(BlockId(1)), Path::new(Base::Result(BlockId(0), RegId(0))))
        .prepend(16).expect("field");
    let query = Query { start, offset: 8, access: Access { width: Width::B64, endian: Endian::Little, align: 1 },
        dispatch: true, lookup: false };
    // Two pushes and the initial caller walk leave one unit for the callee.
    for (mut work, tag) in [(Work::new(5), BudgetKind::Work), (Work::for_site(5), BudgetKind::ImageWork)] {
        assert!(world.providers(start, &mut work).is_none());
        let loss = work.failure(&row, &query, true);
        assert_eq!((loss.owner, loss.at_block, loss.receiver.as_ref(), loss.field, loss.budget),
            (at(2).into(), Some(1), Some(&crate::LossReceiver::Entry(1)), Some(16), Some(tag)));
    }
    Ok(())
}

#[test]
fn loss_emission_keeps_the_first_sites_in_inventory_order() -> Result<(), String> {
    let owner = at(1);
    let image = ReadOnlyImage::new(&[])?;
    let items = BTreeMap::from([(owner, collected())]);
    let mut joined = super::super::super::join(None, &items, &Evaluations::new(&BTreeMap::new(), 0),
        &|a| items.contains_key(&a), &|_| false, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
    let cap = crate::flow_loss::MAX_PER_FUNCTION;
    joined.records.insert(owner, (0..=cap).map(|id| IndirectRecord {
        block: Some(id as u32), source: Some(owner.into()), kind: SiteKind::ComputedCall,
        origin: crate::SiteOrigin::Unclassified, completeness: Completeness::Open, location: None,
        reason: (id % 2 == 0).then_some(IndirectReason::JoinBudgetCapped), targets: Vec::new(), evidence: Default::default(),
    }).collect());
    resolve(&[], &items, &mut joined, &arch_common::abi::WIN64, &image, None, None, &|_| Default::default(), Transport::default());
    let notes = &joined.losses[&owner];
    assert!(notes.iter().filter_map(|loss| loss.block).eq(0..cap as u32));
    Ok(())
}

#[test]
fn exposed_reload_is_the_store_address_frontier() -> Result<(), String> {
    let program = "%sp: bv64 = read_reg[4, bv64]
        %slot: bv64 = sub %sp, 16:bv64
        write_reg[1, bv64] %slot
        %address: bv64 = read_mem[bv64, le, align=1] %slot
        write_mem[bv64, le, align=1] %address, 0x4000:bv64
        %receiver: bv64 = read_reg[2, bv64]
        %v: bv64 = read_mem[bv64, le, align=1] %receiver
        %m: bv64 = read_mem[bv64, le, align=1] %v
        call 0:bv32, %m, done
      done: ret";
    let (loss, notes) = frontier(local_abi(at(1), program, &arch_common::abi::WIN64)?, BlockId(0), false)?;
    assert_eq!((loss.instruction, loss.stack_interval), (Some(3), Some((-16,-8))), "{notes:?}");
    assert!(notes.iter().any(|s| s.contains("stack-reject bb0 exposed at=bb0:3")));
    Ok(())
}

#[test]
fn all_rejections_are_byte_identical_on_cold_parallel_and_reused_sccs() -> Result<(), String> {
    let entries: BTreeMap<_,_> = [0x1000, 0x1100, 0x2000, 0x3000, 0x4000, 0x5000].map(|pc| (at(pc), format!("f{pc}"))).into();
    let mut deep = String::from("%v0: bv64 = read_reg[1, bv64]\n");
    for i in 1..=32 { deep.push_str(&format!("%v{i}: bv64 = add %v{}, 8:bv64\n", i-1)); }
    deep.push_str("call 0:bv32, %v32, done\ndone: ret");
    let load = |entry: Address| {
        let program = match entry.pc {
            0x1000 | 0x1100 => "%sp: bv64 = read_reg[4, bv64]
                write_mem[bv64, le, align=1] 0x8000:bv64, %sp
                %alias: bv64 = read_mem[bv64, le, align=1] 0x8000:bv64
                write_mem[bv8, le, align=1] %alias, 0:bv8
                %target: bv64 = read_mem[bv64, le, align=1] %sp
                %pop: bv64 = add %sp, 8:bv64
                write_reg[4, bv64] %pop
                indirect_jump 0:bv32, %target".replace("8:bv64", if entry.pc == 0x1000 { "8:bv64" } else { "16:bv64" }),
            0x2000 => "%sp: bv64 = read_reg[4, bv64]
                %slot: bv64 = sub %sp, 16:bv64
                write_reg[1, bv64] %slot
                %value: bv64 = read_mem[bv64, le, align=1] %slot
                call 0:bv32, %value, done
              done: ret".to_owned(),
            0x3000 => deep.clone(),
            0x4000 => "%other: bv64 = read_reg[3, bv64]
                write_reg[1, bv64] 32:bv64
                call 0:bv32, 0x5000:bv64, born
              born: %p: bv64 = read_reg[0, bv64]
                write_mem[bv64, le, align=1] 0x9000:bv64, %p
                %v: bv64 = read_mem[bv64, le, align=1] %p
                %m: bv64 = read_mem[bv64, le, align=1] %v
                call 0:bv32, %m, unrelated
              unrelated: %table: bv64 = read_mem[bv64, le, align=1] %other
                %next: bv64 = read_mem[bv64, le, align=1] %table
                call 0:bv32, %next, done
              done: ret".to_owned(),
            _ => return Err("unexpected body".into()),
        };
        let f = parse(&format!("fn @body() -> () {{ entry: {program} }}"))?;
        let mut sites = Provenance::new();
        for (i, b) in f.blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            let pc = entry.pc + i as u64 * 64;
            for n in 0..b.insts.len() {
                sites.insert(Site::Inst(id,n), [SourceInst { address: at(pc+n as u64), bytes: Box::new([0]) }].into());
            }
            sites.insert(Site::Term(id), [SourceInst { address: at(pc+48), bytes: Box::new([if entry.pc < 0x2000 { 0xc3 } else { 0 }]) }].into());
        }
        let mut found = Discovery::default();
        found.insert_standalone(entry, f, sites)?;
        Ok(found)
    };
    let declared = BTreeMap::from([(at(0x5000), parse("fn @allocate() -> () { entry:
        %result: bv64 = havoc[bv64]
        write_reg[0, bv64] %result
        %sp: bv64 = read_reg[4, bv64]
        %pop: bv64 = add %sp, 8:bv64
        write_reg[4, bv64] %pop
        ret }")?)]);
    let allocators = BTreeMap::from([(at(0x5000), ir_analysis::project::Allocation::Allocate {
        bytes: 1, count: None, result: 0, nullable: false, zeroed: false, exclusive: true })]);
    let build = |jobs, reuse: Option<&crate::ReuseTable>| -> Result<_, String> {
        let opts = BuildOptions { reusable: Some("fixture"), jobs, reuse, declared: Some(&declared), declared_allocators: Some(&allocators),
            frame_contract: FrameContract::AbiPrivateLocals, ..Default::default() };
        let image = [(0x7000, &[0; 8][..])];
        let (functions, profile, products) = build_exporting(&entries, &arch_common::abi::WIN64, &image, Limits::default(), opts, load)?;
        let table = crate::ReuseTable { fingerprint: "fixture".into(), schedule: products.schedule, components: products.components,
            evicted: products.evicted, evaluations_refused: products.evaluations_refused, ..Default::default() };
        let mut semantic_contract = crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default());
        let entry = at(0x5000).into();
        semantic_contract.declared.push(crate::EntryIdentity { entry, sha1: "ff".repeat(20) });
        semantic_contract.allocators.push((entry, allocators[&at(0x5000)]));
        let header = crate::Header { semantic_contract, ..Default::default() };
        let index = crate::Index { functions, header, reuse: Some(table), ..Default::default() };
        let row = |pc| index.functions.iter().find(|f| f.entry == at(pc).into()).expect("entry");
        let has = |pc, text: &str| row(pc).diagnostics().iter().any(|d| d.contains(text));
        assert!(has(0x1000,"return-reject pointer_store_before_load seed=pointer_store"));
        assert!(has(0x1100,"return-reject wrong_exit_sp") && !has(0x1100,"seed=pointer_store"));
        assert!(has(0x2000,"stack-reject bb0 exposed"), "{:?}", row(0x2000).diagnostics());
        let budget = row(0x3000);
        let site = &budget.joined().indirect_sites.as_ref().expect("budget inventory")[0];
        let loss = FlowLoss::for_site(site, &budget.joined().flow_losses).expect("budget loss");
        assert_eq!((loss.blocker, loss.budget), (Blocker::BudgetExhausted, Some(BudgetKind::OperandDepth)));
        assert!(has(0x4000,"factory-reject bb1 fresh escape"), "{:?}", row(0x4000).diagnostics());
        let consumer = row(0x4000);
        let unrelated = consumer.joined().indirect_sites.iter().flatten().find(|r| r.block == Some(2)).expect("unrelated dispatch");
        assert_eq!(unrelated.completeness, Completeness::Open);
        assert!(!consumer.site_rejections(unrelated).iter().any(|d| d.starts_with("factory-reject ")));
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        Ok((bytes, profile))
    };
    let (cold, _) = build(1, None)?;
    let (parallel, _) = build(12, None)?;
    let archive = crate::Index::read(cold.as_slice())?;
    let (warm, profile) = build(12, archive.reuse.as_ref())?;
    assert_eq!(profile.reused_sccs, entries.len());
    assert!(cold == parallel, "parallel bytes differ");
    assert!(cold == warm, "replay bytes differ");
    Ok(())
}

#[test]
fn query_rejection_distinguishes_endian_and_shape() {
    use super::super::QueryRejection;
    let owner = at(0x1000);
    let site_block = BlockId(0);
    let base_site = IndirectSite {
        block: site_block,
        transfer: Some(Transfer::Context(owner.context)),
        origin: None,
        extension: None,
        conditions: Default::default(),
        forwarded: false,
    };
    let block_with = |target| {
        let mut b = Block::default();
        b.target = target;
        b
    };
    let empty_body = Body {
        blocks: vec![block_with(None)],
        ..Default::default()
    };
    assert_eq!(
        Query::diagnose_from_site(owner, &empty_body, &base_site, Width::B32, |_| false).err(),
        Some(QueryRejection::NoBlockTarget)
    );

    let non_load_body = Body {
        blocks: vec![block_with(Some(Path::new(Base::Entry(RegId(0)))))],
        ..Default::default()
    };
    assert_eq!(
        Query::diagnose_from_site(owner, &non_load_body, &base_site, Width::B32, |_| false).err(),
        Some(QueryRejection::TargetNotLoad)
    );

    let load_at = At { block: site_block, index: 0 };
    let big_endian_body = Body {
        blocks: vec![block_with(Some(Path::new(Base::Load(load_at))))],
        reads: BTreeMap::from([(
            load_at,
            (
                Path::new(Base::Entry(RegId(0))),
                Access { width: Width::B32, endian: Endian::Big, align: 4 },
            ),
        )]),
        ..Default::default()
    };
    assert_eq!(
        Query::diagnose_from_site(owner, &big_endian_body, &base_site, Width::B32, |_| false).err(),
        Some(QueryRejection::NonLittleEndian)
    );

    let bad_origin_body = Body {
        blocks: vec![block_with(Some(Path::new(Base::Load(load_at))))],
        reads: BTreeMap::from([(
            load_at,
            (
                Path::new(Base::Entry(RegId(0))),
                Access { width: Width::B32, endian: Endian::Little, align: 4 },
            ),
        )]),
        ..Default::default()
    };
    assert_eq!(
        Query::diagnose_from_site(owner, &bad_origin_body, &base_site, Width::B32, |_| false).err(),
        Some(QueryRejection::OriginShapeMismatch)
    );
}
