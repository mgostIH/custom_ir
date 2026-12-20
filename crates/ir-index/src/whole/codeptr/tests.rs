use super::*;
use ir_core::ast::ContextId;

fn join(
    collected: &BTreeMap<Address, Collected>, trampolines: &Evaluations<'_>, entry: &dyn Fn(Address) -> bool,
    image: Option<&ir_passes::ReadOnlyImage<'_>>, premises: &dyn Fn(Address) -> CodePtrConditions,
    leaf_vtables: Option<leaf::LeafVtables<'_>>,
) -> Joined {
    super::join(None, collected, trampolines, entry, &|pc| entry(Address { context: ContextId(0), pc }),
        image, premises, &BTreeMap::new(), leaf_vtables, None)
}

#[test]
fn persisted_facts_reject_duplicate_lookup_keys() -> Result<(), Box<dyn std::error::Error>> {
    let block = BlockId(1);
    let store = Site::Inst(block, 0);
    let tail = IndirectSite { block, forwarded: false, transfer: None, extension: None,
        conditions: Default::default(), origin: None };
    let one = Facts { table_store_offsets: vec![(store, 0)], tail_sites: vec![tail.clone()], ..Default::default() };
    let round_trip = |facts| -> Result<Collected, serde_json::Error> {
        let row = Collected { facts, discovery: Default::default(), sources: BTreeMap::new(),
            writer_sources: BTreeMap::new(), callbacks: Default::default() };
        serde_json::from_slice(&serde_json::to_vec(&row)?)
    };
    round_trip(one.clone())?.validate()?;
    for (facts, expected) in [
        (Facts { table_store_offsets: vec![(store, 0), (store, 8)], ..one.clone() }, "table store offset site"),
        (Facts { tail_sites: vec![tail.clone(), IndirectSite { forwarded: true, ..tail }], ..one }, "tail site block"),
    ] {
        let error = round_trip(facts)?.validate().expect_err("duplicate persisted lookup key");
        assert!(error.contains("duplicate") && error.contains(expected), "{error}");
    }
    Ok(())
}

#[test]
fn persisted_receiver_facts_require_strict_lookup_order() -> Result<(), Box<dyn std::error::Error>> {
    let dispatch = |block| (block, codeptr::DispatchReceiver::Entry, Default::default());
    let first = BlockId(1);
    let next = BlockId(2);
    let store = |block| Site::Inst(block, 0);
    let validate = |facts| -> Result<Result<(), String>, serde_json::Error> {
        let row = Collected { facts, discovery: Default::default(), sources: BTreeMap::new(),
            writer_sources: BTreeMap::new(), callbacks: Default::default() };
        let decoded: Collected = serde_json::from_slice(&serde_json::to_vec(&row)?)?;
        Ok(decoded.validate())
    };
    for (a, b, valid) in [(first, next, true), (first, first, false), (next, first, false)] {
        for (facts, expected) in [
            (Facts { dispatch_receivers: vec![dispatch(a), dispatch(b)], ..Default::default() }, "dispatch receiver block"),
            (Facts { receiver_table_stores: vec![(store(a), Default::default()), (store(b), Default::default())],
                ..Default::default() }, "receiver table store site"),
            (Facts { register_only_receivers: vec![a, b], ..Default::default() }, "register-only receiver block"),
            (Facts { table_stores: vec![(store(a), 0x4000), (store(b), 0x5000)], ..Default::default() }, "table store site"),
        ] {
            let result = validate(facts)?;
            if valid { result?; }
            else { assert!(result.expect_err("bad persisted lookup order").ends_with(expected)); }
        }
    }
    Ok(())
}

#[test]
fn forwarded_tail_table_and_spilled_import_remain_conditional() {
    let at = |pc| Address {context: ContextId(0),pc};
    let owner = at(0x100);
    let block = BlockId(0);
    let location = Location {base:0x4000,stride:8,count:Some(2),bytes:8,big_endian:false};
    let discovery = Discovered {
        jumps:vec![DiscoveredJump {block:Some(block),proof:Default::default(),table:None,residual:Some(block),
            source:Some(owner.into()),constant:false,closed:false,targets:BTreeSet::from([at(0x200)]),static_targets:BTreeSet::new()}],
        ..Default::default()
    };
    let tail = IndirectSite {block,forwarded:true,transfer:Some(Transfer::Context(owner.context)),extension:None,
        conditions:codeptr::Conditions {open_call_preservation:true,..Default::default()},
        origin:Some(Origin::Table {location,targets:vec![at(0x200),at(0x300)],exhaustive:false})};
    let spill = IndirectSite {block:BlockId(1),forwarded:false,transfer:tail.transfer,extension:None,
        conditions:codeptr::Conditions {stack_frame:true,..Default::default()},origin:Some(Origin::Constant(at(0x8000)))};
    let facts = Facts {tail_sites:vec![tail],sites:vec![spill],..Default::default()};
    let mut items = BTreeMap::from([(owner,Collected {discovery,facts,sources:BTreeMap::new(),
        writer_sources:BTreeMap::new(),callbacks:Default::default()})]);
    let resolve = |items: &BTreeMap<_,_>| join(items,&Evaluations::new(&BTreeMap::new(),0),&|_| true,None,&|_| Default::default(),None);
    let mut joined = resolve(&items);
    assert_eq!(joined.records[&owner][0].reason,Some(IndirectReason::GuardDispatchRegisterForwarding));
    joined.restrict_static_only(|_| true);
    let rows = &joined.records[&owner];
    assert_eq!(rows[0].targets,[at(0x200).into(),at(0x300).into()]);
    assert_eq!(rows[0].completeness,Completeness::Corroborated);
    assert!(rows[0].evidence.conditions.open_call_preservation);
    assert_eq!(joined.edges[&owner].iter().filter(|e| e.kind == EdgeKind::IndirectAbi).map(|e| e.target).collect::<Vec<_>>(),rows[0].targets);
    assert_eq!(rows[1].reason,Some(IndirectReason::StaticOnlyElfReads));
    assert_eq!(rows[1].completeness,Completeness::Corroborated);
    assert!(!rows[1].evidence.conditions.open_call_preservation);

    items.get_mut(&owner).expect("caller").facts.tail_sites[0].forwarded = false;
    let ordinary = resolve(&items);
    let row = &ordinary.records[&owner][0];
    assert_eq!(row.reason,Some(IndirectReason::CandidatesNotExhaustive));
    assert_eq!(row.completeness,Completeness::Corroborated);
    assert_eq!(row.targets,rows[0].targets);

    let site = &mut items.get_mut(&owner).expect("caller").facts.tail_sites[0];
    site.forwarded = true;
    site.origin = Some(Origin::Constant(at(0x300)));
    let forwarded = resolve(&items);
    let row = &forwarded.records[&owner][0];
    assert_eq!(row.reason,Some(IndirectReason::GuardDispatchRegisterForwarding));
    assert_eq!(row.completeness,Completeness::Corroborated);
    assert_eq!(row.targets,[at(0x200).into(),at(0x300).into()]);
    assert_eq!(row.evidence.derivation,Some(crate::TargetDerivation::Subset(vec![at(0x300).into()])));
    assert!(forwarded.edges[&owner].iter().any(|e| e.kind == EdgeKind::IndirectAbi && e.target == at(0x300).into()));
}

#[test]
fn closed_guards_and_folded_boot_calls_have_separate_derivations() {
    let at = |pc| Address { context: ContextId(0), pc };
    let owner = at(0x100);
    let discovery = Discovered {
        jumps: vec![DiscoveredJump { block: Some(BlockId(0)), proof: Default::default(), table: None,
            residual: None, source: Some(owner.into()), constant: false, closed: true,
            targets: BTreeSet::from([at(0x200), at(0x300)]), static_targets: BTreeSet::from([at(0x200)]) }],
        folded_calls: vec![(BlockId(1), at(0x400))],
        call_proofs: BTreeMap::from([(BlockId(1), ir_analysis::discover::TransferProof {
            immutable_read: true, ..Default::default()
        })]), ..Default::default()
    };
    let items = BTreeMap::from([(owner, Collected { discovery, facts: Default::default(),
        sources: BTreeMap::from([(BlockId(1), at(0x104).into())]), writer_sources: BTreeMap::new(), callbacks: Default::default() })]);
    let boot = Some(crate::BootMemory::ImmutablePayload);
    let joined = super::join(boot, &items, &Evaluations::new(&BTreeMap::new(), 0),
        &|_| true, &|_| true, None, &|_| Default::default(), &BTreeMap::new(), None, None);
    let sites = &joined.records[&owner];
    let supports = |i: usize, p| sites[i].statically_supports(at(p).into(), std::iter::empty(), sites.iter());
    assert_eq!(sites[0].completeness, Completeness::Exhaustive);
    assert!(supports(0, 0x200) && !supports(0, 0x300));
    assert_eq!(sites[1].completeness, Completeness::Corroborated);
    assert_eq!(sites[1].evidence.boot_memory, boot);
    assert!(supports(1, 0x400));
}

#[test]
fn closed_jump_cannot_crowd_out_direct_fold_proof() -> Result<(),String> {
    let at = |pc| Address {context:ContextId(0),pc};
    let owner = at(0x100);
    let target = Pc::from(at(0x400));
    let source = Pc::from(at(0x104));
    for size in [MAX_FUNCTION_EDGES-1,MAX_FUNCTION_EDGES] {
        let discovery = Discovered {
            jumps:vec![DiscoveredJump {block:Some(BlockId(0)),proof:Default::default(),table:None,
                residual:None,source:Some(owner.into()),constant:false,closed:true,
                targets:(0..size as u64).map(|i| at(0x10000+4*i)).collect(),static_targets:BTreeSet::new()}],
            folded_calls:vec![(BlockId(1),target.into())],..Default::default()
        };
        let items = BTreeMap::from([(owner,Collected {discovery,facts:Default::default(),
            sources:BTreeMap::from([(BlockId(1),source)]),writer_sources:BTreeMap::new(),callbacks:Default::default()})]);
        let mut joined = join(&items,&Evaluations::new(&BTreeMap::new(),0),&|_| true,None,&|_| Default::default(),None);
        let sites = joined.records.remove(&owner).expect("caller");
        assert_eq!(sites[0].targets.len(),if size == MAX_FUNCTION_EDGES {0} else {size});
        assert_eq!(sites[1].targets,[target]);
        assert_eq!(sites[1].evidence.derivation,Some(crate::TargetDerivation::FoldedCall));
        let mut row = {
            let mut fixture = crate::PublishedSummary::fixture();
            fixture.edit_identity().entry = owner.into();
            fixture.edit_identity().blocks = 2;
            fixture.edit_joined().indirect_sites = Some(sites);
            fixture
        };
        row.edit_joined().calls.push(CallEdge {target,source,kind:EdgeKind::Direct,location:None,reads:None,args:vec![]});
        row.edit_call_facts().direct.push((1,target,Some(source)));
        row.call_facts().validate(row.component(), None, &row.joined().calls, row.joined().indirect_sites.as_deref())?;
    }
    Ok(())
}

#[test]
fn folds_alone_can_exhaust_the_function_target_budget() -> Result<(),String> {
    let owner = Address {context:ContextId(0),pc:0x100};
    let target = Address {pc:0x200,..owner};
    let blocks = MAX_FUNCTION_EDGES as u32+1;
    let discovery = Discovered {folded_calls:(0..blocks).map(|b| (BlockId(b),target)).collect(),..Default::default()};
    let items = BTreeMap::from([(owner,Collected {discovery,facts:Default::default(),sources:BTreeMap::new(),
        writer_sources:BTreeMap::new(),callbacks:Default::default()})]);
    let mut joined = join(&items,&Evaluations::new(&BTreeMap::new(),0),&|_| true,None,&|_| Default::default(),None);
    let mut row = {
        let mut fixture = crate::PublishedSummary::fixture();
        fixture.edit_identity().entry = owner.into();
        fixture.edit_identity().blocks = blocks;
        fixture.edit_joined().indirect_sites = joined.records.remove(&owner);
        fixture
    };
    row.edit_call_facts().direct = (0..blocks).map(|b| (b,target.into(),None)).collect();
    let capped = &row.joined().indirect_sites.as_ref().expect("sites")[MAX_FUNCTION_EDGES];
    assert_eq!(capped.reason,Some(IndirectReason::TargetBudgetCapped));
    assert!(capped.evidence.target_set_incomplete);
    assert!(!capped.evidence.scan_incomplete);
    assert!(capped.targets.is_empty());
    row.call_facts().validate(row.component(), None, &row.joined().calls, row.joined().indirect_sites.as_deref())?;
    row.edit_identity().blocks += 1;
    let sites = row.edit_joined().indirect_sites.as_mut().expect("sites");
    let mut extra = sites[0].clone();
    extra.block = Some(blocks);
    extra.evidence.derivation = Some(crate::TargetDerivation::All);
    sites.push(extra);
    assert!(row.call_facts().validate(row.component(), None, &row.joined().calls, row.joined().indirect_sites.as_deref()).is_err());
    row.edit_joined().indirect_sites.as_mut().expect("sites").pop();
    row.edit_joined().indirect_sites.as_mut().expect("sites").remove(0);
    assert!(row.call_facts().validate(row.component(), None, &row.joined().calls, row.joined().indirect_sites.as_deref()).is_err());
    Ok(())
}

#[test]
fn trampoline_is_not_a_computed_argument_site() {
    let thunk = Address { context: ContextId(0), pc: 0x100 };
    let mut facts = Facts::default();
    facts.sites.push(IndirectSite { forwarded: false, block: BlockId(1), transfer: Some(Transfer::Trampoline(thunk)),
        origin: None, extension: None, conditions: Default::default() });
    let mut code = Collected { facts, sources: BTreeMap::new(), writer_sources: BTreeMap::new(),
        discovery: Discovered::default(), callbacks: Default::default() };
    code.discovery.folded_calls.push((BlockId(2), thunk));
    assert_eq!(code.computed_blocks(),BTreeSet::from([2]));
}

#[test]
fn partially_resolved_linked_tail_jump_round_trips_both_targets() -> Result<(), String> {
    check_partially_resolved_linked_tail_jump(false)
}

#[test]
fn overlapping_discovered_tail_jump_keeps_linked_provenance() -> Result<(), String> {
    check_partially_resolved_linked_tail_jump(true)
}

fn check_partially_resolved_linked_tail_jump(overlap: bool) -> Result<(), String> {
    let at = |pc| Address { context: ContextId(0), pc };
    let (owner, linked_target) = (at(0x100), at(0x1020));
    let discovered = if overlap { linked_target } else { at(0x200) };
    let table = crate::DispatchTable {
        base: 0x1000, bits: 32, big_endian: false, targets: vec![linked_target.into()],
    };
    let block = BlockId(0);
    let facts = Facts {
        tail_sites: vec![IndirectSite {
            forwarded: false,
            block, transfer: Some(Transfer::Context(owner.context)), extension: None,
            conditions: codeptr::Conditions { stack_frame: true, ..Default::default() },
            origin: Some(Origin::Slot {
                offset: 0, vptr: Some(0), linked_table: Some(table.base),
                access: ir_core::ast::Access {
                    width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Little, align: 4,
                },
            }),
        }],
        ..Facts::default()
    };
    let discovery = Discovered {
        jumps: vec![DiscoveredJump {
            block: Some(block), residual: Some(block), source: Some(owner.into()),
            proof: Default::default(),
            table: None, constant: false, closed: false, targets: BTreeSet::from([discovered]),
            static_targets: BTreeSet::from([discovered]),
        }],
        ..Discovered::default()
    };
    let collected = BTreeMap::from([(owner, Collected {
        facts, discovery, sources: BTreeMap::new(), writer_sources: BTreeMap::new(), callbacks: Default::default(),
    })]);
    let mut joined = super::join(None, &collected, &Evaluations::new(&BTreeMap::new(), 0),
        &|target| target == discovered, &|pc| pc == discovered.pc, None, &|_| Default::default(),
        &BTreeMap::from([(table.base, table.clone())]), None, None);
    let mut calls = vec![CallEdge {
        source: owner.into(), target: discovered.into(), kind: EdgeKind::StaticLocal, reads: None, location: None, args: Vec::new(),
    }];
    calls.extend(joined.edges.remove(&owner).ok_or("missing joined tail edge")?);
    let index = crate::Index {
        header: crate::Header {
            semantic_contract: crate::SemanticContract {
                linked_exports: vec![crate::whole::LinkedLibrary {
                    name: "dependency".into(), sha1: "0".repeat(40), exports_sha256: "0".repeat(64), bound: 1, declared: false,
                    placement: ir_analysis::effects::Placement { start: 0, end: 0x100, window: 0x1000 },
                }],
                ..crate::SemanticContract::new(&"1".repeat(40), "gba", arch_common::abi::AAPCS.name, Default::default())
            },
            contracts: Vec::new(),
        },
        functions: vec![{
            let mut fixture = crate::PublishedSummary::fixture();
            fixture.edit_identity().entry = owner.into();
            fixture.edit_identity().blocks = 1;
            fixture.edit_joined().indirect_sites = joined.records.remove(&owner);
            fixture.edit_joined().calls = calls;
            fixture
        }],
        linked_dispatch: vec![table],
        linked_dispatch_entries: vec![linked_target.into()],
        ..Default::default()
    };
    let mut wire = Vec::new();
    index.write(&mut wire)?;
    let restored = crate::Index::read(wire.as_slice())?;
    let rows = restored.functions[0].joined().indirect_sites.as_deref().expect("tail-jump inventory");
    let [row] = rows else { panic!("expected one tail-jump row, got {rows:?}") };
    let expected_targets = if overlap { vec![Pc::from(linked_target)] } else { vec![discovered.into(), linked_target.into()] };
    assert_eq!(row.targets, expected_targets);
    assert_eq!(row.completeness, Completeness::Corroborated);
    assert_eq!(row.evidence.linked_table, overlap.then_some(0x1000));
    assert!(row.evidence.conditions.linked_library);
    assert_eq!(restored.functions[0].joined().calls.iter().map(|edge| (edge.target, edge.kind)).collect::<Vec<_>>(),
        [(discovered.into(), EdgeKind::StaticLocal), (linked_target.into(), EdgeKind::IndirectLinked)]);
    for (option, address) in [("--callers", "0x1020"), ("--callees", "0x100")] {
        let mut answer = Vec::new();
        restored.query(option, Some(address), &mut answer)?;
        let answer = String::from_utf8(answer).map_err(|error| error.to_string())?;
        assert!(answer.contains("linked-library corroboration") && answer.contains("ABI-conditional (stack frame)"), "{answer}");
    }
    Ok(())
}

#[test]
fn callback_union_bounds_shared_target_merge() {
    let at = |pc| Address { context: ContextId(0), pc };
    let primary = Rc::new((0..MAX_FUNCTION_EDGES as u64 - 1).map(at).collect::<BTreeSet<_>>());
    let shared = Rc::clone(&primary);
    let novel = at(MAX_FUNCTION_EDGES as u64);
    let mut budget = MAX_FUNCTION_EDGES + 1;
    let mut charge = |steps| {
        let Some(left) = budget.checked_sub(steps) else { return false };
        budget = left;
        true
    };
    let merged = union_targets(&primary, BTreeSet::from([at(0), novel]), &mut charge).expect("one bounded union");
    assert_eq!(merged.len(), MAX_FUNCTION_EDGES);
    assert!(merged.contains(&novel) && primary.is_subset(&merged) && !shared.contains(&novel));
    assert!(union_targets(&primary, BTreeSet::from([novel]), &mut charge).is_none());
    assert_eq!(budget, 0);

    assert!(union_targets(&merged, BTreeSet::from([at(novel.pc + 1)]), |steps| steps == 1).is_none());
    let duplicate = union_targets(&primary, BTreeSet::from([at(0)]), |steps| steps == 1).expect("only a probe");
    assert!(Rc::ptr_eq(&shared, &duplicate));
}

/// Review regression: a function's indirect edges are bounded, and a complete
/// table set is published whole or not at all; every evidenced target is still
/// reported (it has an indirect caller), also past the allowance.
#[test]
fn indirect_edges_per_function_are_bounded_by_whole_sites() {
    let at = |pc: u64| Address { context: ContextId(0), pc };
    let targets: Vec<Address> = (0..1024).map(|k| at(0x1_0000 + 4 * k)).collect();
    let location = Location { base: 0x0800_0000, stride: 4, count: Some(1024), bytes: 4, big_endian: false };
    let mut sites: Vec<IndirectSite> = (0..5).map(|n| IndirectSite {
        forwarded: false,
        block: BlockId(n),
        transfer: Some(Transfer::Context(ContextId(0))),
        origin: Some(Origin::Table { location, targets: targets.clone(), exhaustive: true }),
        extension: None,
        conditions: Default::default(),
    }).collect();
    let late = at(0x9000);
    sites.push(IndirectSite { block: BlockId(5), transfer: Some(Transfer::Context(ContextId(0))), origin: Some(Origin::Constant(late)),
        forwarded: false,
        extension: None, conditions: Default::default() });
    let sources = (0..6).map(|n| (BlockId(n), Pc::from(at(0x100 + 4 * u64::from(n))))).collect();
    let collected = BTreeMap::from([(at(0x100), Collected { facts: Facts { sites, ..Facts::default() }, sources,
        writer_sources: BTreeMap::new(), discovery: Discovered::default(), callbacks: Default::default() })]);
    let Joined { edges, targets: seen, profile, records, .. } = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true, None, &|_| Default::default(), None);
    assert_eq!(records[&at(0x100)][4].reason, Some(IndirectReason::TargetBudgetCapped));
    assert_eq!((profile.closed, profile.partial, profile.open), (4,0,2));
    assert_eq!((profile.edges, profile.truncated), (4 * 1024, 2));
    let sources: BTreeSet<Pc> = edges[&at(0x100)].iter().map(|e| e.source).collect();
    assert_eq!(sources.len(), 4, "the fifth site gets no edge rather than a subset");
    assert!(seen.contains(&late) && !edges[&at(0x100)].iter().any(|e| Address::from(e.target) == late));
}

#[test]
fn site_inventory_keeps_bounded_constant_targets_without_source() {
    let at = |pc| Address { context: ContextId(0), pc };
    let site = |n: u32| IndirectSite {
        forwarded: false,
        block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
        origin: Some(Origin::Constant(at(0x10_000 + 4 * u64::from(n)))), extension: None,
        conditions: Default::default(),
    };
    let facts = Facts { sites: (0..=MAX_FUNCTION_EDGES as u32).map(site).collect(), ..Facts::default() };
    let collected = BTreeMap::from([(at(0x100), Collected {
        facts, sources: BTreeMap::new(), discovery: Discovered::default(),
        writer_sources: BTreeMap::new(),
        callbacks: Default::default(),
    })]);
    let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true, None, &|_| Default::default(), None);
    assert!(joined.edges.is_empty());
    assert_eq!((joined.profile.closed, joined.profile.open, joined.profile.truncated), (MAX_FUNCTION_EDGES, 1, 1));
    let rows = &joined.records[&at(0x100)];
    assert_eq!((rows[0].source, rows[0].targets.as_slice()), (None, &[Pc::from(at(0x10_000))][..]));
    assert_eq!(rows[MAX_FUNCTION_EDGES].reason, Some(IndirectReason::TargetBudgetCapped));
}

/// Review regression: the field join's store comparisons are bounded independently
/// of edges and veneer evaluations.
#[test]
fn field_join_comparisons_are_bounded() {
    let at = |pc: u64| Address { context: ContextId(0), pc };
    let pattern = |n: u64| Location { base: 0x0200_0000 + 0x1_0000 * n, stride: 8, count: Some(4), bytes: 4, big_endian: false };
    let stores = (0..2048).map(|n| (Site::Inst(BlockId(0), n as usize), pattern(n), 0x100)).collect();
    let sites = (0..3000).map(|n| IndirectSite {
        forwarded: false,
        block: BlockId(n),
        transfer: Some(Transfer::Context(ContextId(0))),
        origin: Some(Origin::Field(Location::cell(0x0300_0000 + 4 * u64::from(n), 4, false))),
        extension: None,
        conditions: Default::default(),
    }).collect();
    let collected = BTreeMap::from([(at(0x100), Collected { facts: Facts { sites, stores, ..Facts::default() }, sources: BTreeMap::new(),
        writer_sources: BTreeMap::new(), discovery: Discovered::default(), callbacks: Default::default() })]);
    let Joined { profile, .. } = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true, None, &|_| Default::default(), None);
    assert!(profile.join_limited > 0 && profile.join_limited < 3000, "{profile:?}");
}

/// A dispatch slot `*(*(object + vptr) + offset)` takes only tables stored at
/// that object displacement, and only where every word from the table's base
/// through the slot is code (or null): a slot past a table's end reads the
/// next table or unrelated data, which corroborates nothing.
#[test]
fn vtable_slots_match_the_vptr_offset_and_stay_inside_the_table() -> Result<(), String> {
    let at = |pc: u64| Address { context: ContextId(0), pc };
    let words: [u32; 12] = [
        0x2000, 0x2010, 0x2020, 0x5555, // table A, stored at [object + 0], then data
        0x3000, 0x3010, 0, 0x5555,      // table B, stored at [object + 0]
        0x4000, 0x4010, 0x4020, 0x4030, // table C, stored at [object + 8]
    ];
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let spans = [(0x1000u64, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let code = [0x2000, 0x2010, 0x2020, 0x3000, 0x3010, 0x4000, 0x4010, 0x4020, 0x4030];
    let entry = |a: Address| code.contains(&a.pc);
    let access = ir_core::ast::Access { width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Little, align: 4 };
    let slot = |n: u32, offset, vptr| IndirectSite {
        forwarded: false,
        block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
        origin: Some(Origin::Slot { offset, access, vptr, linked_table: None }), extension: None, conditions: Default::default(),
    };
    let sites = vec![slot(0, 8, Some(0)), slot(1, 0x10, Some(0)), slot(2, 4, Some(8)), slot(3, 4, None), slot(4, 4, Some(16))];
    let stores = [(0, 0x1000, 0), (1, 0x1010, 0), (2, 0x1020, 8)];
    let facts = Facts {
        sites,
        table_stores: stores.iter().map(|&(n, table, _)| (Site::Inst(BlockId(9), n), table)).collect(),
        table_store_offsets: stores.iter().map(|&(n, _, k)| (Site::Inst(BlockId(9), n), k)).collect(),
        ..Facts::default()
    };
    let sources = (0..5).map(|n| (BlockId(n), Pc::from(at(0x100 + 4 * u64::from(n))))).collect();
    let collected = BTreeMap::from([(at(0x100), Collected { facts, sources, writer_sources: BTreeMap::new(), discovery: Discovered::default(), callbacks: Default::default() })]);
    let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &entry, Some(&image), &|_| Default::default(), None);
    let targets = |n: usize| joined.records[&at(0x100)][n].targets.iter().map(|&pc| Address::from(pc).pc).collect::<Vec<_>>();
    // Slot 2 of the tables at offset 0: A's third entry; B holds null there; C is at offset 8.
    assert_eq!(targets(0), [0x2020]);
    // Slot 4 lies past A (its fourth word is data) and past B: neither the next
    // table's entries nor anything else corroborate it.
    assert_eq!(targets(1), Vec::<u64>::new());
    assert_eq!(joined.records[&at(0x100)][1].reason, Some(IndirectReason::NoTableStoredAtTheVptrOffsetReachesTheSlot));
    // The secondary vptr at offset 8 takes C alone.
    assert_eq!(targets(2), [0x4010]);
    assert_eq!(joined.records[&at(0x100)][2].completeness, Completeness::Corroborated);
    // Without a known vptr offset, every stored table whose extent reaches the slot.
    assert_eq!(targets(3), [0x2010, 0x3010, 0x4010]);
    // A displacement no constructor stored a table at corroborates nothing.
    assert_eq!(targets(4), Vec::<u64>::new());
    Ok(())
}

#[test]
fn metadata_headed_fat_pointer_vtables_and_virtual_tail_jumps_corroborate_cleanly() -> Result<(), String> {
    let at = |pc: u64| Address { context: ContextId(0), pc };
    let words: [u32; 22] = [
        // 0x1000: ZST fat-pointer vtable (drop=0, size=0, align=1, methods=[0x2000, 0x2010])
        0, 0, 1, 0x2000, 0x2010,
        // 0x1014: adjacent ZST fat-pointer vtable (drop=0, size=0, align=1, method=[0x2020])
        // Must NOT bleed into 0x1000 at slot +0x14 (index 5)!
        0, 0, 1, 0x2020,
        // 0x1024: non-ZST fat-pointer vtable (drop=0x2030, size=24, align=8, method=[0x2040])
        0x2030, 24, 8, 0x2040,
        // 0x1034: invalid header (align=3 not power of two) -> rejected at slot +0x0c
        0, 6, 3, 0x2050,
        // 0x1044: invalid header (size=12 not multiple of align=8) -> rejected at slot +0x0c
        0, 12, 8, 0x2060,
        // 0x1054: direct C++ vtable at vptr=0 for tail jump test
        0x3000,
    ];
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let spans = [(0x1000u64, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let code = [0x2000, 0x2010, 0x2020, 0x2030, 0x2040, 0x2050, 0x2060, 0x3000];
    let entry = |a: Address| code.contains(&a.pc);
    let access = ir_core::ast::Access { width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Little, align: 4 };
    let slot = |n: u32, offset, vptr| IndirectSite {
        forwarded: false,
        block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
        origin: Some(Origin::Slot { offset, access, vptr, linked_table: None }), extension: None, conditions: Default::default(),
    };
    // Stored into an unrolled fat-pointer array at offsets +4, +12, +20, +28, +36; C++ table at +0.
    let stores = [
        (0, 0x1000, 4),
        (1, 0x1014, 12),
        (2, 0x1024, 20),
        (3, 0x1034, 28),
        (4, 0x1044, 36),
        (5, 0x1054, 0),
        (6, 0x1054, 0),
    ];
    let sites = vec![
        slot(0, 12, Some(8)),  // method 0 (+0x0c) via container fat-ptr at +8 -> 0x2000, 0x2020, 0x2040 (NOT 0x2050/0x2060)
        slot(1, 16, Some(8)),  // method 1 (+0x10) -> only 0x1000 reaches index 4 -> 0x2010
        slot(2, 20, Some(8)),  // method 2 (+0x14) -> 0x1000 stops before 0x1014's null drop! -> empty
        slot(3, 0, Some(16)),  // drop_in_place (+0x00) via fat-ptr at +16 -> 0x2030 (NOT C++ 0x3000 at vptr=0!)
        slot(4, 8, Some(4)),   // header word 2 (`align`) -> not code -> empty
    ];
    let tail_sites = vec![slot(5, 0, Some(0))];
    let discovery = Discovered {
        jumps: vec![DiscoveredJump {
            block: Some(BlockId(5)), residual: Some(BlockId(5)), source: Some(Pc::from(at(0x180))),
            proof: Default::default(),
            table: None, constant: false, closed: false, targets: BTreeSet::new(),
            static_targets: BTreeSet::new(),
        }],
        ..Discovered::default()
    };
    let facts = Facts {
        sites,
        tail_sites,
        table_stores: stores.iter().map(|&(n, table, _)| (Site::Inst(BlockId(9), n), table)).collect(),
        table_store_offsets: stores.iter().map(|&(n, _, k)| (Site::Inst(BlockId(9), n), k)).collect(),
        ..Facts::default()
    };
    let sources = (0..6).map(|n| (BlockId(n), Pc::from(at(0x100 + 4 * u64::from(n))))).collect();
    let collected = BTreeMap::from([(at(0x100), Collected { facts, sources, writer_sources: BTreeMap::new(), discovery, callbacks: Default::default() })]);
    let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &entry, Some(&image), &|_| Default::default(), None);
    let rows = &joined.records[&at(0x100)];
    let by_block = |b: u32| rows.iter().find(|r| r.block == Some(b)).expect("row");
    let pcs = |b: u32| by_block(b).targets.iter().map(|&pc| Address::from(pc).pc).collect::<Vec<_>>();
    assert_eq!(pcs(0), [0x2000, 0x2020, 0x2040]);
    assert_eq!(by_block(0).reason, Some(IndirectReason::SlotOfStoredReadonlyTables));
    assert_eq!(pcs(1), [0x2010]);
    assert_eq!(pcs(2), Vec::<u64>::new(), "adjacent ZST vtable must not bleed into preceding vtable");
    assert_eq!(pcs(3), [0x2030], "fat-pointer drop_in_place matches without pulling in vptr=0 C++ tables");
    assert_eq!(pcs(4), Vec::<u64>::new());
    // Virtual tail jump (`IndirectJump` at block 5) gets full dispatch-slot corroboration and call edge.
    assert_eq!((by_block(5).kind, by_block(5).origin, by_block(5).completeness),
        (SiteKind::IndirectJump, SiteOrigin::TableRun, Completeness::Corroborated));
    assert_eq!(by_block(5).evidence.slot, Some(DispatchSlot { offset: 0, vptr: Some(0) }));
    assert_eq!(pcs(5), [0x3000]);
    assert!(by_block(5).evidence.installation_witnesses_coalesced);
    assert_eq!(by_block(5).evidence.placement_witnesses_omitted, 0);
    assert!(!by_block(5).evidence.scan_incomplete);
    assert!(joined.edges[&at(0x100)].iter().any(|e| Address::from(e.target).pc == 0x3000 && e.kind == EdgeKind::IndirectTableRun));
    Ok(())
}

/// Seeded differential for dispatch slots against a direct reading of the
/// rule (tables stored at the vptr offset, in read-only memory, whose code
/// prefix reaches the slot), with mutant controls: a join that ignored the
/// vptr offset, the table's extent, or the read-only requirement must
/// disagree with it on the corpus. `IR_FUZZ_SEED`/`IR_FUZZ_CASES` override.
#[test]
fn slot_join_matches_the_rule_and_kills_its_mutants() -> Result<(), String> {
    let env = |name: &str, default: u64| std::env::var(name).ok().and_then(|v| match v.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).ok(),
        None => v.parse().ok(),
    }).unwrap_or(default);
    let mut state = env("IR_FUZZ_SEED", 0x5107_7ab1e);
    let mut next = move |bound: u64| {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % bound
    };
    let at = |pc: u64| Address { context: ContextId(0), pc };
    let access = ir_core::ast::Access { width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Little, align: 4 };
    let is_code = |w: u64| (0x2000..0x2400).contains(&w) && w.is_multiple_of(0x10);
    const WRITABLE: u64 = 0x9000;
    #[derive(Clone, Copy)]
    enum Mutant { Exact, AnyVptr, NoExtent, Writable, BadHeader }
    let (mut killed, cases) = ([false; 4], env("IR_FUZZ_CASES", 256));
    for case in 0..cases {
        // Tables back to back in read-only memory (both direct C++ prefix tables
        // and metadata-headed fat-pointer tables, plus malformed header near-misses),
        // some ended by a data word, and a few in memory the image does not hold read-only.
        let mut words: Vec<u32> = Vec::new();
        let mut writable: Vec<u32> = Vec::new();
        let mut tables = Vec::new();
        for _ in 0..1 + next(5) {
            let (list, base) = if next(6) == 0 { (&mut writable, WRITABLE) } else { (&mut words, 0x1000) };
            tables.push(base + 4 * list.len() as u64);
            match next(5) {
                // Valid metadata-headed fat-pointer vtable: [drop_or_0, size, align, methods...]
                0 => {
                    let align = 1u32 << next(4);
                    let size = align * next(5) as u32;
                    list.push(if next(2) == 0 { 0 } else { 0x2000 + 0x10 * next(64) as u32 });
                    list.push(size);
                    list.push(align);
                    for _ in 0..1 + next(4) {
                        list.push(0x2000 + 0x10 * next(64) as u32);
                    }
                }
                // Near-miss invalid metadata header: non-power-of-two align or unaligned size.
                1 => {
                    list.push(0);
                    list.push(7);
                    list.push(3);
                    list.push(0x2000 + 0x10 * next(64) as u32);
                }
                _ => {
                    for _ in 0..1 + next(5) {
                        list.push(if next(5) == 0 { 0 } else { 0x2000 + 0x10 * next(64) as u32 });
                    }
                }
            }
            if next(3) != 0 {
                list.push(0x5555);
            }
        }
        words.push(0x5555);
        let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let spans = [(0x1000u64, bytes.as_slice())];
        let image = ir_passes::ReadOnlyImage::new(&spans)?;
        let mut stores = Vec::new();
        for &table in &tables {
            for k in [0, 8, 16] {
                if next(3) == 0 {
                    stores.push((table, k));
                }
            }
        }
        // A few sites read below the table or between its words, or reach
        // the target through a trampoline: no prefix can be checked there.
        let sites: Vec<(i64, Option<i64>, bool)> = (0..6).map(|_| {
            let offset = match next(10) {
                0 => 2 + 4 * next(8) as i64,
                1 => -4 * (1 + next(4) as i64),
                _ => 4 * next(8) as i64,
            };
            (offset, [Some(0), Some(8), Some(16), Some(24), None][next(5) as usize], next(10) == 0)
        }).collect();
        let facts = Facts {
            sites: sites.iter().enumerate().map(|(n, &(offset, vptr, trampoline))| IndirectSite {
                forwarded: false,
                block: BlockId(n as u32),
                transfer: Some(if trampoline { Transfer::Trampoline(at(0x500)) } else { Transfer::Context(ContextId(0)) }),
                origin: Some(Origin::Slot { offset, access, vptr, linked_table: None }), extension: None, conditions: Default::default(),
            }).collect(),
            table_stores: stores.iter().enumerate().map(|(n, &(table, _))| (Site::Inst(BlockId(99), n), table)).collect(),
            table_store_offsets: stores.iter().enumerate().map(|(n, &(_, k))| (Site::Inst(BlockId(99), n), k)).collect(),
            ..Facts::default()
        };
        let collected = BTreeMap::from([(at(0x100), Collected {
            facts, sources: BTreeMap::new(), writer_sources: BTreeMap::new(), discovery: Discovered::default(),
            callbacks: Default::default(),
        })]);
        let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a: Address| is_code(a.pc), Some(&image), &|_| Default::default(), None);
        // The writable mutant also reads tables the image does not hold read-only.
        let word = |mutant: Mutant, address: u64| {
            if matches!(mutant, Mutant::Writable) && address >= WRITABLE {
                return writable.get(((address - WRITABLE) / 4) as usize).filter(|_| address.is_multiple_of(4)).map(|&w| u64::from(w));
            }
            image.read(address, access).map(|w| w.low_u64())
        };
        let rule = |mutant: Mutant, offset: i64, vptr: Option<i64>, trampoline: bool| -> BTreeSet<u64> {
            let mut out = BTreeSet::new();
            // A negative or unaligned offset names no word of any table, and a
            // trampoline's transfer is not checked against a table's prefix.
            if offset < 0 || offset % 4 != 0 || trampoline {
                return out;
            }
            let index = (offset / 4) as u64;
            let all_tables: BTreeSet<u64> = stores.iter().map(|&(table, _)| table).collect();
            let boundary = |mutant: Mutant, at: u64| !matches!(mutant, Mutant::NoExtent) && all_tables.contains(&at);
            let layout = |table: u64| -> (u64, u64) {
                let prefix = (0..MAX_DISPATCH_WORDS)
                    .take_while(|&k| {
                        (k == 0 || !boundary(mutant, table + 4 * k))
                            && word(mutant, table + 4 * k).is_some_and(|w| w == 0 || is_code(w))
                    })
                    .count() as u64;
                let mut fat = 0u64;
                if (prefix == 1 || prefix == 2)
                    && !boundary(mutant, table + 4)
                    && !boundary(mutant, table + 8)
                    && !boundary(mutant, table + 12)
                {
                    let (w1, w2, w3) = (word(mutant, table + 4), word(mutant, table + 8), word(mutant, table + 12));
                    let ok = match (w1, w2, w3) {
                        (Some(w1), Some(w2), Some(w3)) if matches!(mutant, Mutant::BadHeader) => {
                            !is_code(w1) && !is_code(w2) && w3 != 0 && is_code(w3)
                        }
                        (Some(w1), Some(w2), Some(w3)) => {
                            w1 <= 0x7fff_ffff && !is_code(w1)
                                && w2.is_power_of_two() && w2 <= 0x8000_0000 && w1.is_multiple_of(w2) && !is_code(w2)
                                && w3 != 0 && is_code(w3)
                        }
                        _ => false,
                    };
                    if ok {
                        fat = 4 + (4..MAX_DISPATCH_WORDS)
                            .take_while(|&k| {
                                !boundary(mutant, table + 4 * k)
                                    && word(mutant, table + 4 * k).is_some_and(|w| w != 0 && is_code(w))
                            })
                            .count() as u64;
                    }
                }
                (prefix, fat)
            };
            for &table in &all_tables {
                let at_vptr = matches!(mutant, Mutant::AnyVptr)
                    || vptr.is_none_or(|v| stores.iter().any(|&(t, k)| t == table && k == v));
                let (prefix, fat) = layout(table);
                let reaches_fat = fat > index && (index == 0 || index >= 3);
                let cross_fat = fat > index && (index >= 3 || (index == 0 && vptr != Some(0)));
                if !matches!(mutant, Mutant::NoExtent) {
                    let reaches = if at_vptr { prefix > index || reaches_fat } else { cross_fat };
                    if !reaches {
                        continue;
                    }
                } else if !at_vptr && !cross_fat {
                    continue;
                }
                out.extend(word(mutant, table.wrapping_add_signed(offset)).filter(|&w| is_code(w)));
            }
            out
        };
        for (n, &(offset, vptr, trampoline)) in sites.iter().enumerate() {
            let row = &joined.records[&at(0x100)][n];
            let got: BTreeSet<u64> = row.targets.iter().map(|&pc| Address::from(pc).pc).collect();
            let expected = rule(Mutant::Exact, offset, vptr, trampoline);
            if got != expected {
                return Err(format!("case {case} site {n} (slot {offset:+} vptr {vptr:?} trampoline {trampoline}): got {got:x?}, rule {expected:x?}"));
            }
            // Observed tables never close the target set.
            assert_ne!(row.completeness, Completeness::Exhaustive, "case {case} site {n}");
            assert_eq!(row.evidence.slot, Some(DispatchSlot { offset, vptr }));
            let uncheckable = offset < 0 || offset % 4 != 0 || trampoline;
            assert_eq!(row.reason == Some(IndirectReason::SlotExtentNotCheckable), uncheckable, "case {case} site {n}: {:?}", row.reason);
            for (kill, mutant) in killed.iter_mut().zip([Mutant::AnyVptr, Mutant::NoExtent, Mutant::Writable, Mutant::BadHeader]) {
                *kill |= rule(mutant, offset, vptr, trampoline) != got;
            }
        }
    }
    assert_eq!(killed, [true; 4], "mutants (any vptr, no extent, writable table, bad header) survived {cases} cases");
    Ok(())
}

/// ADD4: a stored O32 word (`0x80001000`) loaded by `lw` decodes sign-extended to
/// the entry at `0xffffffff80001000`, and the edge names the cell it was loaded
/// from; through `lwu` (zero extension) the same word names no entry.
#[test]
fn field_values_decode_through_the_sites_extension() {
    use ir_core::ast::Width;
    let mips = |pc: u64| Address { context: ContextId(0), pc };
    let entry = mips(0xffff_ffff_8000_1000);
    let cell = Location::cell(0xffff_ffff_8030_0010, 4, true);
    let site = |signed| IndirectSite {
        forwarded: false,
        block: BlockId(0),
        transfer: Some(Transfer::Context(ContextId(0))),
        origin: Some(Origin::Field(cell)),
        extension: Some(Extension { signed, from: Width::B32, to: Width::B64 }),
        conditions: Default::default(),
    };
    let caller = mips(0xffff_ffff_8000_0400);
    let join_with = |signed| {
        let facts = Facts { sites: vec![site(signed)], stores: vec![(Site::Inst(BlockId(0), 2), cell, 0x8000_1000)], ..Facts::default() };
        let sources = BTreeMap::from([(BlockId(0), Pc::from(mips(0xffff_ffff_8000_0414)))]);
        let writer_sources = BTreeMap::from([(Site::Inst(BlockId(0), 2), Pc::from(mips(0xffff_ffff_8000_0408)))]);
        let collected = BTreeMap::from([(caller, Collected { facts, sources, writer_sources, discovery: Discovered::default(), callbacks: Default::default() })]);
        join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a| a == entry, None, &|_| Default::default(), None)
    };
    let signed = join_with(true);
    let [edge] = signed.edges[&caller].as_slice() else { panic!("one edge: {:?}", signed.edges) };
    assert_eq!((Address::from(edge.target), edge.kind.as_str(), edge.location), (entry, "indirect:field", Some(cell.base)));
    let row = &signed.records[&caller][0];
    assert_eq!(row.completeness, Completeness::Corroborated);
    assert_eq!(row.evidence.writers, [FieldWriter {
        function: caller.into(), source: Some(mips(0xffff_ffff_8000_0408).into()), block: 0, instruction: 2,
        target: entry.into(), base: cell.base, stride: 0, count: Some(1), parameter: None, conditions: Default::default(),
    }]);
    let unsigned = join_with(false);
    assert!(unsigned.edges.get(&caller).is_none_or(Vec::is_empty) && unsigned.profile.uncorroborated == 1);
    let row = &unsigned.records[&caller][0];
    assert_eq!((row.origin, row.completeness, row.location), (SiteOrigin::Field, Completeness::Open, Some(cell.base)));
    assert!(row.evidence.writers.is_empty());
}

#[test]
fn abi_origin_and_caller_fed_writers_are_not_exhaustive() {
    let at = |pc| Address { context: ContextId(0), pc };
    let use_fn = at(0x100);
    let writer = at(0x200);
    let callback = at(0x300);
    let cell = Location::cell(0x3000, 4, false);
    let access = Site::Inst(BlockId(1), 2);
    let transfer = Some(Transfer::Context(ContextId(0)));
    let collect = |facts, sources, writer_sources| Collected { facts, sources, writer_sources, discovery: Discovered::default(), callbacks: Default::default() };
    let collected = BTreeMap::from([
        (use_fn, collect(Facts {
            sites: vec![
                IndirectSite { forwarded: false, block: BlockId(0), transfer, origin: Some(Origin::Field(cell)), extension: None, conditions: Default::default() },
                IndirectSite { forwarded: false, block: BlockId(1), transfer, origin: Some(Origin::Constant(callback)), extension: None,
                    conditions: codeptr::Conditions { open_call_preservation: true, stack_frame: false } },
                IndirectSite { forwarded: false, block: BlockId(2), transfer, extension: None, conditions: Default::default(),
                    origin: Some(Origin::ParameterTable(codeptr::ParameterTable {
                        register: RegId(4), base_extension: None, offset: 0, stride: 4, arithmetic: AddressArithmetic::Native,
                        access: ir_core::ast::Access { width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Big, align: 4 },
                        address_width: ir_core::ast::Width::B64, bounds: None,
                    })) },
            ],
            arguments: vec![(writer, RegId(4), 0xab00_0000_0000_0300), (writer, RegId(4), callback.pc), (use_fn, RegId(4), callback.pc)],
            ..Facts::default()
        }, BTreeMap::from([(BlockId(0), Pc::from(use_fn)), (BlockId(1), Pc::from(at(0x108)))]), BTreeMap::new())),
        (writer, collect(Facts { parameter_stores: vec![codeptr::ParameterStore {
            site: access, location: cell, register: RegId(4), extension: None,
            conditions: codeptr::Conditions { stack_frame: true, open_call_preservation: false },
        }], ..Facts::default() }, BTreeMap::new(), BTreeMap::new())),
    ]);
    let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a| a == callback, None, &|_| Default::default(), None);
    let rows = &joined.records[&use_fn];
    assert_eq!((rows[0].completeness, rows[1].completeness, rows[2].completeness),
        (Completeness::Corroborated, Completeness::Corroborated, Completeness::Open));
    assert_eq!(rows[0].targets, [Pc::from(callback)]);
    let [witness] = rows[0].evidence.writers.as_slice() else { panic!("{rows:?}") };
    assert_eq!((witness.function, witness.source, witness.block, witness.instruction, witness.parameter),
        (writer.into(), None, 1, 2, Some(4)));
    assert!(witness.conditions.stack_frame && rows[0].evidence.conditions.stack_frame);
    assert!(rows[1].evidence.conditions.open_call_preservation);
    assert!(rows[2].targets.is_empty() && rows[2].evidence.parameter_table.is_some());
    assert_eq!(joined.edges[&use_fn].len(), 2);
    assert!(joined.edges[&use_fn].iter().all(|edge| edge.kind == EdgeKind::IndirectAbi));
    assert!(!rows[0].evidence.conditions.declared_body && !witness.conditions.declared_body);
    // The storing row rests on a declared body: the candidate and its
    // witness say so; the reader's own constant site does not.
    let marked = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a| a == callback, None,
        &|a| CodePtrConditions { declared_body: a == writer, ..Default::default() }, None);
    let rows = &marked.records[&use_fn];
    assert!(rows[0].evidence.conditions.declared_body && rows[0].evidence.writers[0].conditions.declared_body);
    assert!(!rows[1].evidence.conditions.declared_body && !rows[2].evidence.conditions.declared_body);
    assert_eq!(rows[0].targets, [Pc::from(callback)]);
    assert!(marked.edges[&use_fn].iter().all(|edge| edge.kind == EdgeKind::IndirectAbi));
    // The reader rests on one itself (it also passes the stored argument):
    // every site its own analysis resolved says so.
    let owner = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|a| a == callback, None,
        &|a| CodePtrConditions { proved_receipt: a == use_fn, ..Default::default() }, None);
    assert!(owner.records[&use_fn].iter().all(|row| row.evidence.conditions.proved_receipt && !row.evidence.conditions.declared_body));
    assert!(owner.records[&use_fn][0].evidence.writers[0].conditions.proved_receipt);
}

#[test]
fn placement_retention_prioritizes_coverage_and_counts_each_omission_once() {
    let writer = |word, target, instruction| FieldWriter {
        function: Pc(0, 0x100), source: None, block: 0, instruction, target: Pc(0, target),
        base: word, stride: 0, count: Some(1), parameter: None,
        conditions: CodePtrConditions { declared_body: instruction != 0, ..Default::default() },
    };
    let mut placements = Placements::default();
    for word in 0..MAX_WRITERS_PER_SITE as u64 {
        placements.merge(writer(word, 1, 0));
    }
    placements.merge(writer(100, 2, 1));
    let evicted = MAX_WRITERS_PER_SITE as u64 - 1;
    placements.merge(writer(evicted, 1, 0));
    assert!(!placements.coalesced);
    placements.shared = Some(Rc::new(std::mem::take(&mut placements.omitted)));
    let memo = placements.clone();
    placements.merge(writer(evicted, 1, 2));
    assert!(placements.coalesced && !memo.coalesced);
    let mut extra = memo.clone();
    extra.merge(writer(101, 2, 0));
    extra.merge(writer(101, 2, 1));
    let mut overflow = IndirectEvidence::default();
    extra.publish(&mut overflow, MAX_WRITERS_PER_SITE);
    assert!(overflow.installation_witnesses_coalesced);
    assert_eq!(overflow.placement_witnesses_omitted, 2);
    let mut limited = IndirectEvidence::default();
    placements.clone().publish(&mut limited, 2);
    assert!(limited.scan_incomplete && !limited.target_set_incomplete);
    assert_eq!(limited.placement_witnesses_omitted, 1);
    assert_eq!(limited.writers, [writer(0, 1, 0), writer(100, 2, 1)]);
    let mut full = IndirectEvidence::default();
    placements.publish(&mut full, MAX_WRITERS_PER_SITE);
    assert_eq!(full.placement_witnesses_omitted, 1);
    assert!(full.installation_witnesses_coalesced && !full.scan_incomplete && !full.target_set_incomplete);
    assert_eq!(full.writers.len(), MAX_WRITERS_PER_SITE);
    assert!(full.writers.contains(&writer(100, 2, 1)));
}

#[test]
fn writer_witness_cap_does_not_remove_candidates() {
    let at = |pc| Address { context: ContextId(0), pc };
    let owner = at(0x100);
    let location = Location::cell(0x3000, 4, false);
    let stores = (0..=MAX_WRITERS_PER_SITE).map(|i| (Site::Inst(BlockId(0), i), location, 0x200 + 4 * i as u64)).collect();
    let sites = vec![IndirectSite { block: BlockId(1), origin: Some(Origin::Field(location)),
        forwarded: false,
        transfer: Some(Transfer::Context(ContextId(0))), extension: None, conditions: Default::default() }];
    let collected = BTreeMap::from([(owner, Collected {
        facts: Facts { sites, stores, ..Facts::default() }, sources: BTreeMap::new(),
        writer_sources: BTreeMap::new(), discovery: Discovered::default(),
        callbacks: Default::default(),
    })]);
    let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &|_| true, None, &|_| Default::default(), None);
    let row = &joined.records[&owner][0];
    assert_eq!(row.completeness, Completeness::Corroborated);
    assert_eq!(row.targets.len(), MAX_WRITERS_PER_SITE + 1);
    assert_eq!(row.evidence.writers.len(), MAX_WRITERS_PER_SITE);
    assert_eq!(row.evidence.placement_witnesses_omitted, 1);
    assert!(!row.evidence.scan_incomplete && !row.evidence.target_set_incomplete);
    assert_eq!(joined.profile.writer_limited, 1);
}

#[test]
fn argument_passed_fat_vtables_negative_vptr_drops_and_discovery_closed_slots() -> Result<(), String> {
    let at = |pc: u64| Address { context: ContextId(0), pc };
    let words: [u32; 7] = [
        // 0x1000: register-passed fat-pointer vtable (never stored via `table_stores`)
        0x2000, 16, 8, 0x2010,
        // 0x1010: arbitrary non-vtable read-only argument data
        0, 7,
        // 0x1018: direct C++ vtable stored at vptr=0
        0x3000,
    ];
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let spans = [(0x1000u64, bytes.as_slice())];
    let image = ir_passes::ReadOnlyImage::new(&spans)?;
    let code = [0x2000, 0x2010, 0x3000, 0x4000];
    let entry = |a: Address| code.contains(&a.pc);
    let access = ir_core::ast::Access { width: ir_core::ast::Width::B32, endian: ir_core::ast::Endian::Little, align: 4 };
    let slot = |n: u32, offset, vptr| IndirectSite {
        forwarded: false,
        block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
        origin: Some(Origin::Slot { offset, access, vptr, linked_table: None }), extension: None, conditions: Default::default(),
    };
    let discovery = Discovered {
        calls: BTreeMap::from([(BlockId(2), BTreeMap::from([(at(0x3000), true)]))]),
        ..Discovered::default()
    };
    let facts = Facts {
        sites: vec![
            slot(0, 12, None),      // trait method (+0x0c) from register-passed fat-ptr vtable 0x1000
            slot(1, 0, Some(-8)),   // reverse-cursor Vec<Box<dyn Trait>>::drop at vptr=-8 -> 0x2000 only
            slot(2, 0, Some(0)),    // slot independently proved exhaustive by discovery -> Constant, no slot metadata
        ],
        table_stores: vec![(Site::Inst(BlockId(9), 0), 0x1018)],
        table_store_offsets: vec![(Site::Inst(BlockId(9), 0), 0)],
        table_arguments: vec![
            (at(0x500), RegId(1), 0x1000),
            (at(0x500), RegId(1), 0x1010),
            (at(0x500), RegId(1), 0x2000), // code address must not be misread as a fat-pointer table
        ],
        ..Facts::default()
    };
    let sources = (0..3).map(|n| (BlockId(n), Pc::from(at(0x100 + 4 * u64::from(n))))).collect();
    let collected = BTreeMap::from([(at(0x100), Collected { facts, sources, writer_sources: BTreeMap::new(), discovery, callbacks: Default::default() })]);
    let joined = join(&collected, &Evaluations::new(&BTreeMap::new(), 0), &entry, Some(&image),
        &|fn_addr| CodePtrConditions { declared_body: fn_addr == at(0x100), ..Default::default() }, None);
    let rows = &joined.records[&at(0x100)];
    assert_eq!(rows[0].targets, [Pc::from(at(0x2010))]);
    assert!(rows[0].evidence.writers.is_empty(), "argument-passed vtable has no memory-store FieldWriter");
    assert!(rows[0].evidence.conditions.declared_body);
    assert_eq!(rows[1].targets, [Pc::from(at(0x2000))], "vptr=-8 matches fat-pointer drop without vptr=0 C++ table");
    assert_eq!(rows[2].completeness, Completeness::Exhaustive);
    assert_eq!(rows[2].origin, SiteOrigin::Unclassified);
    assert_eq!(rows[2].evidence.slot, None, "discovery-closed row must not carry unproved slot metadata");
    assert!(rows[2].evidence.writers.is_empty());
    assert_eq!(rows[2].targets, [Pc::from(at(0x3000))]);
    assert!(!joined.edges.get(&at(0x100)).into_iter().flatten().any(|e| e.source == Pc::from(at(0x108))),
        "discovery-proved target must not receive a duplicate indirect edge");
    Ok(())
}
