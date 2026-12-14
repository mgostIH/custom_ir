//! Both files describe the *same* altered evidence. Only semantic checks,
//! not stale query certificates or archive/cache checksums, can reject it.
use super::*;
use crate::{Access, CallEdge, CodePtrConditions, Completeness, DispatchSlot, EdgeKind, FieldBase, FieldDep,
    FieldKey, FieldRef, FieldWriter, FreshStore, GlobalFootprint, GlobalRegion, GlobalSpan, IndirectEvidence,
    IndirectRecord, Mutation, Pc, Record, RegisterFact, SemanticContract, SiteKind, SiteOrigin, WriterAccounting,
    WriterCoverage, ownership::{CallbackStore, CheckedUses, ConfinedReturn, RegistryCheck, VptrPreservation}};
use ir_analysis::{codeptr::flow::Stamp, memory::{ConfinedEscape, Freshness, Preservation, PreservationStep, Publication},
    project::{Allocation, FunctionAnnotation}, value::AbsVal};

type Result = std::result::Result<(), Box<dyn std::error::Error>>;
type Case = (&'static str, fn(&mut Index));
type Query = (&'static str, &'static str);

// Deliberately bypass Index::write's semantic admission, but use the wire
// encoder itself. Compare to the real writer on each unaltered control.
fn archive(index: &Index) -> std::result::Result<Vec<u8>, String> {
    let (mut bytes, mut buf, mut left) = (Vec::new(), Vec::new(), MAX_INDEX_BYTES);
    let mut emit = |row| crate::record(&mut bytes, &mut buf, &mut left, row);
    emit(Record::Header { version: CURRENT_SCHEMA_VERSION, header: &index.header, annotations: &index.annotations,
        query_digest: index.query_digest()? })?;
    for data in &index.objects { emit(Record::Object { data })?; }
    for data in &index.functions { emit(Record::Function { data })?; }
    emit(Record::End { objects: index.objects.len(), functions: index.functions.len(), delegation_truncated: vec![] })?;
    Ok(bytes)
}

fn matrix(original: &Index, cases: &[Case], queries: &[Query]) -> Result {
    let temp = tempfile::tempdir()?;
    let source = temp.path().join("archive");
    let cache = temp.path().join("cache");
    let mut baseline = Vec::new();
    original.write(&mut baseline)?;
    let mut violations = Vec::new();
    for case in std::iter::once(None).chain(cases.iter().copied().map(Some)) {
        let mut changed = original.clone();
        let mut name = "valid control";
        if let Some((label, edit)) = case { name = label; edit(&mut changed); }
        let bytes = archive(&changed)?;
        assert_eq!(bytes == baseline, case.is_none(), "{name}");
        let decoded = Index::read(bytes.as_slice());
        assert_eq!(decoded.is_ok(), case.is_none(), "archive: {name}: {:?}", decoded.as_ref().err());
        if let Err(e) = &decoded { assert!(!e.contains("digest disagrees"), "{name}: {e}"); }
        std::fs::write(&source, &bytes)?;
        // Rebuild every adjacency, row extent, body SHA-256, source binding
        // and directory checksum, even for dropped witnesses.
        write_snapshot(changed, digest(&bytes), &mut File::create(&cache)?)?;
        for &(flag, value) in queries {
            let arg = (flag != "--list-functions").then_some(value);
            let mut out = Vec::new();
            // Semantic rejection during open is equally fail-closed. Once
            // open succeeds, the repaired directory must be certified.
            let result = match WorkspaceSession::open_with_cache(&source, &cache) {
                Ok(mut session) => {
                    let crate::session::Backing::Seekable(snapshot) = &session.backing else { unreachable!() };
                    snapshot.require_certificate()?;
                    session.query(flag, arg, &mut out)
                }
                Err(error) => Err(error),
            };
            if result.is_ok() != decoded.is_ok() {
                violations.push(format!("{name}: {flag} {value}: archive {:?}, cache {result:?}", decoded.as_ref().err()));
                continue;
            }
            if let Ok(index) = &decoded {
                let mut expected = Vec::new();
                index.query(flag, arg, &mut expected)?;
                assert_eq!(out, expected);
            } else {
                assert!(out.is_empty(), "{name}: partial output from {flag}");
                let error = result.expect_err("rejected");
                assert!(!error.contains("SHA-256") && !error.contains("directory disagrees with source"), "{name}: {error}");
            }
        }
    }
    assert!(violations.is_empty(), "{}", violations.join("\n"));
    Ok(())
}

fn fixture(names: &[&str]) -> Index {
    let mut index = Index::default();
    index.header.semantic_contract = SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default());
    index.header.semantic_contract.memory_regions.push(GlobalRegion { start: 0x4000, end: 0x6000 });
    index.functions = names.iter().enumerate().map(|(i,name)| FunctionSummary {
        entry: Pc(0, 0x1000 + i as u64 * 0x100), name: (*name).into(), blocks: 1, ops: 3, ..Default::default()
    }).collect();
    index
}

fn call(row: &mut FunctionSummary, block: u32, source: Pc, target: Pc) {
    row.calls.push(CallEdge { target, source, kind: EdgeKind::Direct, location: None, reads: None, args: vec![] });
    row.call_facts.direct.push((block, target, Some(source)));
}

fn site(source: Pc, target: Pc, reason: &str, evidence: IndirectEvidence) -> IndirectRecord {
    IndirectRecord { source: Some(source), block: Some(0), kind: SiteKind::ComputedCall, origin: SiteOrigin::Field,
        location: None, completeness: Completeness::Corroborated, reason: Some(reason.into()), targets: vec![target], evidence }
}

fn writer(function: Pc, target: Pc, base: u64) -> FieldWriter {
    FieldWriter { function, target, source: Some(function), block: 0, instruction: 0, base,
        stride: 0, count: Some(1), parameter: None, conditions: Default::default() }
}

fn stamp(function: Pc) -> Stamp {
    Stamp { writer: function, store: function, table: 0x4000, register: 1, offset: 0, returned: false,
        stack_frame: false, open_call_preservation: false }
}

fn evidence(index: &mut Index) -> &mut IndirectEvidence {
    &mut index.functions[0].indirect_sites.as_mut().expect("site")[0].evidence
}

fn store(row: &mut FunctionSummary, base: u64) {
    row.accesses.push(Access { base, write: true, source: Some(row.entry), address_bits: 64, width: 64,
        arithmetic: "native".into(), ..Default::default() });
    row.direct_globals.writes.push(GlobalSpan::ExactRange { start: base, end: base + 8 });
    row.transitive_globals.clone_from(&row.direct_globals);
}

fn sparse_function(index: &Index, name: &str, decoded: usize) -> Result {
    let dir = tempfile::tempdir()?;
    let source = dir.path().join("archive");
    let cache = dir.path().join("cache");
    index.write(File::create(&source)?)?;
    WorkspaceSession::write_query_cache(&source,&cache)?;
    let mut session = WorkspaceSession::open_with_cache(&source,&cache)?;
    let mut expected = Vec::new();
    index.query("--function",Some(name),&mut expected)?;
    let mut actual = Vec::new();
    session.query("--function",Some(name),&mut actual)?;
    assert_eq!(actual,expected);
    let crate::session::Backing::Seekable(s) = session.backing else { unreachable!() };
    assert!(s.full.is_none());
    assert_eq!(s.decoded.len(),decoded);
    Ok(())
}

#[test]
fn sparse_non_top_footprint_walks_only_reachable_callees() -> Result {
    let mut index = fixture(&["first","relay","setter"]);
    index.functions.extend((0..32).map(|i| FunctionSummary { entry:Pc(0,0x3000+i*4),..Default::default() }));
    store(&mut index.functions[2],0x4800);
    for i in 0..2 {
        let target = index.functions[i+1].entry;
        let f = &mut index.functions[i];
        call(f,0,f.entry,target);
        f.transitive_globals.writes.push(GlobalSpan::ExactRange { start:0x4800,end:0x4808 });
    }
    matrix(&index,&[("two missing transitive writes",|i| {
        i.functions[0].transitive_globals.writes.clear();
        i.functions[1].transitive_globals.writes.clear();
    })],&[("--function","first")])?;
    sparse_function(&index,"first",3)?;
    index.functions[0].transitive_globals = GlobalFootprint::unknown();
    sparse_function(&index,"first",1)
}

#[test]
fn sparse_forwarded_ranges_require_an_independent_seed() -> Result {
    let fact = RegisterFact::new(0,AbsVal::constant(ir_core::ast::Width::B32,7)).expect("scalar");
    for cycle in [false,true] {
        let mut index = fixture(&["seed","one","two","last"]);
        index.header.semantic_contract = SemanticContract::new(&"a".repeat(40),"gba",arch_gba::AAPCS.name,Default::default());
        index.functions.extend((0..32).map(|i| FunctionSummary { entry:Pc(0,0x3000+i*4),..Default::default() }));
        for dst in 1..=3 {
            let from = if cycle && dst == 1 { 3 } else { dst-1 };
            let value = (from == 0).then_some(fact);
            let f = &mut index.functions[dst];
            f.inputs.push(0);
            f.caller_arguments.push(crate::CallerArgument { register:0,sites:1,value,
                constants:if from == 0 { vec![7] } else { vec![] }, nonconstant_sites:u32::from(from != 0),
                origins:vec![],origins_truncated:false,constants_truncated:false });
            let target = f.entry;
            let caller = &mut index.functions[from];
            call(caller,0,caller.entry,target);
            caller.call_observations.push((0,target,0,value));
            caller.calls[0].args.push(crate::CallSiteArg { register:0,value:if from == 0 { crate::CallArgValue::Const { v:7 } }
                else { crate::CallArgValue::Param { reg:0,off:0,arithmetic:Default::default() } } });
        }
        let roots = BTreeMap::from([(index.functions[0].entry.into(),"seed".into())]);
        crate::numeric::join(&mut index.functions,&arch_gba::AAPCS,&roots,None,true,
            (&ir_passes::ReadOnlyImage::new(&[])?,None),Default::default());
        assert_eq!(index.functions[3].caller_ranges.is_none(),cycle);
        sparse_function(&index,"last",if cycle { 3 } else { 4 })?;
        let cases: &[Case] = if cycle {
            &[("invented unseeded cycle", |i| {
                for f in &mut i.functions[1..4] {
                    f.unknown_callers = false;
                    f.caller_ranges = Some(crate::CallerRanges { sites:1,callers_closed:true,
                        registers:vec![RegisterFact::new(0,AbsVal::constant(ir_core::ast::Width::B32,7)).expect("scalar")] });
                }
            })]
        } else {
            &[("missing propagated range", |i| {
                i.functions[3].caller_ranges = None;
                i.functions[3].unknown_callers = true;
            }), ("consistently forged forwarded lanes", |i| {
                for f in &mut i.functions[2..4] {
                    f.caller_ranges.as_mut().expect("range").registers[0] =
                        RegisterFact::new(0,AbsVal::constant(ir_core::ast::Width::B32,8)).expect("scalar");
                }
            })]
        };
        matrix(&index,cases,&[("--function","last")])?;
    }
    Ok(())
}

#[test]
fn unsourced_recursive_and_external_calls_require_footprint_closure() -> Result {
    let mut index = fixture(&["relay","setter"]);
    let [relay,setter] = [index.functions[0].entry,index.functions[1].entry];
    store(&mut index.functions[1],0x4800);
    index.functions[0].call_facts.direct.push((0,setter,None));
    index.functions[1].call_facts.direct.push((0,relay,None));
    index.functions[0].transitive_globals = index.functions[1].transitive_globals.clone();
    matrix(&index,&[
        ("dropped recursive write",|i| i.functions[0].transitive_globals.writes.clear()),
        ("missing unsourced callee",|i| i.functions[0].call_facts.direct[0].1 = Pc(0,0x3200)),
    ],&[("--function","relay")])?;
    let mut delegated = crate::tests::delegation_fixture();
    delegated.functions[0].direct_globals.writes.clear();
    for row in &mut delegated.functions[1..] {
        row.direct_globals = GlobalFootprint::default();
        row.transitive_globals = GlobalFootprint::default();
    }
    matrix(&delegated,&[
        ("lost delegated writes",|i| i.functions[0].transitive_globals.writes.clear()),
    ],&[("--function","Caller")])
}

fn receiver_index() -> Index {
    let mut index = fixture(&["reader","target"]);
    let [reader,target] = [index.functions[0].entry,index.functions[1].entry];
    let mut transfer = site(reader,target,"display only", IndirectEvidence {
        slot:Some(DispatchSlot { offset:8,vptr:Some(0) }),
        receiver_scan:Some(crate::ReceiverScan::Scoped),
        writers:vec![writer(reader,target,0x4008)],
        derivation:Some(crate::TargetDerivation::All),
        ..Default::default()
    });
    transfer.origin = SiteOrigin::TableRun;
    let installation = crate::FreshStore { block:0,instruction:0,source:reader,table:0x4000,receiver_offset:0 };
    index.functions[0].receiver_stores.push(installation);
    index.functions[0].receiver_scopes.push(crate::ReceiverScope { block:0,source:reader,kind:transfer.kind,
        scan:crate::ReceiverScan::Scoped,slot:transfer.evidence.slot.expect("slot"),installation:Some(installation),
        words:vec![(0x4008,target)] });
    index.functions[0].indirect_sites = Some(vec![transfer]);
    index.functions[0].transitive_globals = GlobalFootprint::unknown();
    index
}

#[test]
fn fitting_drops_only_membership_dependent_receiver_exclusions() -> Result {
    let mut index = receiver_index();
    let row = &mut index.functions[0];
    row.method_slots.push((0x4000,0));
    // Keep an installed receiver on another transfer in the same row.
    row.blocks = 2;
    let sites = row.indirect_sites.as_mut().expect("transfers");
    let mut other = sites[0].clone();
    other.block = Some(1);
    other.source = Some(Pc(0,0x1004));
    let mut local = row.receiver_scopes[0].clone();
    local.block = 1;
    local.source = other.source.expect("source");
    row.receiver_scopes[0].installation = None;
    row.receiver_scopes.push(local);
    sites.push(other);
    row.diagnostics.push(String::new());
    row.diagnostics[0] = "x".repeat(crate::MAX_RECORD_BYTES - crate::record_bytes(row).expect("row"));
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let round_trip = Index::read(bytes.as_slice())?;
    let fitted = &round_trip.functions[0];
    assert!(fitted.method_slots_truncated && fitted.method_slots.is_empty());
    let scans = fitted.indirect_sites.as_ref().expect("positive transfers");
    assert_eq!(scans[0].evidence.receiver_scan,None);
    assert_eq!(scans[0].targets,[index.functions[1].entry]);
    assert_eq!(scans[1].evidence.receiver_scan,Some(crate::ReceiverScan::Scoped));
    assert_eq!(fitted.receiver_scopes,index.functions[0].receiver_scopes[1..]);
    Ok(())
}

#[test]
fn receiver_and_method_must_agree_on_the_immutable_word() -> Result {
    let mut index = receiver_index();
    index.functions[1].method_slots.push((0x4000,1));
    matrix(&index,&[("receiver contradicts the slot owner",|i| {
        i.functions[1].method_slots.clear();
        i.functions[0].method_slots.push((0x4000,1));
    })],&[("--function","reader"),("--function","target")])
}

#[test]
fn receiver_scan_requires_static_witnesses_without_open_preservation() -> Result {
    let index = receiver_index();
    matrix(&index,&[
        ("ordinary table run promoted to scoped",|i| i.functions[0].receiver_scopes.clear()),
        ("missing receiver",|i| i.functions[0].receiver_scopes[0].installation = None),
        ("unbound writer",|i| evidence(i).writers.clear()),
        ("misaligned slot",|i| {
            let slot = DispatchSlot { offset:1,vptr:Some(0) };
            i.functions[0].receiver_scopes[0].slot = slot;
            i.functions[0].receiver_scopes[0].words[0].0 = 0x4001;
            evidence(i).slot = Some(slot);
            evidence(i).writers[0].base = 0x4001;
        }),
        ("writer stride",|i| evidence(i).writers[0].stride = 8),
        ("writer count",|i| evidence(i).writers[0].count = Some(2)),
        ("writer parameter",|i| evidence(i).writers[0].parameter = Some(1)),
        ("writer address",|i| evidence(i).writers[0].base = 0x4010),
        ("wrong writer site",|i| evidence(i).writers[0].instruction = 1),
        ("wrong writer source",|i| evidence(i).writers[0].source = Some(Pc(0,0x1004))),
        ("nonexistent writer",|i| evidence(i).writers[0].function = Pc(0,0x8000)),
        ("other function has no store",|i| evidence(i).writers[0].function = i.functions[1].entry),
        ("unavailable writer",|i| i.functions[0].receiver_stores.clear()),
        ("open preservation",|i| evidence(i).conditions.open_call_preservation = true),
        ("missing slot",|i| evidence(i).slot = None),
        ("no static transfer proof",|i| evidence(i).derivation = None),
    ],&[("--function","reader")])
}

#[test]
fn folded_transfer_requires_the_same_canonical_direct_call() -> Result {
    let mut index = fixture(&["caller", "callee"]);
    let target = index.functions[1].entry;
    let row = &mut index.functions[0];
    row.blocks = 2;
    row.transitive_globals = GlobalFootprint::unknown();
    call(row, 0, row.entry, target);
    let mut folded = site(row.entry, target, "folded_computed_call", IndirectEvidence {
        derivation: Some(crate::TargetDerivation::FoldedCall), ..Default::default()
    });
    folded.origin = SiteOrigin::Constant;
    folded.completeness = Completeness::Exhaustive;
    row.indirect_sites = Some(vec![folded]);
    fn transfer(i: &mut Index) -> &mut IndirectRecord { &mut i.functions[0].indirect_sites.as_mut().expect("site")[0] }
    matrix(&index, &[
        ("direct edge without a canonical call", |i| i.functions[0].call_facts.direct.clear()),
        ("another block", |i| transfer(i).block = Some(1)),
        ("out-of-range block", |i| transfer(i).block = Some(2)),
        ("contradictory destination", |i| transfer(i).targets[0] = i.functions[0].entry),
        ("contradictory source", |i| transfer(i).source = Some(Pc(0,0x1004))),
    ], &[("--function", "caller")])
}

#[test]
fn confined_publications_calls_and_return_slots() -> Result {
    let mut index = fixture(&["consumer", "factory", "helper", "nested"]);
    let (reader, factory, target) = (index.functions[0].entry, index.functions[1].entry, index.functions[2].entry);
    let nested = index.functions[3].entry;
    store(&mut index.functions[3], 0x4800);
    call(&mut index.functions[2], 0, target, nested);
    index.functions[2].transitive_globals.writes.push(GlobalSpan::ExactRange { start: 0x4800, end: 0x4808 });
    let allocator = Pc(0, 0x2000);
    let header = &mut index.header.semantic_contract;
    header.declared.push(crate::EntryIdentity { entry: allocator, sha1: "b".repeat(40) });
    header.allocators.push((allocator, Allocation::Allocate { bytes: 1, count: None, result: 0,
        nullable: true, zeroed: false, exclusive: true }));
    let publication = Publication { cell: 0x5000, writer: factory, store: factory, block: 0, instruction: 1, bits: 64 };
    let calls = [0, 1].map(|block| PreservationStep { caller: factory, block, source: Pc(0, factory.1 + 8 + u64::from(block)*4),
        callee: target, regions: 1, basis: Preservation::DisjointGlobals });
    let escape = ConfinedEscape { derived_access_only_through_load: true, publications: vec![publication],
        slots_preserved: vec![0, 24], calls: calls.to_vec() };
    let origin = Freshness { allocator, bits: 64, register: 0, min_bytes: 32, aliases: 0, depth: 1, nullable: true,
        fresh_unaliased: true, fresh_except_escaped_to: Some(Box::new(escape)) };
    let f = &mut index.functions[1];
    f.blocks = 3;
    f.declared = true;
    store(f, publication.cell);
    f.transitive_globals.writes.insert(0, GlobalSpan::ExactRange { start: 0x4800, end: 0x4808 });
    f.publication_stores.push(publication);
    f.fresh_stores.push(FreshStore { block: 0, instruction: 0, source: factory, table: 0x4000, receiver_offset: 0 });
    for step in calls {
        call(f, step.block, step.source, target);
        f.checked_uses.push(CheckedUses { step, publications: vec![publication], slots: vec![0,24] });
    }
    let returned = Stamp { returned: true, register: 0, ..stamp(factory) };
    f.confined_return = Some(Box::new(ConfinedReturn { origin: origin.clone(),
        stamps: vec![returned, Stamp { offset: 24, table: 0x4100, ..returned }] }));
    let conditions = CodePtrConditions { declared_body: true, fresh_unaliased: true, ..Default::default() };
    let site = site(reader, target, "fresh_object_declared_contract", IndirectEvidence {
        fresh: Some(origin), conditions, writers: vec![FieldWriter { conditions, ..writer(factory, target, 0x4000) }],
        slot: Some(DispatchSlot { offset: 0, vptr: Some(0) }), ..Default::default() });
    let row = &mut index.functions[0];
    row.declared = true;
    row.transitive_globals = GlobalFootprint::unknown();
    row.confined_loads.push(site.confined_load(reader).expect("sealed load"));
    row.indirect_sites = Some(vec![site]);
    matrix(&index, &[
        ("reordered return slots", |i| i.functions[1].confined_return.as_mut().expect("proof").stamps.swap(0,1)),
        ("dropped return stamp", |i| i.functions[1].confined_return.as_mut().expect("proof").stamps.truncate(1)),
        ("dropped publication", |i| i.functions[1].publication_stores.clear()),
        ("reordered use witnesses", |i| i.functions[1].checked_uses.swap(0,1)),
        ("missing second call", |i| i.functions[1].checked_uses.truncate(1)),
        ("swapped call steps", |i| evidence(i).fresh.as_mut().expect("fresh").fresh_except_escaped_to.as_mut().expect("escape").calls.swap(0,1)),
        ("substituted installation", |i| i.functions[1].fresh_stores[0].table = 0x4100),
        ("unsealed load", |i| i.functions[0].confined_loads.clear()),
        ("dropped callee writes", |i| i.functions[2].transitive_globals.writes.clear()),
        ("hidden write behind disjoint callee", |i| {
            let nested = &mut i.functions[3];
            nested.accesses.clear();
            nested.direct_globals.writes.clear();
            store(nested, 0x5000);
        }),
    ], &[("--function", "consumer")])
}

#[test]
fn registry_closure_binds_the_writer_and_disjoint_catalog() -> Result {
    let mut index = fixture(&["reader", "installer", "target", "other"]);
    let (reader, installer, target) = (index.functions[0].entry, index.functions[1].entry, index.functions[2].entry);
    let field = FieldKey { base: FieldBase::GlobalBase(0x4000), byte_offset: 0 };
    let w = writer(installer, target, 0x4000);
    store(&mut index.functions[1], 0x4000);
    store(&mut index.functions[3], 0x5000);
    index.functions[1].callback_stores.push(CallbackStore::write(field, &w));
    let mut s = site(reader, target, "singleton_global_assuming_no_external_runtime_registration_override", IndirectEvidence {
        writers: vec![w], writer_accounting: Some(WriterAccounting { field, installation: None,
            coverage: WriterCoverage::ClosedImageObserved { initializer: None } }), ..Default::default() });
    s.location = Some(0x4000);
    let row = &mut index.functions[0];
    row.indirect_sites = Some(vec![s]);
    row.transitive_globals = GlobalFootprint::unknown();
    row.registry_checks.push(RegistryCheck { block: 0, source: reader, cell: 0x4000, initializer: None, writers: vec![w] });
    index.functions[0].registry_catalog = crate::ownership::catalog_digest(index.functions.iter()).map(Box::new);
    matrix(&index, &[
        ("missing check", |i| i.functions[0].registry_checks.clear()),
        ("substituted check cell", |i| i.functions[0].registry_checks[0].cell = 0x5000),
        ("unbound writer", |i| i.functions[0].registry_checks[0].writers.clear()),
        ("wrong registry base", |i| evidence(i).writer_accounting.as_mut().expect("field").field.base = FieldBase::GlobalBase(0x5000)),
        ("missing callback store", |i| i.functions[1].callback_stores.clear()),
        ("forged callback target", |i| {
            let CallbackStore::Write { target, .. } = &mut i.functions[1].callback_stores[0] else { unreachable!() };
            *target = Pc(0, 0x1300);
        }),
        ("disjoint row acquires write", |i| {
            let row = &mut i.functions[3];
            row.direct_globals.writes.insert(0, GlobalSpan::ExactRange { start: 0x4000, end: 0x4008 });
            row.transitive_globals.clone_from(&row.direct_globals);
        }),
    ], &[("--function", "reader")])
}

#[test]
fn immutable_installation_barrier_and_method_coordinates() -> Result {
    let mut index = fixture(&["owner", "ctor", "barrier", "method"]);
    let (owner, ctor, barrier, target) = (index.functions[0].entry, index.functions[1].entry,
        index.functions[2].entry, index.functions[3].entry);
    let header = &mut index.header.semantic_contract;
    header.assumptions.vptr_immutable_post_ctor = true;
    header.immutable_vtables.push(0x4000);
    index.objects.push(ObjectName { base: 0x4000, name: "Class".into(), provenance: Some(crate::ObjectProvenance::Rtti), ..Default::default() });
    let installation = stamp(ctor);
    let proof = VptrPreservation { constructor_call: (0, owner), barrier_call: (1, Pc(0, owner.1+4)), installation, across: barrier };
    let mut s = site(Pc(0, owner.1+8), target, "vptr_immutable_post_ctor", IndirectEvidence {
        vptr_immutable_post_ctor: Some(proof), slot: Some(DispatchSlot { offset: 8, vptr: Some(0) }),
        writers: vec![writer(ctor, target, 0x4008)], ..Default::default() });
    s.block = Some(2);
    let row = &mut index.functions[0];
    row.blocks = 4;
    call(row, 0, owner, ctor);
    call(row, 1, proof.barrier_call.1, barrier);
    row.indirect_sites = Some(vec![s]);
    row.transitive_globals = GlobalFootprint::unknown();
    index.functions[1].receiver_stamps.push(installation);
    index.functions[1].inputs.push(1);
    index.functions[1].input_types.insert(1, "ptr -> S0".into());
    index.functions[3].method_slots.push((0x4000, 1));
    matrix(&index, &[
        ("wrong slot", |i| evidence(i).slot.as_mut().expect("slot").offset = 0),
        ("wrong writer base", |i| evidence(i).writers[0].base = 0x4010),
        ("wrong constructor table", |i| i.functions[1].receiver_stamps[0].table = 0x4100),
        ("wrong method slot", |i| i.functions[3].method_slots[0].1 = 2),
        ("barrier aliases constructor", |i| evidence(i).vptr_immutable_post_ctor.as_mut().expect("proof").barrier_call.0 = 0),
        ("barrier no longer leaf", |i| i.functions[2].method_slots.push((0x4000, 2))),
    ], &[("--function", "owner")])
}

fn numeric() -> Index {
    let mut index = fixture(&["value", "caller"]);
    index.header.semantic_contract = SemanticContract::new(&"a".repeat(40), "gba", arch_gba::AAPCS.name, Default::default());
    let fact = RegisterFact::new(0, AbsVal::constant(ir_core::ast::Width::B32, 7)).expect("scalar");
    let row = &mut index.functions[0];
    row.inputs.push(0);
    row.returns.push(fact);
    row.return_range = Some(crate::ReturnRange { registers: vec![fact], link_mode: None });
    row.caller_arguments.push(crate::CallerArgument { register: 0, sites: 1, value: Some(fact), constants: vec![7],
        origins: vec![], origins_truncated: false, constants_truncated: false, nonconstant_sites: 0 });
    for i in 0..2 {
        row.accesses.push(Access { site: Some((0,i)), width: 32, address_bits: 32, base: 0x2000, write: true,
            arithmetic: "native".into(), ..Default::default() });
        row.field_deps.push(FieldDep { write: FieldRef::Global(i), read: None, effect: Mutation::ConstWrite, amount: 7 });
    }
    row.direct_globals.writes.push(GlobalSpan::ExactRange { start: 0x2000, end: 0x2004 });
    row.transitive_globals.clone_from(&row.direct_globals);
    let target = row.entry;
    let caller = &mut index.functions[1];
    caller.transitive_globals.writes.push(GlobalSpan::ExactRange { start: 0x2000, end: 0x2004 });
    caller.call_observations.push((0,target,0,Some(fact)));
    call(caller, 0, caller.entry, target);
    caller.calls[0].args.push(crate::CallSiteArg { register: 0, value: crate::CallArgValue::Const { v: 7 } });
    let roots = BTreeMap::from([(caller.entry.into(), caller.name.clone())]);
    crate::numeric::join(&mut index.functions, &arch_gba::AAPCS, &roots, None, true,
        (&ir_passes::ReadOnlyImage::new(&[]).expect("empty image"), None), Default::default());
    assert!(index.functions[0].caller_ranges.as_ref().expect("observed").callers_closed);
    index.objects.push(ObjectName { base: 0x2000, size: 4, name: "Counter".into(), ..Default::default() });
    index.annotations.functions.push(FunctionAnnotation { address: target, name: "Update".into() });
    index
}

const BODY: &[Query] = &[("--function", "Update"), ("--symbol", "value"), ("--address", "0x1000")];
const FIELD: &[Query] = &[("--field-deps", "Counter"), ("--field-deps", "0x2000")];
// Object views currently use the session's full-archive fallback.
const OBJECT: &[Query] = &[("--layout", "Counter"), ("--field-accesses", "Counter"), ("--touches", "Counter"),
    ("--global-struct", "Counter"), ("--who-touches", "Counter")];

#[test]
fn scalar_coverage_field_and_footprint_rows() -> Result {
    let queries = [BODY, FIELD, OBJECT].concat();
    matrix(&numeric(), &[
        ("callers reopened", |i| i.functions[0].caller_ranges.as_mut().expect("ranges").callers_closed = false),
        ("internal claimed root", |i| i.functions[0].entry_coverage = Some(crate::EntryCoverage::Root)),
        ("missing loader witness", |i| i.functions[0].entry_witness = None),
        ("return disagrees", |i| i.functions[0].return_range.as_mut().expect("range").registers[0] =
            RegisterFact::new(0, AbsVal::constant(ir_core::ast::Width::B32, 8)).expect("scalar")),
        ("dropped second store dependency", |i| i.functions[0].field_deps.truncate(1)),
        ("reordered stores", |i| i.functions[0].field_deps.swap(0,1)),
        ("missing direct writes", |i| i.functions[0].direct_globals.writes.clear()),
        ("missing transitive writes", |i| i.functions[0].transitive_globals.writes.clear()),
    ], &queries)
}

const NO_DEPS: Case = ("dropped all store dependencies", |i| i.functions[0].field_deps.clear());
const BAD_OBJECT: Case = ("overflowing object", |i| i.objects[0].size = u64::MAX);
const BAD_ROOT: Case = ("root claimed internal", |i| i.functions[1].entry_coverage = Some(crate::EntryCoverage::Internal));
const BAD_ANNOTATION: Case = ("duplicate annotation", |i| i.annotations.functions.push(i.annotations.functions[0].clone()));
const BAD_CLOSED: Case = ("forged closed argument", |i| i.functions[0].caller_ranges.as_mut().expect("ranges").registers[0] =
    RegisterFact::new(0, AbsVal::constant(ir_core::ast::Width::B32, 8)).expect("scalar"));

#[test]
fn full_object_views_validate_directory_and_rows() -> Result {
    matrix(&numeric(), &[BAD_OBJECT, BAD_ANNOTATION, BAD_CLOSED, BAD_ROOT, NO_DEPS], OBJECT)
}

#[test]
fn section_split_pointer_exposes_an_otherwise_closed_helper() -> Result {
    let abi = &arch_x86::SYSV;
    let mut index = fixture(&["helper","root"]);
    index.header.semantic_contract = SemanticContract::new(&"a".repeat(40),"x86",abi.name,Default::default());
    let reg = abi.args[0].0;
    let fact = RegisterFact::new(reg,AbsVal::constant(ir_core::ast::Width::B64,7)).expect("scalar");
    let helper = &mut index.functions[0];
    helper.entry = Pc(arch_x86::LONG.0,0x401140);
    helper.inputs.push(reg);
    helper.caller_arguments.push(crate::CallerArgument { register:reg,sites:1,value:Some(fact),constants:vec![7],
        origins:vec![],origins_truncated:false,constants_truncated:false,nonconstant_sites:0 });
    let target = helper.entry;
    let root = &mut index.functions[1];
    root.entry = Pc(arch_x86::LONG.0,0x401200);
    call(root,0,root.entry,target);
    root.call_observations.push((0,target,reg,Some(fact)));
    root.calls[0].args.push(crate::CallSiteArg { register:reg,value:crate::CallArgValue::Const { v:7 } });
    let roots = BTreeMap::from([(root.entry.into(),"root".into())]);
    let bytes = target.1.to_le_bytes();
    for gap in [0,1] {
        let spans = [(0x402000,&bytes[..3]),(0x402003,&bytes[3..4]),(0x402004+gap,&bytes[4..])];
        let image = ir_passes::ReadOnlyImage::new(&spans)?;
        assert!(image.read(0x402000,ir_core::ast::Access { width:ir_core::ast::Width::B64,
            endian:ir_core::ast::Endian::Little,align:1 }).is_none());
        crate::numeric::join(&mut index.functions,abi,&roots,None,true,(&image,None),Default::default());
        let helper = &index.functions[0];
        let expected = if gap == 0 { crate::EntryCoverage::AddressTaken } else { crate::EntryCoverage::Internal };
        assert_eq!(helper.entry_coverage,Some(expected));
        assert_eq!(helper.caller_ranges.as_ref().expect("observed").callers_closed,gap != 0);
        sparse_function(&index,"helper",2)?;
    }
    Ok(())
}

#[test]
fn sparse_numeric_exposures_include_unrelated_bodies() -> Result {
    let mut index = numeric();
    index.functions.extend((0..32).map(|i| FunctionSummary { entry:Pc(0,0x3000+i*4),..Default::default() }));
    let roots = BTreeMap::from([(index.functions[1].entry.into(),"caller".into())]);
    let join = |index:&mut Index| crate::numeric::join(&mut index.functions,&arch_gba::AAPCS,&roots,None,true,
        (&ir_passes::ReadOnlyImage::new(&[]).expect("empty image"),None),Default::default());
    join(&mut index);
    let reference = crate::DataRef { addr:0x1000,source:None };
    matrix(&index,&[
        ("address taken by caller",|i| i.functions[1].data_refs.push(crate::DataRef { addr:0x1000,source:None })),
        ("address taken outside caller cone",|i| i.functions[29].data_refs.push(crate::DataRef { addr:0x1000,source:None })),
    ],&[("--function","Update")])?;
    index.functions[29].data_refs.push(reference);
    join(&mut index);
    assert_eq!(index.functions[0].entry_coverage,Some(crate::EntryCoverage::AddressTaken));
    assert!(!index.functions[0].caller_ranges.as_ref().expect("observed").callers_closed);
    sparse_function(&index,"Update",2)
}

#[test]
fn sparse_dependency_plans_bind_to_the_validated_source() -> Result {
    let mut index = numeric();
    // Unrelated bodies must never be needed for a one-caller numeric join.
    index.functions.extend((0..32).map(|i| FunctionSummary { entry: Pc(0,0x3000+i*4), ..Default::default() }));
    let roots = BTreeMap::from([(index.functions[1].entry.into(), "caller".to_string())]);
    crate::numeric::join(&mut index.functions, &arch_gba::AAPCS, &roots, None, true,
        (&ir_passes::ReadOnlyImage::new(&[]).expect("empty image"), None), Default::default());
    // Jointly forged source and cache: full admission and any targeted
    // decode of the writer must reject it. An empty plan reads no writer.
    matrix(&index, &[NO_DEPS], BODY)?;
    let dir = tempfile::tempdir()?;
    let source = dir.path().join("archive");
    let cache = dir.path().join("cache");
    let bytes = archive(&index)?;
    std::fs::write(&source, &bytes)?;
    WorkspaceSession::write_query_cache(&source, &cache)?;
    for (flag, value, count) in [("--function", "Update", 2), ("--function", "caller", 2),
        ("--field-deps", "Counter", 1), ("--field-deps", "0x3000", 0)] {
        let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
        let mut expected = Vec::new();
        index.query(flag, Some(value), &mut expected)?;
        let mut actual = Vec::new();
        session.query(flag, Some(value), &mut actual)?;
        assert_eq!(actual, expected);
        let crate::session::Backing::Seekable(snapshot) = session.backing else { unreachable!() };
        assert!(snapshot.full.is_none());
        assert_eq!(snapshot.decoded.len(), count, "{flag} {value}");
    }
    // With an intact archive, dropping all links and repairing both QIDX
    // checksums must still fail before rendering even an empty plan.
    (NO_DEPS.1)(&mut index);
    write_snapshot(index, digest(&bytes), &mut File::create(&cache)?)?;
    let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
    for &(flag, value) in FIELD {
        let mut out = Vec::new();
        let err = session.query(flag, Some(value), &mut out).expect_err("uncertified empty plan");
        assert!(err.contains("source archive") && out.is_empty(), "{err}");
    }
    Ok(())
}

#[test]
fn dependency_selector_requires_valid_object_extents() -> Result { matrix(&numeric(), &[BAD_OBJECT], FIELD) }

#[test]
fn function_selector_requires_unique_annotations() -> Result {
    matrix(&numeric(), &[BAD_ANNOTATION], &[BODY, &[("--list-functions", "")]].concat())
}

#[test]
fn numeric_catalog_binds_closed_arguments_and_loader_roots() -> Result {
    matrix(&numeric(), &[
        BAD_CLOSED,
        ("coordinated argument and range substitution", |i| {
            let fact = RegisterFact::new(0, AbsVal::constant(ir_core::ast::Width::B32, 8)).expect("scalar");
            let row = &mut i.functions[0];
            row.caller_ranges.as_mut().expect("ranges").registers[0] = fact;
            row.caller_arguments[0].value = Some(fact);
            row.caller_arguments[0].constants[0] = 8;
        }),
        ("inflated site count", |i| i.functions[0].caller_ranges.as_mut().expect("ranges").sites += 1),
        ("unobserved argument lane", |i| {
            let ranges = i.functions[0].caller_ranges.as_mut().expect("ranges");
            ranges.registers.push(RegisterFact { register: 1, ..ranges.registers[0] });
        }),
        ("nonargument register", |i| i.functions[0].caller_ranges.as_mut().expect("ranges").registers[0].register = 4),
    ], BODY)?;
    matrix(&numeric(), &[BAD_ROOT, ("lost callee write", |i| i.functions[1].transitive_globals.writes.clear())],
        &[("--function", "caller")])
}
