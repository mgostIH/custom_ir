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
        query_digest: index.query_digest(1)? })?;
    for data in &index.objects { emit(Record::Object { data })?; }
    for data in &index.functions { emit(Record::Function { data })?; }
    if !index.linked_dispatch.is_empty() {
        emit(Record::LinkedDispatch { tables: index.linked_dispatch.as_slice(), entries: index.linked_dispatch_entries.as_slice() })?;
    }
    if let Some(exports) = &index.exports {
        emit(Record::Exports { image: exports.image, symbols: exports.symbols.len(), tables: exports.tables.as_slice() })?;
        for data in &exports.symbols { emit(Record::Export { data })?; }
    }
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

#[test]
fn escaped_record_kinds_work_in_seekable_queries() -> Result {
    let mut index = fixture(&["reader"]);
    split_elf(&mut index);
    index.functions[0].diagnostics.push(crate::STATIC_ONLY_READS.into());
    let raw = String::from_utf8(archive(&index)?)?.replace(r#""kind":"function""#, r#""kind":"funct\u0069on""#);
    assert!(raw.contains(r#""kind":"funct\u0069on""#));
    let temp = tempfile::tempdir()?;
    let source = temp.path().join("archive");
    let cache = temp.path().join("cache");
    std::fs::write(&source, &raw)?;
    let full = Index::read(raw.as_bytes())?;
    WorkspaceSession::write_query_cache(&source, &cache)?;
    let mut session = WorkspaceSession::open_with_cache(&source, &cache)?;
    let (mut expected, mut actual) = (Vec::new(), Vec::new());
    full.query("--function", Some("reader"), &mut expected)?;
    session.query("--function", Some("reader"), &mut actual)?;
    assert_eq!(actual, expected);
    Ok(())
}

fn split_elf(index: &mut Index) {
    let c = &mut index.header.semantic_contract;
    c.placement = crate::ImagePlacement::Elf64 { mode: crate::ElfPlacement::Fixed, load_base: 0,
        relro: crate::RelroModel::ProtectedFullPages, pltgot: crate::PltGotModel::BoundPltMutableResolverSlots };
    c.execution_mode = c.placement.execution_mode();
    c.admission = crate::ImageAdmission::from_ranges(
        &[ir_analysis::project::CodeRange { context: 0, start: 0x1000, end: 0x1100 }],
        &[(0x4000, &[1,2]), (0x5000, &[3,4])]).with_eval_readonly(&[(0x4000, &[1,2])]);
}

#[test]
fn elf_numeric_image_is_bound_in_both_archive_and_directory() -> Result {
    let mut index = fixture(&["reader"]);
    split_elf(&mut index);
    matrix(&index, &[
        ("numeric substitution", |i| i.header.semantic_contract.admission.eval_readonly_sha256 = Some([7;32])),
        ("dispatch substitution", |i| i.header.semantic_contract.admission.readonly_sha256 = Some([8;32])),
        ("empty numeric", |i| i.header.semantic_contract.admission.eval_readonly_sha256 = None),
        ("missing binding", |i| i.header.semantic_contract.admission.elf_views_sha256 = None),
        ("dispatch as concrete", |i| {
            let a = &mut i.header.semantic_contract.admission;
            a.eval_readonly_sha256 = a.readonly_sha256;
        }),
        ("non-ELF", |i| {
            let c = &mut i.header.semantic_contract;
            c.placement = crate::ImagePlacement::Unmapped;
            c.execution_mode = c.placement.execution_mode();
        }),
    ], &[("--function", "reader"), ("--list-functions", "")])
}

#[test]
fn static_only_rows_cannot_certify_registers_or_semantic_exports() -> Result {
    use ir_analysis::effects::ExportSummary;
    let mut index = fixture(&["reader", "leaf"]);
    split_elf(&mut index);
    let (entry, target) = (index.functions[0].entry, index.functions[1].entry);
    let row = &mut index.functions[0];
    row.diagnostics.push(crate::STATIC_ONLY_READS.into());
    call(row, 0, entry, target);
    row.transitive_globals = GlobalFootprint::unknown();
    index.functions[1].diagnostics.push(crate::STATIC_ONLY_READS.into());
    // Opaque globals normally stop sparse decoding at the caller. Even a
    // rebuilt, certified directory cannot hide the marked direct dependency.
    matrix(&index, &[
        ("stripped caller marker", |i| i.functions[0].diagnostics.clear()),
        ("stripped caller with constant", |i| {
            i.functions[0].diagnostics.clear();
            i.functions[0].calls[0].args.push(crate::CallSiteArg { register:1, value:crate::CallArgValue::Const { v:7 } });
        }),
        ("unsourced call", |i| {
            i.functions[0].diagnostics.clear();
            i.functions[0].calls.clear();
            i.functions[0].call_facts.direct[0].2 = None;
        }),
    ], &[("--function","reader"),("--function","leaf"),("--list-functions","")])?;
    index.exports = Some(crate::ExportTable { image: (0x1000,0x6000), tables:vec![], symbols:vec![crate::Export {
        name:Some("reader".into()), entry:Some(entry), ordinal:None, forward:None,
        summary:Some(ExportSummary::dispatch_only(&arch_x86::WIN64)),
    }] });
    matrix(&index, &[
        ("synthetic argument", |i| i.functions[0].calls[0].args.push(crate::CallSiteArg {
            register:1, value:crate::CallArgValue::Const { v:7 },
        })),
        ("spurious preservation", |i| i.functions[0].preserved.push(1)),
        ("spurious overwrite", |i| i.functions[0].must_write_regs.push(1)),
        ("semantic export", |i| {
            let (_, scheme) = ExportSummary::opaque_declared(&arch_x86::WIN64).import(&[]).expect("interface");
            i.exports.as_mut().expect("exports").symbols[0].summary = Some(ExportSummary::new(&Default::default(), &scheme));
        }),
    ], &[("--function","reader")])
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
fn compact_spans_retain_distinct_witnesses_and_reject_bad_lengths() -> Result {
    let mut index = fixture(&["setter"]);
    let row = &mut index.functions[0];
    for start in [0x4800, 0x4804, 0x480c] { store(row, start); }
    let bytes = archive(&index)?;
    let decoded = Index::read(bytes.as_slice())?;
    assert_eq!(decoded.functions[0].direct_globals, index.functions[0].direct_globals);
    sparse_function(&index, "setter", 1)?;
    matrix(&index, &[("missing overlapping witness", |i| {
        i.functions[0].direct_globals.writes.remove(1);
    })], &[("--function", "setter")])?;

    let mut encoded = serde_json::to_value(&index.functions[0])?;
    for words in [
        serde_json::json!([0, u64::MAX, 1]),
        serde_json::json!([0, u64::MAX - 1, 1, 0, 2, 1]),
        serde_json::json!([1, 32, 4, 2]),
        serde_json::json!(vec![3; GlobalFootprint::LIMIT + 1]),
    ] {
        encoded["direct_globals"][1] = words;
        assert!(serde_json::from_value::<FunctionSummary>(encoded.clone()).is_err());
    }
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
fn primary_and_structural_leaf_partition_roundtrip() -> Result {
    let mut index = receiver_index();
    let mut leaves = index.functions.split_off(1);
    let primary = &mut index.functions[0];
    primary.method_slots.push((0x4000, 0));
    primary.receiver_scopes[0].scan = crate::ReceiverScan::StructuralLeaf;
    primary.indirect_sites.as_mut().expect("dispatch")[0].evidence.receiver_scan =
        Some(crate::ReceiverScan::StructuralLeaf);
    primary.caller_dead.push(0);
    primary.entry_coverage = Some(crate::EntryCoverage::Root);
    let leaf = &mut leaves[0];
    leaf.merge_method_slots(&mut vec![(0x4100, 0), (0x4000, 1)], false);
    let source = leaf.entry;
    call(leaf, 0, source, primary.entry);
    leaf.transitive_globals = GlobalFootprint::unknown();
    crate::whole::append_partition(&mut index.functions, leaves, &arch_x86::WIN64);

    let mut bytes = vec![];
    index.write(&mut bytes)?;
    let decoded = Index::read(bytes.as_slice())?;
    assert_eq!(decoded.functions, index.functions);
    let rows = &decoded.functions;
    assert!(rows[0].caller_dead.is_empty());
    assert!(rows.iter().all(|r| r.entry_coverage.is_none() && r.unknown_callers));
    assert_eq!(decoded.slot_inventory(), [
        (0x4000, 0, rows[0].entry), (0x4000, 1, source), (0x4100, 0, source),
    ]);
    for name in ["reader", "target"] { sparse_function(&decoded, name, 1)?; }

    // Rebuild both files and all certificates after each mutation. A method
    // cannot cross the partition by taking the other owner's immutable slot.
    matrix(&decoded, &[
        ("leaf claims primary slot", |i| i.functions[1].method_slots[0].1 = 0),
        ("primary claims leaf slot", |i| i.functions[0].method_slots[0].1 = 1),
        ("primary coverage survived independent discovery", |i| {
            i.functions[0].entry_coverage = Some(crate::EntryCoverage::Root);
        }),
    ], &[("--function", "reader")])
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
        ("synthetically closed", |i| {
            split_elf(i);
            i.functions[0].diagnostics.push(crate::STATIC_ONLY_READS.into());
        }),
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
    let publication = Publication { cell: 0x5000, buffer_offset: None, writer: factory, store: factory, block: 0, instruction: 1, bits: 64 };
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
    f.accesses[0].site = Some((0, 1));
    f.field_deps.push(crate::FieldDep { write: crate::FieldRef::Global(0), read: None, effect: crate::Mutation::Computed, amount: 0 });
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
        ("substituted buffer slot", |i| i.functions[1].publication_stores[0].buffer_offset = Some(8)),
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
    ], &[("--function", "consumer")])?;

    // Unlike a direct cell, a cursor's footprint alone cannot preserve a
    // published buffer element. Bind the offset and require inspected uses.
    let f = &mut index.functions[1];
    let a = &mut f.accesses[0];
    a.cell = true;
    a.cell_width = Some(64);
    a.offset = 8;
    f.direct_globals = GlobalFootprint::unknown();
    f.transitive_globals = GlobalFootprint::unknown();
    f.publication_stores[0].buffer_offset = Some(8);
    let publication = f.publication_stores[0];
    let origin = &mut f.confined_return.as_mut().expect("proof").origin;
    let escape = origin.fresh_except_escaped_to.as_mut().expect("escape");
    escape.publications[0] = publication;
    for (use_, call) in f.checked_uses.iter_mut().zip(&mut escape.calls) {
        call.basis = Preservation::CheckedElementUses;
        use_.step = *call;
        use_.publications[0] = publication;
    }
    let origin = origin.clone();
    evidence(&mut index).fresh = Some(origin);
    let row = &mut index.functions[0];
    row.confined_loads[0] = row.indirect_sites.as_ref().expect("sites")[0].confined_load(reader).expect("buffer");
    let mut exported = index.clone();
    let mut summary = ir_analysis::effects::ExportSummary::opaque_declared(&arch_x86::WIN64);
    let returned = exported.functions[1].confined_return.as_ref().expect("return");
    let mut flow = ir_analysis::codeptr::flow::ExportFlow { entry: factory, vptr_immutable_post_ctor: false,
        stamps: vec![returned.stamps[0]], fresh: Some(returned.origin.clone()), extents: vec![] };
    flow.sync_preserved_slots();
    summary.flow = Some(Box::new(flow));
    exported.exports = Some(crate::ExportTable { image: (0x1000,0x6000), tables: vec![crate::DispatchTable {
        base: 0x4000, bits: 64, big_endian: false, targets: vec![target] }], symbols: vec![crate::Export {
            name: Some("make".into()), entry: Some(factory), ordinal: None, forward: None, summary: Some(summary) }] });
    matrix(&exported, &[
        ("missing exported publication", |i| i.functions[1].publication_stores.clear()),
        ("allocator masquerades as conditional", |i| exported_flow(i).vptr_immutable_post_ctor = true),
        ("exported buffer basis", |i| exported_flow(i).fresh.as_mut().expect("fresh").fresh_except_escaped_to.as_mut()
            .expect("escape").calls[0].basis = Preservation::DisjointGlobals),
    ], &[("--function", "factory"), ("--function", "nested")])?;
    matrix(&index, &[
        ("wrong captured slot", |i| i.functions[1].accesses[0].offset += 8),
        ("same source, different operation", |i| i.functions[1].accesses[0].site = Some((0, 2))),
        ("ambiguous cursor", |i| i.functions[1].accesses[0].places = 2),
        ("unchecked element", |i| i.functions[1].checked_uses[0].step.basis = Preservation::DisjointGlobals),
    ], &[("--function", "consumer")])
}

#[test]
fn callback_targets_require_their_supplying_calls() -> Result {
    use crate::ownership::{Actual, CallbackBasis, CallbackCheck, Payload};
    let mut index = fixture(&["reader", "caller", "setter", "callback", "unrelated"]);
    let (reader,caller,setter,target) = (index.functions[0].entry,index.functions[1].entry,index.functions[2].entry,index.functions[3].entry);
    let mut arg = Actual { caller, callee:reader, block:0, source:caller, formal:1, payload:Payload::Constant(target.1),
        conditions:Default::default(), tail:false };
    let mut s = site(reader,target,"callback_forwarded_by_known_callers",Default::default());
    s.origin = SiteOrigin::Param;
    let row = &mut index.functions[0];
    row.transitive_globals = GlobalFootprint::unknown();
    row.callback_checks.push(CallbackCheck::new(reader,&s,CallbackBasis::Forwarded(1),vec![arg]));
    row.indirect_sites = Some(vec![s]);
    let row = &mut index.functions[1];
    row.transitive_globals = GlobalFootprint::unknown();
    row.callback_actuals.push(arg);
    call(row,0,caller,reader);
    fn transfer(i: &mut Index) -> &mut IndirectRecord { &mut i.functions[0].indirect_sites.as_mut().expect("site")[0] }
    let mutations: &[Case] = &[
        ("no supplying call", |i| i.functions[1].call_facts.direct.clear()),
        ("no supplying operand", |i| i.functions[1].callback_actuals.clear()),
        ("duplicate operand on dependency", |i| { let a = i.functions[1].callback_actuals[0]; i.functions[1].callback_actuals.push(a); }),
        ("contradictory actual on dependency", |i| {
            let mut a = i.functions[1].callback_actuals[0];
            a.payload = Payload::Constant(0x1400);
            i.functions[1].callback_actuals.push(a);
        }),
        ("another formal", |i| i.functions[1].callback_actuals[0].formal = 9),
        ("unrelated payload", |i| i.functions[1].callback_actuals[0].payload = Payload::Constant(0x1400)),
        ("another target", |i| transfer(i).targets[0] = Pc(0,0x1400)),
        ("upgraded coverage", |i| transfer(i).completeness = Completeness::Exhaustive),
        ("missing derivation", |i| i.functions[0].callback_checks.clear()),
    ];
    matrix(&index,mutations,&[("--function","reader")])?;
    let field = FieldKey { base:FieldBase::Object(reader), byte_offset:16 };
    let w = FieldWriter { parameter:Some(2), ..writer(setter,target,16) };
    arg.callee = setter;
    arg.formal = 2;
    index.functions[2].callback_stores.push(CallbackStore::write(field,&w));
    let row = &mut index.functions[1];
    row.callback_actuals[0] = arg;
    row.call_facts.direct[0].1 = setter;
    row.calls[0].target = setter;
    let row = &mut index.functions[0];
    let s = &mut row.indirect_sites.as_mut().expect("site")[0];
    s.reason = Some("observed_mutable_callback_writers".into());
    s.origin = SiteOrigin::Field;
    s.evidence.writers.push(w);
    s.evidence.writer_accounting = Some(WriterAccounting { field, installation:None, coverage:WriterCoverage::OpaqueOrExternal });
    use crate::ownership::{Binding,Cursor,Grounding,Supply};
    use ir_analysis::codeptr::flow::Base;
    use ir_core::ast::RegId;
    let cursor = Cursor { base:Base::Entry(RegId(1)),offset:16 };
    let value = Cursor { base:Base::Static(0x6000),offset:0 };
    let path = |callee,block| Grounding { cursor,lane:0,steps:vec![Binding::Argument {
        call:Supply { caller,block,source:caller,callee,tail:false },formal:1,value }] };
    let basis = CallbackBasis::Grounded { reader:path(reader,1), writers:vec![path(setter,0)] };
    row.callback_checks[0] = CallbackCheck::new(reader,s,basis,vec![arg]);
    let mut bindings = Vec::new();
    row.callback_checks[0].bindings(reader,s,|b| bindings.push(b.clone()));
    index.functions[1].blocks = 2;
    call(&mut index.functions[1],1,caller,reader);
    for b in bindings {
        let row = index.functions.iter_mut().find(|r| r.entry == b.owner()).expect("origin");
        row.callback_bindings.push(b);
        row.callback_bindings.sort_unstable();
    }
    matrix(&index,mutations,&[("--function","reader")])?;
    matrix(&index,&[
        ("writer made literal", |i| evidence(i).writers[0].parameter = None),
        ("reader grounding removed", |i| { i.functions[1].callback_bindings.pop(); }),
        ("destination substituted", |i| {
            let Binding::Argument { value,.. } = &mut i.functions[1].callback_bindings[0] else { unreachable!() };
            value.base = Base::Static(0x6100);
        }),
        ("erased writer accounting", |i| { transfer(i).reason = None; evidence(i).writer_accounting = None; }),
        ("changed writer conditions", |i| evidence(i).writers[0].conditions.open_call_preservation = true),
        ("cleared store formal", |i| {
            let CallbackStore::Write { parameter,.. } = &mut i.functions[2].callback_stores[0] else { unreachable!() };
            *parameter = None;
        }),
    ],&[("--function","reader")])
}

#[test]
fn stack_and_layout_callbacks_keep_their_distinct_witnesses() -> Result {
    use crate::ownership::{CallbackBasis,CallbackCheck,Cursor,Grounding,Supply};
    use ir_analysis::codeptr::flow::Base;
    use ir_core::ast::RegId;
    for stack in [true,false] {
        let mut index = fixture(&["reader","installer","callback"]);
        let (reader,caller,target) = (index.functions[0].entry,index.functions[1].entry,index.functions[2].entry);
        let field = FieldKey { base:FieldBase::Object(reader),byte_offset:40 };
        let mut w = writer(caller,target,40);
        w.conditions.stack_frame = stack;
        let s = site(reader,target,"observed_mutable_callback_writers",IndirectEvidence {
            writer_accounting:Some(WriterAccounting { field,coverage:WriterCoverage::OpaqueOrExternal,installation:None }),
            conditions:w.conditions,writers:vec![w],..Default::default()
        });
        let basis = if stack {
            call(&mut index.functions[1],0,caller,reader);
            index.functions[1].transitive_globals = GlobalFootprint::unknown();
            CallbackBasis::StackArgument { offset:40,supplies:vec![Supply { caller,block:0,source:caller,callee:reader,tail:false }] }
        } else {
            for row in &mut index.functions[..2] {
                row.inputs.push(1);
                row.input_types.insert(1,"ptr -> S0".into());
                row.param_fields = [8,16,24].into_iter().enumerate().map(|(i,offset)| crate::ParamField {
                    site:(0,i as _),register:1,offset,width:64,write:false,source:None,type_hint:Some(crate::FieldType::Ptr),
                    guarded:false,guards:Vec::new(),arithmetic:crate::AddressArithmetic::Native }).collect();
            }
            CallbackBasis::Layout { register:1,contributors:vec![(caller,1)],signature:[24,16,8].map(|off| (off,64,Some(crate::FieldType::Ptr))),
                writers:vec![Grounding { cursor:Cursor { base:Base::Entry(RegId(1)),offset:40 },lane:0,steps:vec![] }] }
        };
        let check = CallbackCheck::new(reader,&s,basis,vec![]);
        check.bindings(reader,&s,|b| index.functions[usize::from(b.owner()!=reader)].callback_bindings.push(b.clone()));
        index.functions[0].callback_checks.push(check);
        index.functions[0].indirect_sites = Some(vec![s]);
        index.functions[0].transitive_globals = GlobalFootprint::unknown();
        index.functions[1].callback_stores.push(CallbackStore::write(field,&w));
        let cases: &[Case] = if stack { &[
            ("supplying call removed",|i| i.functions[1].call_facts.direct.clear()),
            ("stack offset unbound",|i| i.functions[1].callback_bindings.clear()),
        ] } else { &[
            ("contributor type changed",|i| i.functions[1].param_fields[0].type_hint = None),
            ("reader layout truncated",|i| i.functions[0].param_fields_truncated = true),
        ] };
        matrix(&index,cases,&[("--function","reader")])?;
    }
    Ok(())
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
    let mut index = fixture(&["owner", "ctor", "barrier", "method", "nested"]);
    let nested = index.functions[4].entry;
    let (owner, ctor, barrier, target) = (index.functions[0].entry, index.functions[1].entry,
        index.functions[2].entry, index.functions[3].entry);
    let header = &mut index.header.semantic_contract;
    header.assumptions.vptr_immutable_post_ctor = true;
    header.immutable_vtables.push(0x4000);
    index.objects.push(ObjectName { base: 0x4000, name: "Class".into(), provenance: Some(crate::ObjectProvenance::Rtti), ..Default::default() });
    let installation = stamp(ctor);
    let proof = VptrPreservation { origin_call: (0, owner), barrier: Some(((1, Pc(0, owner.1+4)), barrier)), installation, factory: None };
    let mut s = site(Pc(0, owner.1+8), target, "vptr_immutable_post_ctor", IndirectEvidence {
        vptr_immutable_post_ctor: Some(proof), slot: Some(DispatchSlot { offset: 8, vptr: Some(0) }),
        writers: vec![writer(ctor, target, 0x4008)], ..Default::default() });
    s.block = Some(2);
    let row = &mut index.functions[0];
    row.blocks = 4;
    use crate::ownership::{CounterStore, CounterValue, VptrCall};
    let update = CounterStore { block: 0, instruction: 0, source: barrier, bits: 32, value: CounterValue::Adjust(-1, Some(1)) };
    let mut trace = crate::VptrTrace::direct(owner, proof.barrier.expect("helper"));
    trace.push(VptrCall::Guard { owner: barrier, block: 0, instruction: 0, source: barrier, retire: 1, relative: 16, bits: 32 }).expect("guard");
    trace.push(VptrCall::Counter { owner: barrier, store: update, relative: 16, offset: 0, bits: 32 }).expect("update");
    trace.push(VptrCall::Virtual { owner:barrier,block:1,source:barrier,target:nested,table:0x4000,slot:2 }).expect("virtual");
    row.vptr_checks.push(crate::VptrCheck::new(owner, &s, proof.origin_call, trace));
    call(row, 0, owner, ctor);
    call(row, 1, Pc(0, owner.1+4), barrier);
    row.indirect_sites = Some(vec![s]);
    row.transitive_globals = GlobalFootprint::unknown();
    index.functions[1].receiver_stamps.push(installation);
    index.functions[1].receiver_stores.push(FreshStore { block: 0, instruction: 0, source: ctor, table: 0x4000, receiver_offset: 0 });
    index.functions[1].inputs.push(1);
    index.functions[1].input_types.insert(1, "ptr -> S0".into());
    index.functions[2].blocks = 2;
    index.functions[2].ops = 2;
    index.functions[2].counter_stores.push(update);
    let mut dispatch = site(barrier,nested,"",Default::default());
    dispatch.block = Some(1);
    dispatch.reason = None;
    dispatch.targets.clear();
    dispatch.completeness = Completeness::Open;
    index.functions[2].indirect_sites = Some(vec![dispatch]);
    index.functions[2].transitive_globals = GlobalFootprint::unknown();
    index.functions[4].method_slots.push((0x4000,2));
    index.functions[3].method_slots.push((0x4000, 1));
    matrix(&index, &[
        ("wrong slot", |i| evidence(i).slot.as_mut().expect("slot").offset = 0),
        ("wrong writer base", |i| evidence(i).writers[0].base = 0x4010),
        ("wrong constructor table", |i| i.functions[1].receiver_stamps[0].table = 0x4100),
        ("static-only installation owner", |i| {
            split_elf(i);
            i.functions[0].diagnostics.push(crate::STATIC_ONLY_READS.into());
        }),
        ("wrong method slot", |i| i.functions[3].method_slots[0].1 = 2),
        ("barrier aliases constructor", |i| evidence(i).vptr_immutable_post_ctor.as_mut().expect("proof").origin_call.0 = 1),
        ("real barrier deleted", |i| evidence(i).vptr_immutable_post_ctor.as_mut().expect("proof").barrier = None),
        ("retirement guard deleted", |i| i.functions[2].counter_stores.clear()),
        ("duplicate counter on dependency", |i| { let s = i.functions[2].counter_stores[0]; i.functions[2].counter_stores.push(s); }),
        ("constant exceeds its counter width", |i| {
            let s = i.functions[2].counter_stores[0];
            i.functions[2].counter_stores.push(CounterStore { instruction:1, bits:8, value:CounterValue::Constant(256), ..s });
        }),
        ("retirement counter substituted", |i| i.functions[2].counter_stores[0].value = CounterValue::Adjust(1, None)),
        ("wrong installation operation", |i| evidence(i).writers[0].instruction = 1),
        ("constructor membership incomplete", |i| i.functions[1].method_slots_truncated = true),
        ("unbound factory", |i| evidence(i).vptr_immutable_post_ctor.as_mut().expect("proof").factory = Some(Pc(0, 7))),
        ("barrier may retire receiver", |i| i.functions[2].method_slots.push((0x4000, 0))),
        ("nested reserved method",|i| i.functions[4].method_slots.push((0x4100,0))),
        ("nested host observer",|i| i.functions[4].effects.arch_host_observer = true),
        ("nested incomplete inventory",|i| i.functions[4].method_slots_truncated = true),
        ("unbound proof on dependency", |i| {
            let proof = i.functions[0].vptr_checks[0].clone();
            i.functions[4].vptr_checks.push(proof);
        }),
    ], &[("--function", "owner")])?;
    let row = &mut index.functions[4];
    row.data_refs.extend((0x4100..0x4104).map(|addr| crate::DataRef { addr,source:Some(nested) }));
    row.diagnostics.push(String::new());
    row.diagnostics[0] = "x".repeat(crate::MAX_RECORD_BYTES - crate::record_bytes(row).expect("row"));
    let mut bytes = vec![];
    index.write(&mut bytes)?;
    let decoded = Index::read(bytes.as_slice())?;
    assert!(decoded.functions[4].data_refs_truncated);
    assert_eq!(decoded.functions[4].method_slots,[(0x4000,2)]);
    Ok(())
}

fn exported_flow(i: &mut Index) -> &mut ir_analysis::codeptr::flow::ExportFlow {
    i.exports.as_mut().expect("exports").symbols[0].summary.as_mut().expect("summary").flow.as_mut().expect("flow")
}

#[test]
fn conditional_exports_require_the_returning_function_and_exact_installation() -> Result {
    use crate::ownership::{FactoryCheck, VptrCall, VptrTrace};
    let mut index = fixture(&["make", "ctor", "method", "other"]);
    let (make, ctor, method) = (index.functions[0].entry, index.functions[1].entry, index.functions[2].entry);
    let header = &mut index.header.semantic_contract;
    header.assumptions.vptr_immutable_post_ctor = true;
    header.immutable_vtables.push(0x4000);
    index.objects.push(ObjectName { base: 0x4000, name: "Class".into(), provenance: Some(crate::ObjectProvenance::Rtti), ..Default::default() });
    let installation = stamp(ctor);
    let returned = Stamp { returned:true, register:0, open_call_preservation:true, ..installation };
    let mut trace = VptrTrace::default();
    trace.push(VptrCall::Return { owner:make, exit:1, block:0, source:make, target:ctor, tail:false }).expect("trace");
    let proof = FactoryCheck::new(make, returned, 0, 0, trace);
    let row = &mut index.functions[0];
    row.blocks = 2;
    call(row, 0, make, ctor);
    row.transitive_globals = GlobalFootprint::unknown();
    index.functions[1].receiver_stores.push(proof.store);
    index.functions[1].receiver_stamps.push(installation);
    index.functions[1].inputs.push(1);
    index.functions[1].input_types.insert(1, "ptr -> S0".into());
    index.functions[0].factory_check = Some(Box::new(proof));
    index.functions[2].method_slots.push((0x4000,0));
    let (_,scheme) = ir_analysis::effects::ExportSummary::opaque_declared(&arch_x86::WIN64).import(&[])?;
    let mut summary = ir_analysis::effects::ExportSummary::new(&Default::default(), &scheme);
    summary.flow = Some(Box::new(ir_analysis::codeptr::flow::ExportFlow { entry:make, vptr_immutable_post_ctor:true,
        stamps:vec![returned], fresh:None, extents:vec![] }));
    index.exports = Some(crate::ExportTable { image:(0x1000,0x6000), tables:vec![crate::DispatchTable {
        base:0x4000, bits:64, big_endian:false, targets:vec![method] }], symbols:vec![crate::Export {
            name:Some("make".into()), entry:Some(make), ordinal:None, forward:None, summary:Some(summary) }] });
    matrix(&index, &[
        ("relabelled conditional return", |i| exported_flow(i).vptr_immutable_post_ctor = false),
        ("no factory witness", |i| i.functions[0].factory_check = None),
        ("static-only factory", |i| {
            split_elf(i);
            i.functions[0].diagnostics.push(crate::STATIC_ONLY_READS.into());
            let summary = i.exports.as_mut().expect("table").symbols[0].summary.as_mut().expect("summary");
            let mut opaque = ir_analysis::effects::ExportSummary::dispatch_only(&arch_x86::WIN64);
            opaque.flow = summary.flow.take();
            *summary = opaque;
        }),
        ("substituted export", |i| {
            let other = i.functions[3].entry;
            i.exports.as_mut().expect("table").symbols[0].entry = Some(other);
            exported_flow(i).entry = other;
        }),
        ("wrong returning register", |i| exported_flow(i).stamps[0].register = 1),
        ("wrong method", |i| i.exports.as_mut().expect("table").tables[0].targets[0] = i.functions[3].entry),
        ("missing constructor instruction", |i| i.functions[1].receiver_stores.clear()),
    ], &[("--function","make"),("--function","other")])?;
    let other = index.functions[3].entry;
    index.exports.as_mut().expect("exports").tables[0].targets.extend([other, method]);
    index.functions[3].method_slots.push((0x4000,1));
    let row = &mut index.functions[2];
    row.method_slots.push((0x4000,2));
    row.data_refs.extend((0x4100..0x4104).map(|addr| crate::DataRef { addr,source:Some(method) }));
    row.diagnostics.push(String::new());
    row.diagnostics[0] = "x".repeat(crate::MAX_RECORD_BYTES - crate::record_bytes(row).expect("row"));
    let mut bytes = vec![];
    index.write(&mut bytes)?;
    let decoded = Index::read(bytes.as_slice())?;
    assert!(decoded.functions[2].data_refs_truncated);
    assert_eq!(decoded.functions[2].method_slots,[(0x4000,0),(0x4000,2)]);
    Ok(())
}

#[test]
fn linked_factory_observations_cannot_change_premises() -> Result {
    let mut index = fixture(&["caller","helper","tail"]);
    let caller = index.functions[0].entry;
    let helper = index.functions[1].entry;
    let tail = index.functions[2].entry;
    let binding = Pc(0,0x1500);
    let target = Pc(0,0x8400);
    let stamp = Stamp { register:0, returned:true, open_call_preservation:true, table:0x8800, ..stamp(Pc(0,0x8200)) };
    let link = crate::LinkedStamp { binding, vptr_immutable_post_ctor:true, entry:Pc(0,0x8100), stamp };
    let contract = &mut index.header.semantic_contract;
    contract.assumptions.vptr_immutable_post_ctor = true;
    contract.linked_exports.push(crate::whole::LinkedLibrary { name:"library".into(), declared:false,
        sha1:"b".repeat(40), exports_sha256:"c".repeat(64), bound:1,
        placement:ir_analysis::effects::Placement { start:0, end:0x1000, window:0x8000 } });
    contract.conditional_imports.push(link);
    index.objects.push(ObjectName { base:binding.1, size:0, name:"library!factory".into(), provenance:Some(crate::ObjectProvenance::PeImport) });
    index.linked_dispatch.push(crate::DispatchTable { base:stamp.table, bits:64, big_endian:false, targets:vec![target] });
    index.linked_dispatch_entries.push(target);
    let mut s = site(Pc(0,0x1008),target,"linked_factory_vptr_immutable_post_ctor",IndirectEvidence {
        slot:Some(DispatchSlot { offset:0, vptr:Some(0) }), linked_exports:vec![link],
        conditions:CodePtrConditions { linked_library:true, open_call_preservation:true, ..Default::default() }, ..Default::default() });
    s.block = Some(2);
    let row = &mut index.functions[0];
    row.blocks = 3;
    row.linked_library = true;
    row.transitive_globals = GlobalFootprint::unknown();
    call(row,0,caller,binding);
    call(row,1,Pc(0,caller.1+4),helper);
    let mut trace = crate::VptrTrace::direct(caller,((1,Pc(0,caller.1+4)),helper));
    trace.push(crate::ownership::VptrCall::Direct { owner:helper,block:0,source:helper,target:tail,tail:true,
        receiver:Some(0),table:None }).expect("tail");
    row.vptr_checks.push(crate::VptrCheck::new(caller,&s,(0,caller),trace));
    row.indirect_sites = Some(vec![s]);
    index.functions[1].returning_tails.push((0,helper,tail));
    fn transfer(i: &mut Index) -> &mut IndirectRecord { &mut i.functions[0].indirect_sites.as_mut().expect("sites")[0] }
    matrix(&index, &[
        ("downgraded stamp", |i| { evidence(i).linked_exports[0].vptr_immutable_post_ctor = false; transfer(i).reason = None; }),
        ("conditional with ordinary reason", |i| transfer(i).reason = None),
        ("static-only imported installation owner", |i| {
            split_elf(i);
            i.functions[0].diagnostics.push(crate::STATIC_ONLY_READS.into());
        }),
        ("conditional closure", |i| transfer(i).completeness = Completeness::Exhaustive),
        ("unbound import", |i| i.header.semantic_contract.conditional_imports.clear()),
        ("alternate export", |i| evidence(i).linked_exports[0].entry.1 += 1),
        ("no binding call", |i| i.functions[0].call_facts.direct.clear()),
        ("tail evidence omitted", |i| i.functions[1].returning_tails.clear()),
        ("another target", |i| transfer(i).targets.push(Pc(0,0x8440))),
    ], &[("--function","caller")])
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
        // Every loader witness and the catalog digest still agree. Only
        // the newly bound split image rules out exhaustive pointer coverage.
        matrix(&index, &[("split views with intact coverage", split_elf)],
            &[("--function","helper"), ("--function","root"), ("--list-functions","")])?;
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
