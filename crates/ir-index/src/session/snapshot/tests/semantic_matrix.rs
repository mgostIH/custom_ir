//! Both files describe the *same* altered evidence. Only semantic checks,
//! not stale query certificates or archive/cache checksums, can reject it.
use crate::{IndirectReason, ReadAuthority};
use super::*;
use crate::{Access, CallEdge, CodePtrConditions, Completeness, DispatchSlot, EdgeKind, FieldBase, FieldDep,
    FieldKey, FieldRef, FieldWriter, FreshStore, GlobalFootprint, GlobalRegion, GlobalSpan, IndirectEvidence,
    IndirectRecord, Mutation, Pc, Record, RegisterFact, SemanticContract, SiteKind, SiteOrigin, WriterAccounting,
    WriterCoverage, ownership::{CallbackStore, CheckedUses, ConfinedReturn, RegistryCheck}};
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
    for (name, entry) in &index.function_aliases { emit(Record::FunctionAlias { name, entry: *entry })?; }
    for data in &index.functions { emit(Record::Function { data })?; }
    if !index.linked_dispatch.is_empty() {
        emit(Record::LinkedDispatch { tables: index.linked_dispatch.as_slice(), entries: index.linked_dispatch_entries.as_slice() })?;
    }
    if let Some(exports) = &index.exports {
        emit(Record::Exports { image: exports.image, summaries_included: exports.summaries_included,
            symbols: exports.symbols.len(), tables: exports.tables.as_slice() })?;
        for data in &exports.symbols { emit(Record::Export { data })?; }
    }
    emit(Record::End { objects: index.objects.len(), functions: index.functions.len() })?;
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
    index.functions = names.iter().enumerate().map(|(i,name)| {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = Pc(0, 0x1000 + i as u64 * 0x100);
        fixture.edit_identity().name = (*name).into();
        fixture.edit_identity().blocks = 1;
        fixture.edit_identity().ops = 3;
        fixture
    }).collect();
    index
}

#[test]
fn names_only_exports_cannot_smuggle_link_evidence() -> Result {
    let mut index = fixture(&["body"]);
    let entry = index.functions[0].entry;
    index.function_aliases.push(("local".into(), entry));
    let mut table = crate::ExportTable {
        image: (0x1000, 0x6000), summaries_included: false, tables: vec![],
        symbols: vec![crate::Export { name: Some("public".into()), entry: Some(entry),
            ordinal: None, forward: None, summary: None }],
    };
    let names = table.fingerprint()?;
    table.summaries_included = true;
    assert_ne!(names, table.fingerprint()?);
    table.summaries_included = false;
    index.exports = Some(table);
    matrix(&index, &[
        ("hidden summary", |i| i.exports.as_mut().expect("exports").symbols[0].summary =
            Some(ir_analysis::effects::ExportSummary::dispatch_only(&arch_common::abi::WIN64))),
        ("hidden table", |i| i.exports.as_mut().expect("exports").tables.push(crate::DispatchTable {
            base: 0x4000, bits: 64, big_endian: false, targets: vec![i.functions[0].entry],
        })),
        ("duplicate alias", |i| i.function_aliases.push(i.function_aliases[0].clone())),
        ("empty alias", |i| i.function_aliases[0].0.clear()),
        ("blank alias", |i| i.function_aliases[0].0 = " \t".into()),
        ("invalid context", |i| i.function_aliases[0].1 = Pc(99, 0x1000)),
        ("outside executable ranges", |i| i.function_aliases[0].1 = Pc(0, u64::MAX)),
        ("linked alias", |i| {
            let contract = &mut i.header.semantic_contract;
            contract.code_ranges.push((0x2000, 0x3000));
            contract.linked_exports.push(crate::whole::LinkedLibrary {
                name: "dependency".into(), sha1: "b".repeat(40), exports_sha256: "c".repeat(64), bound: 1, declared: false,
                placement: ir_analysis::effects::Placement { start: 0, end: 0x1000, window: 0x2000 },
            });
            i.function_aliases[0].1 = Pc(0, 0x2100);
        }),
    ], &[("--function", "public"), ("--function", "local"), ("--list-functions", "")])
}

#[test]
fn cached_names_and_link_capability_must_agree_with_the_source() -> Result {
    let dir = tempfile::tempdir()?;
    let (source, cache) = (dir.path().join("archive"), dir.path().join("cache"));
    let mut original = fixture(&["body"]);
    let entry = original.functions[0].entry;
    original.function_aliases.push(("local".into(), entry));
    original.exports = Some(crate::ExportTable {
        image: (0x1000, 0x6000), summaries_included: false, tables: vec![],
        symbols: vec![crate::Export { name: Some("public".into()), entry: Some(entry),
            ordinal: None, forward: None, summary: None }],
    });
    let proof = original.query_digest(1)?;
    let cases: &[Case] = &[
        ("capability", |i| i.exports.as_mut().expect("exports").summaries_included = true),
        ("visibility", |i| {
            let name = i.exports.as_mut().expect("exports").symbols[0].name.as_mut().expect("name");
            std::mem::swap(name, &mut i.function_aliases[0].0);
        }),
        ("local", |i| i.function_aliases[0].0 = "renamed".into()),
        ("export", |i| i.exports.as_mut().expect("exports").symbols[0].name = Some("renamed".into())),
        ("body", |i| i.functions[0].edit_identity().name = "renamed".into()),
        ("annotation", |i| i.annotations.functions.push(FunctionAnnotation { address: Pc(0,0x1000), name: "extra".into() })),
        ("import", |i| i.objects.push(ObjectName { base: 0x4000, size: 0, name: "library!extra".into(),
            provenance: Some(crate::ObjectProvenance::PeImport) })),
    ];
    for &(label, change) in cases {
        let mut changed = original.clone();
        change(&mut changed);
        let altered = changed.query_digest(1)?;
        assert_ne!(proof, altered, "{label}");
        let bytes = String::from_utf8(archive(&changed)?)?.replacen(&altered, &proof, 1);
        assert!(Index::read(bytes.as_bytes()).is_err_and(|e| e.contains("digest")), "{label}");
        std::fs::write(&source, &bytes)?;
        // Repair both seals but leave the stale selector inventory in place.
        write_snapshot(original.clone(), digest(bytes.as_bytes()), &mut File::create(&cache)?)?;
        let mut out = Vec::new();
        let result = WorkspaceSession::open_with_cache(&source, &cache)
            .and_then(|mut s| s.query("--function", Some("local"), &mut out));
        assert!(result.is_err_and(|e| e.contains("source archive")) && out.is_empty(), "{label}");
    }
    Ok(())
}

#[test]
fn escaped_record_kinds_work_in_seekable_queries() -> Result {
    let mut index = fixture(&["reader"]);
    split_elf(&mut index);
    index.functions[0].fixture_authority(ReadAuthority::UnboundStaticOnly);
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
fn executable_numeric_image_is_bound_in_both_archive_and_directory() -> Result {
    let mut index = fixture(&["reader"]);
    split_elf(&mut index);
    for placement in [index.header.semantic_contract.placement, crate::ImagePlacement::Pe32Plus {
        load_base: 0, loader: crate::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
    }] {
        index.header.semantic_contract.placement = placement;
        check_split(&index)?;
    }
    Ok(())
}

fn check_split(index: &Index) -> Result {
    matrix(index, &[
        ("numeric substitution", |i| i.header.semantic_contract.admission.eval_readonly_sha256 = Some([7;32])),
        ("dispatch substitution", |i| i.header.semantic_contract.admission.readonly_sha256 = Some([8;32])),
        ("empty numeric", |i| i.header.semantic_contract.admission.eval_readonly_sha256 = None),
        ("missing binding", |i| i.header.semantic_contract.admission.split_views_sha256 = None),
        ("dispatch as concrete", |i| {
            let a = &mut i.header.semantic_contract.admission;
            a.eval_readonly_sha256 = a.readonly_sha256;
        }),
        ("non-executable", |i| {
            let c = &mut i.header.semantic_contract;
            c.placement = crate::ImagePlacement::Unmapped;
            c.execution_mode = c.placement.execution_mode();
        }),
    ], &[("--function", "reader"), ("--list-functions", "")])
}

#[test]
fn resealed_cache_cannot_exchange_restricted_authorities() -> Result {
    let mut index = fixture(&["reader"]);
    split_elf(&mut index);
    index.header.semantic_contract.placement = crate::ImagePlacement::Pe32Plus {
        load_base: 0, loader: crate::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
    };
    index.functions[0].fixture_authority(ReadAuthority::BoundDispatchOnly);
    let temp = tempfile::tempdir()?;
    let source = temp.path().join("archive");
    let cache = temp.path().join("cache");
    let raw = archive(&index)?;
    std::fs::write(&source, &raw)?;
    let mut forged = index.clone();
    forged.functions[0].fixture_authority(ReadAuthority::UnboundStaticOnly);
    write_snapshot(forged, digest(&raw), &mut File::create(&cache)?)?;
    let mut snapshot = Snapshot::open(&source, &cache)?;
    let err = snapshot.decode(0).expect_err("same restriction, wrong authority");
    assert!(err.to_string().contains("source read authority"), "{err}");
    let missing = String::from_utf8(raw)?.replace("\"read_authority\":\"bound_dispatch_only\",", "");
    std::fs::write(&source, &missing)?;
    write_snapshot(index, digest(missing.as_bytes()), &mut File::create(&cache)?)?;
    assert!(Snapshot::open(&source, &cache).is_err_and(|e| e.contains("read_authority")));
    Ok(())
}

#[test]
fn static_only_rows_cannot_certify_registers_or_semantic_exports() -> Result {
    use ir_analysis::effects::ExportSummary;
    let mut index = fixture(&["reader", "leaf"]);
    split_elf(&mut index);
    let (entry, target) = (index.functions[0].entry, index.functions[1].entry);
    let row = &mut index.functions[0];
    row.fixture_authority(ReadAuthority::UnboundStaticOnly);
    call(row, 0, entry, target);
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    index.functions[1].fixture_authority(ReadAuthority::UnboundStaticOnly);
    // Opaque globals normally stop sparse decoding at the caller. Even a
    // rebuilt, certified directory cannot hide the marked direct dependency.
    matrix(&index, &[
        ("stripped caller marker", |i| i.functions[0].fixture_authority(ReadAuthority::Numeric)),
        ("stripped caller with constant", |i| {
            i.functions[0].fixture_authority(ReadAuthority::Numeric);
            i.functions[0].edit_joined().calls[0].args.push(crate::CallSiteArg { register:1, value:crate::CallArgValue::Const { v:7 } });
        }),
        ("unsourced call", |i| {
            i.functions[0].fixture_authority(ReadAuthority::Numeric);
            i.functions[0].edit_joined().calls.clear();
            i.functions[0].edit_call_facts().direct[0].2 = None;
        }),
    ], &[("--function","reader"),("--function","leaf"),("--list-functions","")])?;
    index.exports = Some(crate::ExportTable { image: (0x1000,0x6000), summaries_included: true, tables:vec![], symbols:vec![crate::Export {
        name:Some("reader".into()), entry:Some(entry), ordinal:None, forward:None,
        summary:Some(ExportSummary::dispatch_only(&arch_common::abi::WIN64)),
    }] });
    static_only_mutations(&index)?;
    index.header.semantic_contract.placement = crate::ImagePlacement::Pe32Plus {
        load_base: 0, loader: crate::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
    };
    for row in &mut index.functions { row.fixture_authority(ReadAuthority::BoundDispatchOnly); }
    static_only_mutations(&index)?;
    index.exports = None;
    let effects = &mut index.functions[0].edit_machine().effects;
    effects.unknown_call = true;
    effects.unknown_read = true;
    effects.unknown_write = true;
    effects.host_observer = true;
    index.functions[0].fixture_authority(ReadAuthority::OpaqueStaticCalls);
    let queries = &[("--function","reader"),("--function","leaf"),("--list-functions","")];
    matrix(&index, &[
        ("barrier carrying precise effects", |i| i.functions[0].edit_machine().effects.unknown_write = false),
        ("barrier inside the same recursive component", |i| {
            let (caller, callee) = (i.functions[0].entry, i.functions[1].entry);
            call(&mut i.functions[1], 0, callee, caller);
            i.functions[1].edit_joined().transitive_globals = GlobalFootprint::unknown();
        }),
        ("split removed with markers retained", |i| {
            let admission = &mut i.header.semantic_contract.admission;
            admission.eval_readonly_sha256 = admission.readonly_sha256;
            admission.split_views_sha256 = None;
        }),
        ("barrier stripped", |i| i.functions[0].fixture_authority(ReadAuthority::Numeric)),
        ("callee marker stripped", |i| i.functions[1].fixture_authority(ReadAuthority::Numeric)),
        ("barrier without a machine call", |i| { i.functions[0].edit_joined().calls.clear(); i.functions[0].edit_call_facts().direct.clear(); }),
        ("barrier on unbound loader", split_elf),
    ], queries)?;
    let failed = &mut index.functions[0];
    failed.fixture_failure("block budget exceeded".into());
    failed.edit_joined().direct_globals = GlobalFootprint::unknown();
    matrix(&index, &[("missing failed boundary", |i| i.functions[0].fixture_authority(ReadAuthority::Numeric))], queries)
}

fn static_only_mutations(index: &Index) -> Result {
    use ir_analysis::effects::ExportSummary;
    // These payloads cannot be injected into a domain product. Attack both
    // archive and QIDX decoders at their common row boundary instead.
    for (field, value) in [
        ("preserved", serde_json::json!([1])), ("must_write_regs", serde_json::json!([1])),
        ("out_writes", serde_json::to_value([crate::OutWrite {
            register:1, return_min_bytes:None, offset:0, bits:64, big_endian:false,
            value:Some(crate::RegisterFact { register:1, bits:64, unsigned:(7,7), signed:(7,7), known_zero:!7, known_one:7 }),
            places:vec![], dispatch_table:None,
        }])?),
    ] {
        let mut forged = serde_json::to_value(&index.functions[0])?;
        let result = &mut forged["component"]["result"];
        if field == "out_writes" { result[field] = value; } else { result["transfers"][field] = value; }
        assert!(serde_json::from_value::<PublishedSummary>(forged).expect_err("unknown field").to_string().contains("unknown field"));
    }
    matrix(index, &[
        ("synthetic argument", |i| i.functions[0].edit_joined().calls[0].args.push(crate::CallSiteArg {
            register:1, value:crate::CallArgValue::Const { v:7 },
        })),
        ("extent on opaque export", |i| {
            let e = &mut i.exports.as_mut().expect("exports").symbols[0];
            e.summary.as_mut().expect("binding").flow = Some(Box::new(ir_analysis::codeptr::flow::ExportFlow {
                entry:e.entry.expect("entry"), stamps:vec![], fresh:None, installed:None,
                extents:vec![ir_analysis::memory::AccessExtent { register:1, bytes:8, alias:None }],
            }));
        }),
        ("semantic export", |i| {
            let (_, scheme) = ExportSummary::opaque_declared(&arch_common::abi::WIN64).import(&[]).expect("interface");
            i.exports.as_mut().expect("exports").symbols[0].summary = Some(ExportSummary::new(&Default::default(), &scheme));
        }),
    ], &[("--function","reader")])
}

fn call(row: &mut PublishedSummary, block: u32, source: Pc, target: Pc) {
    row.edit_joined().calls.push(CallEdge { target, source, kind: EdgeKind::Direct, location: None, reads: None, args: vec![] });
    row.edit_call_facts().direct.push((block, target, Some(source)));
}

fn site(source: Pc, target: Pc, reason: IndirectReason, evidence: IndirectEvidence) -> IndirectRecord {
    IndirectRecord { source: Some(source), block: Some(0), kind: SiteKind::ComputedCall, origin: SiteOrigin::Field,
        location: None, completeness: Completeness::Corroborated, reason: Some(reason), targets: vec![target], evidence }
}

fn writer(function: Pc, target: Pc, base: u64) -> FieldWriter {
    FieldWriter { function, target, source: Some(function), block: 0, instruction: 0, base,
        stride: 0, count: Some(1), parameter: None, conditions: Default::default() }
}

#[test]
fn indirect_completeness_rejects_impossible_budget_and_installation_claims() -> Result {
    let mut index = fixture(&["reader", "target"]);
    let owner = index.functions[0].entry;
    let target = index.functions[1].entry;
    index.functions[0].edit_joined().transitive_globals = GlobalFootprint::unknown();
    index.functions[0].edit_joined().indirect_sites = Some(vec![site(owner, target, IndirectReason::CandidatesNotExhaustive, Default::default())]);
    matrix(&index, &[
        ("coalesced without any installation", |i| evidence(i).installation_witnesses_coalesced = true),
        ("omitted below site allowance", |i| evidence(i).placement_witnesses_omitted = 1),
        ("unflagged scan cap", |i| i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0].reason = Some(IndirectReason::JoinBudgetCapped)),
        ("unflagged target cap", |i| i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0].reason = Some(IndirectReason::TargetBudgetCapped)),
        ("target refusal retains corroborated status", |i| {
            let s = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0];
            s.reason = Some(IndirectReason::TargetBudgetCapped);
            s.targets.clear();
            s.evidence.target_set_incomplete = true;
        }),
        ("incomplete field scan with exhaustive status", |i| {
            let s = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0];
            s.completeness = Completeness::Exhaustive;
            s.evidence.scan_incomplete = true;
        }),
        ("capped exhaustive set", |i| {
            let s = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0];
            s.completeness = Completeness::Exhaustive;
            s.evidence.target_set_incomplete = true;
        }),
    ], &[("--function", "reader")])
}

fn stamp(function: Pc) -> Stamp {
    Stamp { writer: function, store: function, table: 0x4000, register: 1, offset: 0, returned: false,
        stack_frame: false, open_call_preservation: false }
}

fn evidence(index: &mut Index) -> &mut IndirectEvidence {
    &mut index.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0].evidence
}

fn store(row: &mut PublishedSummary, base: u64) {
    let entry = row.entry;
    row.edit_local().accesses.push(Access { base, write: true, source: Some(entry), address_bits: 64, width: 64,
        ..Default::default() });
    row.edit_joined().direct_globals.writes.push(GlobalSpan::ExactRange { start: base, end: base + 8 });
    row.edit_joined().transitive_globals = row.joined().direct_globals.clone();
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
    assert_eq!(decoded.functions[0].joined().direct_globals, index.functions[0].joined().direct_globals);
    sparse_function(&index, "setter", 1)?;
    matrix(&index, &[("missing overlapping witness", |i| {
        i.functions[0].edit_joined().direct_globals.writes.remove(1);
    })], &[("--function", "setter")])?;

    let mut encoded = serde_json::to_value(&index.functions[0])?;
    for words in [
        serde_json::json!([0, u64::MAX, 1]),
        serde_json::json!([0, u64::MAX - 1, 1, 0, 2, 1]),
        serde_json::json!([1, 32, 4, 2]),
        serde_json::json!(vec![3; GlobalFootprint::LIMIT + 1]),
    ] {
        encoded["joined"]["direct_globals"][1] = words;
        assert!(serde_json::from_value::<PublishedSummary>(encoded.clone()).is_err());
    }
    Ok(())
}

#[test]
fn sparse_non_top_footprint_walks_only_reachable_callees() -> Result {
    let mut index = fixture(&["first","relay","setter"]);
    index.functions.extend((0..32).map(|i| {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = Pc(0,0x3000+i*4);
        fixture
    }));
    store(&mut index.functions[2],0x4800);
    for i in 0..2 {
        let target = index.functions[i+1].entry;
        let f = &mut index.functions[i];
        call(f,0,f.entry,target);
        f.edit_joined().transitive_globals.writes.push(GlobalSpan::ExactRange { start:0x4800,end:0x4808 });
    }
    matrix(&index,&[("two missing transitive writes",|i| {
        i.functions[0].edit_joined().transitive_globals.writes.clear();
        i.functions[1].edit_joined().transitive_globals.writes.clear();
    })],&[("--function","first")])?;
    sparse_function(&index,"first",3)?;
    index.functions[0].edit_joined().transitive_globals = GlobalFootprint::unknown();
    sparse_function(&index,"first",1)
}

#[test]
fn sparse_forwarded_ranges_require_an_independent_seed() -> Result {
    let fact = RegisterFact::new(0,AbsVal::constant(ir_core::ast::Width::B32,7)).expect("scalar");
    for cycle in [false,true] {
        let mut index = fixture(&["seed","one","two","last"]);
        index.header.semantic_contract = SemanticContract::new(&"a".repeat(40),"gba",arch_common::abi::AAPCS.name,Default::default());
        index.functions.extend((0..32).map(|i| {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0,0x3000+i*4);
            fixture
        }));
        for dst in 1..=3 {
            let from = if cycle && dst == 1 { 3 } else { dst-1 };
            let value = (from == 0).then_some(fact);
            let f = &mut index.functions[dst];
            f.edit_local().inputs.push(0);
            f.edit_joined().caller_arguments.push(crate::CallerArgument { register:0,sites:1,value,
                constants:if from == 0 { vec![7] } else { vec![] }, nonconstant_sites:u32::from(from != 0),
                origins:vec![],origins_truncated:false,constants_truncated:false });
            let target = f.entry;
            let caller = &mut index.functions[from];
            call(caller,0,caller.entry,target);
            caller.edit_call_observations().push((0,target,0,value));
            caller.edit_joined().calls[0].args.push(crate::CallSiteArg { register:0,value:if from == 0 { crate::CallArgValue::Const { v:7 } }
                else { crate::CallArgValue::Param { reg:0,off:0,arithmetic:Default::default() } } });
        }
        let roots = BTreeMap::from([(index.functions[0].entry.into(),"seed".into())]);
        crate::numeric::join(&mut index.functions,&arch_common::abi::AAPCS,&roots,None,true,
            (&ir_passes::ReadOnlyImage::new(&[])?,None),Default::default());
        assert_eq!(index.functions[3].joined().caller_ranges.is_none(),cycle);
        sparse_function(&index,"last",if cycle { 3 } else { 4 })?;
        let cases: &[Case] = if cycle {
            &[("invented unseeded cycle", |i| {
                for f in &mut i.functions[1..4] {
                    f.edit_joined().unknown_callers = false;
                    f.edit_joined().caller_ranges = Some(crate::CallerRanges { sites:1,callers_closed:true,
                        registers:vec![RegisterFact::new(0,AbsVal::constant(ir_core::ast::Width::B32,7)).expect("scalar")] });
                }
            })]
        } else {
            &[("missing propagated range", |i| {
                i.functions[3].edit_joined().caller_ranges = None;
                i.functions[3].edit_joined().unknown_callers = true;
            }), ("consistently forged forwarded lanes", |i| {
                for f in &mut i.functions[2..4] {
                    f.edit_joined().caller_ranges.as_mut().expect("range").registers[0] =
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
    index.functions[0].edit_call_facts().direct.push((0,setter,None));
    index.functions[1].edit_call_facts().direct.push((0,relay,None));
    index.functions[0].edit_joined().transitive_globals = index.functions[1].joined().transitive_globals.clone();
    matrix(&index,&[
        ("dropped recursive write",|i| i.functions[0].edit_joined().transitive_globals.writes.clear()),
        ("missing unsourced callee",|i| i.functions[0].edit_call_facts().direct[0].1 = Pc(0,0x3200)),
    ],&[("--function","relay")])?;
    let mut delegated = crate::tests::delegation_fixture();
    delegated.functions[0].edit_joined().direct_globals.writes.clear();
    for row in &mut delegated.functions[1..] {
        row.edit_joined().direct_globals = GlobalFootprint::default();
        row.edit_joined().transitive_globals = GlobalFootprint::default();
    }
    matrix(&delegated,&[
        ("lost delegated writes",|i| i.functions[0].edit_joined().transitive_globals.writes.clear()),
    ],&[("--function","Caller")])
}

fn receiver_index() -> Index {
    let mut index = fixture(&["reader","target"]);
    let [reader,target] = [index.functions[0].entry,index.functions[1].entry];
    let mut transfer = site(reader,target,IndirectReason::CandidatesNotExhaustive, IndirectEvidence {
        slot:Some(DispatchSlot { offset:8,vptr:Some(0) }),
        receiver_scan:Some(crate::ReceiverScan::Scoped),
        writers:vec![writer(reader,target,0x4008)],
        derivation:Some(crate::TargetDerivation::All),
        ..Default::default()
    });
    transfer.origin = SiteOrigin::TableRun;
    let installation = crate::FreshStore { block:0,instruction:0,source:reader,table:0x4000,receiver_offset:0 };
    index.functions[0].edit_joined().receiver_stores.push(installation);
    index.functions[0].edit_joined().receiver_scopes.push(crate::ReceiverScope { block:0,source:reader,kind:transfer.kind,
        scan:crate::ReceiverScan::Scoped,slot:transfer.evidence.slot.expect("slot"),installation:Some(installation),
        words:vec![(0x4008,target)] });
    index.functions[0].edit_joined().indirect_sites = Some(vec![transfer]);
    index.functions[0].edit_joined().transitive_globals = GlobalFootprint::unknown();
    index
}

fn force_semantic_overflow(row: &mut PublishedSummary) {
    // Optional presentation notes cannot force semantic truncation.
    let padding = crate::MAX_RECORD_BYTES - crate::record_bytes(row).expect("row");
    row.edit_identity().name.push_str(&"x".repeat(padding));
}

#[test]
fn fitting_drops_only_membership_dependent_receiver_exclusions() -> Result {
    let mut index = receiver_index();
    let row = &mut index.functions[0];
    row.edit_joined().method_slots.push((0x4000,0));
    // Keep an installed receiver on another transfer in the same row.
    row.edit_identity().blocks = 2;
    let joined = row.edit_joined();
    let sites = joined.indirect_sites.as_mut().expect("transfers");
    let mut other = sites[0].clone();
    other.block = Some(1);
    other.source = Some(Pc(0,0x1004));
    let mut local = joined.receiver_scopes[0].clone();
    local.block = 1;
    local.source = other.source.expect("source");
    joined.receiver_scopes[0].installation = None;
    joined.receiver_scopes.push(local);
    sites.push(other);
    force_semantic_overflow(row);
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let round_trip = Index::read(bytes.as_slice())?;
    let fitted = &round_trip.functions[0];
    assert!(fitted.joined().method_slots_truncated && fitted.joined().method_slots.is_empty());
    let scans = fitted.joined().indirect_sites.as_ref().expect("positive transfers");
    assert_eq!(scans[0].evidence.receiver_scan,None);
    assert_eq!(scans[0].targets,[index.functions[1].entry]);
    assert_eq!(scans[1].evidence.receiver_scan,Some(crate::ReceiverScan::Scoped));
    assert_eq!(fitted.joined().receiver_scopes,index.functions[0].joined().receiver_scopes[1..]);
    Ok(())
}

#[test]
fn primary_and_structural_leaf_partition_roundtrip() -> Result {
    let mut index = receiver_index();
    let mut leaves = index.functions.split_off(1);
    let primary = &mut index.functions[0];
    primary.edit_joined().method_slots.push((0x4000, 0));
    primary.edit_joined().receiver_scopes[0].scan = crate::ReceiverScan::StructuralLeaf;
    primary.edit_joined().indirect_sites.as_mut().expect("dispatch")[0].evidence.receiver_scan =
        Some(crate::ReceiverScan::StructuralLeaf);
    primary.edit_joined().caller_dead.push(0);
    primary.edit_joined().entry_coverage = Some(crate::EntryCoverage::Root);
    let leaf = &mut leaves[0];
    leaf.merge_method_slots(&mut vec![(0x4100, 0), (0x4000, 1)], false);
    let source = leaf.entry;
    call(leaf, 0, source, primary.entry);
    leaf.edit_joined().transitive_globals = GlobalFootprint::unknown();
    crate::whole::append_partition(&mut index.functions, leaves, &arch_common::abi::WIN64);

    let mut bytes = vec![];
    index.write(&mut bytes)?;
    let decoded = Index::read(bytes.as_slice())?;
    assert_eq!(decoded.functions, index.functions);
    let rows = &decoded.functions;
    assert!(rows[0].joined().caller_dead.is_empty());
    assert!(rows.iter().all(|r| r.joined().entry_coverage.is_none() && r.joined().unknown_callers));
    assert_eq!(decoded.slot_inventory(), [
        (0x4000, 0, rows[0].entry), (0x4000, 1, source), (0x4100, 0, source),
    ]);
    for name in ["reader", "target"] { sparse_function(&decoded, name, 1)?; }

    // Rebuild both files and all certificates after each mutation. A method
    // cannot cross the partition by taking the other owner's immutable slot.
    matrix(&decoded, &[
        ("leaf claims primary slot", |i| i.functions[1].edit_joined().method_slots[0].1 = 0),
        ("primary claims leaf slot", |i| i.functions[0].edit_joined().method_slots[0].1 = 1),
        ("primary coverage survived independent discovery", |i| {
            i.functions[0].edit_joined().entry_coverage = Some(crate::EntryCoverage::Root);
        }),
    ], &[("--function", "reader")])
}

#[test]
fn receiver_and_method_must_agree_on_the_immutable_word() -> Result {
    let mut index = receiver_index();
    index.functions[1].edit_joined().method_slots.push((0x4000,1));
    matrix(&index,&[("receiver contradicts the slot owner",|i| {
        i.functions[1].edit_joined().method_slots.clear();
        i.functions[0].edit_joined().method_slots.push((0x4000,1));
    })],&[("--function","reader"),("--function","target")])
}

#[test]
fn receiver_scan_requires_static_witnesses_without_open_preservation() -> Result {
    let index = receiver_index();
    matrix(&index,&[
        ("ordinary table run promoted to scoped",|i| i.functions[0].edit_joined().receiver_scopes.clear()),
        ("complete scan without a certificate", |i| {
            i.functions[0].edit_joined().receiver_scopes.clear();
            let site = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0];
            site.evidence.receiver_scan = None;
            site.reason = Some(IndirectReason::ReceiverScopedReadonlyDispatchSlotCompleteScan);
        }),
        ("complete scan wording after a refusal", |i| {
            i.functions[0].edit_joined().receiver_scopes.clear();
            let site = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0];
            site.evidence.receiver_scan = None;
            site.evidence.scan_incomplete = true;
            site.reason = Some(IndirectReason::ReceiverScopedReadonlyDispatchSlotCompleteScan);
        }),
        ("work cap precludes complete receiver scan",|i| evidence(i).scan_incomplete = true),
        ("target cap precludes complete receiver scan",|i| evidence(i).target_set_incomplete = true),
        ("inconsistent placement allowance",|i| evidence(i).placement_witnesses_omitted = 1),
        ("duplicate placements cannot fill the allowance", |i| {
            let words = &mut i.functions[0].edit_joined().receiver_scopes[0].words;
            words.resize(32, words[0]);
            let e = evidence(i);
            e.writers.resize(32, e.writers[0]);
            e.placement_witnesses_omitted = 1;
        }),
        ("missing receiver",|i| i.functions[0].edit_joined().receiver_scopes[0].installation = None),
        ("unbound writer",|i| evidence(i).writers.clear()),
        ("misaligned slot",|i| {
            let slot = DispatchSlot { offset:1,vptr:Some(0) };
            i.functions[0].edit_joined().receiver_scopes[0].slot = slot;
            i.functions[0].edit_joined().receiver_scopes[0].words[0].0 = 0x4001;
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
        ("unavailable writer",|i| i.functions[0].edit_joined().receiver_stores.clear()),
        ("open preservation",|i| evidence(i).conditions.open_call_preservation = true),
        ("missing slot",|i| evidence(i).slot = None),
        ("no static transfer proof",|i| evidence(i).derivation = None),
    ],&[("--function","reader")])
}

#[test]
fn frontier_requires_its_site_and_budget_tag() -> Result {
    let mut index = fixture(&["owner"]);
    let row = &mut index.functions[0];
    let site = IndirectRecord { source: Some(row.entry), block: Some(0), kind: SiteKind::ComputedCall,
        origin: SiteOrigin::Unclassified, location: None, completeness: Completeness::Open,
        reason: Some(IndirectReason::UnclassifiedOrigin), targets: Vec::new(), evidence: Default::default() };
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    let entry = row.entry;
    row.edit_joined().flow_losses.push(crate::FlowLoss::limited(&site, entry, crate::BudgetKind::Providers));
    row.edit_joined().indirect_sites = Some(vec![site]);
    // Unknown tags cannot be constructed in the semantic matrix. Corrupt the
    // serialized row instead, including the positional flow-loss tuple.
    let wire = serde_json::to_string(row)?;
    for tag in ["providers", "unclassified_origin"] {
        let invalid = wire.replace(tag, "arbitrary");
        let err = serde_json::from_str::<PublishedSummary>(&invalid).expect_err("unknown diagnostic");
        assert!(err.to_string().contains("arbitrary"), "{tag}: {err}");
    }
    fn close(index: &mut Index, completeness: Completeness) {
        let row = &mut index.functions[0];
        let entry = row.entry;
        let site = &mut row.edit_joined().indirect_sites.as_mut().expect("site")[0];
        site.targets.push(entry);
        site.completeness = completeness;
    }
    let queries = &[("--function", "owner"), ("--address", "0x1000")];
    matrix(&index, &[
        ("orphan frontier", |i| i.functions[0].edit_joined().flow_losses[0].block = None),
        ("missing budget tag", |i| i.functions[0].edit_joined().flow_losses[0].budget = None),
        ("point outside owner", |i| i.functions[0].edit_joined().flow_losses[0].at_block = Some(1)),
        ("instruction outside owner", |i| i.functions[0].edit_joined().flow_losses[0].instruction = Some(3)),
        ("instruction without block", |i| {
            let loss = &mut i.functions[0].edit_joined().flow_losses[0];
            loss.at_block = None;
            loss.instruction = Some(0);
        }),
        ("corroborated frontier", |i| close(i, Completeness::Corroborated)),
        ("exhaustive frontier", |i| close(i, Completeness::Exhaustive)),
        ("duplicate frontier", |i| i.functions[0].edit_joined().flow_losses.extend_from_within(..)),
        ("duplicate site key", |i| {
            let row = &mut i.functions[0];
            row.edit_joined().indirect_sites.as_mut().expect("inventory").extend_from_within(..);
            row.edit_joined().flow_losses.extend_from_within(..);
        }),
    ], queries)?;
    let mut foreign = index.clone();
    let mut owner = fixture(&["foreign"]).functions.remove(0);
    owner.edit_identity().entry = Pc(0,0x1200);
    owner.edit_identity().blocks = 2;
    owner.edit_identity().ops = 5;
    let loss = &mut foreign.functions[0].edit_joined().flow_losses[0];
    loss.owner = owner.entry;
    loss.at_block = Some(1);
    loss.instruction = Some(4);
    foreign.functions.push(owner);
    matrix(&foreign, &[
        ("missing foreign owner", |i| i.functions[0].edit_joined().flow_losses[0].owner.1 += 1),
        ("foreign block", |i| i.functions[0].edit_joined().flow_losses[0].at_block = Some(2)),
        ("foreign instruction", |i| i.functions[0].edit_joined().flow_losses[0].instruction = Some(5)),
    ], queries)?;
    let row = &mut index.functions[0];
    row.edit_joined().indirect_sites.as_mut().expect("site")[0].block = None;
    row.edit_joined().flow_losses[0].block = None;
    row.edit_joined().flow_losses[0].at_block = None;
    matrix(&index, &[], queries)
}

#[test]
fn fresh_binding_cannot_be_downgraded_to_an_ordinary_stamp() -> Result {
    let mut index = fixture(&["consumer"]);
    let contract = &mut index.header.semantic_contract;
    contract.linked_exports.push(crate::whole::LinkedLibrary { name: "dependency".into(), declared: true,
        sha1: "b".repeat(40), exports_sha256: "c".repeat(64), bound: 1,
        placement: ir_analysis::effects::Placement { start: 0, end: 0x1000, window: 0x2000 } });
    let target = Pc(0, 0x2300);
    let origin = Freshness { allocator: Pc(0, 0x2200), bits: 64, register: 0, min_bytes: 32,
        aliases: 0, depth: 1, nullable: true, fresh_unaliased: true, fresh_except_escaped_to: None };
    let link = crate::LinkedStamp { binding: Pc(0, 0x1100), entry: Pc(0, 0x2050), stamp: Stamp {
        returned: true, register: 0, table: 0x2400, ..stamp(Pc(0, 0x2100)) } };
    contract.linked_factories.push((link, origin.clone()));
    index.objects.push(crate::ObjectName { base: link.binding.1, size: 0, name: "dependency!factory".into(),
        provenance: Some(crate::ObjectProvenance::PeImport) });
    index.linked_dispatch.push(crate::DispatchTable { base: link.stamp.table, bits: 64, big_endian: false, targets: vec![target] });
    index.linked_dispatch_entries.push(target);
    let row = &mut index.functions[0];
    row.edit_machine().declared = true;
    row.edit_local().linked_library = true;
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    row.edit_joined().indirect_sites = Some(vec![site(row.entry, target, IndirectReason::FreshObjectDeclaredContract, IndirectEvidence {
        fresh: Some(origin), linked_exports: vec![link], slot: Some(DispatchSlot { offset: 0, vptr: Some(0) }),
        conditions: CodePtrConditions { linked_library: true, declared_body: true, fresh_unaliased: true, ..Default::default() },
        ..Default::default() })]);
    fn downgrade(index: &mut Index) {
        let site = &mut index.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0];
        site.reason = Some(IndirectReason::LinkedExportStampAssumingFieldsUnchanged);
        site.evidence.fresh = None;
        site.evidence.conditions.fresh_unaliased = false;
        site.evidence.conditions.declared_body = false;
    }
    matrix(&index, &[
        ("stripped fresh certificate", downgrade),
        ("shifted binding to the same fresh entry", |i| {
            downgrade(i);
            evidence(i).linked_exports[0].binding.1 += 16;
        }),
        ("different slot on same binding", |i| {
            downgrade(i);
            evidence(i).linked_exports[0].stamp.offset = 8;
            evidence(i).slot.as_mut().expect("slot").vptr = Some(8);
        }),
    ], &[("--function", "consumer")])
}

#[test]
fn conditional_register_and_initializer_targets_cannot_be_promoted() -> Result {
    for (reason,conditions) in [
        (IndirectReason::GuardDispatchRegisterForwarding,CodePtrConditions {open_call_preservation:true,..Default::default()}),
        (IndirectReason::InitialDataImportThunkMutableCallback,CodePtrConditions {initial_data_section:true,..Default::default()}),
    ] {
        let mut index = fixture(&["reader","target"]);
        let target = index.functions[1].entry;
        let row = &mut index.functions[0];
        row.edit_joined().transitive_globals = GlobalFootprint::unknown();
        row.edit_joined().indirect_sites = Some(vec![site(row.entry,target,reason,IndirectEvidence {
            conditions,derivation:Some(crate::TargetDerivation::All),..Default::default()
        })]);
        fn promote(i:&mut Index) -> &mut IndirectRecord {
            let r = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0];
            r.completeness = Completeness::Exhaustive;
            r
        }
        matrix(&index,&[
            ("promoted with premise",|i| promote(i).reason = None),
            ("promoted with reason but stripped premise",|i| promote(i).evidence.conditions = Default::default()),
        ],&[("--function","reader")])?;
    }
    Ok(())
}

#[test]
fn installed_return_binds_the_arm_writer_epoch_and_active_premise() -> Result {
    use ir_analysis::codeptr::flow::{Generation,InstalledReturn,ReturnArm,ExportFlow};
    use crate::{InstalledMode,InstalledProducer,InstalledLoad,LiveCall};
    let mut index = fixture(&["consumer","produce","method","allocate","import"]);
    let [reader,producer,target,allocator,import] = std::array::from_fn(|i| index.functions[i].entry);
    index.header.semantic_contract.assumptions.observed_vptr_stability = true;
    index.objects.push(crate::ObjectName {base:import.1,size:0,name:"other!external".into(),
        provenance:Some(crate::ObjectProvenance::PeImport)});
    let row = &mut index.functions[1];
    row.edit_identity().blocks = 3;
    call(row,0,producer,allocator);
    let s = Stamp {returned:true,register:0,..stamp(producer)};
    let origin = InstalledReturn {
        chain:vec![ReturnArm {owner:producer,route:vec![1,0],source:producer,tail:false,
            null:vec![vec![2]],alternatives:vec![],reloads:vec![],cleanup_slots:vec![]}],
        generation:Generation {block:0,source:producer,publication:None},constructor:None,
    };
    let mut p = InstalledProducer::new(origin.clone(),vec![s],vec![(1,0)]);
    let flow = ExportFlow {entry:producer,stamps:vec![s],extents:vec![],installed:Some(origin),fresh:None};
    let tables = vec![crate::DispatchTable {base:s.table,bits:64,big_endian:false,targets:vec![target,target]}];
    p.bind_prefix(&flow,&tables);
    row.edit_joined().installed_tables.clone_from(&tables);
    row.edit_joined().installations.extend(p.installations());
    row.edit_joined().installed_return = Some(Box::new(p));
    let mut summary = ir_analysis::effects::ExportSummary::dispatch_only(&arch_common::abi::WIN64);
    summary.flow = Some(Box::new(flow));
    index.exports = Some(crate::ExportTable {image:(0x1000,0x6000),summaries_included:true,tables,symbols:vec![crate::Export {
        name:Some("produce".into()),entry:Some(producer),ordinal:None,forward:None,summary:Some(summary),
    }]});
    let row = &mut index.functions[0];
    row.edit_identity().blocks = 3;
    call(row,0,reader,producer);
    call(row,1,Pc(0,reader.1+1),import);
    row.edit_joined().installed_predecessors = vec![(1,0),(2,1)];
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    let conditions = CodePtrConditions {observed_vptr_stability:true,open_call_preservation:true,..Default::default()};
    let mut r = site(Pc(0,reader.1+2),target,IndirectReason::InstalledReturnAssumingFieldsUnchanged,IndirectEvidence {
        installed:Some(Box::new(InstalledLoad {binding:producer,call:0,load:(2,1),displacement:0,
            evidence:InstalledMode::LiveEpoch { crossings:vec![LiveCall::Import {block:1,target:import}] }})),
        conditions,slot:Some(DispatchSlot {offset:8,vptr:Some(0)}),
        writers:vec![FieldWriter {conditions,block:1,..writer(producer,target,0x4008)}],
        derivation:Some(crate::TargetDerivation::All),..Default::default()
    });
    r.block = Some(2);
    row.edit_joined().installed_loads.push(r.installed_load(reader).expect("load seal"));
    row.edit_joined().indirect_sites = Some(vec![r]);
    matrix(&index,&[
        ("disabled premise",|i| i.header.semantic_contract.assumptions.observed_vptr_stability = false),
        ("non-import crossing",|i| i.objects.clear()),
        ("suppressed crossing",|i| {
            let crate::InstalledMode::LiveEpoch { crossings } = &mut evidence(i).installed.as_mut().expect("load").evidence else { unreachable!() };
            crossings.clear();
        }),
        ("stripped premise",|i| evidence(i).conditions.observed_vptr_stability = false),
        ("load epoch",|i| evidence(i).installed.as_mut().expect("load").load.1 += 1),
        ("lost writer",|i| i.functions[1].edit_joined().installations.clear()),
        ("wrong subobject",|i| evidence(i).slot.as_mut().expect("slot").vptr = Some(320)),
        ("lost failure edge",|i| exported_flow(i).installed.as_mut().expect("origin").chain[0].null.clear()),
        ("changed prefix",|i| i.exports.as_mut().expect("exports").tables[0].targets[1] = i.functions[0].entry),
        ("lost load proof",|i| i.functions[0].edit_joined().installed_loads.clear()),
        ("exhaustive promotion",|i| i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0].completeness = Completeness::Exhaustive),
    ],&[("--function","consumer")])?;

    // No export or catalog membership can independently veto a forged word.
    index.exports = None;
    fn revise_producer(i:&mut Index, change:impl FnOnce(&mut InstalledProducer)) {
        let row = &mut i.functions[1];
        let p = row.edit_joined().installed_return.as_mut().expect("producer");
        change(p);
        p.seal = crate::session::sha256::serialized((&p.origin,&p.stamps,&p.positions));
        row.edit_joined().installations = p.installations().collect();
    }
    fn revise_load(i:&mut Index, change:impl FnOnce(&mut IndirectRecord)) {
        let row = &mut i.functions[0];
        let entry = row.entry;
        let site = row.edit_joined().indirect_sites.as_mut().expect("sites").last_mut().expect("load");
        change(site);
        *row.edit_joined().installed_loads.last_mut().expect("seal") = site.installed_load(entry).expect("load");
    }
    matrix(&index,&[
        ("empty producer chain",|i| revise_producer(i,|p| p.origin.chain.clear())),
        ("store before allocation terminator",|i| {
            revise_producer(i,|p| p.positions[0].0 = 0);
            revise_load(i,|s| s.evidence.writers[0].block = 0);
        }),
        ("load before binding terminator",|i| revise_load(i,|s| s.evidence.installed.as_mut().expect("load").load.0 = 0)),
        ("empty epoch with stripped premise",|i| revise_load(i,|s| {
            let crate::InstalledMode::LiveEpoch { crossings } = &mut s.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
            crossings.clear();
            s.evidence.conditions.observed_vptr_stability = false;
            s.evidence.writers[0].conditions = s.evidence.conditions;
        })),
        ("null-only store",|i| {
            revise_producer(i,|p| p.positions[0].0 = 2);
            revise_load(i,|s| s.evidence.writers[0].block = 2);
        }),
        ("missing local prefix",|i| i.functions[1].edit_joined().installed_tables.clear()),
        ("beyond local prefix",|i| revise_load(i,|s| {
            s.evidence.slot.as_mut().expect("slot").offset = 16;
            s.evidence.writers[0].base += 8;
        })),
        ("invented local target",|i| {
            let wrong = i.functions[3].entry;
            revise_load(i,|s| { s.targets[0] = wrong; s.evidence.writers[0].target = wrong; });
        }),
    ],&[("--function","consumer")])?;

    let mut folded = index.clone();
    folded.functions[0].edit_joined().indirect_sites.as_mut().expect("sites").insert(0,IndirectRecord {
        block:Some(1),source:Some(Pc(0,reader.1+1)),kind:SiteKind::ComputedCall,origin:SiteOrigin::Constant,
        completeness:Completeness::Exhaustive,location:None,targets:vec![import],reason:None,
        evidence:IndirectEvidence {derivation:Some(crate::TargetDerivation::FoldedCall),..Default::default()},
    });
    matrix(&folded,&[
        ("folded import masquerades as a virtual crossing",|i| {
            let table = i.functions[1].joined().installed_tables[0].base;
            let target = i.functions[2].entry;
            revise_load(i,|s| crossings(s)[0] = LiveCall::Virtual {block:1,table,slot:8,target});
        }),
    ],&[("--function","consumer")])?;

    let row = &mut index.functions[0];
    row.edit_identity().blocks = 4;
    row.edit_joined().installed_predecessors.push((3,2));
    let joined = row.edit_joined();
    let sites = joined.indirect_sites.as_mut().expect("sites");
    let mut next = sites[0].clone();
    next.source = Some(Pc(0,reader.1+3));
    next.block = Some(3);
    let load = next.evidence.installed.as_mut().expect("load");
    load.load.0 = 3;
    let crate::InstalledMode::LiveEpoch { crossings: next_crossings } = &mut load.evidence else { unreachable!() };
    next_crossings.insert(0,LiveCall::Virtual {block:2,table:s.table,slot:8,target});
    joined.installed_loads.push(next.installed_load(reader).expect("load"));
    sites.push(next);
    fn crossings(s:&mut IndirectRecord) -> &mut Vec<LiveCall> {
        let crate::InstalledMode::LiveEpoch { crossings } = &mut s.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
        crossings
    }
    // A real second installation has the same slot number but another
    // word. Resealing the load must not make those words interchangeable.
    revise_producer(&mut index,|p| {
        p.stamps.push(Stamp {offset:320,table:0x4100,..s});
        p.positions.push((1,1));
    });
    index.functions[1].edit_joined().installed_tables.push(crate::DispatchTable {
        base:0x4100,bits:64,big_endian:false,targets:vec![allocator,allocator],
    });
    let mut scoped = index.clone();
    let row = &mut scoped.functions[0];
    row.edit_joined().installed_loads.remove(0);
    let prior = &mut row.edit_joined().indirect_sites.as_mut().expect("sites")[0];
    prior.origin = SiteOrigin::TableRun;
    prior.reason = Some(IndirectReason::SlotOfReadonlyTablesStoredAtTheVptrOffset);
    prior.evidence = IndirectEvidence {slot:Some(DispatchSlot {offset:8,vptr:Some(0)}),
        derivation:Some(crate::TargetDerivation::All),..Default::default()};
    matrix(&scoped,&[
        ("slotless unrelated call",|i| evidence(i).slot = None),
        ("exhaustive prior excludes installed target",|i| {
            let other = i.functions[3].entry;
            let prior = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0];
            prior.completeness = Completeness::Exhaustive;
            prior.targets[0] = other;
        }),
        ("unrelated constant",|i| i.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0].origin = SiteOrigin::Constant),
        ("absent subobject and no exact word",|i| evidence(i).slot.as_mut().expect("slot").vptr = None),
        ("contradictory truncated writer",|i| {
            let (producer,target) = (i.functions[1].entry,i.functions[2].entry);
            evidence(i).writers.push(writer(producer,target,0x4208));
            evidence(i).installation_witnesses_coalesced = true;
        }),
    ],&[("--function","consumer")])?;

    // The producer's immutable prefix is an independent witness. With
    // only one optional membership left, retaining it would prevent writing.
    {
        let mut tight = scoped.clone();
        let method = &mut tight.functions[2];
        method.edit_joined().method_slots.push((s.table,1));
        method.edit_joined().method_slots_truncated = true;
        force_semantic_overflow(method);
        let mut bytes = Vec::new();
        tight.write(&mut bytes)?;
        let fitted = Index::read(bytes.as_slice())?;
        assert!(fitted.functions[2].joined().method_slots.is_empty());
    }

    // A prior call on a different receiver can pin an unrelated local
    // table only if the independent method inventory also owns the word.
    scoped.functions[2].edit_joined().method_slots.push((0x4200,1));
    evidence(&mut scoped).writers.push(writer(producer,target,0x4208));
    revise_load(&mut scoped,|s| crossings(s)[0] = LiveCall::Virtual {block:2,table:0x4200,slot:8,target});
    fn substitute(i:&mut Index, table:u64, target:Pc) {
        let site = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0];
        site.targets[0] = target;
        site.evidence.writers[0].base = table+8;
        site.evidence.writers[0].target = target;
        revise_load(i,|s| crossings(s)[0] = LiveCall::Virtual {block:2,table,slot:8,target});
    }
    matrix(&scoped,&[
        ("resealed other target",|i| substitute(i,0x4200,i.functions[3].entry)),
        ("resealed other table",|i| substitute(i,0x4300,i.functions[2].entry)),
        ("invented other method",|i| substitute(i,0x4200,Pc(0,0x9000))),
        ("conflicting immutable installed word",|i| substitute(i,0x4100,i.functions[2].entry)),
        ("no method membership",|i| i.functions[2].edit_joined().method_slots.clear()),
    ],&[("--function","consumer")])?;
    // Fitting an unrelated row must not break the consumer's witness.
    let method = &mut scoped.functions[2];
    method.edit_joined().method_slots.extend((0..32).map(|i| (0x4300,i)));
    force_semantic_overflow(method);
    let mut bytes = Vec::new();
    scoped.write(&mut bytes)?;
    let fitted = Index::read(bytes.as_slice())?;
    assert_eq!(fitted.functions[2].joined().method_slots,[(0x4200,1)]);
    assert!(fitted.functions[2].joined().method_slots_truncated);
    matrix(&index,&[
        ("self crossing",|i| revise_load(i,|s| {
            let LiveCall::Virtual {block,..} = &mut crossings(s)[0] else { unreachable!() };
            *block = 3;
        })),
        ("duplicate crossing",|i| revise_load(i,|s| { let c = crossings(s); c.insert(0,c[0]); })),
        ("reversed epoch",|i| revise_load(i,|s| crossings(s).reverse())),
        ("omit virtual crossing",|i| revise_load(i,|s| { crossings(s).remove(0); })),
        ("omit virtual via fabricated sourceless direct",|i| {
            let target = i.functions[3].entry;
            i.functions[0].edit_call_facts().direct.push((2,target,None));
            revise_load(i,|s| { crossings(s).remove(0); });
        }),
        ("direct and virtual at one block",|i| {
            let target = i.functions[3].entry;
            i.functions[0].edit_call_facts().direct.push((2,target,None));
        }),
        ("omit import crossing",|i| revise_load(i,|s| { crossings(s).pop(); })),
        ("load outside binding path",|i| {
            i.functions[0].edit_identity().blocks = 5;
            revise_load(i,|s| s.evidence.installed.as_mut().expect("load").load.0 = 4);
        }),
        ("cross-substituted installed table and word",|i| {
            let wrong = i.functions[3].entry;
            revise_load(i,|s| {
                let LiveCall::Virtual {table,target,..} = &mut crossings(s)[0] else { unreachable!() };
                *table = 0x4100;
                *target = wrong;
            });
        }),
        ("invented crossed word",|i| {
            let wrong = i.functions[3].entry;
            revise_load(i,|s| {
                let LiveCall::Virtual {target,..} = &mut crossings(s)[0] else { unreachable!() };
                *target = wrong;
            });
        }),
    ],&[("--function","consumer")])
}

#[test]
fn installed_link_cannot_shift_downgrade_or_reuse_a_shorter_prefix() -> Result {
    use ir_analysis::codeptr::flow::{Generation,InstalledReturn,ReturnArm};
    let mut index = fixture(&["reader"]);
    let caller = index.functions[0].entry;
    let (binding,entry,writer,target) = (Pc(0,0x1700),Pc(0,0x2100),Pc(0,0x2200),Pc(0,0x2300));
    let s = Stamp {table:0x2400,register:0,returned:true,offset:320,..stamp(writer)};
    let layout = crate::DispatchTable {base:s.table,bits:64,big_endian:false,targets:vec![target,target]};
    let mut producer = crate::InstalledProducer::new(InstalledReturn {
        chain:vec![ReturnArm {owner:entry,route:vec![2,1],source:entry,tail:false,null:vec![vec![3]],
            alternatives:vec![],reloads:vec![],cleanup_slots:vec![16]}],
        generation:Generation {block:0,source:Pc(0,0x2110),publication:None},
        constructor:Some((1,entry,writer)),
    },vec![s],vec![]);
    producer.prefix = Some(crate::session::sha256::serialized([&layout]));
    let contract = &mut index.header.semantic_contract;
    contract.linked_exports.push(crate::whole::LinkedLibrary {name:"dependency".into(),declared:false,
        sha1:"b".repeat(40),exports_sha256:"c".repeat(64),bound:1,
        placement:ir_analysis::effects::Placement {start:0,end:0x1000,window:0x2000}});
    contract.linked_installations.push((binding,producer));
    index.objects.push(crate::ObjectName {base:binding.1,size:0,name:"dependency!new".into(),
        provenance:Some(crate::ObjectProvenance::PeImport)});
    index.linked_dispatch.push(layout);
    index.linked_dispatch_entries.push(target);
    let row = &mut index.functions[0];
    row.edit_identity().blocks = 2;
    row.edit_joined().installed_predecessors = vec![(1,0)];
    row.edit_local().linked_library = true;
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    call(row,0,caller,binding);
    let mut r = site(Pc(0,caller.1+1),target,IndirectReason::InstalledReturnAssumingFieldsUnchanged,IndirectEvidence {
        installed:Some(Box::new(crate::InstalledLoad {binding,call:0,load:(1,0),displacement:320,
            evidence:crate::InstalledMode::LiveEpoch { crossings:vec![] }})),
        linked_exports:vec![crate::LinkedStamp {binding,entry,stamp:s}],
        conditions:CodePtrConditions {linked_library:true,..Default::default()},
        slot:Some(DispatchSlot {offset:8,vptr:Some(320)}),derivation:Some(crate::TargetDerivation::All),..Default::default()
    });
    r.block = Some(1);
    row.edit_joined().installed_loads.push(r.installed_load(caller).expect("load"));
    row.edit_joined().indirect_sites = Some(vec![r]);
    matrix(&index,&[
        ("moved owner",|i| i.header.semantic_contract.linked_installations[0].1.origin.chain[0].owner.1 += 8),
        ("retired slot",|i| i.header.semantic_contract.linked_installations[0].1.origin.chain[0].cleanup_slots.clear()),
        ("changed publication",|i| i.header.semantic_contract.linked_installations[0].1.origin.generation.source.1 += 8),
        ("extended prefix",|i| i.linked_dispatch[0].targets.push(i.linked_dispatch_entries[0])),
        ("short prefix",|i| { i.linked_dispatch[0].targets.pop(); }),
        ("lost import",|i| i.objects.clear()),
        ("lost factory",|i| i.header.semantic_contract.linked_installations.clear()),
        ("shifted downgrade",|i| {
            i.functions[0].edit_joined().installed_loads.clear();
            i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0].reason = Some(IndirectReason::ReturnedStampAssumingFieldsUnchanged);
            evidence(i).installed = None;
            evidence(i).linked_exports[0].binding.1 += 8;
        }),
    ],&[("--function","reader")])?;

    // A second load crosses the first call. Recompute the ordinary load
    // certificate after mutating the crossing: the table must still agree.
    index.header.semantic_contract.assumptions.observed_vptr_stability = true;
    let row = &mut index.functions[0];
    row.edit_identity().blocks = 3;
    row.edit_joined().installed_predecessors = vec![(1,0),(2,1)];
    let joined = row.edit_joined();
    let sites = joined.indirect_sites.as_mut().expect("sites");
    let mut second = sites[0].clone();
    second.source = Some(Pc(0,caller.1+2));
    second.block = Some(2);
    second.evidence.conditions.observed_vptr_stability = true;
    second.evidence.conditions.open_call_preservation = true;
    let load = second.evidence.installed.as_mut().expect("load");
    load.load.0 = 2;
    let crate::InstalledMode::LiveEpoch { crossings: load_crossings } = &mut load.evidence else { unreachable!() };
    load_crossings.push(crate::LiveCall::Virtual {block:1,table:s.table,slot:8,target});
    joined.installed_loads.push(second.installed_load(caller).expect("load seal"));
    sites.push(second);

    // Both placed tables really contain this target. The explicit table
    // remains binding even if truncation makes the pin non-singleton.
    let mut truncated = index.clone();
    truncated.linked_dispatch.push(crate::DispatchTable {base:0x2500,bits:64,big_endian:false,targets:vec![target,target]});
    let row = &mut truncated.functions[0];
    row.edit_joined().installed_loads.remove(0);
    let prior = &mut row.edit_joined().indirect_sites.as_mut().expect("sites")[0];
    prior.origin = SiteOrigin::TableRun;
    prior.reason = Some(IndirectReason::LinkedReadonlyDispatchSlot);
    prior.evidence.installed = None;
    prior.evidence.linked_exports.clear();
    prior.evidence.linked_table = Some(s.table);
    prior.evidence.scan_incomplete = true;
    matrix(&truncated,&[
        ("contradictory truncated linked table",|i| evidence(i).linked_table = Some(0x2500)),
    ],&[("--function","reader")])?;
    let e = evidence(&mut truncated);
    e.linked_table = None;
    e.linked_exports.push(crate::LinkedStamp {binding:Pc(0,0x1710),entry:Pc(0,0x2180),stamp:s});
    matrix(&truncated,&[
        ("contradictory truncated export stamp",|i| evidence(i).linked_exports[0].stamp.table = 0x2500),
    ],&[("--function","reader")])?;

    fn revise(i:&mut Index, change:impl FnOnce(&mut u32,&mut u64,&mut i64,&mut Pc)) {
        let row = &mut i.functions[0];
        let entry = row.entry;
        let r = &mut row.edit_joined().indirect_sites.as_mut().expect("sites")[1];
        let crate::InstalledMode::LiveEpoch { crossings } = &mut r.evidence.installed.as_mut().expect("load").evidence else { panic!("expected live epoch") };
        let crate::LiveCall::Virtual {block,table,slot,target} = &mut crossings[0]
            else { panic!("expected virtual crossing") };
        change(block,table,slot,target);
        row.edit_joined().installed_loads[1] = r.installed_load(entry).expect("load seal");
    }
    matrix(&index,&[
        ("omit linked virtual and premise",|i| {
            let row = &mut i.functions[0];
            let entry = row.entry;
            let r = &mut row.edit_joined().indirect_sites.as_mut().expect("sites")[1];
            let crate::InstalledMode::LiveEpoch { crossings } = &mut r.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
            crossings.clear();
            r.evidence.conditions.observed_vptr_stability = false;
            row.edit_joined().installed_loads[1] = r.installed_load(entry).expect("load seal");
        }),
        ("crossed unbound target",|i| revise(i,|_,_,_,target| target.1 += 8)),
        ("crossed unbound table",|i| revise(i,|_,table,_,_| *table += 8)),
        ("crossed destructor",|i| revise(i,|_,_,slot,_| *slot = 0)),
        ("crossed cleanup method",|i| revise(i,|_,_,slot,_| *slot = 16)),
        ("crossed non-call",|i| revise(i,|block,_,_,_| *block = 0)),
        ("crossed consuming site",|i| revise(i,|block,_,_,_| *block = 2)),
    ],&[("--function","reader")])
}

#[test]
fn folded_transfer_requires_the_same_canonical_direct_call() -> Result {
    let mut index = fixture(&["caller", "callee"]);
    let target = index.functions[1].entry;
    let row = &mut index.functions[0];
    row.edit_identity().blocks = 2;
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    call(row, 0, row.entry, target);
    let mut folded = site(row.entry, target, IndirectReason::CandidatesNotExhaustive, IndirectEvidence {
        derivation: Some(crate::TargetDerivation::FoldedCall), ..Default::default()
    });
    folded.origin = SiteOrigin::Constant;
    folded.completeness = Completeness::Exhaustive;
    row.edit_joined().indirect_sites = Some(vec![folded]);
    fn transfer(i: &mut Index) -> &mut IndirectRecord { &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0] }
    matrix(&index, &[
        ("direct edge without a canonical call", |i| i.functions[0].edit_call_facts().direct.clear()),
        ("another block", |i| transfer(i).block = Some(1)),
        ("out-of-range block", |i| transfer(i).block = Some(2)),
        ("contradictory destination", |i| transfer(i).targets[0] = i.functions[0].entry),
        ("contradictory source", |i| transfer(i).source = Some(Pc(0,0x1004))),
        ("synthetically closed", |i| {
            split_elf(i);
            i.functions[0].fixture_authority(ReadAuthority::UnboundStaticOnly);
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
    index.functions[2].edit_joined().transitive_globals.writes.push(GlobalSpan::ExactRange { start: 0x4800, end: 0x4808 });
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
    f.edit_identity().blocks = 3;
    f.edit_machine().declared = true;
    store(f, publication.cell);
    f.edit_local().accesses[0].site = Some((0, 1));
    f.edit_local().field_deps.push(crate::FieldDep { write: crate::FieldRef::Global(0), read: None, effect: crate::Mutation::Computed, amount: 0 });
    f.edit_joined().transitive_globals.writes.insert(0, GlobalSpan::ExactRange { start: 0x4800, end: 0x4808 });
    f.edit_joined().publication_stores.push(publication);
    f.edit_joined().fresh_stores.push(FreshStore { block: 0, instruction: 0, source: factory, table: 0x4000, receiver_offset: 0 });
    for step in calls {
        call(f, step.block, step.source, target);
        f.edit_joined().checked_uses.push(CheckedUses { step, publications: vec![publication], slots: vec![0,24] });
    }
    let returned = Stamp { returned: true, register: 0, ..stamp(factory) };
    f.edit_joined().confined_return = Some(Box::new(ConfinedReturn { origin: origin.clone(),
        stamps: vec![returned, Stamp { offset: 24, table: 0x4100, ..returned }] }));
    let conditions = CodePtrConditions { declared_body: true, fresh_unaliased: true, ..Default::default() };
    let site = site(reader, target, IndirectReason::FreshObjectDeclaredContract, IndirectEvidence {
        fresh: Some(origin), conditions, writers: vec![FieldWriter { conditions, ..writer(factory, target, 0x4000) }],
        slot: Some(DispatchSlot { offset: 0, vptr: Some(0) }), ..Default::default() });
    let row = &mut index.functions[0];
    row.edit_machine().declared = true;
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    row.edit_joined().confined_loads.push(site.confined_load(reader).expect("sealed load"));
    row.edit_joined().indirect_sites = Some(vec![site]);
    matrix(&index, &[
        ("reordered return slots", |i| i.functions[1].edit_joined().confined_return.as_mut().expect("proof").stamps.swap(0,1)),
        ("dropped return stamp", |i| i.functions[1].edit_joined().confined_return.as_mut().expect("proof").stamps.truncate(1)),
        ("dropped publication", |i| i.functions[1].edit_joined().publication_stores.clear()),
        ("substituted buffer slot", |i| i.functions[1].edit_joined().publication_stores[0].buffer_offset = Some(8)),
        ("reordered use witnesses", |i| i.functions[1].edit_joined().checked_uses.swap(0,1)),
        ("missing second call", |i| i.functions[1].edit_joined().checked_uses.truncate(1)),
        ("swapped call steps", |i| evidence(i).fresh.as_mut().expect("fresh").fresh_except_escaped_to.as_mut().expect("escape").calls.swap(0,1)),
        ("substituted installation", |i| i.functions[1].edit_joined().fresh_stores[0].table = 0x4100),
        ("unsealed load", |i| i.functions[0].edit_joined().confined_loads.clear()),
        ("dropped callee writes", |i| i.functions[2].edit_joined().transitive_globals.writes.clear()),
        ("hidden write behind disjoint callee", |i| {
            let nested = &mut i.functions[3];
            nested.edit_local().accesses.clear();
            nested.edit_joined().direct_globals.writes.clear();
            store(nested, 0x5000);
        }),
    ], &[("--function", "consumer")])?;

    // Unlike a direct cell, a cursor's footprint alone cannot preserve a
    // published buffer element. Bind the offset and require inspected uses.
    let f = &mut index.functions[1];
    let a = &mut f.edit_local().accesses[0];
    a.cell = true;
    a.cell_width = Some(64);
    a.offset = 8;
    f.edit_joined().direct_globals = GlobalFootprint::unknown();
    f.edit_joined().transitive_globals = GlobalFootprint::unknown();
    f.edit_joined().publication_stores[0].buffer_offset = Some(8);
    let publication = f.joined().publication_stores[0];
    let joined = f.edit_joined();
    let origin = &mut joined.confined_return.as_mut().expect("proof").origin;
    let escape = origin.fresh_except_escaped_to.as_mut().expect("escape");
    escape.publications[0] = publication;
    for (use_, call) in joined.checked_uses.iter_mut().zip(&mut escape.calls) {
        call.basis = Preservation::CheckedElementUses;
        use_.step = *call;
        use_.publications[0] = publication;
    }
    let origin = origin.clone();
    evidence(&mut index).fresh = Some(origin);
    let row = &mut index.functions[0];
    row.edit_joined().confined_loads[0] = row.joined().indirect_sites.as_ref().expect("sites")[0].confined_load(reader).expect("buffer");
    let mut exported = index.clone();
    let mut summary = ir_analysis::effects::ExportSummary::opaque_declared(&arch_common::abi::WIN64);
    let returned = exported.functions[1].joined().confined_return.as_ref().expect("return");
    let mut flow = ir_analysis::codeptr::flow::ExportFlow { entry: factory,
        installed: None,
        stamps: vec![returned.stamps[0]], fresh: Some(returned.origin.clone()), extents: vec![] };
    flow.sync_preserved_slots();
    summary.flow = Some(Box::new(flow));
    exported.exports = Some(crate::ExportTable { image: (0x1000,0x6000), summaries_included: true, tables: vec![crate::DispatchTable {
        base: 0x4000, bits: 64, big_endian: false, targets: vec![target] }], symbols: vec![crate::Export {
            name: Some("make".into()), entry: Some(factory), ordinal: None, forward: None, summary: Some(summary) }] });
    matrix(&exported, &[
        ("undeclared argument extent from declared body", |i| {
            let mut ordinary = ir_analysis::effects::ExportSummary::dispatch_only(&arch_common::abi::WIN64);
            ordinary.flow = Some(Box::new(ir_analysis::codeptr::flow::ExportFlow {
                entry: i.functions[1].entry, stamps: vec![], fresh: None,
                installed: None,
                extents: vec![ir_analysis::memory::AccessExtent { register: 1, bytes: 8, alias: None }],
            }));
            ordinary.validate().expect("valid ordinary extent in isolation");
            i.exports.as_mut().expect("exports").symbols[0].summary = Some(ordinary);
        }),
        ("missing exported publication", |i| i.functions[1].edit_joined().publication_stores.clear()),
        ("exported buffer basis", |i| exported_flow(i).fresh.as_mut().expect("fresh").fresh_except_escaped_to.as_mut()
            .expect("escape").calls[0].basis = Preservation::DisjointGlobals),
    ], &[("--function", "factory"), ("--function", "nested")])?;
    matrix(&index, &[
        ("wrong captured slot", |i| i.functions[1].edit_local().accesses[0].offset += 8),
        ("same source, different operation", |i| i.functions[1].edit_local().accesses[0].site = Some((0, 2))),
        ("ambiguous cursor", |i| i.functions[1].edit_local().accesses[0].places = 2),
        ("unchecked element", |i| i.functions[1].edit_joined().checked_uses[0].step.basis = Preservation::DisjointGlobals),
    ], &[("--function", "consumer")])
}

#[test]
fn immutable_table_copy_binds_the_actual_and_both_lanes() -> Result {
    use crate::ownership::{Actual,Binding,CallbackBasis,CallbackCheck,Cursor,Grounding,Payload,Supply,TableCopy};
    use ir_analysis::codeptr::flow::{At,Base};
    use ir_core::ast::{BlockId,Width};
    let mut index = fixture(&["reader","caller","writer","callback","veneer"]);
    let [reader,caller,setter,target] = std::array::from_fn(|i| index.functions[i].entry);
    let field = FieldKey { base:FieldBase::GlobalBase(0x4008), byte_offset:0 };
    let arg = Actual { caller, callee:setter, block:0, source:caller, formal:2, payload:Payload::Constant(0x6000),
        conditions:Default::default(), tail:false };
    call(&mut index.functions[1],0,caller,setter);
    index.functions[1].edit_joined().callback_actuals.push(arg);
    let mut s = site(reader,target,IndirectReason::ObservedMutableCallbackWriters,Default::default());
    s.location = Some(0x4008);
    let w = FieldWriter { parameter:Some(2),instruction:1,..writer(setter,target,0x4008) };
    s.evidence.writers.push(w);
    s.evidence.writer_accounting = Some(WriterAccounting { field, installation:None, coverage:WriterCoverage::OpaqueOrExternal });
    index.functions[2].edit_joined().callback_stores.push(CallbackStore::write(field,&w));
    let copy = TableCopy { call:Supply { caller,block:0,source:caller,callee:setter,tail:false }, formal:2,
        read:At { block:BlockId(0), index:0 }, write:At { block:BlockId(0), index:1 },
        base:0x6000,offset:16,read_align:1,write_align:1,width:Width::new(128).expect("width"),destination:0x4000,lane:8,word:target.1 };
    index.functions[2].edit_joined().callback_bindings.push(Binding::CopyGeometry { owner:setter,read:copy.read,write:copy.write,
        formal:2,offset:16,width:copy.width,read_align:1,write_align:1,destination:0x4000 });
    let path = |base,lane,steps| Grounding { cursor:Cursor { base:Base::Static(base),offset:0 }, lane, steps };
    let basis = CallbackBasis::Grounded { reader:path(0x4008,0,vec![]), writers:vec![path(0x4000,8,vec![Binding::TableCopy(copy)])] };
    let check = CallbackCheck::new(reader,&s,basis,vec![arg]);
    check.bindings(reader,&s,|b| {
        let row = index.functions.iter_mut().find(|r| r.entry == b.owner()).expect("owner");
        row.edit_joined().callback_bindings.push(b.clone());
        row.edit_joined().callback_bindings.sort_unstable();
    });
    index.functions[0].edit_joined().transitive_globals = GlobalFootprint::unknown();
    index.functions[1].edit_joined().transitive_globals = GlobalFootprint::unknown();
    index.functions[0].edit_joined().callback_checks.push(check);
    index.functions[0].edit_joined().indirect_sites = Some(vec![s]);
    fn change(i: &mut Index, mutate: impl Fn(&mut TableCopy)) {
        // Re-seal the consumer and update its dependency together. Neither
        // a digest mismatch nor an absent binding can reject this mutation.
        for b in &mut i.functions[2].edit_joined().callback_bindings {
            if let Binding::TableCopy(c) = b { mutate(c); }
        }
        let row = &mut i.functions[0];
        let mut basis = row.joined().callback_checks[0].basis.clone();
        let CallbackBasis::Grounded { writers,.. } = &mut basis else { unreachable!() };
        let Binding::TableCopy(c) = &mut writers[0].steps[0] else { unreachable!() };
        mutate(c);
        row.edit_joined().callback_checks[0] = CallbackCheck::new(row.entry,&row.joined().indirect_sites.as_ref().expect("site")[0],
            basis,row.joined().callback_checks[0].actuals.clone());
    }
    matrix(&index,&[
        ("wrong source base", |i| change(i,|c| c.base += 16)),
        ("wrong aligned source offset", |i| change(i,|c| c.offset = 32)),
        ("contradictory source geometry for one write", |i| {
            let bindings = &mut i.functions[2].edit_joined().callback_bindings;
            let mut other = bindings.iter().find(|b| matches!(b, Binding::CopyGeometry { .. })).expect("geometry").clone();
            let Binding::CopyGeometry { offset,.. } = &mut other else { unreachable!() };
            *offset = 32;
            bindings.push(other);
            bindings.sort_unstable();
            change(i,|c| c.offset = 32);
        }),
        ("wrong load alignment", |i| change(i,|c| c.read_align = 8)),
        ("fake veneer", |i| {
            i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0].kind = SiteKind::TrampolineCall;
            change(i, |_| {});
        }),
        ("unaligned source", |i| change(i,|c| c.offset += 1)),
        ("wrapping read", |i| change(i,|c| c.offset = -0x7000)),
        ("short copy", |i| change(i,|c| c.width = Width::B64)),
        ("wrong write", |i| change(i,|c| c.write.index += 1)),
        ("wrong lane", |i| change(i,|c| c.lane = 0)),
        ("wrong target", |i| change(i,|c| c.word += 4)),
        ("wrong call", |i| change(i,|c| c.call.block += 1)),
        ("lost supplier", |i| i.functions[1].edit_joined().callback_actuals.clear()),
        ("closed writer", |i| evidence(i).writer_accounting.as_mut().expect("coverage").coverage =
            WriterCoverage::ClosedImageObserved { initializer:None }),
    ],&[("--function","reader")])?;

    // A reader sees +8 on its own object; the caller places that object at
    // 0x4000. The setter has no such relative coordinate.
    let mut object = index.clone();
    object.functions[1].edit_identity().blocks = 2;
    call(&mut object.functions[1],1,caller,reader);
    let field = FieldKey { base:FieldBase::Object(reader), byte_offset:8 };
    let row = &mut object.functions[0];
    let joined = row.edit_joined();
    let s = &mut joined.indirect_sites.as_mut().expect("site")[0];
    s.location = None;
    s.evidence.writer_accounting.as_mut().expect("accounting").field = field;
    s.evidence.writers[0].base = 8;
    let store = CallbackStore::write(field,&s.evidence.writers[0]);
    let mut basis = joined.callback_checks[0].basis.clone();
    let CallbackBasis::Grounded { reader:p,.. } = &mut basis else { unreachable!() };
    p.cursor = Cursor { base:Base::Entry(ir_core::ast::RegId(1)),offset:8 };
    let arg_step = Binding::Argument { call:Supply { caller,block:1,source:caller,callee:reader,tail:false },
        formal:1,value:Cursor { base:Base::Static(0x4000),offset:0 } };
    p.steps.push(arg_step.clone());
    joined.callback_bindings = vec![Binding::Field { owner:reader,block:0,instruction:None,cursor:p.cursor,lane:0 }];
    joined.callback_checks[0] = CallbackCheck::new(reader,s,basis,vec![arg]);
    object.functions[1].edit_joined().callback_bindings.push(arg_step);
    object.functions[2].edit_joined().callback_stores = vec![store];
    matrix(&object,&[("wrong physical lane",|i| change(i,|c| c.lane = 0))],&[("--function","reader")])?;

    let veneer = index.functions[4].entry;
    index.functions[4].edit_joined().callback_bindings.push(Binding::Decode { owner:veneer,word:copy.word,target });
    let row = &mut index.functions[0];
    call(row,0,reader,veneer);
    let binding = Binding::Veneer { call:Supply { caller:reader,block:0,source:reader,callee:veneer,tail:false },source:reader,alignment:8 };
    row.edit_joined().callback_bindings.push(binding.clone());
    row.edit_joined().callback_bindings.sort_unstable();
    let mut basis = row.joined().callback_checks[0].basis.clone();
    let CallbackBasis::Grounded { reader:p,.. } = &mut basis else { unreachable!() };
    p.steps.push(binding);
    let s = &mut row.edit_joined().indirect_sites.as_mut().expect("site")[0];
    s.kind = SiteKind::TrampolineCall;
    row.edit_joined().callback_checks[0] = CallbackCheck::new(reader,s,basis,vec![arg]);
    fn strip_veneer(i: &mut Index, kind: SiteKind) {
        let row = &mut i.functions[0];
        row.edit_joined().indirect_sites.as_mut().expect("site")[0].kind = kind;
        let CallbackBasis::Grounded { reader,.. } = &mut row.edit_joined().callback_checks[0].basis else { unreachable!() };
        reader.steps.clear();
        row.edit_joined().callback_bindings.retain(|b| !matches!(b,Binding::Veneer { .. }));
        change(i, |_| {});
    }
    matrix(&index,&[
        ("missing direct veneer", |i| { i.functions[0].edit_call_facts().direct.clear(); i.functions[0].edit_joined().calls.clear(); }),
        ("different veneer", |i| {
            let other = i.functions[3].entry;
            i.functions[0].edit_call_facts().direct[0].1 = other;
            i.functions[0].edit_joined().calls[0].target = other;
        }),
        ("different veneer input and exit", |i| {
            let row = &mut i.functions[4];
            row.edit_joined().callback_bindings[0] = Binding::Decode { owner:row.entry,word:0x1200,target:Pc(0,0x1200) };
        }),
        ("lost veneer evaluation", |i| i.functions[4].edit_joined().callback_bindings.clear()),
        ("relabel as computed", |i| {
            i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0].kind = SiteKind::ComputedCall;
            change(i, |_| {});
        }),
        ("strip veneer path and reseal as computed", |i| strip_veneer(i,SiteKind::ComputedCall)),
        ("strip veneer path and reseal as jump", |i| strip_veneer(i,SiteKind::IndirectJump)),
    ],&[("--function","reader")])
}

#[test]
fn callback_targets_require_their_supplying_calls() -> Result {
    use crate::ownership::{Actual, CallbackBasis, CallbackCheck, Payload};
    let mut index = fixture(&["reader", "caller", "setter", "callback", "unrelated"]);
    let (reader,caller,setter,target) = (index.functions[0].entry,index.functions[1].entry,index.functions[2].entry,index.functions[3].entry);
    let mut arg = Actual { caller, callee:reader, block:0, source:caller, formal:1, payload:Payload::Constant(target.1),
        conditions:Default::default(), tail:false };
    let mut s = site(reader,target,IndirectReason::CallbackForwardedByKnownCallers,Default::default());
    s.origin = SiteOrigin::Param;
    let row = &mut index.functions[0];
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    row.edit_joined().callback_checks.push(CallbackCheck::new(reader,&s,CallbackBasis::Forwarded(1),vec![arg]));
    row.edit_joined().indirect_sites = Some(vec![s]);
    let row = &mut index.functions[1];
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    row.edit_joined().callback_actuals.push(arg);
    call(row,0,caller,reader);
    fn transfer(i: &mut Index) -> &mut IndirectRecord { &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("site")[0] }
    let mutations: &[Case] = &[
        ("no supplying call", |i| i.functions[1].edit_call_facts().direct.clear()),
        ("no supplying operand", |i| i.functions[1].edit_joined().callback_actuals.clear()),
        ("duplicate operand on dependency", |i| { let a = i.functions[1].joined().callback_actuals[0]; i.functions[1].edit_joined().callback_actuals.push(a); }),
        ("contradictory actual on dependency", |i| {
            let mut a = i.functions[1].joined().callback_actuals[0];
            a.payload = Payload::Constant(0x1400);
            i.functions[1].edit_joined().callback_actuals.push(a);
        }),
        ("another formal", |i| i.functions[1].edit_joined().callback_actuals[0].formal = 9),
        ("unrelated payload", |i| i.functions[1].edit_joined().callback_actuals[0].payload = Payload::Constant(0x1400)),
        ("another target", |i| transfer(i).targets[0] = Pc(0,0x1400)),
        ("upgraded coverage", |i| transfer(i).completeness = Completeness::Exhaustive),
        ("missing derivation", |i| i.functions[0].edit_joined().callback_checks.clear()),
    ];
    matrix(&index,mutations,&[("--function","reader")])?;
    let field = FieldKey { base:FieldBase::Object(reader), byte_offset:16 };
    let w = FieldWriter { parameter:Some(2), ..writer(setter,target,16) };
    arg.callee = setter;
    arg.formal = 2;
    index.functions[2].edit_joined().callback_stores.push(CallbackStore::write(field,&w));
    let row = &mut index.functions[1];
    row.edit_joined().callback_actuals[0] = arg;
    row.edit_call_facts().direct[0].1 = setter;
    row.edit_joined().calls[0].target = setter;
    let row = &mut index.functions[0];
    let joined = row.edit_joined();
    let s = &mut joined.indirect_sites.as_mut().expect("site")[0];
    s.reason = Some(IndirectReason::ObservedMutableCallbackWriters);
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
    joined.callback_checks[0] = CallbackCheck::new(reader,s,basis,vec![arg]);
    let mut bindings = Vec::new();
    joined.callback_checks[0].bindings(reader,s,|b| bindings.push(b.clone()));
    index.functions[1].edit_identity().blocks = 2;
    call(&mut index.functions[1],1,caller,reader);
    for b in bindings {
        let row = index.functions.iter_mut().find(|r| r.entry == b.owner()).expect("origin");
        row.edit_joined().callback_bindings.push(b);
        row.edit_joined().callback_bindings.sort_unstable();
    }
    matrix(&index,mutations,&[("--function","reader")])?;
    matrix(&index,&[
        ("writer made literal", |i| evidence(i).writers[0].parameter = None),
        ("reader grounding removed", |i| { i.functions[1].edit_joined().callback_bindings.pop(); }),
        ("destination substituted", |i| {
            let Binding::Argument { value,.. } = &mut i.functions[1].edit_joined().callback_bindings[0] else { unreachable!() };
            value.base = Base::Static(0x6100);
        }),
        ("erased writer accounting", |i| { transfer(i).reason = None; evidence(i).writer_accounting = None; }),
        ("changed writer conditions", |i| evidence(i).writers[0].conditions.open_call_preservation = true),
        ("cleared store formal", |i| {
            let CallbackStore::Write { parameter,.. } = &mut i.functions[2].edit_joined().callback_stores[0] else { unreachable!() };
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
        let s = site(reader,target,IndirectReason::ObservedMutableCallbackWriters,IndirectEvidence {
            writer_accounting:Some(WriterAccounting { field,coverage:WriterCoverage::OpaqueOrExternal,installation:None }),
            conditions:w.conditions,writers:vec![w],..Default::default()
        });
        let basis = if stack {
            call(&mut index.functions[1],0,caller,reader);
            index.functions[1].edit_joined().transitive_globals = GlobalFootprint::unknown();
            CallbackBasis::StackArgument { offset:40,supplies:vec![Supply { caller,block:0,source:caller,callee:reader,tail:false }] }
        } else {
            for row in &mut index.functions[..2] {
                row.edit_local().inputs.push(1);
                row.edit_local().input_types.insert(1, crate::PortType { scalar: crate::PortScalar::Pointer,
                    shape: Some(crate::ShapeRef(0)), ..Default::default() });
                row.edit_local().shapes = vec![crate::Shape {
                    fields: [8, 16, 24].into_iter().map(|offset| crate::ShapeFieldGroup::Field(crate::ShapeField {
                        offset, width: 64, writes: Vec::new(),
                        reads: vec![crate::PortType { scalar: crate::PortScalar::Pointer, ..Default::default() }],
                    })).collect(),
                    ..Default::default()
                }];
                row.edit_local().param_fields = [8,16,24].into_iter().enumerate().map(|(i,offset)| crate::ParamField {
                    site:(0,i as _),register:1,offset,width:64,write:false,source:None,type_hint:Some(crate::FieldType::Ptr),
                    guarded:false,guards:Vec::new(),arithmetic:crate::AddressArithmetic::Native }).collect();
            }
            CallbackBasis::Layout { register:1,contributors:vec![(caller,1)],signature:[24,16,8].map(|off| (off,64,Some(crate::FieldType::Ptr))),
                writers:vec![Grounding { cursor:Cursor { base:Base::Entry(RegId(1)),offset:40 },lane:0,steps:vec![] }] }
        };
        let check = CallbackCheck::new(reader,&s,basis,vec![]);
        check.bindings(reader,&s,|b| index.functions[usize::from(b.owner()!=reader)].edit_joined().callback_bindings.push(b.clone()));
        index.functions[0].edit_joined().callback_checks.push(check);
        index.functions[0].edit_joined().indirect_sites = Some(vec![s]);
        index.functions[0].edit_joined().transitive_globals = GlobalFootprint::unknown();
        index.functions[1].edit_joined().callback_stores.push(CallbackStore::write(field,&w));
        let cases: &[Case] = if stack { &[
            ("supplying call removed",|i| i.functions[1].edit_call_facts().direct.clear()),
            ("stack offset unbound",|i| i.functions[1].edit_joined().callback_bindings.clear()),
        ] } else { &[
            ("contributor type changed",|i| i.functions[1].edit_local().param_fields[0].type_hint = None),
            ("reader layout truncated",|i| i.functions[0].edit_local().param_fields_truncated = true),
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
    index.functions[1].edit_joined().callback_stores.push(CallbackStore::write(field, &w));
    let mut s = site(reader, target, IndirectReason::SingletonGlobalAssumingNoExternalRuntimeRegistrationOverride, IndirectEvidence {
        writers: vec![w], writer_accounting: Some(WriterAccounting { field, installation: None,
            coverage: WriterCoverage::ClosedImageObserved { initializer: None } }), ..Default::default() });
    s.location = Some(0x4000);
    let row = &mut index.functions[0];
    row.edit_joined().indirect_sites = Some(vec![s]);
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    row.edit_joined().registry_checks.push(RegistryCheck { block: 0, source: reader, cell: 0x4000, initializer: None, writers: vec![w] });
    index.functions[0].edit_joined().registry_catalog = crate::ownership::catalog_digest(index.functions.iter()).map(Box::new);
    matrix(&index, &[
        ("missing check", |i| i.functions[0].edit_joined().registry_checks.clear()),
        ("substituted check cell", |i| i.functions[0].edit_joined().registry_checks[0].cell = 0x5000),
        ("unbound writer", |i| i.functions[0].edit_joined().registry_checks[0].writers.clear()),
        ("wrong registry base", |i| evidence(i).writer_accounting.as_mut().expect("field").field.base = FieldBase::GlobalBase(0x5000)),
        ("missing callback store", |i| i.functions[1].edit_joined().callback_stores.clear()),
        ("forged callback target", |i| {
            let CallbackStore::Write { target, .. } = &mut i.functions[1].edit_joined().callback_stores[0] else { unreachable!() };
            *target = Pc(0, 0x1300);
        }),
        ("disjoint row acquires write", |i| {
            let row = &mut i.functions[3];
            row.edit_joined().direct_globals.writes.insert(0, GlobalSpan::ExactRange { start: 0x4000, end: 0x4008 });
            row.edit_joined().transitive_globals = row.joined().direct_globals.clone();
        }),
    ], &[("--function", "reader")])
}

fn exported_flow(i: &mut Index) -> &mut ir_analysis::codeptr::flow::ExportFlow {
    i.exports.as_mut().expect("exports").symbols[0].summary.as_mut().expect("summary").flow.as_mut().expect("flow")
}

fn numeric() -> Index {
    let mut index = fixture(&["value", "caller"]);
    index.header.semantic_contract = SemanticContract::new(&"a".repeat(40), "gba", arch_common::abi::AAPCS.name, Default::default());
    let fact = RegisterFact::new(0, AbsVal::constant(ir_core::ast::Width::B32, 7)).expect("scalar");
    let row = &mut index.functions[0];
    row.edit_local().inputs.push(0);
    row.edit_transfers().returns.push(fact);
    row.edit_transfers().return_range = Some(crate::ReturnRange { registers: vec![fact], link_mode: None });
    row.edit_joined().caller_arguments.push(crate::CallerArgument { register: 0, sites: 1, value: Some(fact), constants: vec![7],
        origins: vec![], origins_truncated: false, constants_truncated: false, nonconstant_sites: 0 });
    for i in 0..2 {
        row.edit_local().accesses.push(Access { site: Some((0,i)), width: 32, address_bits: 32, base: 0x2000, write: true,
            ..Default::default() });
        row.edit_local().field_deps.push(FieldDep { write: FieldRef::Global(i), read: None, effect: Mutation::ConstWrite, amount: 7 });
    }
    row.edit_joined().direct_globals.writes.push(GlobalSpan::ExactRange { start: 0x2000, end: 0x2004 });
    row.edit_joined().transitive_globals = row.joined().direct_globals.clone();
    let target = row.entry;
    let caller = &mut index.functions[1];
    caller.edit_joined().transitive_globals.writes.push(GlobalSpan::ExactRange { start: 0x2000, end: 0x2004 });
    caller.edit_call_observations().push((0,target,0,Some(fact)));
    call(caller, 0, caller.entry, target);
    caller.edit_joined().calls[0].args.push(crate::CallSiteArg { register: 0, value: crate::CallArgValue::Const { v: 7 } });
    let roots = BTreeMap::from([(caller.entry.into(), caller.name.clone())]);
    crate::numeric::join(&mut index.functions, &arch_common::abi::AAPCS, &roots, None, true,
        (&ir_passes::ReadOnlyImage::new(&[]).expect("empty image"), None), Default::default());
    assert!(index.functions[0].joined().caller_ranges.as_ref().expect("observed").callers_closed);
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
        ("callers reopened", |i| i.functions[0].edit_joined().caller_ranges.as_mut().expect("ranges").callers_closed = false),
        ("internal claimed root", |i| i.functions[0].edit_joined().entry_coverage = Some(crate::EntryCoverage::Root)),
        ("missing loader witness", |i| i.functions[0].edit_joined().entry_witness = None),
        ("return disagrees", |i| i.functions[0].edit_transfers().return_range.as_mut().expect("range").registers[0] =
            RegisterFact::new(0, AbsVal::constant(ir_core::ast::Width::B32, 8)).expect("scalar")),
        ("dropped second store dependency", |i| i.functions[0].edit_local().field_deps.truncate(1)),
        ("reordered stores", |i| i.functions[0].edit_local().field_deps.swap(0,1)),
        ("missing direct writes", |i| i.functions[0].edit_joined().direct_globals.writes.clear()),
        ("missing transitive writes", |i| i.functions[0].edit_joined().transitive_globals.writes.clear()),
    ], &queries)
}

const NO_DEPS: Case = ("dropped all store dependencies", |i| i.functions[0].edit_local().field_deps.clear());
const BAD_OBJECT: Case = ("overflowing object", |i| i.objects[0].size = u64::MAX);
const BAD_ROOT: Case = ("root claimed internal", |i| i.functions[1].edit_joined().entry_coverage = Some(crate::EntryCoverage::Internal));
const BAD_ANNOTATION: Case = ("duplicate annotation", |i| i.annotations.functions.push(i.annotations.functions[0].clone()));
const BAD_CLOSED: Case = ("forged closed argument", |i| i.functions[0].edit_joined().caller_ranges.as_mut().expect("ranges").registers[0] =
    RegisterFact::new(0, AbsVal::constant(ir_core::ast::Width::B32, 8)).expect("scalar"));

#[test]
fn full_object_views_validate_directory_and_rows() -> Result {
    matrix(&numeric(), &[BAD_OBJECT, BAD_ANNOTATION, BAD_CLOSED, BAD_ROOT, NO_DEPS], OBJECT)
}

#[test]
fn section_split_pointer_exposes_an_otherwise_closed_helper() -> Result {
    let abi = &arch_common::abi::SYSV;
    let mut index = fixture(&["helper","root"]);
    index.header.semantic_contract = SemanticContract::new(&"a".repeat(40),"x86",abi.name,Default::default());
    let reg = abi.args[0].0;
    let fact = RegisterFact::new(reg,AbsVal::constant(ir_core::ast::Width::B64,7)).expect("scalar");
    let helper = &mut index.functions[0];
    helper.edit_identity().entry = Pc(arch_common::registers::x86::LONG.0,0x401140);
    helper.edit_local().inputs.push(reg);
    helper.edit_joined().caller_arguments.push(crate::CallerArgument { register:reg,sites:1,value:Some(fact),constants:vec![7],
        origins:vec![],origins_truncated:false,constants_truncated:false,nonconstant_sites:0 });
    let target = helper.entry;
    let root = &mut index.functions[1];
    root.edit_identity().entry = Pc(arch_common::registers::x86::LONG.0,0x401200);
    call(root,0,root.entry,target);
    root.edit_call_observations().push((0,target,reg,Some(fact)));
    root.edit_joined().calls[0].args.push(crate::CallSiteArg { register:reg,value:crate::CallArgValue::Const { v:7 } });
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
        assert_eq!(helper.joined().entry_coverage,Some(expected));
        assert_eq!(helper.joined().caller_ranges.as_ref().expect("observed").callers_closed,gap != 0);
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
    index.functions.extend((0..32).map(|i| {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = Pc(0,0x3000+i*4);
        fixture
    }));
    let roots = BTreeMap::from([(index.functions[1].entry.into(),"caller".into())]);
    let join = |index:&mut Index| crate::numeric::join(&mut index.functions,&arch_common::abi::AAPCS,&roots,None,true,
        (&ir_passes::ReadOnlyImage::new(&[]).expect("empty image"),None),Default::default());
    join(&mut index);
    let reference = crate::DataRef { addr:0x1000,source:None };
    matrix(&index,&[
        ("address taken by caller",|i| i.functions[1].edit_local().data_refs.push(crate::DataRef { addr:0x1000,source:None })),
        ("address taken outside caller cone",|i| i.functions[29].edit_local().data_refs.push(crate::DataRef { addr:0x1000,source:None })),
    ],&[("--function","Update")])?;
    index.functions[29].edit_local().data_refs.push(reference);
    join(&mut index);
    assert_eq!(index.functions[0].joined().entry_coverage,Some(crate::EntryCoverage::AddressTaken));
    assert!(!index.functions[0].joined().caller_ranges.as_ref().expect("observed").callers_closed);
    sparse_function(&index,"Update",2)
}

#[test]
fn sparse_dependency_plans_bind_to_the_validated_source() -> Result {
    let mut index = numeric();
    // Unrelated bodies must never be needed for a one-caller numeric join.
    index.functions.extend((0..32).map(|i| {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = Pc(0,0x3000+i*4);
        fixture
    }));
    let roots = BTreeMap::from([(index.functions[1].entry.into(), "caller".to_string())]);
    crate::numeric::join(&mut index.functions, &arch_common::abi::AAPCS, &roots, None, true,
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
            row.edit_joined().caller_ranges.as_mut().expect("ranges").registers[0] = fact;
            row.edit_joined().caller_arguments[0].value = Some(fact);
            row.edit_joined().caller_arguments[0].constants[0] = 8;
        }),
        ("inflated site count", |i| i.functions[0].edit_joined().caller_ranges.as_mut().expect("ranges").sites += 1),
        ("unobserved argument lane", |i| {
            let ranges = i.functions[0].edit_joined().caller_ranges.as_mut().expect("ranges");
            ranges.registers.push(RegisterFact { register: 1, ..ranges.registers[0] });
        }),
        ("nonargument register", |i| i.functions[0].edit_joined().caller_ranges.as_mut().expect("ranges").registers[0].register = 4),
    ], BODY)?;
    matrix(&numeric(), &[BAD_ROOT, ("lost callee write", |i| i.functions[1].edit_joined().transitive_globals.writes.clear())],
        &[("--function", "caller")])
}

#[test]
fn captured_target_replay_rejects_tampered_witnesses() -> Result {
    use ir_analysis::codeptr::flow::{ExportFlow, Generation, InstalledReturn, ReturnArm};
    use crate::{CapturedCrossing, CapturedRead, InstalledLoad, InstalledMode, InstalledProducer};
    let mut index = fixture(&["consumer", "produce", "method", "allocator", "helper"]);
    let [reader, producer, target, allocator, helper] = std::array::from_fn(|i| index.functions[i].entry);
    let p_row = &mut index.functions[1];
    p_row.edit_identity().blocks = 3;
    call(p_row, 0, producer, allocator);
    let s = Stamp { returned: true, register: 0, ..stamp(producer) };
    let origin = InstalledReturn {
        chain: vec![ReturnArm {
            owner: producer, route: vec![1, 0], source: producer, tail: false,
            null: vec![vec![2]], alternatives: vec![], reloads: vec![], cleanup_slots: vec![],
        }],
        generation: Generation { block: 0, source: producer, publication: None },
        constructor: None,
    };
    let mut prod = InstalledProducer::new(origin.clone(), vec![s], vec![(1, 0)]);
    let flow = ExportFlow { entry: producer, stamps: vec![s], extents: vec![], installed: Some(origin), fresh: None };
    let tables = vec![crate::DispatchTable { base: s.table, bits: 64, big_endian: false, targets: vec![target, target] }];
    prod.bind_prefix(&flow, &tables);
    p_row.edit_joined().installed_tables.clone_from(&tables);
    p_row.edit_joined().installations.extend(prod.installations());
    p_row.edit_joined().installed_return = Some(Box::new(prod));

    let h_row = &mut index.functions[4];
    h_row.edit_identity().blocks = 1;
    h_row.edit_identity().ops = 1;

    let row = &mut index.functions[0];
    row.edit_identity().blocks = 3;
    row.edit_identity().ops = 4;
    call(row, 0, reader, producer);
    call(row, 1, Pc(0, reader.1 + 1), helper);
    row.edit_joined().installed_predecessors = vec![(1, 0), (2, 1)];
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    let conditions = CodePtrConditions { open_call_preservation: true, ..Default::default() };
    let mut r = site(Pc(0, reader.1 + 2), target, IndirectReason::InstalledTargetCaptured, IndirectEvidence {
        installed: Some(Box::new(InstalledLoad {
            binding: producer,
            call: 0,
            load: (1, 0),
            displacement: 0,
            evidence: InstalledMode::CapturedTarget {
                slot_load: (2, 0),
                transfer: 2,
                path: vec![2, 1, 0],
                crossings: vec![CapturedCrossing::Direct { block: 1, target: helper }],
            },
        })),
        conditions,
        slot: Some(DispatchSlot { offset: 8, vptr: Some(0) }),
        writers: vec![FieldWriter { conditions, block: 1, ..writer(producer, target, 0x4008) }],
        derivation: Some(crate::TargetDerivation::All),
        ..Default::default()
    });
    r.block = Some(2);
    row.edit_joined().installed_loads.push(r.installed_load(reader).expect("load seal"));
    row.edit_joined().captured_reads.push(CapturedRead {
        transfer: 2, call: 0, vptr_load: (1, 0), slot_load: (2, 0), displacement: 0, slot_offset: 8,
        conditions: CodePtrConditions::default(),
    });
    row.edit_joined().indirect_sites = Some(vec![r]);

    fn revise_cap(i: &mut Index, change: impl FnOnce(&mut IndirectRecord)) {
        let row = &mut i.functions[0];
        let entry = row.entry;
        let site = &mut row.edit_joined().indirect_sites.as_mut().expect("sites")[0];
        change(site);
        row.edit_joined().installed_loads[0] = site.installed_load(entry).expect("seal");
    }

    matrix(&index, &[
        ("missing captured_reads", |i| i.functions[0].edit_joined().captured_reads.clear()),
        ("mismatched slot_load", |i| i.functions[0].edit_joined().captured_reads[0].slot_load = (2, 1)),
        ("mismatched vptr_load", |i| i.functions[0].edit_joined().captured_reads[0].vptr_load = (1, 1)),
        ("missing direct crossing", |i| revise_cap(i, |s| {
            let InstalledMode::CapturedTarget { crossings, .. } = &mut s.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
            crossings.clear();
        })),
        ("extra fabricated crossing", |i| {
            let h = i.functions[4].entry;
            revise_cap(i, |s| {
                let InstalledMode::CapturedTarget { crossings, .. } = &mut s.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
                crossings.push(CapturedCrossing::Direct { block: 1, target: h });
            });
        }),
        ("retiring helper", |i| i.functions[4].edit_machine().effects.may_retire = true),
        ("unmodeled helper", |i| i.functions[4].edit_local().unmodeled = true),
        ("unknown_call helper", |i| i.functions[4].edit_machine().effects.unknown_call = true),
        ("declared helper", |i| i.functions[4].edit_machine().declared = true),
        ("stability flag set", |i| revise_cap(i, |s| {
            s.evidence.conditions.observed_vptr_stability = true;
            s.evidence.writers[0].conditions.observed_vptr_stability = true;
        })),
        ("wrong reason", |i| revise_cap(i, |s| s.reason = Some(IndirectReason::InstalledReturnAssumingFieldsUnchanged))),
        ("exhaustive promotion", |i| revise_cap(i, |s| s.completeness = Completeness::Exhaustive)),
        ("broken predecessor path", |i| { i.functions[0].edit_joined().installed_predecessors.pop(); }),
        ("slot precedes load in same block", |i| {
            revise_cap(i, |s| {
                let load = s.evidence.installed.as_mut().expect("load");
                load.load = (2, 2);
                let InstalledMode::CapturedTarget { slot_load, .. } = &mut load.evidence else { unreachable!() };
                *slot_load = (2, 1);
            });
            i.functions[0].edit_joined().captured_reads[0].vptr_load = (2, 2);
            i.functions[0].edit_joined().captured_reads[0].slot_load = (2, 1);
        }),
        ("orphan captured_read", |i| {
            i.functions[0].edit_joined().captured_reads.push(CapturedRead {
                transfer: 1, call: 0, vptr_load: (1, 0), slot_load: (2, 0), displacement: 0, slot_offset: 8,
                conditions: CodePtrConditions::default(),
            });
            i.functions[0].edit_joined().captured_reads.sort_unstable();
        }),
        ("unsatisfied captured_read stack_frame premise", |i| {
            i.functions[0].edit_joined().captured_reads[0].conditions.stack_frame = true;
        }),
    ], &[("--function", "consumer")])?;

    // QIDX lazy decode must also pull pre-capture direct-call callees into closure.
    let mut precap = fixture(&["consumer", "produce", "method", "allocator", "helper", "pre_helper"]);
    let [reader, producer, target, allocator, helper, pre_helper] = std::array::from_fn(|i| precap.functions[i].entry);
    let p_row = &mut precap.functions[1];
    p_row.edit_identity().blocks = 3;
    call(p_row, 0, producer, allocator);
    let s = Stamp { returned: true, register: 0, ..stamp(producer) };
    let origin = InstalledReturn {
        chain: vec![ReturnArm {
            owner: producer, route: vec![1, 0], source: producer, tail: false,
            null: vec![vec![2]], alternatives: vec![], reloads: vec![], cleanup_slots: vec![],
        }],
        generation: Generation { block: 0, source: producer, publication: None },
        constructor: None,
    };
    let mut prod = InstalledProducer::new(origin.clone(), vec![s], vec![(1, 0)]);
    let flow = ExportFlow { entry: producer, stamps: vec![s], extents: vec![], installed: Some(origin), fresh: None };
    let tables = vec![crate::DispatchTable { base: s.table, bits: 64, big_endian: false, targets: vec![target, target] }];
    prod.bind_prefix(&flow, &tables);
    p_row.edit_joined().installed_tables.clone_from(&tables);
    p_row.edit_joined().installations.extend(prod.installations());
    p_row.edit_joined().installed_return = Some(Box::new(prod));
    for idx in [4usize, 5usize] {
        precap.functions[idx].edit_identity().blocks = 1;
        precap.functions[idx].edit_identity().ops = 1;
    }
    let row = &mut precap.functions[0];
    row.edit_identity().blocks = 4;
    row.edit_identity().ops = 4;
    call(row, 0, reader, producer);
    call(row, 1, Pc(0, reader.1 + 1), pre_helper);
    call(row, 2, Pc(0, reader.1 + 2), helper);
    row.edit_joined().installed_predecessors = vec![(1, 0), (2, 1), (3, 2)];
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    let conditions = CodePtrConditions { open_call_preservation: true, ..Default::default() };
    let mut r = site(Pc(0, reader.1 + 3), target, IndirectReason::InstalledTargetCaptured, IndirectEvidence {
        installed: Some(Box::new(InstalledLoad {
            binding: producer,
            call: 0,
            load: (2, 0),
            displacement: 0,
            evidence: InstalledMode::CapturedTarget {
                slot_load: (3, 0),
                transfer: 3,
                path: vec![3, 2, 1, 0],
                crossings: vec![CapturedCrossing::Direct { block: 2, target: helper }],
            },
        })),
        conditions,
        slot: Some(DispatchSlot { offset: 8, vptr: Some(0) }),
        writers: vec![FieldWriter { conditions, block: 1, ..writer(producer, target, 0x4008) }],
        derivation: Some(crate::TargetDerivation::All),
        ..Default::default()
    });
    r.block = Some(3);
    row.edit_joined().installed_loads.push(r.installed_load(reader).expect("load seal"));
    row.edit_joined().captured_reads.push(CapturedRead {
        transfer: 3, call: 0, vptr_load: (2, 0), slot_load: (3, 0), displacement: 0, slot_offset: 8,
        conditions: CodePtrConditions::default(),
    });
    row.edit_joined().indirect_sites = Some(vec![r]);
    // Phase-stability regression: pre_helper occupying a vtable slot 0 remains valid on replay.
    precap.functions[5].edit_joined().method_slots.push((s.table + 0x100, 0));
    matrix(&precap, &[
        ("retiring pre-capture helper", |i| i.functions[5].edit_machine().effects.may_retire = true),
        ("unknown_call pre-capture helper", |i| i.functions[5].edit_machine().effects.unknown_call = true),
        ("unresolved_indirect pre-capture helper", |i| i.functions[5].edit_machine().effects.unresolved_indirect = true),
    ], &[("--function", "consumer")])
}

#[test]
fn captured_target_linked_import_and_secondary_rtti_replay_validation() -> Result {
    use ir_analysis::codeptr::flow::{ExportFlow, Generation, InstalledReturn, ReturnArm};
    use crate::{CapturedCrossing, CapturedRead, InstalledLoad, InstalledMode, InstalledProducer, LinkedCapturedHelper, SecondaryRttiWitness};

    // --- Part A: CapturedCrossing::LinkedImport ---
    let mut index = fixture(&["consumer", "produce", "method", "allocator"]);
    index.header.semantic_contract.placement = crate::ImagePlacement::Pe32Plus {
        load_base: 0x1000, loader: crate::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
    };
    index.header.semantic_contract.execution_mode = crate::ExecutionMode::X86Long;
    let [reader, producer, target, allocator] = std::array::from_fn(|i| index.functions[i].entry);
    let import_pc = Pc(0, 0x9000);
    let placed_entry = Pc(0, 0x7e00_0000_0050);
    index.objects.push(crate::ObjectName {
        base: import_pc.1, size: 0, name: "lib.dll!helper".into(), provenance: Some(crate::ObjectProvenance::PeImport),
    });
    index.header.semantic_contract.linked_exports.push(crate::whole::LinkedLibrary {
        name: "lib.dll".into(), declared: false, sha1: "b".repeat(40), exports_sha256: "c".repeat(64),
        bound: 1, placement: ir_analysis::effects::Placement { start: 0, end: 0x1000, window: 0x7e00_0000_0000 },
    });
    index.header.semantic_contract.linked_captured_helpers.push(LinkedCapturedHelper { binding: import_pc, entry: placed_entry });
    let p_row = &mut index.functions[1];
    p_row.edit_identity().blocks = 3;
    call(p_row, 0, producer, allocator);
    let s = Stamp { returned: true, register: 0, ..stamp(producer) };
    let origin = InstalledReturn {
        chain: vec![ReturnArm {
            owner: producer, route: vec![1, 0], source: producer, tail: false,
            null: vec![vec![2]], alternatives: vec![], reloads: vec![], cleanup_slots: vec![],
        }],
        generation: Generation { block: 0, source: producer, publication: None },
        constructor: None,
    };
    let mut prod = InstalledProducer::new(origin.clone(), vec![s], vec![(1, 0)]);
    let flow = ExportFlow { entry: producer, stamps: vec![s], extents: vec![], installed: Some(origin), fresh: None };
    let tables = vec![crate::DispatchTable { base: s.table, bits: 64, big_endian: false, targets: vec![target, target] }];
    prod.bind_prefix(&flow, &tables);
    p_row.edit_joined().installed_tables.clone_from(&tables);
    p_row.edit_joined().installations.extend(prod.installations());
    p_row.edit_joined().installed_return = Some(Box::new(prod));

    let row = &mut index.functions[0];
    row.edit_identity().blocks = 3;
    row.edit_identity().ops = 4;
    call(row, 0, reader, producer);
    call(row, 1, Pc(0, reader.1 + 1), import_pc);
    row.edit_joined().installed_predecessors = vec![(1, 0), (2, 1)];
    row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    let conditions = CodePtrConditions { stack_frame: true, open_call_preservation: true, linked_library: true, ..Default::default() };
    let mut r = site(Pc(0, reader.1 + 2), target, IndirectReason::InstalledTargetCaptured, IndirectEvidence {
        installed: Some(Box::new(InstalledLoad {
            binding: producer,
            call: 0,
            load: (1, 0),
            displacement: 0,
            evidence: InstalledMode::CapturedTarget {
                slot_load: (2, 0),
                transfer: 2,
                path: vec![2, 1, 0],
                crossings: vec![CapturedCrossing::LinkedImport { block: 1, target: import_pc, entry: placed_entry }],
            },
        })),
        conditions,
        slot: Some(DispatchSlot { offset: 8, vptr: Some(0) }),
        writers: vec![FieldWriter { conditions, block: 1, ..writer(producer, target, 0x4008) }],
        derivation: Some(crate::TargetDerivation::All),
        ..Default::default()
    });
    r.block = Some(2);
    row.edit_joined().installed_loads.push(r.installed_load(reader).expect("load seal"));
    row.edit_joined().captured_reads.push(CapturedRead {
        transfer: 2, call: 0, vptr_load: (1, 0), slot_load: (2, 0), displacement: 0, slot_offset: 8,
        conditions: CodePtrConditions::default(),
    });
    row.edit_joined().indirect_sites = Some(vec![r]);
    fn revise(i: &mut Index, change: impl FnOnce(&mut IndirectRecord)) {
        let row = &mut i.functions[0];
        let entry = row.entry;
        let site = &mut row.edit_joined().indirect_sites.as_mut().expect("sites")[0];
        change(site);
        row.edit_joined().installed_loads[0] = site.installed_load(entry).expect("seal");
    }
    matrix(&index, &[
        ("missing linked_captured_helpers binding", |i| i.header.semantic_contract.linked_captured_helpers.clear()),
        ("non-import target in linked_captured_helpers", |i| {
            let local = i.functions[3].entry;
            i.header.semantic_contract.linked_captured_helpers[0].binding = local;
        }),
        ("cross-context linked_captured_helpers entry", |i| {
            i.header.semantic_contract.linked_captured_helpers[0].entry.0 = 1;
        }),
        ("unbound linked library window", |i| i.header.semantic_contract.linked_exports[0].bound = 0),
        ("duplicate unsorted linked_captured_helpers", |i| {
            let h = i.header.semantic_contract.linked_captured_helpers[0];
            i.header.semantic_contract.linked_captured_helpers.push(h);
        }),
        ("Direct variant for import crossing", |i| revise(i, |s| {
            let InstalledMode::CapturedTarget { crossings, .. } = &mut s.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
            let CapturedCrossing::LinkedImport { block, target, .. } = crossings[0] else { unreachable!() };
            crossings[0] = CapturedCrossing::Direct { block, target };
        })),
        ("mismatched helper entry in semantic contract", |i| {
            i.header.semantic_contract.linked_captured_helpers[0].entry.1 += 1;
        }),
        ("mismatched PE DLL prefix for helper import", |i| {
            let binding = i.header.semantic_contract.linked_captured_helpers[0].binding.1;
            let obj = i.objects.iter_mut().find(|o| o.base == binding).expect("import obj");
            obj.name = "other.dll!helper".into();
        }),
        ("ElfImport provenance rejected for PE helper", |i| {
            let binding = i.header.semantic_contract.linked_captured_helpers[0].binding.1;
            let obj = i.objects.iter_mut().find(|o| o.base == binding).expect("import obj");
            obj.provenance = Some(crate::ObjectProvenance::ElfImport);
            obj.name = "helper".into();
        }),
        ("PE helper with sysv ABI rejected", |i| {
            i.header.semantic_contract.abi = "sysv".into();
        }),
        ("helper binding inside library window rejected", |i| {
            let old = i.header.semantic_contract.linked_captured_helpers[0].binding;
            let in_window = Pc(0, 0x7e00_0000_0010);
            i.header.semantic_contract.linked_captured_helpers[0].binding = in_window;
            let obj = i.objects.iter_mut().find(|o| o.base == old.1).expect("import obj");
            obj.base = in_window.1;
            i.functions[0].edit_call_facts().direct[1].1 = in_window;
            i.functions[0].edit_joined().calls[1].target = in_window;
            revise(i, |s| {
                let InstalledMode::CapturedTarget { crossings, .. } = &mut s.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
                let CapturedCrossing::LinkedImport { block, entry, .. } = crossings[0] else { unreachable!() };
                crossings[0] = CapturedCrossing::LinkedImport { block, target: in_window, entry };
            });
        }),
        ("helper binding colliding with local function row", |i| {
            let local = i.functions[3].entry;
            let old = i.header.semantic_contract.linked_captured_helpers[0].binding;
            i.header.semantic_contract.linked_captured_helpers[0].binding = local;
            let obj = i.objects.iter_mut().find(|o| o.base == old.1).expect("import obj");
            obj.base = local.1;
            i.functions[0].edit_call_facts().direct[1].1 = local;
            i.functions[0].edit_joined().calls[1].target = local;
            revise(i, |s| {
                let InstalledMode::CapturedTarget { crossings, .. } = &mut s.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
                let CapturedCrossing::LinkedImport { block, entry, .. } = crossings[0] else { unreachable!() };
                crossings[0] = CapturedCrossing::LinkedImport { block, target: local, entry };
            });
        }),
        ("helper-only contract with invalid ABI", |i| {
            i.header.semantic_contract.abi = "unknown".into();
        }),
        ("incompatible linked factory entry for helper binding", |i| {
            let h = i.header.semantic_contract.linked_captured_helpers[0];
            let other_entry = Pc(h.entry.0, h.entry.1 + 0x10);
            i.header.semantic_contract.linked_exports[0].declared = true;
            i.header.semantic_contract.linked_factories.push((
                crate::LinkedStamp {
                    binding: h.binding,
                    entry: other_entry,
                    stamp: Stamp {
                        returned: true, register: 0, offset: 0,
                        table: 0x7e00_0000_0200, writer: other_entry, store: other_entry,
                        stack_frame: false, open_call_preservation: false,
                    },
                },
                ir_analysis::memory::Freshness {
                    fresh_unaliased: true, depth: 1, aliases: 0, nullable: false,
                    allocator: other_entry, bits: 64, register: 0, min_bytes: 16,
                    fresh_except_escaped_to: None,
                },
            ));
        }),
        ("same-entry declared factory and modeled helper contradiction", |i| {
            let h = i.header.semantic_contract.linked_captured_helpers[0];
            let other_binding = Pc(h.binding.0, h.binding.1 + 0x10);
            i.objects.push(crate::ObjectName {
                base: other_binding.1, size: 0, name: "lib.dll!factory_alias".into(),
                provenance: Some(crate::ObjectProvenance::PeImport),
            });
            i.header.semantic_contract.linked_exports[0].declared = true;
            i.header.semantic_contract.linked_factories.push((
                crate::LinkedStamp {
                    binding: other_binding,
                    entry: h.entry,
                    stamp: Stamp {
                        returned: true, register: 0, offset: 0,
                        table: 0x7e00_0000_0200, writer: h.entry, store: h.entry,
                        stack_frame: false, open_call_preservation: false,
                    },
                },
                ir_analysis::memory::Freshness {
                    fresh_unaliased: true, depth: 1, aliases: 0, nullable: false,
                    allocator: h.entry, bits: 64, register: 0, min_bytes: 16,
                    fresh_except_escaped_to: None,
                },
            ));
        }),
        ("helper entry inside published linked dispatch table", |i| {
            let table_addr = 0x7e00_0000_0100u64;
            let code_witness = Pc(0, 0x7e00_0000_0200);
            i.linked_dispatch_entries.push(code_witness);
            i.linked_dispatch.push(crate::DispatchTable {
                base: table_addr, bits: 64, big_endian: false, targets: vec![code_witness, code_witness],
            });
            i.header.semantic_contract.linked_captured_helpers[0].entry = Pc(0, table_addr);
            revise(i, |s| {
                let InstalledMode::CapturedTarget { crossings, .. } = &mut s.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
                let CapturedCrossing::LinkedImport { block, target, .. } = crossings[0] else { unreachable!() };
                crossings[0] = CapturedCrossing::LinkedImport { block, target, entry: Pc(0, table_addr) };
            });
        }),
        ("missing linked_library condition", |i| revise(i, |s| {
            s.evidence.conditions.linked_library = false;
            s.evidence.writers[0].conditions.linked_library = false;
        })),
        ("missing stack_frame condition on LinkedImport", |i| revise(i, |s| {
            s.evidence.conditions.stack_frame = false;
            s.evidence.writers[0].conditions.stack_frame = false;
        })),
        ("stability flag set on LinkedImport", |i| revise(i, |s| {
            s.evidence.conditions.observed_vptr_stability = true;
            s.evidence.writers[0].conditions.observed_vptr_stability = true;
        })),
        ("tampered crossing block", |i| revise(i, |s| {
            let InstalledMode::CapturedTarget { crossings, .. } = &mut s.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
            let CapturedCrossing::LinkedImport { target, entry, .. } = crossings[0] else { unreachable!() };
            crossings[0] = CapturedCrossing::LinkedImport { block: 0, target, entry };
        })),
        ("tampered crossing entry", |i| revise(i, |s| {
            let InstalledMode::CapturedTarget { crossings, .. } = &mut s.evidence.installed.as_mut().expect("load").evidence else { unreachable!() };
            let CapturedCrossing::LinkedImport { block, target, entry } = crossings[0] else { unreachable!() };
            crossings[0] = CapturedCrossing::LinkedImport { block, target, entry: Pc(entry.0, entry.1 + 1) };
        })),
    ], &[("--function", "consumer")])?;

    // --- Part B: negative-vptr secondary_rtti replay validation ---
    let mut rtti = fixture(&["consumer", "ctor", "target"]);
    let [owner, ctor, tgt] = std::array::from_fn(|i| rtti.functions[i].entry);
    let (prim_table, sec_table) = (0x10_000u64, 0x10_100u64);
    let ctor_row = &mut rtti.functions[1];
    ctor_row.edit_identity().blocks = 2;
    ctor_row.edit_identity().ops = 4;
    ctor_row.edit_joined().receiver_stores = vec![
        FreshStore { block: 0, instruction: 1, source: ctor, table: prim_table, receiver_offset: 0 },
        FreshStore { block: 0, instruction: 3, source: Pc(0, ctor.1 + 3), table: sec_table, receiver_offset: 16 },
    ];
    ctor_row.edit_joined().secondary_tables = vec![
        crate::DispatchTable { base: prim_table, bits: 64, big_endian: false, targets: vec![tgt, tgt] },
        crate::DispatchTable { base: sec_table, bits: 64, big_endian: false, targets: vec![owner, owner] },
    ];
    let owner_row = &mut rtti.functions[0];
    owner_row.edit_identity().blocks = 1;
    owner_row.edit_identity().ops = 2;
    owner_row.edit_joined().transitive_globals = GlobalFootprint::unknown();
    let mut rs = site(owner, tgt, IndirectReason::SlotOfReadonlyTablesStoredAtTheVptrOffset, IndirectEvidence {
        slot: Some(DispatchSlot { offset: 8, vptr: Some(-16) }),
        writers: vec![FieldWriter { block: 0, instruction: 1, ..writer(ctor, tgt, prim_table + 8) }],
        derivation: Some(crate::TargetDerivation::All),
        secondary_rtti: vec![SecondaryRttiWitness {
            primary_table: prim_table,
            secondary_table: sec_table,
            primary_store: (ctor, 0, 1),
            secondary_store: (Pc(0, ctor.1 + 3), 0, 3),
            constructor: ctor,
            displacement: 16,
            type_descriptor: 0x20_000,
            target: tgt,
            conditions: CodePtrConditions::default(),
        }],
        ..Default::default()
    });
    rs.block = Some(0);
    rs.origin = SiteOrigin::TableRun;
    owner_row.edit_joined().indirect_sites = Some(vec![rs]);
    matrix(&rtti, &[
        ("positive vptr rejected", |i| {
            i.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0].evidence.slot = Some(DispatchSlot { offset: 8, vptr: Some(16) });
        }),
        ("owner missing from secondary table", |i| {
            let other = i.functions[2].entry;
            i.functions[1].edit_joined().secondary_tables[1].targets = vec![other, other];
        }),
        ("primary table slot mismatch", |i| {
            let other = i.functions[0].entry;
            i.functions[1].edit_joined().secondary_tables[0].targets = vec![other, other];
        }),
        ("missing receiver store", |i| {
            i.functions[1].edit_joined().receiver_stores.pop();
        }),
        ("secondary_rtti marked exhaustive", |i| {
            i.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0].completeness = Completeness::Exhaustive;
        }),
        ("identical primary and secondary store coordinates", |i| {
            let s = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0].evidence.secondary_rtti[0];
            s.secondary_store = s.primary_store;
        }),
        ("secondary witness stack_frame missing on site", |i| {
            let s = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0];
            s.evidence.secondary_rtti[0].conditions.stack_frame = true;
            s.evidence.conditions.stack_frame = false;
        }),
        ("secondary witness open_call_preservation missing on site", |i| {
            let s = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0];
            s.evidence.secondary_rtti[0].conditions.open_call_preservation = true;
            s.evidence.conditions.open_call_preservation = false;
        }),
        ("secondary_rtti with incomplete writer inventory", |i| {
            let s = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0];
            s.evidence.scan_incomplete = true;
        }),
        ("overlapping secondary_tables prefixes rejected", |i| {
            let prim = i.functions[1].joined().secondary_tables[0].base;
            i.functions[1].edit_joined().secondary_tables[1].base = prim + 8;
            i.functions[1].edit_joined().receiver_stores[1].table = prim + 8;
            let s = &mut i.functions[0].edit_joined().indirect_sites.as_mut().expect("sites")[0].evidence.secondary_rtti[0];
            s.secondary_table = prim + 8;
        }),
        ("cross-constructor conflicting immutable word rejected", |i| {
            let prim = i.functions[1].joined().secondary_tables[0].base;
            let other = i.functions[0].entry;
            i.functions[2].edit_joined().secondary_tables = vec![
                crate::DispatchTable { base: prim + 8, bits: 64, big_endian: false, targets: vec![other, other] },
            ];
        }),
    ], &[("--function", "consumer")])
}
