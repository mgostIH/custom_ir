use ir_index::IndirectReason;
use std::{
    fs,
    path::{Path, PathBuf},
};

use ir_analysis::Pc;
use ir_index::{
    Completeness, Header, Index, IndirectRecord, PublishedSummary, SiteKind, SiteOrigin,
};
use serde_json::{Value, json};

#[path = "index_support/mod.rs"]
mod support;
use support::Build;

use ir_sdk::{
    ReportFormat,
    index::{
        open_index,
        query::{self, QueryRequest},
        trace::{self, DiffFormat, TraceAuditRequest, TraceDiffRequest},
        why::{self, TraceDetail},
    },
};
use support::eval_elf as fixture;

fn audit_file(
    index: impl AsRef<Path>,
    trace: impl AsRef<Path>,
    base: Option<u64>,
    fmt: ReportFormat,
) -> ir_sdk::Result<(bool, String)> {
    let mut session = open_index(index)?;
    let index = session.report_snapshot()?;
    let capture = trace::load_trace(index, trace.as_ref(), base)?;
    let report = trace::trace_audit(TraceAuditRequest {
        index,
        trace: &capture,
    })?;
    let mut out = Vec::new();
    trace::write_audit(&report, fmt, &mut out)?;
    Ok((
        report.counts.discrepancies != 0,
        String::from_utf8(out).expect("utf8"),
    ))
}
fn trace_diff(
    index: Option<&str>,
    include: &[&str],
    exclude: &[&str],
    min_hits: u64,
    format: &str,
) -> ir_sdk::Result<String> {
    let read = |paths: &[&str]| {
        paths
            .iter()
            .map(|p| trace::Trace::read_text(Path::new(p)))
            .collect::<Result<Vec<_>, _>>()
    };
    let included = read(include)?;
    let excluded = read(exclude)?;
    let mut session = index.map(open_index).transpose()?;
    let snapshot = session.as_mut().map(|s| s.report_snapshot()).transpose()?;
    let include: Vec<_> = included.iter().map(String::as_str).collect();
    let exclude: Vec<_> = excluded.iter().map(String::as_str).collect();
    let report = trace::trace_diff(TraceDiffRequest {
        index: snapshot,
        include: &include,
        exclude: &exclude,
        min_hits,
    })?;
    let mut out = Vec::new();
    report.write(
        if format == "json" {
            DiffFormat::Json
        } else {
            DiffFormat::Text
        },
        &mut out,
    )?;
    Ok(String::from_utf8(out).expect("result"))
}
fn difference(index: &str, trace: &str) -> Value {
    serde_json::from_str(&trace_diff(Some(index), &[trace], &[], 1, "json").expect("diff"))
        .expect("JSON")
}

struct Captured<'a> {
    index: &'a str,
    trace: &'a str,
    base: Option<u64>,
}
impl<'a> Captured<'a> {
    fn new(index: &'a str, trace: &'a str) -> Self {
        Self {
            index,
            trace,
            base: None,
        }
    }
    fn open(&self) -> ir_sdk::Result<(ir_index::WorkspaceSession, trace::Trace)> {
        let mut session = open_index(self.index)?;
        let capture =
            trace::load_trace(session.report_snapshot()?, Path::new(self.trace), self.base)?;
        Ok((session, capture))
    }
    fn explain(
        &self,
        owner: Option<&str>,
        site: &str,
        detail: TraceDetail,
        format: &str,
    ) -> ir_sdk::Result<String> {
        let (mut session, capture) = self.open()?;
        let report = why::indexed(&mut session, owner, site, Some(&capture), detail)?;
        let mut out = Vec::new();
        why::write(
            &mut out,
            report,
            if format == "json" {
                ReportFormat::Json
            } else {
                ReportFormat::Text
            },
            Some(&session),
        )?;
        Ok(String::from_utf8(out).expect("report"))
    }
    fn touches(&self, symbol: &str) -> String {
        self.query(
            QueryRequest::Touches {
                landmarks: vec![symbol.into()],
                hops: Some(0),
            },
            None,
            "json",
        )
        .expect("touches")
    }
    fn layout(&self, snap: &str, format: &str) -> ir_sdk::Result<String> {
        self.query(
            QueryRequest::Layout {
                selector: "method".into(),
            },
            Some(snap),
            format,
        )
    }
    fn query(
        &self,
        request: QueryRequest,
        snapshot: Option<&str>,
        format: &str,
    ) -> ir_sdk::Result<String> {
        let (mut session, mut trace) = self.open()?;
        if let Some(s) = snapshot {
            trace.attach_snapshots(Path::new(s))?;
        }
        let mut out = Vec::new();
        query::execute(
            &mut session,
            request,
            query::Resources {
                trace: Some(&trace),
                format: if format == "json" {
                    query::Format::Json
                } else {
                    query::Format::Text
                },
                ..Default::default()
            },
            &mut out,
        )?;
        Ok(String::from_utf8(out).expect("query"))
    }
}
fn import_trace(index: &Index, path: &Path, overlay: &Path) -> ir_sdk::Result<bool> {
    let identity = ir_workbench::workspace::Identity::index(&index.header);
    let trace = trace::load_trace(index, path, None)?;
    let proposal = ir_sdk::index::overlay::trace_hypotheses(&index.header, trace)?;
    let result = ir_workbench::workspace::tx::commit(
        overlay,
        &index.header.semantic_contract.sha1,
        identity.overlay_base(),
        None,
        ir_sdk::workspace::ConflictPolicy::Fail,
        &proposal.edits,
    )?;
    Ok(result.changed)
}

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        Self(
            (0..)
                .map(|id| parent.join(format!("custom-ir-trace-{}-{id}", std::process::id())))
                .find(|dir| match fs::create_dir(dir) {
                    Ok(()) => true,
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => false,
                    Err(e) => panic!("create test workspace: {e}"),
                })
                .expect("temporary directory"),
        )
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn path(p: &Path) -> &str {
    p.to_str().expect("UTF-8 path")
}

#[test]
fn trace_audit_classifies_each_edge_and_returns_discrepancies() {
    let scratch = Scratch::new();
    let index = scratch.0.join("sites.jsonl");
    let trace = scratch.0.join("runtime.ndjson");
    let sha = "f".repeat(40);
    let site =
        |src: u64, completeness, reason: Option<IndirectReason>, targets: &[u64]| IndirectRecord {
            block: None,
            source: Some(Pc(0, 0x5000 + src)),
            kind: SiteKind::ComputedCall,
            origin: SiteOrigin::Field,
            completeness,
            location: None,
            reason,
            targets: targets.iter().map(|rva| Pc(0, 0x5000 + rva)).collect(),
            evidence: Default::default(),
        };
    use Completeness::{Corroborated, Exhaustive, Open};
    let narrowed = |src| {
        site(
            src,
            Corroborated,
            Some(IndirectReason::ReceiverScopedReadonlyDispatchSlotNonExcluding),
            &[31],
        )
    };
    let mut truncated = narrowed(7);
    truncated.evidence.scan_incomplete = true;
    let capped = |src, completeness, reason| {
        let mut row = site(src, completeness, reason, &[30]);
        row.evidence.scan_incomplete = true;
        row
    };
    let scanned = |src, scan| {
        let mut row = capped(
            src,
            Corroborated,
            Some(IndirectReason::CandidatesNotExhaustive),
        );
        row.origin = SiteOrigin::TableRun;
        row.block = Some((src - 8) as u32);
        row.evidence.receiver_scan = Some(scan);
        row.evidence.scan_incomplete = false;
        row.evidence.installation_witnesses_coalesced = true;
        row.evidence.derivation = Some(ir_index::TargetDerivation::All);
        row.evidence.slot = Some(ir_index::DispatchSlot {
            offset: 8,
            vptr: Some(0),
        });
        row.evidence.writers.push(ir_index::FieldWriter {
            function: Pc(0, 0x5000),
            source: Some(Pc(0, 0x5000)),
            block: 0,
            instruction: 0,
            base: 0x6008,
            stride: 0,
            count: Some(1),
            parameter: None,
            target: row.targets[0],
            conditions: Default::default(),
        });
        row
    };
    let conditional_leaf = site(
        11,
        Corroborated,
        Some(IndirectReason::ReceiverCorroboratedLeafVtableAssumingVptrUnchanged),
        &[30],
    );
    let mut conditional_scan = site(
        12,
        Corroborated,
        Some(IndirectReason::ReceiverScopedReadonlyDispatchSlotNonExcluding),
        &[30],
    );
    conditional_scan.evidence.conditions.open_call_preservation = true;
    let mixed_leaf = site(
        13,
        Corroborated,
        Some(IndirectReason::ReceiverCorroboratedLeafVtableNonExcluding),
        &[30],
    );
    let sites = vec![
        site(1, Exhaustive, None, &[30]),
        site(2, Corroborated, None, &[31]),
        site(3, Open, None, &[]),
        site(5, Exhaustive, None, &[30]),
        narrowed(6),
        truncated,
        scanned(8, ir_index::ReceiverScan::Scoped),
        capped(
            9,
            Corroborated,
            Some(IndirectReason::ReceiverScopedReadonlyDispatchSlotIncompleteScan),
        ),
        scanned(10, ir_index::ReceiverScan::StructuralLeaf),
        conditional_leaf,
        conditional_scan,
        mixed_leaf,
    ];
    let installation = ir_index::FreshStore {
        block: 0,
        instruction: 0,
        source: Pc(0, 0x5000),
        table: 0x6000,
        receiver_offset: 0,
    };
    let receiver_scopes = sites
        .iter()
        .filter_map(|s| {
            Some(ir_index::ReceiverScope {
                block: s.block?,
                source: s.source?,
                kind: s.kind,
                scan: s.evidence.receiver_scan?,
                slot: s.evidence.slot?,
                installation: Some(installation),
                words: vec![(0x6008, Pc(0, 0x501e))],
            })
        })
        .collect();
    let mut archive = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &sha,
                "x86",
                "sysv",
                ir_index::ImagePlacement::Elf64 {
                    mode: ir_index::ElfPlacement::PositionIndependent,
                    load_base: 0x5000,
                    relro: ir_index::RelroModel::NotAssumed,
                    pltgot: ir_index::PltGotModel::BoundPltMutableResolverSlots,
                },
            ),
            contracts: vec!["test image at base 0x5000: mapped".into()],
        },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_identity().name = "owner".into();
                fixture.edit_identity().entry = Pc(0, 0x5000);
                fixture.edit_joined().indirect_sites = Some(sites);
                fixture.edit_identity().blocks = 3;
                fixture.edit_identity().ops = 4;
                fixture.edit_joined().receiver_stores = vec![installation];
                fixture.edit_joined().receiver_scopes = receiver_scopes;
                fixture.edit_joined().calls = [(2, 31), (13, 30)]
                    .map(|(src, dst)| ir_index::CallEdge {
                        source: Pc(0, 0x5000 + src),
                        target: Pc(0, 0x5000 + dst),
                        kind: ir_index::EdgeKind::IndirectField,
                        reads: None,
                        location: None,
                        args: vec![],
                    })
                    .into();
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().name = "other_owner".into();
                fixture.edit_identity().entry = Pc(0, 0x5010);
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_joined().indirect_sites = Some(vec![site(1, Exhaustive, None, &[40])]);
                fixture
            },
        ],
        ..Default::default()
    };
    let write = |archive: &Index| {
        archive
            .write(fs::File::create(&index).expect("index"))
            .expect("write index")
    };
    write(&archive);
    let header =
        json!({"trace_version":1,"image_sha1":sha,"module_base":"0x9000","truncated":true});
    let mut rows = format!("{header}\n");
    let edge = |src, dst, kind| {
        format!(
            "{}\n",
            json!({"kind":"edge","src_rva":src,"dst_rva":dst,"edge_kind":kind,"count":1})
        )
    };
    for (src, dst) in [(1, 30), (2, 31), (3, 32), (4, 33), (13, 30)] {
        rows += &edge(src, dst, "indirect_call");
    }
    rows += &edge(5, 33, "direct_call");
    fs::write(&trace, &rows).expect("trace");
    let (bad, text) = audit_file(&index, &trace, Some(0x5000), ReportFormat::Json).expect("audit");
    assert!(!bad);
    let report: Value = serde_json::from_str(&text).expect("json");
    assert_eq!(report["truncated"], true);
    assert_eq!(
        report["counts"],
        json!({"matched_closed":0,"ambiguous":1,"matched_corroborated":2,"newly_witnessed_open":1,
        "unmatched_site":1,"discrepancies":0})
    );
    assert_eq!(report["open_sites"][0]["source"], 0x5003);
    let captured = Captured::new(path(&index), path(&trace));
    let explanation: Value = serde_json::from_str(
        &captured
            .explain(Some("0x5010"), "0x5001", TraceDetail::Observations, "json")
            .expect("explain"),
    )
    .expect("why");
    assert_eq!(
        explanation["observations"][0]["trace_consistency"],
        "ambiguous"
    );
    assert_eq!(explanation["observations"][0]["discrepancies"], json!([]));
    let query = captured
        .query(
            QueryRequest::IndirectSites {
                selector: None,
                open_only: false,
                slot: None,
                vptr: None,
                limit: None,
                result_offset: None,
                witness_limit: None,
            },
            None,
            "text",
        )
        .expect("query");
    assert!(query.contains("0x5003/ctx0 ComputedCall Field Open targets=0\n  Observed (observed-trace) -> 0x5020 hit 1×"), "{query}");
    // Missing non-exclusive candidates add witnesses, never contradictions.
    // Neither a complete-looking catalog nor a single indexed owner
    // excludes an unindexed entry into this tail. V1 lacks that evidence.
    fs::write(&trace, format!("{rows}{}", edge(5, 33, "indirect_call"))).expect("unattributed");
    assert!(
        !audit_file(&index, &trace, Some(0x5000), ReportFormat::Json)
            .expect("audit")
            .0
    );
    rows = rows.replacen(r#""trace_version":1"#, r#""trace_version":2"#, 1);
    let edge = |src, dst, kind| {
        format!(
            "{}\n",
            json!({"kind":"edge","owner_rva":0,"src_rva":src,"dst_rva":dst,"edge_kind":kind,"count":1})
        )
    };
    for (src, dst) in [(7, 35), (11, 38), (12, 39), (13, 31)] {
        rows += &edge(src, dst, "indirect_call");
    }
    rows += &edge(5, 33, "indirect_call");
    rows += &edge(6, 34, "indirect_call");
    for (src, dst) in [(8, 35), (9, 36), (10, 37)] {
        rows += &edge(src, dst, "indirect_call");
    }
    fs::write(&trace, rows).expect("write contradictions");
    let (bad, text) = audit_file(&index, &trace, Some(0x5000), ReportFormat::Text).expect("audit");
    assert!(bad);
    assert!(
        text.contains("Trace truncated: capture stopped at its stop budget."),
        "{text}"
    );
    assert_eq!(
        text.matches("DISCREPANCY (observed-trace)").count(),
        3,
        "{text}"
    );
    assert!(
        text.contains("Closed (Exhaustive)") && text.contains("RTTI/receiver-scoped"),
        "{text}"
    );
    archive
        .header
        .contracts
        .push(ir_index::whole::rtti::TRUNCATED_NOTE.into());
    write(&archive);
    let report: Value = serde_json::from_str(
        &audit_file(&index, &trace, Some(0x5000), ReportFormat::Json)
            .expect("audit")
            .1,
    )
    .expect("report");
    assert_eq!(report["counts"]["discrepancies"], 3, "{report}");
    assert_eq!(report["counts"]["newly_witnessed_open"], 7, "{report}");
    assert!(
        report["edges"]
            .as_array()
            .expect("edges")
            .iter()
            .any(|row| row["target"] == 0x5022 && row["status"] == "newly_witnessed_open"),
        "{report}"
    );
    for target in [0x5021, 0x5023, 0x5025] {
        assert!(
            report["edges"]
                .as_array()
                .expect("edges")
                .iter()
                .any(|row| row["target"] == target && row["status"] == "discrepancy"),
            "{report}"
        );
    }
}

#[test]
fn split_elf_relocated_arguments_do_not_disagree_with_static_placeholders() {
    let scratch = Scratch::new();
    let (elf, trace, index) = (
        scratch.0.join("split.elf"),
        scratch.0.join("runtime.json"),
        scratch.0.join("index"),
    );
    fs::write(&elf, fixture::split_callers()).expect("fixture");
    Build::elf(&elf, &index).run();
    let archive = Index::read(fs::read(&index).expect("index").as_slice()).expect("read");
    let row = |pc| {
        archive
            .functions
            .iter()
            .find(|f| f.entry == Pc(0, pc))
            .expect("caller")
    };
    let direct = row(0x401000);
    assert_eq!(direct.joined().calls[0].target, Pc(0, fixture::DECRYPT));
    assert!(direct.joined().calls[0].args.is_empty() && direct.joined().calls[0].reads.is_none());
    assert!(row(0x401180).call_facts().computed.is_empty());
    fs::write(&trace, json!({"trace_version":2,"image_sha1":archive.header.semantic_contract.sha1,"module_base":0,
        "records":[
            {"kind":"call_sample","owner_rva":0x401000,"site_rva":0x401007,"callee_rva":fixture::DECRYPT,"regs":{"rsi":0x77abcd}},
            {"kind":"call_sample","owner_rva":0x401180,"site_rva":0x401187,"callee_rva":fixture::DECRYPT,"regs":{"rsi":0x77abcd}}
        ]}).to_string()).expect("trace");
    let report = support::audit(&index, &trace);
    assert_eq!(report["counts"]["matched_closed"], 1, "{report}");
    assert_eq!(report["counts"]["newly_witnessed_open"], 1, "{report}");
    assert_eq!(report["counts"]["discrepancies"], 0, "{report}");
}

#[test]
fn split_elf_folded_computed_calls_do_not_exclude_runtime_aliases() {
    let scratch = Scratch::new();
    let (elf, trace, index) = (
        scratch.0.join("split.elf"),
        scratch.0.join("runtime.json"),
        scratch.0.join("index"),
    );
    fs::write(&elf, fixture::split_dispatch()).expect("fixture");
    Build::elf(&elf, &index).run();
    let archive = Index::read(fs::read(&index).expect("index").as_slice()).expect("read");
    let row = archive
        .functions
        .iter()
        .find(|f| f.entry == Pc(0, 0x401150))
        .expect("caller");
    assert!(row.authority().is_restricted());
    let site = row
        .joined()
        .indirect_sites
        .iter()
        .flatten()
        .find(|s| s.source == Some(Pc(0, 0x40116c)))
        .expect("call rax");
    assert_eq!(site.targets, [Pc(0, fixture::DECRYPT)]);
    assert_eq!(
        site.evidence.derivation,
        Some(ir_index::TargetDerivation::FoldedCall)
    );
    assert_eq!(site.completeness, Completeness::Corroborated);
    fs::write(&trace, json!({"trace_version":2,"image_sha1":archive.header.semantic_contract.sha1,"module_base":0,
        "records":[{"kind":"call_sample","owner_rva":0x401150,"site_rva":0x40116c,"callee_rva":0x401180,"regs":{"rcx":0x401180}}]
    }).to_string()).expect("trace");
    let report = support::audit(&index, &trace);
    assert_eq!(report["counts"]["newly_witnessed_open"], 1, "{report}");
    assert_eq!(report["counts"]["discrepancies"], 0, "{report}");
    assert_ne!(site.completeness, Completeness::Exhaustive);
}

#[test]
fn folded_candidate_and_direct_call_sharing_a_pc_are_ambiguous() {
    use ir_index::{CallEdge, EdgeKind, GlobalFootprint};
    let scratch = Scratch::new();
    let (elf, trace, index) = (
        scratch.0.join("split.elf"),
        scratch.0.join("runtime.json"),
        scratch.0.join("index"),
    );
    fs::write(&elf, fixture::split_dispatch()).expect("fixture");
    Build::elf(&elf, &index).run();
    let archive = Index::read(fs::read(&index).expect("index").as_slice()).expect("read");
    let caller = archive
        .functions
        .into_iter()
        .find(|f| f.entry == Pc(0, 0x401150))
        .expect("caller");
    assert!(caller.authority().is_restricted());
    let edge = |target, kind| CallEdge {
        source: Pc(0, 0x40116c),
        target: Pc(0, target),
        kind,
        reads: None,
        location: None,
        args: vec![],
    };
    // Failed analysis leaves only legacy edges. A second owner of this PC
    // has just the direct call and is distinguishable by a witnessed root.
    let failed = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().name = caller.name.clone();
        fixture.edit_identity().entry = caller.entry;
        *fixture.edit_diagnostics() = caller.diagnostics().to_vec();
        fixture.edit_joined().direct_globals = GlobalFootprint::unknown();
        fixture.edit_joined().transitive_globals = GlobalFootprint::unknown();
        fixture.edit_joined().calls = vec![
            edge(fixture::DECRYPT, EdgeKind::StaticCall),
            edge(0x401180, EdgeKind::Direct),
        ];
        fixture.fixture_failure("canonical function exceeds block limit".into());
        fixture
    };
    let other = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().name = "other".into();
        fixture.edit_identity().entry = Pc(0, 0x401000);
        fixture.edit_joined().transitive_globals = GlobalFootprint::unknown();
        fixture.edit_joined().calls = vec![edge(0x401180, EdgeKind::Direct)];
        fixture
    };
    let snapshot = Index {
        header: archive.header,
        functions: vec![other, failed],
        ..Default::default()
    };
    snapshot
        .write(fs::File::create(&index).expect("index"))
        .expect("archive");
    let sample = |owner, target| {
        json!({"kind":"call_sample","owner_rva":owner,"site_rva":0x40116c,
        "callee_rva":target,"regs":{"rcx":0x401180}})
    };
    fs::write(&trace, json!({"trace_version":2,"image_sha1":snapshot.header.semantic_contract.sha1,"module_base":0,
        "records":[sample(0x401150,fixture::DECRYPT),sample(0x401150,0x401180),sample(0x401000,0x401180)]
    }).to_string()).expect("trace");
    let report = support::audit(&index, &trace);
    assert_eq!(report["counts"]["ambiguous"], 2, "{report}");
    assert_eq!(report["counts"]["matched_closed"], 1, "{report}");
    assert_eq!(report["counts"]["discrepancies"], 0, "{report}");
}

#[test]
fn computed_call_argument_is_a_site_fact_even_without_a_known_target() {
    let scratch = Scratch::new();
    let elf = scratch.0.join("computed.elf");
    let trace = scratch.0.join("runtime.json");
    let index = scratch.0.join("computed.index");
    let cache = scratch.0.join("computed.qidx");
    let mut image = fixture::image();
    // mov edi,42; call rax; ret
    image[0x10c0..0x10c8].copy_from_slice(&[0xbf, 42, 0, 0, 0, 0xff, 0xd0, 0xc3]);
    fs::write(&elf, image).expect("fixture");
    Build::elf(&elf, &index).run();
    let archive = Index::read(fs::read(&index).expect("index").as_slice()).expect("read");
    ir_index::WorkspaceSession::write_query_cache(&index, &cache).expect("cache");
    for (owner, actual, status) in [
        (None, 7, 0),
        (Some(0x4010c0), 42, 0),
        (Some(0x4010c0), 41, 1),
    ] {
        fs::write(&trace, json!({"trace_version":2,"image_sha1":archive.header.semantic_contract.sha1,"module_base":0,
            "records":[{"kind":"call_sample","owner_rva":owner,"site_rva":"0x4010c5","callee_rva":"0x401180","regs":{"rdi":actual}}]}).to_string()).expect("trace");
        let (bad, report) = audit_file(&index, &trace, None, ReportFormat::Json).expect("audit");
        assert_eq!(bad, status == 1);
        assert_eq!(report.contains("argument rdi="), status == 1, "{report}");
    }
}

#[test]
fn contextless_returns_are_candidates_and_local_layouts_cannot_satisfy_linked_identity() {
    let scratch = Scratch::new();
    let index = scratch.0.join("contexts.index");
    let trace = scratch.0.join("contexts.trace");
    let sha = "e".repeat(40);
    let mut contract = ir_index::SemanticContract::new(
        &sha,
        "gba",
        arch_common::abi::AAPCS.name,
        ir_index::ImagePlacement::Cartridge { load_base: 0 },
    );
    // Link order need not match synthetic address order.
    contract
        .linked_exports
        .push(ir_index::whole::LinkedLibrary {
            name: "other".into(),
            sha1: "d".repeat(40),
            exports_sha256: "a".repeat(64),
            bound: 1,
            declared: false,
            placement: ir_analysis::effects::Placement {
                start: 0x8000,
                end: 0x8100,
                window: 0x5000,
            },
        });
    contract
        .linked_exports
        .push(ir_index::whole::LinkedLibrary {
            name: "dependency".into(),
            sha1: "b".repeat(40),
            exports_sha256: "c".repeat(64),
            bound: 1,
            declared: false,
            placement: ir_analysis::effects::Placement {
                start: 0,
                end: 0x1000,
                window: 0x2000,
            },
        });
    let linked = Pc(0, 0x2100);
    let open = IndirectRecord {
        source: Some(Pc(0, 0x1000)),
        block: Some(0),
        kind: SiteKind::ComputedCall,
        origin: SiteOrigin::Field,
        completeness: Completeness::Open,
        location: None,
        reason: None,
        targets: vec![],
        evidence: Default::default(),
    };
    let dispatch = IndirectRecord {
        source: Some(Pc(0, 0x1004)),
        block: Some(1),
        origin: SiteOrigin::TableRun,
        completeness: Completeness::Corroborated,
        targets: vec![linked],
        evidence: ir_index::IndirectEvidence {
            slot: Some(ir_index::DispatchSlot {
                offset: 0,
                vptr: Some(0),
            }),
            linked_table: Some(0x2000),
            conditions: ir_index::CodePtrConditions {
                linked_library: true,
                ..Default::default()
            },
            ..Default::default()
        },
        ..open.clone()
    };
    Index {
        header: Header {
            semantic_contract: contract,
            ..Default::default()
        },
        functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x1000);
                fixture.edit_identity().name = "owner".into();
                fixture.edit_identity().blocks = 2;
                fixture.edit_identity().ops = 2;
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_joined().indirect_sites = Some(vec![open, dispatch]);
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x1100);
                fixture.edit_identity().name = "target".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 1;
                fixture.edit_transfers().returns = vec![ir_index::RegisterFact {
                    register: 0,
                    bits: 32,
                    unsigned: (42, 42),
                    signed: (42, 42),
                    known_zero: 0,
                    known_one: 0,
                }];
                fixture.edit_joined().method_slots = vec![(0x3000, 0)];
                fixture
            },
        ],
        linked_dispatch: vec![ir_index::DispatchTable {
            base: 0x2000,
            bits: 32,
            big_endian: false,
            targets: vec![linked],
        }],
        linked_dispatch_entries: vec![linked],
        ..Default::default()
    }
    .write(fs::File::create(&index).expect("index"))
    .expect("archive");
    fs::write(&trace,json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":[
        {"kind":"call_sample","site_rva":4096,"site_context":0,"callee_rva":4352,"regs":{"r1":0},"return_reg":41},
        {"kind":"call_sample","site_rva":4096,"site_context":0,"callee_rva":4352,"callee_context":0,"regs":{"r1":0},"return_reg":41},
        {"kind":"vptr_sample","site_rva":4100,"site_context":0,"owner_rva":4096,"owner_context":0,"receiver_addr":8,
         "vptr_rva":12288,"vptr_offset":0,"vptr_at_load":true}
    ]}).to_string()).expect("trace");
    let report = support::audit(&index, &trace);
    assert_eq!(report["counts"]["ambiguous"], 1, "{report}");
    assert_eq!(report["counts"]["discrepancies"], 2, "{report}");
    assert!(report.to_string().contains("callee register bound"));
    assert!(report.to_string().contains("linked-image dispatch table"));
    fs::write(
        &trace,
        json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":[
            {"kind":"edge","src_rva":4100,"src_context":0,"owner_rva":4096,"owner_context":0,
             "edge_kind":"indirect_call","dst_rva":linked.1,"dst_context":0,"count":1}
        ]})
        .to_string(),
    )
    .expect("collision");
    let report: Value = serde_json::from_str(
        &Captured::new(path(&index), path(&trace))
            .explain(None, "0x1004", TraceDetail::Verify, "json")
            .expect("explain"),
    )
    .expect("linked verdict");
    assert_eq!(
        report["observations"][0]["verification"]["verdicts"][0]["blocker"],
        "unbound_linked_image_placement"
    );
    fs::write(&trace,json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":[
        {"kind":"edge","src_rva":4100,"src_context":0,"owner_rva":linked.1,"owner_context":0,
         "edge_kind":"indirect_jump","dst_rva":linked.1,"dst_context":0,"count":1},
        {"kind":"call_sample","site_rva":4100,"site_context":0,"callee_rva":linked.1,"callee_context":0,"regs":{"r1":7}},
        {"kind":"hit","rva":linked.1,"context":0,"count":1},
        {"kind":"snapshot","id":"s","entry_rva":linked.1,"regs":{"t":"0x0"},"memory":[]}
    ]}).to_string()).expect("linked observations");
    let diff = difference(path(&index), path(&trace));
    assert_eq!(diff["functions"], json!([]));
    assert_eq!(diff["block_pcs"][0]["pc"], linked.1);
    assert_eq!(diff["indirect_edges"][0]["target"]["pc"], linked.1);
    let records = [0x1ffc,0x2000,0x2ffc,0x3000,0x5000,0x50fc,0x5100].map(|dst| json!({
        "kind":"edge","src_rva":4100,"src_context":0,"edge_kind":"direct_call","dst_rva":dst,"dst_context":0,"count":1
    }));
    fs::write(
        &trace,
        json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":records}).to_string(),
    )
    .expect("boundaries");
    let diff = difference(path(&index), path(&trace));
    let entries: Vec<_> = diff["functions"]
        .as_array()
        .expect("functions")
        .iter()
        .map(|f| f["pc"].as_u64().expect("pc"))
        .collect();
    assert_eq!(entries, [0x1ffc, 0x3000, 0x5100]);
}

#[test]
fn audit_comparison_budget_rejects_large_cross_products() {
    let scratch = Scratch::new();
    let index = scratch.0.join("bounded.index");
    let trace = scratch.0.join("bounded.trace");
    let sha = "e".repeat(40);
    let sites = (0..256)
        .map(|i| IndirectRecord {
            block: Some(i),
            source: Some(Pc(0, 0x1000)),
            kind: SiteKind::ComputedCall,
            origin: SiteOrigin::Field,
            completeness: Completeness::Open,
            location: None,
            reason: None,
            targets: vec![],
            evidence: Default::default(),
        })
        .collect();
    Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &sha,
                "gba",
                arch_common::abi::AAPCS.name,
                ir_index::ImagePlacement::Cartridge { load_base: 0x1000 },
            ),
            ..Default::default()
        },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().name = "owner".into();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_identity().blocks = 256;
            fixture.edit_identity().ops = 512;
            fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            fixture.edit_joined().indirect_sites = Some(sites);
            fixture
        }],
        ..Default::default()
    }
    .write(fs::File::create(&index).expect("index"))
    .expect("write");
    let header = json!({"trace_version":2,"image_sha1":sha,"module_base":4096});
    let sample = json!({"kind":"call_sample","site_rva":0,"callee_rva":16,"regs":{"r0":1}});
    fs::write(
        &trace,
        format!("{header}\n{}", format!("{sample}\n").repeat(16_000)),
    )
    .expect("trace");
    assert!(
        matches!(audit_file(&index,&trace,None,ReportFormat::Json),Err(e) if e.to_string().contains("comparison budget"))
    );
}

#[test]
fn an_imported_register_hypothesis_can_be_refuted_by_check() {
    use ir_index::overlay::{HypothesisStatus, OverlayProvenance};
    let scratch = Scratch::new();
    let image = scratch.0.join("fixture.elf");
    let trace = scratch.0.join("observations.json");
    let overlay = scratch.0.join("overlay.json");
    let bytes = fixture::image();
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&image, bytes).expect("image");
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
        "kind":"observation","entry_rva":"0x401180","site_rva":"0x401183","reg_ranges":{"rax":[11,19]},"non_null_regs":["rax"]
    }]}).to_string()).expect("trace");
    let p = ir_sdk::Program::<ir_sdk::Elf64>::open_elf(&image).expect("elf");
    let index = ir_sdk::index::IndexBuildRequest::new(&p)
        .build()
        .expect("build")
        .artifact;
    assert!(import_trace(&index, &trace, &overlay).expect("import"));
    assert!(!import_trace(&index, &trace, &overlay).expect("idempotent"));
    let metadata = ir_index::overlay::read_hypotheses_optional(
        &ir_index::overlay::stores::hypotheses_path(&overlay),
    )
    .expect("imported hypotheses");
    assert_eq!(metadata.len(), 2);
    for hypothesis in &metadata {
        assert_eq!(hypothesis.legacy_status, Some(HypothesisStatus::Hypothesis));
        assert_eq!(hypothesis.provenance, OverlayProvenance::ObservedHypothesis);
        assert_eq!(hypothesis.claim["site"], "0x401183");
        let reg = hypothesis.claim["reg"].as_str().expect("register");
        let query = if hypothesis.kind == "non-null" {
            format!("return:{reg}!=0")
        } else {
            let min = hypothesis.claim["min"].as_str().expect("min");
            let max = hypothesis.claim["max"].as_str().expect("max");
            format!("return:{reg}>={min} && {reg}<={max}")
        };
        let report = p
            .function(support::num(&hypothesis.entry))
            .expect("entry")
            .check()
            .assert("return", query.strip_prefix("return:").expect("selector"))
            .run()
            .expect("query");
        assert_eq!(report.outcome(), ir_workbench::claim::Outcome::Refuted);
    }
}

#[test]
fn gba_trace_rva_base_does_not_bind_overlay_to_the_rom_window() {
    let scratch = Scratch::new();
    let rom = scratch.0.join("fixture.gba");
    let trace = scratch.0.join("trace.json");
    let overlay = scratch.0.join("overlay.json");
    let mut bytes = vec![0; 0x104];
    bytes[0x100..].copy_from_slice(&[0x2a, 0x20, 0x70, 0x47]);
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&rom, bytes).expect("ROM");
    fs::write(
        &trace,
        json!({"trace_version":1,"image_sha1":sha,"module_base":"0x08000000","records":[{
            "kind":"observation","entry_rva":"0x100","reg_ranges":{},"non_null_regs":["r0"]
        }]})
        .to_string(),
    )
    .expect("trace");
    let p = ir_sdk::Program::<ir_sdk::Gba>::open_gba(&rom, None).expect("GBA");
    let mut request = ir_sdk::index::IndexBuildRequest::new(&p);
    request
        .options
        .roots
        .push(p.thumb_function(0x0800_0100).expect("entry").address());
    let index = request.build().expect("build").artifact;
    for changed in [true, false] {
        assert_eq!(
            import_trace(&index, &trace, &overlay).expect("import"),
            changed
        );
        let placement = Some(0);
        let imported = ir_index::overlay::Overlay::read(&overlay).expect("overlay");
        assert_eq!(imported.image_base, placement);
        let hyps = ir_index::overlay::read_hypotheses_optional(
            &ir_index::overlay::stores::hypotheses_path(&overlay),
        )
        .expect("hypotheses");
        assert_eq!(hyps[0].entry, "0x8000100");
    }
    ir_workbench::workspace::Identity::image(p.image())
        .check_overlay(&ir_index::overlay::Overlay::read(&overlay).expect("read"))
        .expect("placement");
}

#[test]
fn sha_only_trace_import_cannot_mix_overlay_placements() {
    let scratch = Scratch::new();
    let trace = scratch.0.join("trace.json");
    let overlay = scratch.0.join("overlay.json");
    let sha = "a".repeat(40);
    fs::write(
        &trace,
        json!({"trace_version":1,"image_sha1":sha,"module_base":"0x9000","records":[{
            "kind":"observation","entry_rva":"0x100","reg_ranges":{},"non_null_regs":["rax"]
        }]})
        .to_string(),
    )
    .expect("trace");
    let at = |base| Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &sha,
                "x86",
                "sysv",
                ir_index::ImagePlacement::Elf64 {
                    mode: ir_index::ElfPlacement::PositionIndependent,
                    load_base: base,
                    relro: ir_index::RelroModel::NotAssumed,
                    pltgot: ir_index::PltGotModel::BoundPltMutableResolverSlots,
                },
            ),
            ..Default::default()
        },
        ..Default::default()
    };
    let mut unplaced = at(0);
    unplaced.header.semantic_contract.placement = ir_index::ImagePlacement::Unmapped;
    assert!(import_trace(&unplaced, &trace, &overlay).is_err());
    assert!(!overlay.exists());
    assert!(import_trace(&at(0x5000), &trace, &overlay).expect("first import"));
    let before = fs::read(&overlay).expect("bound overlay");
    assert!(import_trace(&at(0x6000), &trace, &overlay).is_err());
    assert_eq!(fs::read(&overlay).expect("unchanged"), before);
    assert!(!import_trace(&at(0x5000), &trace, &overlay).expect("same placement"));
    let bound = ir_index::overlay::Overlay::read(&overlay).expect("bound overlay");
    assert_eq!(bound.image_base, Some(0x5000));
    let hyps = ir_index::overlay::read_hypotheses_optional(
        &ir_index::overlay::stores::hypotheses_path(&overlay),
    )
    .expect("hypotheses");
    assert_eq!(hyps[0].entry, "0x5100");
    assert_eq!(hyps.len(), 1);
}

#[test]
fn trace_diff_subtracts_keys_after_rebasing_and_merges_sample_channels_once() {
    let dir = Scratch::new();
    let (a, b, x) = (dir.0.join("a"), dir.0.join("b"), dir.0.join("x"));
    let sha = "1".repeat(40);
    let common = [
        json!({"kind":"hit","rva":42,"count":1}),
        json!({"kind":"edge","src_rva":42,"dst_rva":88,"edge_kind":"indirect_call","count":1}),
        json!({"kind":"vptr_sample","site_rva":42,"receiver_addr":15,"vptr_rva":166}),
        json!({"kind":"mem_range","pc_rva":42,"min_addr":16,"max_addr":19,"stride":1,"write":false}),
    ];
    let mut records = common.to_vec();
    records.extend([
        json!({"kind":"hit","rva":44,"count":2}),
        json!({"kind":"hit","rva":45,"count":1}),
        json!({"kind":"call_sample","site_rva":44,"callee_rva":89,"regs":{"rax":7}}),
        json!({"kind":"edge","src_rva":44,"dst_rva":89,"edge_kind":"indirect_call","count":1}),
        json!({"kind":"vptr_sample","site_rva":42,"receiver_addr":15,"vptr_value":166}),
        json!({"kind":"mem_range","pc_rva":42,"min_addr":16,"max_addr":19,"stride":1,"write":true}),
    ]);
    let doc = json!({"trace_version":2,"image_sha1":sha,"arch":"x86","module_base":4096,"records":records});
    let exclude = json!({"trace_version":2,"image_sha1":sha,"arch":"x86","module_base":8192,"records":common});
    let mut ndjson = format!(
        "{}\n",
        json!({"trace_version":2,"image_sha1":sha,"arch":"x86","module_base":12288})
    );
    for record in records
        .iter()
        .filter(|v| v["rva"] != 45 && v["kind"] != "edge")
    {
        ndjson.push_str(&format!("{record}\n"));
    }
    fs::write(&a, doc.to_string()).expect("A");
    fs::write(&b, &ndjson).expect("B");
    fs::write(&x, exclude.to_string()).expect("exclude");
    let (a, b, x) = (path(&a), path(&b), path(&x));
    let run =
        |first, second, format| trace_diff(None, &[first, second], &[x], 2, format).expect("diff");
    for format in ["json", "text"] {
        let cli = run(a, b, format);
        assert_eq!(cli, run(b, a, format));
        if format == "json" {
            let v: Value = serde_json::from_str(&cli).expect("trace difference");
            assert_eq!(v["functions"], json!([{"pc":89,"context":0,"hits":2}]));
            assert_eq!(v["block_pcs"], json!([{"pc":44,"context":0,"hits":4}]));
            assert_eq!(v["indirect_edges"], json!([]));
            assert_eq!(v["call_samples"][0]["hits"], 2);
            assert_eq!(v["call_samples"][0]["target"]["pc"], 89);
            assert_eq!(v["vptr_samples"][0]["vptr"], json!({"external":166}));
            assert_eq!(v["mem_ranges"][0]["write"], true);
            for k in ["call_samples", "vptr_samples", "mem_ranges"] {
                assert_eq!(v[k].as_array().expect("group").len(), 1);
            }
        }
    }
    for (field, value) in [
        ("arch", json!("gba")),
        ("image_sha1", json!("2".repeat(40))),
        ("module_base", json!(u64::MAX)),
        ("records", json!([{"kind":"hit","rva":42,"count":0}])),
    ] {
        let mut bad = exclude.clone();
        bad[field] = value;
        fs::write(x, bad.to_string()).expect("invalid exclusion");
        assert!(trace_diff(None, &[a], &[x], 1, "text").is_err(), "{field}");
    }
}

#[test]
fn trace_diff_rejects_a_report_over_the_budget() {
    let dir = Scratch::new();
    let trace = dir.0.join("big.ndjson");
    let mut text = format!(
        "{}\n",
        json!({"trace_version":2,"image_sha1":"a".repeat(40),"module_base":0,"arch":"x86"})
    );
    for pc in 0..65_600u64 {
        text.push_str(&format!("{}\n", json!({"kind":"hit","rva":pc,"count":1})));
    }
    fs::write(&trace, text).expect("big trace");
    assert!(
        matches!(trace_diff(None,&[path(&trace)],&[],1,"json"),Err(e) if e.to_string().contains("budget exceeded"))
    );
}

#[test]
fn folded_machine_calls_do_not_change_trace_keys_or_pass_a_false_threshold() {
    let dir = Scratch::new();
    let (index, trace, excluded) = (
        dir.0.join("index"),
        dir.0.join("trace"),
        dir.0.join("excluded"),
    );
    let sha = "e".repeat(40);
    let owner = Pc(0, 0x100);
    let pc = Pc(0, 0x108);
    let target = Pc(0, 0x200);
    let site = IndirectRecord {
        source: Some(pc),
        block: Some(0),
        kind: SiteKind::ComputedCall,
        origin: SiteOrigin::Constant,
        completeness: Completeness::Exhaustive,
        location: None,
        reason: None,
        targets: vec![target],
        evidence: ir_index::IndirectEvidence {
            derivation: Some(ir_index::TargetDerivation::FoldedCall),
            ..Default::default()
        },
    };
    let archive = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &sha,
                "x86",
                "sysv",
                ir_index::ImagePlacement::Elf64 {
                    mode: ir_index::ElfPlacement::PositionIndependent,
                    load_base: 0,
                    relro: ir_index::RelroModel::NotAssumed,
                    pltgot: ir_index::PltGotModel::BoundPltMutableResolverSlots,
                },
            ),
            ..Default::default()
        },
        functions: vec![
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = owner;
                f.edit_identity().name = "owner".into();
                f.edit_identity().blocks = 2;
                f.edit_identity().ops = 3;
                f.edit_joined().calls = vec![ir_index::CallEdge {
                    source: pc,
                    target,
                    kind: ir_index::EdgeKind::Direct,
                    reads: None,
                    location: None,
                    args: vec![],
                }];
                *f.edit_call_facts() = ir_index::trace::CallFacts {
                    direct: vec![(0, target, Some(pc))],
                    ..Default::default()
                };
                f.edit_joined().indirect_sites = Some(vec![
                    site.clone(),
                    IndirectRecord {
                        source: None,
                        block: Some(1),
                        evidence: Default::default(),
                        ..site
                    },
                ]);
                f.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                f
            },
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = target;
                f.edit_identity().name = "callee".into();
                f.edit_identity().blocks = 1;
                f.edit_identity().ops = 1;
                f
            },
        ],
        ..Default::default()
    };
    archive
        .write(fs::File::create(&index).expect("index"))
        .expect("folded index");
    let sample =
        json!({"kind":"call_sample","site_rva":pc.1,"callee_rva":target.1,"regs":{"rdi":42}});
    let sample_only =
        json!({"trace_version":2,"arch":"x86","image_sha1":sha,"module_base":0,"records":[sample]});
    let mut capture = sample_only.clone();
    capture["records"]
        .as_array_mut()
        .expect("observations")
        .push(json!({"kind":"edge","src_rva":pc.1,"dst_rva":target.1,
        "edge_kind":"indirect_call","owner_rva":owner.1,"count":1}));
    fs::write(&trace, capture.to_string()).expect("capture");
    fs::write(&excluded, sample_only.to_string()).expect("exclusion");
    let (index, trace, excluded) = (path(&index), path(&trace), path(&excluded));
    let plain: Value =
        serde_json::from_str(&trace_diff(None, &[trace], &[], 1, "json").expect("diff"))
            .expect("plain");
    for (min, subtract) in [(1, false), (2, false), (1, true)] {
        let report: Value = serde_json::from_str(
            &trace_diff(
                Some(index),
                &[trace],
                if subtract {
                    std::slice::from_ref(&excluded)
                } else {
                    &[]
                },
                min,
                "json",
            )
            .expect("diff"),
        )
        .expect("report");
        if min == 1 && !subtract {
            assert_eq!(report["indirect_edges"], plain["indirect_edges"]);
            assert_eq!(report["indirect_edges"][0]["hits"], 1);
            assert_eq!(report["functions"][0]["static"]["call_sites"], 2);
            assert_eq!(report["functions"][0]["static"]["unsourced_call_sites"], 1);
            assert_eq!(report["functions"][1]["hits"], 1);
        } else {
            assert_eq!(report["call_samples"], json!([]));
            assert_eq!(
                report["indirect_edges"]
                    .as_array()
                    .expect("typed calls")
                    .len(),
                usize::from(subtract)
            );
            assert!(
                !report["functions"]
                    .as_array()
                    .expect("functions")
                    .iter()
                    .any(|f| f["pc"] == target.1)
            );
        }
    }
    capture["records"][1]["edge_kind"] = json!("direct_call");
    fs::write(trace, capture.to_string()).expect("explicit direct call");
    let diff: Value = serde_json::from_str(
        &trace_diff(Some(index), &[excluded], &[trace], 1, "json").expect("diff"),
    )
    .expect("json");
    for key in ["functions", "indirect_edges", "call_samples"] {
        assert_eq!(diff[key], json!([]));
    }
}

#[test]
fn trace_feedback_is_presentation_only_sdk() {
    let dir = Scratch::new();
    let (index, trace, snap) = (
        dir.0.join("index"),
        dir.0.join("trace"),
        dir.0.join("snapshot"),
    );
    let sha = "c".repeat(40);
    let pc = |rva: u64| Pc(0, 0x5000 + rva);
    let mut sites = Vec::new();
    let mut records = vec![json!({"kind":"hit","rva":0,"count":7})];
    for (offset, completeness) in [
        (16, Completeness::Corroborated),
        (32, Completeness::Open),
        (48, Completeness::Exhaustive),
    ] {
        let mut site = IndirectRecord {
            block: None,
            source: Some(pc(offset)),
            kind: SiteKind::ComputedCall,
            origin: SiteOrigin::Field,
            completeness,
            location: None,
            reason: None,
            targets: if completeness == Completeness::Open {
                vec![]
            } else {
                vec![pc(256)]
            },
            evidence: Default::default(),
        };
        if offset == 16 {
            site.evidence.conditions.stack_frame = true;
        }
        sites.push(site);
        records.push(
            json!({"kind":"edge","src_rva":offset,"dst_rva":if offset == 48 { 272 } else { 256 },
            "edge_kind":"indirect_call","owner_rva":0,"count":1}),
        );
    }
    records.push(
        json!({"kind":"edge","src_rva":48,"dst_rva":280,"edge_kind":"indirect_call","count":1}),
    );
    let loss = ir_index::FlowLoss {
        source: Some(pc(32)),
        block: None,
        kind: SiteKind::ComputedCall,
        blocker: ir_analysis::codeptr::flow::Blocker::UnknownAddressStore,
        owner: pc(0),
        at_block: Some(0),
        instruction: Some(0),
        receiver: None,
        field: None,
        publications: 0,
        coordinate: None,
        callee: None,
        store: Some(pc(8)),
        stack_interval: None,
        budget: None,
    };
    let archive = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &sha,
                "x86",
                "sysv",
                ir_index::ImagePlacement::Elf64 {
                    mode: ir_index::ElfPlacement::PositionIndependent,
                    load_base: 0x5000,
                    relro: ir_index::RelroModel::NotAssumed,
                    pltgot: ir_index::PltGotModel::BoundPltMutableResolverSlots,
                },
            ),
            ..Default::default()
        },
        functions: vec![
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = pc(0);
                f.edit_identity().name = "owner".into();
                f.edit_identity().blocks = 1;
                f.edit_identity().ops = 3;
                f.edit_joined().indirect_sites = Some(sites);
                f.edit_joined().calls = vec![ir_index::CallEdge {
                    source: pc(16),
                    target: pc(256),
                    kind: ir_index::EdgeKind::IndirectField,
                    args: vec![],
                    location: None,
                    reads: None,
                }];
                f.edit_joined().flow_losses = vec![loss];
                f.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                f
            },
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = pc(128);
                f.edit_identity().name = "supplement_only".into();
                f.edit_identity().blocks = 1;
                f.edit_identity().ops = 1;
                f
            },
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = pc(256);
                f.edit_identity().name = "method".into();
                f.edit_identity().blocks = 1;
                f.edit_identity().ops = 2;
                f.edit_local().inputs = vec![7];
                f.edit_joined().method_slots = vec![(0x6000, 0)];
                f.edit_local().param_fields = vec![
                    ir_index::ParamField {
                        site: (0, 0),
                        register: 7,
                        offset: 8,
                        width: 32,
                        write: false,
                        arithmetic: Default::default(),
                        source: Some(pc(260)),
                        type_hint: Some(ir_index::FieldType::Ptr),
                        guarded: false,
                        guards: vec![],
                    },
                    ir_index::ParamField {
                        site: (0, 1),
                        register: 7,
                        offset: 16,
                        width: 32,
                        write: true,
                        arithmetic: Default::default(),
                        source: Some(pc(264)),
                        type_hint: None,
                        guarded: false,
                        guards: vec![],
                    },
                ];
                f.edit_local().field_deps = vec![ir_index::FieldDep {
                    write: ir_index::FieldRef::Parameter(1),
                    read: Some(ir_index::FieldRef::Parameter(0)),
                    effect: ir_index::Mutation::AffineDec,
                    amount: 2,
                }];
                f
            },
        ],
        ..Default::default()
    };
    archive
        .write(fs::File::create(&index).expect("archive"))
        .expect("write fixture");
    let original = fs::read(&index).expect("original");
    records.push(json!({"kind":"hit","rva":260,"count":9}));
    for base in [0x8000, 0x9000] {
        records.push(json!({"kind":"vptr_sample","site_rva":16,"receiver_addr":base,"vptr_rva":4096,"vptr_offset":0}));
        records.push(json!({"kind":"mem_range","pc_rva":260,"min_addr":base + 8,"max_addr":base + 11,"write":base == 0x9000}));
    }
    records.push(json!({"kind":"mem_range","pc_rva":260,"min_addr":32768,"max_addr":32784,"stride":16,"write":false}));
    let capture = json!({"trace_version":2,"arch":"x86_64","image_sha1":sha,"module_base":65536,"truncated":true,"records":records});
    fs::write(&trace, capture.to_string()).expect("capture");
    let snapshot = json!({"trace_version":2,"image_sha1":sha,"module_base":65536,"truncated":true,"records":[
        {"kind":"snapshot","entry_rva":128,"id":"s","regs":{},"memory":[
            {"addr":"0x8008","bytes_hex":"1122","writable":true},{"addr":"0x800a","bytes_hex":"3344","writable":false},
            {"addr":"0x9008","bytes_hex":"aabbccdd","writable":true}]}]});
    fs::write(&snap, snapshot.to_string()).expect("snapshot");
    let (index, trace, snap) = (path(&index), path(&trace), path(&snap));
    let touches = Captured::new(index, trace).touches("supplement_only");
    assert_eq!(
        serde_json::from_str::<Value>(&touches).expect("coverage")["candidates"],
        json!([])
    );
    let diff = difference(index, trace);
    assert_eq!(diff["functions"][0]["pc"], 0x5000);
    let facts = &diff["functions"][0]["static"];
    assert_eq!(facts["name"], "owner");
    assert_eq!(facts["indirect_sites"], 3);
    assert_eq!(facts["call_sites"], 3);
    let dep = &diff["functions"][1]["static"]["field_deps"][0];
    assert_eq!(dep["effect"], "AffineDec");
    assert_eq!(dep["amount"], 2);
    assert_eq!(dep["may_wrap"], true);
    assert_eq!(dep["read"]["offset"], 8);
    assert_eq!(dep["write"]["offset"], 16);
    assert_eq!(dep["write_site"], json!([[0, 1], 32, pc(264)]));
    for field in [
        "direct_globals",
        "transitive_globals",
        "callback_stores",
        "writer_accounting",
        "field_writers",
    ] {
        assert!(!facts[field].is_null());
    }
    for (field, bad) in [
        ("arch", json!("gba")),
        ("image_sha1", json!("e".repeat(40))),
    ] {
        let mut wrong = capture.clone();
        wrong[field] = bad;
        let invalid = dir.0.join("wrong.trace");
        fs::write(&invalid, wrong.to_string()).expect("wrong image");
        let file = path(&invalid);
        let captured = Captured::new(index, file);
        assert!(
            captured
                .explain(None, "0x5010", TraceDetail::Verify, "json")
                .is_err()
        );
        assert!(
            captured
                .query(
                    QueryRequest::Layout {
                        selector: "method".into()
                    },
                    None,
                    "json"
                )
                .is_err()
        );
        assert!(trace_diff(Some(index), &[file], &[], 1, "json").is_err());
    }
    for format in ["text", "json"] {
        for (site, kind) in [
            ("0x5010", "CorroboratedWithPremise"),
            ("0x5020", "BlockedBy"),
            ("0x5030", "StaticConflict"),
        ] {
            let cli = Captured::new(index, trace)
                .explain(None, site, TraceDetail::Verify, format)
                .expect("why");
            assert!(cli.contains(kind), "{cli}");
            if format == "text" {
                assert!(cli.contains("trace_truncated: true"), "{cli}");
                continue;
            }
            let row = &serde_json::from_str::<Value>(&cli).expect("why")["observations"][0];
            assert_eq!(row["trace_truncated"], true);
            let verdicts = &row["verification"]["verdicts"];
            assert_eq!(verdicts[0]["kind"], kind);
            match site {
                "0x5010" => {
                    assert_eq!(verdicts[0]["premise"], json!({"stack_frame":true}));
                    assert_eq!(row["site"]["completeness"], "corroborated");
                    assert_eq!(verdicts[1]["kind"], "BlockedBy");
                }
                "0x5020" => {
                    assert_eq!(verdicts[0]["blocker"], "unknown_address_store");
                    assert_eq!(verdicts[0]["pc"], json!(pc(8)));
                    assert_eq!(row["site"]["completeness"], "open");
                }
                _ => {
                    assert_eq!(verdicts[0]["target"], json!(pc(272)));
                    assert_eq!(verdicts[1]["kind"], "BlockedBy");
                    assert_eq!(verdicts[1]["blocker"], "unwitnessed_owner");
                }
            }
        }
        let cli = Captured::new(index, trace)
            .layout(snap, format)
            .expect("layout");
        assert!(
            cli.contains("observed-runtime")
                && cli.contains("11223344")
                && cli.contains("aabbccdd"),
            "{cli}"
        );
        if format == "json" {
            let mut report = serde_json::from_str::<Value>(&cli).expect("layout");
            assert_eq!(report["runtime"]["truncated"], true);
            let mut field = report["fields"][0].take();
            let live = field
                .as_object_mut()
                .expect("field")
                .remove("runtime")
                .expect("runtime");
            assert_eq!(live["provenance"], "observed-runtime");
            assert_eq!(live["hits"], 9);
            assert_eq!(live["instances"], 2);
            assert_eq!(live["read_ranges"], 1);
            assert_eq!(live["write_ranges"], 1);
            let mut plain = Vec::new();
            open_index(index)
                .expect("index")
                .query_json("--layout", Some("method"), &mut plain)
                .expect("static layout");
            let unchanged = String::from_utf8(plain).expect("utf8");
            assert_eq!(
                field,
                serde_json::from_str::<Value>(&unchanged).expect("static")["fields"][0]
            );
            let complete = dir.0.join("complete.trace");
            let mut primary = capture.clone();
            primary["truncated"] = json!(false);
            fs::write(&complete, primary.to_string()).expect("complete capture");
            let primary = path(&complete);
            let supplemental = Captured::new(index, primary)
                .layout(snap, "json")
                .expect("layout");
            assert_eq!(
                serde_json::from_str::<Value>(&supplemental).expect("layout")["runtime"]["truncated"],
                true
            );
            let verification = Captured::new(index, primary)
                .explain(None, "0x5010", TraceDetail::Verify, "json")
                .expect("why");
            assert_eq!(
                serde_json::from_str::<Value>(&verification).expect("why")["observations"][0]["trace_truncated"],
                false
            );
        }
    }
    assert_eq!(fs::read(index).expect("after"), original);
    for key in ["module_base", "image_sha1", "arch", "bytes_hex"] {
        let mut bad = snapshot.clone();
        match key {
            "bytes_hex" => bad["records"][0]["memory"][1][key] = json!("ab1"),
            "module_base" => bad[key] = json!(0),
            "image_sha1" => bad[key] = json!("d".repeat(40)),
            _ => bad[key] = json!("mips"),
        }
        fs::write(snap, bad.to_string()).expect("bad snapshot");
        assert!(Captured::new(index, trace).layout(snap, "json").is_err());
    }
}

#[test]
fn v2_premise_discrepancies_sdk() {
    use ir_index::{CallArgValue, CallEdge, CallSiteArg, DispatchSlot, EdgeKind, FieldWriter};
    let dir = Scratch::new();
    let (index, trace) = (dir.0.join("dispatch.index"), dir.0.join("dispatch.json"));
    let sha = "a".repeat(40);
    let pc = |addr| Pc(0, addr);
    let mut sites: Vec<_> = [Completeness::Corroborated, Completeness::Exhaustive]
        .into_iter()
        .enumerate()
        .map(|(i, completeness)| {
            let mut site = IndirectRecord {
                block: None,
                source: Some(pc(0x1010 + i as u64 * 4)),
                kind: SiteKind::ComputedCall,
                origin: SiteOrigin::TableRun,
                completeness,
                location: None,
                reason: None,
                targets: vec![pc(0x1100), pc(0x1104)],
                evidence: Default::default(),
            };
            site.evidence.slot = Some(DispatchSlot {
                offset: 4,
                vptr: Some(8),
            });
            site.evidence.installation_witnesses_coalesced =
                completeness == Completeness::Corroborated;
            site.evidence.writers.push(FieldWriter {
                function: pc(0x1000),
                source: Some(pc(0x1004)),
                block: 0,
                instruction: 0,
                target: pc(0x1100),
                base: 0x2004,
                stride: 0,
                count: Some(1),
                parameter: None,
                conditions: Default::default(),
            });
            site
        })
        .collect();
    sites.push(IndirectRecord {
        block: None,
        source: Some(pc(0x1020)),
        kind: SiteKind::TrampolineCall,
        origin: SiteOrigin::Constant,
        completeness: Completeness::Exhaustive,
        location: None,
        reason: None,
        targets: vec![Pc(1, 0x1140)],
        evidence: Default::default(),
    });
    let archive = Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &sha,
                "gba",
                arch_common::abi::AAPCS.name,
                ir_index::ImagePlacement::Cartridge { load_base: 0x1000 },
            ),
            ..Default::default()
        },
        functions: vec![
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = pc(0x1000);
                f.edit_identity().name = "owner".into();
                f.edit_identity().blocks = 1;
                f.edit_identity().ops = 4;
                f.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                f.edit_joined().calls = vec![
                    CallEdge {
                        source: pc(0x1010),
                        target: pc(0x1104),
                        kind: EdgeKind::IndirectTableRun,
                        location: None,
                        reads: None,
                        args: vec![],
                    },
                    CallEdge {
                        source: pc(0x1014),
                        target: pc(0x1104),
                        kind: EdgeKind::StaticCall,
                        location: None,
                        reads: None,
                        args: vec![],
                    },
                    CallEdge {
                        source: pc(0x1020),
                        target: pc(0x1100),
                        kind: EdgeKind::Direct,
                        location: None,
                        reads: None,
                        args: vec![CallSiteArg {
                            register: 1,
                            value: CallArgValue::Const { v: 42 },
                        }],
                    },
                ];
                f.edit_joined().indirect_sites = Some(sites);
                f
            },
            {
                let mut f = PublishedSummary::fixture();
                f.edit_identity().entry = pc(0x1100);
                f.edit_identity().name = "callee".into();
                f.edit_identity().blocks = 1;
                f.edit_identity().ops = 1;
                f.edit_local().inputs = vec![1];
                f.edit_joined().method_slots = vec![(0x4000, 1)];
                f
            },
        ],
        ..Default::default()
    };
    archive
        .write(fs::File::create(&index).expect("archive"))
        .expect("index");
    let (index, trace) = (path(&index), path(&trace));
    for bad in [false, true] {
        let mut records = vec![
            json!({"kind":"call_sample","owner_rva":0,"site_rva":32,"callee_rva":256,"regs":{"r1":if bad { 41 } else { 42 }}}),
        ];
        for site in [16, 20] {
            records.extend([json!({"kind":"vptr_sample","site_rva":site,"receiver_addr":"0x9000","vptr_rva":4096,"vptr_offset":8}),
                json!({"kind":"edge","src_rva":site,"dst_rva":if bad { 260 } else { 256 },"vptr_rva":4096,"vptr_offset":8,"vptr_at_load":true,"edge_kind":"indirect_call","count":1}),
                json!({"kind":"edge","src_rva":site,"dst_rva":if bad { 260 } else { 256 },"vptr_rva":12288,"vptr_offset":8,"vptr_at_load":true,"edge_kind":"indirect_call","count":1}),
                json!({"kind":"edge","src_rva":site,"dst_rva":260,"vptr_rva":4096,"edge_kind":"indirect_call","count":1}),
                json!({"kind":"edge","src_rva":site,"dst_rva":260,"vptr_rva":4096,"vptr_offset":0,"edge_kind":"indirect_call","count":1}),
                json!({"kind":"edge","src_rva":site,"dst_rva":260,"vptr_rva":8192,"vptr_offset":8,"edge_kind":"indirect_call","count":1}),
                json!({"kind":"call_sample","site_rva":site,"callee_rva":if bad { 264 } else { 256 },"regs":{"r1":7}})]);
        }
        for r in &mut records {
            r["owner_rva"] = json!(0);
            r["owner_context"] = json!(0);
            if r["kind"] == "edge" {
                r["src_context"] = json!(0);
                r["dst_context"] = json!(0);
            } else {
                r["site_context"] = json!(0);
                if r["kind"] == "call_sample" {
                    r["callee_context"] = json!(0);
                }
            }
        }
        fs::write(
            trace,
            json!({"trace_version":2,"image_sha1":sha,"module_base":"0x1000","records":records})
                .to_string(),
        )
        .expect("trace");
        for site in ["0x1010", "0x1014"] {
            let cli = Captured::new(index, trace)
                .explain(None, site, TraceDetail::Observations, "json")
                .expect("why");
            let row = &serde_json::from_str::<Value>(&cli).expect("report")["observations"][0];
            assert_eq!(
                row["trace_consistency"],
                if bad {
                    "discrepancy"
                } else {
                    "newly_witnessed"
                }
            );
            assert_eq!(
                row["discrepancies"].as_array().expect("issues").len(),
                if !bad {
                    0
                } else if site == "0x1010" {
                    1
                } else {
                    2
                }
            );
            assert_eq!(row["site"]["targets"], json!([pc(0x1100), pc(0x1104)]));
        }
        let (mismatch, text) = audit_file(index, trace, None, ReportFormat::Json).expect("audit");
        assert_eq!(mismatch, bad);
        let audit: Value = serde_json::from_str(&text).expect("audit");
        assert_eq!(audit["counts"]["discrepancies"], if bad { 4 } else { 0 });
        assert_eq!(
            audit["counts"]["newly_witnessed_open"],
            2 + usize::from(bad)
        );
        if bad {
            assert!(text.contains("vptr disagrees") && text.contains("argument r1="));
        }
    }
    let records = [
        json!({"kind":"edge","owner_rva":0,"owner_context":0,"src_rva":20,"dst_rva":256,"edge_kind":"indirect_call","src_context":0,"dst_context":1,"count":1}),
        json!({"kind":"call_sample","owner_rva":0,"owner_context":0,"site_rva":20,"site_context":0,"callee_rva":257,"regs":{"r1":7}}),
        json!({"kind":"edge","owner_rva":0,"owner_context":0,"src_rva":20,"src_context":0,"dst_context":0,"dst_rva":260,"vptr_rva":12288,"vptr_offset":8,"edge_kind":"indirect_call","count":1}),
        json!({"kind":"call_sample","owner_rva":0,"site_rva":32,"callee_rva":256,"regs":{"r1":7}}),
        json!({"kind":"call_sample","owner_rva":0,"owner_context":0,"site_rva":32,"site_context":0,"callee_rva":256,"regs":{"r1":41}}),
        json!({"kind":"call_sample","site_rva":32,"site_context":0,"callee_rva":256,"callee_context":0,"regs":{"r1":7}}),
        json!({"kind":"call_sample","site_rva":20,"site_context":1,"callee_rva":256,"regs":{"r1":7}}),
    ];
    fs::write(
        trace,
        json!({"trace_version":2,"image_sha1":sha,"module_base":4096,"records":records})
            .to_string(),
    )
    .expect("contexts");
    let report = support::audit(index, trace);
    assert_eq!(report["counts"]["discrepancies"], 3);
    assert!(report.to_string().contains("argument r1=0x29"));
    assert_eq!(report["counts"]["ambiguous"], 1);
    assert_eq!(report["counts"]["unmatched_site"], 1);
    let touches = Captured::new(index, trace).touches("callee");
    assert_eq!(
        serde_json::from_str::<Value>(&touches).expect("touches")["candidates"]
            .as_array()
            .expect("entries")
            .len(),
        1
    );
    fs::write(
        trace,
        json!({"trace_version":2,"image_sha1":sha,"module_base":4096,"records":[records[0]]})
            .to_string(),
    )
    .expect("thumb");
    let touches = Captured::new(index, trace).touches("callee");
    assert_eq!(
        serde_json::from_str::<Value>(&touches).expect("touches")["candidates"],
        json!([])
    );
    for (sample, expected) in [
        (json!({"kind":"hit","rva":256,"count":1}), 0),
        (json!({"kind":"hit","rva":256,"context":0,"count":1}), 1),
        (
            json!({"kind":"snapshot","id":"T","entry_rva":256,"regs":{"t":"0x1"},"memory":[]}),
            0,
        ),
        (
            json!({"kind":"snapshot","id":"A","entry_rva":257,"regs":{"t":"0x0"},"memory":[]}),
            1,
        ),
        (
            json!({"kind":"mem_range","pc_rva":256,"context":1,"min_addr":4,"max_addr":7,"write":false}),
            0,
        ),
    ] {
        fs::write(
            trace,
            json!({"trace_version":2,"image_sha1":sha,"module_base":4096,"records":[sample]})
                .to_string(),
        )
        .expect("mode");
        let result = Captured::new(index, trace).touches("callee");
        assert_eq!(
            serde_json::from_str::<Value>(&result).expect("touches")["candidates"]
                .as_array()
                .expect("entries")
                .len(),
            expected
        );
    }
}

#[test]
fn unplaced_index_uses_startup_trace_base_and_does_not_compare_relocated_words() {
    use ir_index::{CallArgValue, CallEdge, CallSiteArg, EdgeKind, RegisterFact};
    let dir = Scratch::new();
    let (index, trace) = (dir.0.join("raw.index"), dir.0.join("aslr.json"));
    let sha = "b".repeat(40);
    let mut caller = PublishedSummary::fixture();
    caller.edit_identity().name = "caller".into();
    caller.edit_identity().entry = Pc(0, 0x5000);
    caller.edit_identity().blocks = 1;
    caller.edit_identity().ops = 4;
    caller.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
    caller.edit_joined().calls.push(CallEdge {
        source: Pc(0, 0x5008),
        target: Pc(0, 0x5100),
        kind: EdgeKind::Direct,
        location: None,
        reads: None,
        args: vec![CallSiteArg {
            register: arch_common::abi::SYSV.args[0].0,
            value: CallArgValue::Const { v: 0x5200 },
        }],
    });
    caller.edit_joined().indirect_sites = Some(vec![IndirectRecord {
        block: None,
        source: Some(Pc(0, 0x5010)),
        kind: SiteKind::ComputedCall,
        origin: SiteOrigin::Field,
        completeness: Completeness::Open,
        location: None,
        reason: None,
        targets: vec![],
        evidence: Default::default(),
    }]);
    let mut callee = PublishedSummary::fixture();
    callee.edit_identity().name = "callee".into();
    callee.edit_identity().entry = Pc(0, 0x5100);
    callee.edit_identity().blocks = 1;
    callee.edit_identity().ops = 2;
    callee.edit_local().outputs = vec![0];
    callee.edit_transfers().returns = vec![RegisterFact {
        register: 0,
        bits: 64,
        unsigned: (0x5200, 0x5200),
        signed: (0x5200, 0x5200),
        known_zero: 0,
        known_one: 0,
    }];
    Index {
        header: Header {
            semantic_contract: ir_index::SemanticContract::new(
                &sha,
                "x86",
                "sysv",
                ir_index::ImagePlacement::Unmapped,
            ),
            ..Default::default()
        },
        functions: vec![caller, callee],
        ..Default::default()
    }
    .write(fs::File::create(&index).expect("index"))
    .expect("write");
    let (index, trace) = (path(&index), path(&trace));
    for (base, bad) in [(0x9000, false), (0x5000, true)] {
        fs::write(trace, json!({"trace_version":2,"image_sha1":sha,"module_base":base,"records":[
            {"kind":"call_sample","owner_rva":0,"site_rva":8,"callee_rva":256,"regs":{"rdi":"0x9200"}},
            {"kind":"call_sample","site_rva":16,"callee_rva":256,"regs":{"rdi":"0x9200"},"return_reg":"0x9200"}]}).to_string()).expect("trace");
        let (mismatch, text) =
            audit_file(index, trace, Some(0x5000), ReportFormat::Json).expect("audit");
        assert_eq!(mismatch, bad);
        assert_eq!(text.contains("argument rdi="), bad);
        assert_eq!(text.contains("return 0x9200"), bad);
        let captured = Captured {
            index,
            trace,
            base: Some(0x5000),
        };
        let why = captured
            .explain(None, "0x5010", TraceDetail::Observations, "json")
            .expect("why");
        assert_eq!(why.contains("return 0x9200"), bad);
        let _ = captured.touches("callee");
    }
}

#[test]
fn eval_snapshot_and_pie_placement_sdk() {
    let dir = Scratch::new();
    let image = dir.0.join("fixture.elf");
    let trace = dir.0.join("capture.json");
    let bytes = fixture::image();
    let digest: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&image, bytes).expect("image");
    fs::write(&trace, json!({"trace_version":1,"image_sha1":digest,"module_base":0,"records":[
        {"kind":"hit","rva":"0x401180","count":142},
        {"kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008","rdi":"0x17"},
         "memory":[{"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}]}
    ]}).to_string()).expect("trace");
    let p = ir_sdk::Program::<ir_sdk::Elf64>::open_elf(&image).expect("ELF");
    let snapshot = || {
        trace::Trace::load(&trace, &digest, 0)
            .expect("trace")
            .snapshots
            .remove("entry")
            .expect("entry")
    };
    let replay = p
        .function_by_name("input_dependent")
        .expect("source")
        .eval()
        .snapshot(snapshot())
        .assume_default_mxcsr()
        .run()
        .expect("eval");
    assert_eq!(
        replay.register(ir_sdk::X86Reg::RAX).expect("rax").low_u64(),
        0x17
    );
    assert!(
        p.function_by_name("decrypt")
            .expect("source")
            .eval()
            .snapshot(snapshot())
            .run()
            .is_err()
    );

    let mut bytes = fixture::image();
    bytes[16] = 3; // ET_DYN: snapshot determines placement.
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&image, bytes).expect("PIE");
    fs::write(&trace, json!({"trace_version":2,"image_sha1":sha,"module_base":"0x10000000","records":[
        {"kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008","rdi":"0x17"},
         "memory":[{"addr":"0x800008","bytes_hex":"1000401000000000","writable":true}]}]}).to_string()).expect("snapshot");
    let mut runtime = trace::Trace::load_runtime(&trace, &sha).expect("trace");
    let mut bind = |digest: &str| runtime.check_image(digest).map(|_| runtime.module_base);
    let p = ir_sdk::Program::<ir_sdk::Elf64>::from_elf_bytes_at(
        fs::read(&image).expect("PIE"),
        ir_image::PlacementRequest::bound(None, true, Some(&mut bind)),
    )
    .expect("PIE");
    let result = p
        .function_by_name("input_dependent")
        .expect("entry")
        .eval()
        .snapshot(runtime.snapshots.remove("entry").expect("snapshot"))
        .run()
        .expect("PIE snapshot");
    assert_eq!(
        result.register(ir_sdk::X86Reg::RAX).expect("rax").low_u64(),
        0x17
    );
}
