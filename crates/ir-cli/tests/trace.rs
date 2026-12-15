use std::{fs, path::{Path, PathBuf}};

use ir_analysis::Pc;
use ir_index::{Completeness, FunctionSummary, Header, Index, IndirectRecord, SiteKind, SiteOrigin};
use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
#[allow(dead_code, reason = "this test uses the executable fixture and CLI runner")]
mod fixture;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        Self((0..).map(|id| parent.join(format!("custom-ir-trace-{}-{id}", std::process::id())))
            .find(|dir| match fs::create_dir(dir) {
                Ok(()) => true,
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(e) => panic!("create test workspace: {e}"),
            }).expect("temporary directory"))
    }
}
impl Drop for Scratch { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
fn path(p: &Path) -> &str { p.to_str().expect("UTF-8 path") }

#[test]
fn trace_audit_classifies_each_edge_and_returns_discrepancies() {
    let scratch = Scratch::new();
    let index = scratch.0.join("sites.jsonl");
    let trace = scratch.0.join("runtime.ndjson");
    let sha = "f".repeat(40);
    let site = |src: u64, completeness, reason: Option<&str>, targets: &[u64]| IndirectRecord {
        block: None, source: Some(Pc(0, 0x5000 + src)), kind: SiteKind::ComputedCall, origin: SiteOrigin::Field,
        completeness, location: None, reason: reason.map(str::to_owned),
        targets: targets.iter().map(|rva| Pc(0, 0x5000 + rva)).collect(), evidence: Default::default(),
    };
    use Completeness::{Corroborated, Exhaustive, Open};
    let narrowed = |src| site(src, Corroborated, Some("receiver_scoped_readonly_dispatch_slot"), &[31]);
    let mut truncated = narrowed(7);
    truncated.evidence.writers_truncated = true;
    let capped = |src, completeness, reason| {
        let mut row = site(src, completeness, reason, &[30]);
        row.evidence.writers_truncated = true;
        row
    };
    let scanned = |src, scan| {
        let mut row = capped(src, Corroborated, Some("display_only"));
        row.origin = SiteOrigin::TableRun;
        row.block = Some((src-8) as u32);
        row.evidence.receiver_scan = Some(scan);
        row.evidence.derivation = Some(ir_index::TargetDerivation::All);
        row.evidence.slot = Some(ir_index::DispatchSlot { offset:8,vptr:Some(0) });
        row.evidence.writers.push(ir_index::FieldWriter { function:Pc(0,0x5000),source:Some(Pc(0,0x5000)),
            block:0,instruction:0,base:0x6008,stride:0,count:Some(1),parameter:None,target:row.targets[0],conditions:Default::default() });
        row
    };
    let conditional_leaf = site(11, Corroborated, Some("receiver_corroborated_leaf_vtable_assuming_vptr_unchanged"), &[30]);
    let mut conditional_scan = site(12, Corroborated, Some("receiver_scoped_readonly_dispatch_slot_complete_scan"), &[30]);
    conditional_scan.evidence.conditions.open_call_preservation = true;
    let mixed_leaf = site(13, Corroborated, Some("receiver_corroborated_leaf_vtable_non_excluding"), &[30]);
    let sites = vec![site(1, Exhaustive, None, &[30]), site(2, Corroborated, None, &[31]),
        site(3, Open, None, &[]), capped(5, Exhaustive, None), narrowed(6), truncated,
        scanned(8, ir_index::ReceiverScan::Scoped),
        capped(9, Corroborated, Some("receiver_scoped_readonly_dispatch_slot_incomplete_scan")),
        scanned(10, ir_index::ReceiverScan::StructuralLeaf), conditional_leaf, conditional_scan, mixed_leaf];
    let installation = ir_index::FreshStore { block:0,instruction:0,source:Pc(0,0x5000),table:0x6000,receiver_offset:0 };
    let receiver_scopes = sites.iter().filter_map(|s| Some(ir_index::ReceiverScope {
        block:s.block?,source:s.source?,kind:s.kind,scan:s.evidence.receiver_scan?,slot:s.evidence.slot?,
        installation:Some(installation),words:vec![(0x6008,Pc(0,0x501e))],
    })).collect();
    let mut archive = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&sha, "x86", "sysv",
        ir_index::ImagePlacement::Elf64 { mode: ir_index::ElfPlacement::PositionIndependent, load_base: 0x5000,
            relro: ir_index::RelroModel::NotAssumed, pltgot: ir_index::PltGotModel::BoundPltMutableResolverSlots }),
        contracts: vec!["test image at base 0x5000: mapped".into()] }, functions: vec![FunctionSummary {
            transitive_globals: ir_index::GlobalFootprint::unknown(),
            name: "owner".into(), entry: Pc(0, 0x5000), indirect_sites: Some(sites),
            blocks:3,ops:4,receiver_stores:vec![installation],receiver_scopes,
            calls: [(2,31),(13,30)].map(|(src,dst)| ir_index::CallEdge { source:Pc(0,0x5000+src),target:Pc(0,0x5000+dst),
                kind:ir_index::EdgeKind::IndirectField,reads:None,location:None,args:vec![] }).into(), ..Default::default()
        }, FunctionSummary {
            name: "other_owner".into(), entry: Pc(0, 0x5010),
            transitive_globals: ir_index::GlobalFootprint::unknown(),
            indirect_sites: Some(vec![site(1, Exhaustive, None, &[40])]), ..Default::default()
        }], ..Default::default() };
    let write = |archive: &Index| archive.write(fs::File::create(&index).expect("index")).expect("write index");
    write(&archive);
    let header = json!({"trace_version":1,"image_sha1":sha,"module_base":"0x9000","truncated":true});
    let mut rows = format!("{header}\n");
    let edge = |src, dst, kind| format!("{}\n", json!({"kind":"edge","src_rva":src,"dst_rva":dst,"edge_kind":kind,"count":1}));
    for (src, dst) in [(1, 30), (2, 31), (3, 32), (4, 33), (13, 30)] {
        rows += &edge(src, dst, "indirect_call");
    }
    rows += &edge(5, 33, "direct_call");
    fs::write(&trace, &rows).expect("trace");
    let args = ["trace-audit", path(&index), path(&trace), "--base", "0x5000", "--format", "json"];
    let clean = fixture::invoke(&args);
    assert!(clean.status.success(), "{}", String::from_utf8_lossy(&clean.stderr));
    let report: Value = serde_json::from_slice(&clean.stdout).expect("audit JSON");
    assert_eq!(report["truncated"], true);
    assert_eq!(report["counts"], json!({"matched_closed":0,"ambiguous":1,"matched_corroborated":2,"newly_witnessed_open":1,
        "unmatched_site":1,"discrepancies":0}));
    assert_eq!(report["open_sites"][0]["source"], 0x5003);
    let why = fixture::invoke(&["why","--indirect-site","--entry","0x5010","--site","0x5001","--index",path(&index),"--trace",path(&trace),"--format","json"]);
    let explanation: Value = serde_json::from_slice(&why.stdout).expect("ambiguous site");
    assert_eq!(explanation["observations"][0]["trace_consistency"], "ambiguous");
    assert_eq!(explanation["observations"][0]["discrepancies"], json!([]));
    let query = fixture::invoke(&["query", path(&index), "--indirect-sites", "--trace", path(&trace)]);
    assert!(query.status.success(), "{}", String::from_utf8_lossy(&query.stderr));
    let query = String::from_utf8(query.stdout).expect("query text");
    assert!(query.contains("0x5003/ctx0 ComputedCall Field Open targets=0\n  Observed (observed-trace) -> 0x5020 hit 1×"), "{query}");
    // Missing non-exclusive candidates add witnesses, never contradictions.
    // Neither a complete-looking catalog nor a single indexed owner
    // excludes an unindexed entry into this tail. V1 lacks that evidence.
    fs::write(&trace, format!("{rows}{}",edge(5,33,"indirect_call"))).expect("unattributed");
    let unbound = fixture::invoke(&args);
    assert!(unbound.status.success(),"{unbound:?}");
    rows = rows.replacen(r#""trace_version":1"#,r#""trace_version":2"#,1);
    let edge = |src,dst,kind| format!("{}\n",json!({"kind":"edge","owner_rva":0,"src_rva":src,"dst_rva":dst,"edge_kind":kind,"count":1}));
    for (src, dst) in [(7, 35), (11, 38), (12, 39), (13, 31)] { rows += &edge(src, dst, "indirect_call"); }
    rows += &edge(5, 33, "indirect_call");
    rows += &edge(6, 34, "indirect_call");
    for (src, dst) in [(8, 35), (9, 36), (10, 37)] { rows += &edge(src, dst, "indirect_call"); }
    fs::write(&trace, rows).expect("write contradictions");
    let fail = fixture::invoke(&args[..5]);
    assert_eq!(fail.status.code(), Some(1));
    let text = String::from_utf8(fail.stdout).expect("audit text");
    assert!(text.contains("Trace truncated: capture stopped at its stop budget."), "{text}");
    assert_eq!(text.matches("DISCREPANCY (observed-trace)").count(), 3, "{text}");
    assert!(text.contains("Closed (Exhaustive)") && text.contains("RTTI/receiver-scoped"), "{text}");
    archive.header.contracts.push(ir_index::whole::rtti::TRUNCATED_NOTE.into());
    write(&archive);
    let partial = fixture::invoke(&args);
    let report: Value = serde_json::from_slice(&partial.stdout).expect("audit JSON");
    assert_eq!(report["counts"]["discrepancies"], 3, "{report}");
    assert_eq!(report["counts"]["newly_witnessed_open"], 7, "{report}");
    assert!(report["edges"].as_array().expect("edges").iter()
        .any(|row| row["target"] == 0x5022 && row["status"] == "newly_witnessed_open"), "{report}");
    for target in [0x5021, 0x5023, 0x5025] {
        assert!(report["edges"].as_array().expect("edges").iter()
            .any(|row| row["target"] == target && row["status"] == "discrepancy"), "{report}");
    }
}

#[test]
fn split_elf_relocated_arguments_do_not_disagree_with_static_placeholders() {
    let scratch = Scratch::new();
    let (elf, trace, index) = (scratch.0.join("split.elf"), scratch.0.join("runtime.json"), scratch.0.join("index"));
    fs::write(&elf, fixture::split_callers()).expect("fixture");
    fixture::build_index(path(&elf), path(&index));
    let archive = Index::read(fs::read(&index).expect("index").as_slice()).expect("read");
    let row = |pc| archive.functions.iter().find(|f| f.entry == Pc(0,pc)).expect("caller");
    let direct = row(0x401000);
    assert_eq!(direct.calls[0].target, Pc(0,fixture::DECRYPT));
    assert!(direct.calls[0].args.is_empty() && direct.calls[0].reads.is_none());
    assert!(row(0x401180).call_facts.computed.is_empty());
    fs::write(&trace, json!({"trace_version":2,"image_sha1":archive.header.semantic_contract.sha1,"module_base":0,
        "records":[
            {"kind":"call_sample","owner_rva":0x401000,"site_rva":0x401007,"callee_rva":fixture::DECRYPT,"regs":{"rsi":0x77abcd}},
            {"kind":"call_sample","owner_rva":0x401180,"site_rva":0x401187,"callee_rva":fixture::DECRYPT,"regs":{"rsi":0x77abcd}}
        ]}).to_string()).expect("trace");
    let audit = fixture::invoke(&["trace-audit",path(&index),path(&trace),"--format","json"]);
    assert!(audit.status.success(), "{audit:?}");
    let report: Value = serde_json::from_slice(&audit.stdout).expect("audit");
    assert_eq!(report["counts"]["matched_closed"], 1, "{report}");
    assert_eq!(report["counts"]["newly_witnessed_open"], 1, "{report}");
    assert_eq!(report["counts"]["discrepancies"], 0, "{report}");
}

#[test]
fn split_elf_folded_computed_calls_do_not_exclude_runtime_aliases() {
    let scratch = Scratch::new();
    let (elf, trace, index) = (scratch.0.join("split.elf"), scratch.0.join("runtime.json"), scratch.0.join("index"));
    fs::write(&elf, fixture::split_dispatch()).expect("fixture");
    fixture::build_index(path(&elf), path(&index));
    let archive = Index::read(fs::read(&index).expect("index").as_slice()).expect("read");
    let row = archive.functions.iter().find(|f| f.entry == Pc(0,0x401150)).expect("caller");
    assert!(row.static_only_reads());
    let site = row.indirect_sites.iter().flatten().find(|s| s.source == Some(Pc(0,0x40116c))).expect("call rax");
    assert_eq!(site.targets, [Pc(0,fixture::DECRYPT)]);
    assert_eq!(site.evidence.derivation, Some(ir_index::TargetDerivation::FoldedCall));
    assert_eq!(site.completeness, Completeness::Corroborated);
    fs::write(&trace, json!({"trace_version":2,"image_sha1":archive.header.semantic_contract.sha1,"module_base":0,
        "records":[{"kind":"call_sample","owner_rva":0x401150,"site_rva":0x40116c,"callee_rva":0x401180,"regs":{"rcx":0x401180}}]
    }).to_string()).expect("trace");
    let audit = fixture::invoke(&["trace-audit",path(&index),path(&trace),"--format","json"]);
    assert!(audit.status.success(), "{audit:?}");
    let report: Value = serde_json::from_slice(&audit.stdout).expect("audit");
    assert_eq!(report["counts"]["newly_witnessed_open"], 1, "{report}");
    assert_eq!(report["counts"]["discrepancies"], 0, "{report}");
    let pseudo = fixture::invoke(&["inspect","--elf",path(&elf),"--index",path(&index),
        "--symbol","opaque","--root-only","--format","pseudo"]);
    assert!(pseudo.status.success(), "{pseudo:?}");
    let listing = String::from_utf8(pseudo.stdout).expect("pseudo");
    assert!(listing.lines().any(|l| l.contains("corroborated") && l.contains("[static-elf]")), "{listing}");
    assert!(!listing.contains("exhaustive ->"), "{listing}");
}

#[test]
fn folded_candidate_and_direct_call_sharing_a_pc_are_ambiguous() {
    use ir_index::{CallEdge, EdgeKind, GlobalFootprint};
    let scratch = Scratch::new();
    let (elf, trace, index) = (scratch.0.join("split.elf"), scratch.0.join("runtime.json"), scratch.0.join("index"));
    fs::write(&elf, fixture::split_dispatch()).expect("fixture");
    fixture::build_index(path(&elf), path(&index));
    let archive = Index::read(fs::read(&index).expect("index").as_slice()).expect("read");
    let caller = archive.functions.into_iter().find(|f| f.entry == Pc(0,0x401150)).expect("caller");
    assert!(caller.static_only_reads());
    let edge = |target, kind| CallEdge { source:Pc(0,0x40116c), target:Pc(0,target), kind,
        reads:None, location:None, args:vec![] };
    // Failed analysis leaves only legacy edges. A second owner of this PC
    // has just the direct call and is distinguishable by a witnessed root.
    let failed = FunctionSummary { name:caller.name, entry:caller.entry, diagnostics:caller.diagnostics,
        failure:Some("canonical function exceeds block limit".into()),
        direct_globals:GlobalFootprint::unknown(), transitive_globals:GlobalFootprint::unknown(),
        calls:vec![edge(fixture::DECRYPT,EdgeKind::StaticCall), edge(0x401180,EdgeKind::Direct)], ..Default::default() };
    let other = FunctionSummary { name:"other".into(), entry:Pc(0,0x401000), transitive_globals:GlobalFootprint::unknown(),
        calls:vec![edge(0x401180,EdgeKind::Direct)], ..Default::default() };
    let snapshot = Index { header:archive.header, functions:vec![other,failed], ..Default::default() };
    snapshot.write(fs::File::create(&index).expect("index")).expect("archive");
    let sample = |owner, target| json!({"kind":"call_sample","owner_rva":owner,"site_rva":0x40116c,
        "callee_rva":target,"regs":{"rcx":0x401180}});
    fs::write(&trace, json!({"trace_version":2,"image_sha1":snapshot.header.semantic_contract.sha1,"module_base":0,
        "records":[sample(0x401150,fixture::DECRYPT),sample(0x401150,0x401180),sample(0x401000,0x401180)]
    }).to_string()).expect("trace");
    let audit = fixture::invoke(&["trace-audit",path(&index),path(&trace),"--format","json"]);
    assert!(audit.status.success(), "{audit:?}");
    let report: Value = serde_json::from_slice(&audit.stdout).expect("audit");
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
    image[0x10c0..0x10c8].copy_from_slice(&[0xbf,42,0,0,0,0xff,0xd0,0xc3]);
    fs::write(&elf, image).expect("fixture");
    fixture::build_index(path(&elf), path(&index));
    let archive = Index::read(fs::read(&index).expect("index").as_slice()).expect("read");
    ir_index::WorkspaceSession::write_query_cache(&index, &cache).expect("cache");
    for (owner,actual,status) in [(None,7,0),(Some(0x4010c0),42,0),(Some(0x4010c0),41,1)] {
        fs::write(&trace, json!({"trace_version":2,"image_sha1":archive.header.semantic_contract.sha1,"module_base":0,
            "records":[{"kind":"call_sample","owner_rva":owner,"site_rva":"0x4010c5","callee_rva":"0x401180","regs":{"rdi":actual}}]}).to_string()).expect("trace");
        let audit = fixture::invoke(&["trace-audit",path(&index),path(&trace),"--format","json"]);
        assert_eq!(audit.status.code(), Some(status), "{audit:?}");
        let report = String::from_utf8(audit.stdout).expect("json");
        assert_eq!(report.contains("argument rdi="), status == 1, "{report}");
    }
}

#[test]
fn contextless_returns_are_candidates_and_local_layouts_cannot_satisfy_linked_identity() {
    let scratch = Scratch::new();
    let index = scratch.0.join("contexts.index");
    let trace = scratch.0.join("contexts.trace");
    let sha = "e".repeat(40);
    let mut contract = ir_index::SemanticContract::new(&sha,"gba",arch_gba::AAPCS.name,
        ir_index::ImagePlacement::Cartridge { load_base:0 });
    // Link order need not match synthetic address order.
    contract.linked_exports.push(ir_index::whole::LinkedLibrary {
        name:"other".into(), sha1:"d".repeat(40), exports_sha256:"a".repeat(64), bound:1, declared:false,
        placement:ir_analysis::effects::Placement { start:0x8000,end:0x8100,window:0x5000 },
    });
    contract.linked_exports.push(ir_index::whole::LinkedLibrary {
        name:"dependency".into(), sha1:"b".repeat(40), exports_sha256:"c".repeat(64), bound:1, declared:false,
        placement:ir_analysis::effects::Placement { start:0,end:0x1000,window:0x2000 },
    });
    let linked = Pc(0,0x2100);
    let open = IndirectRecord { source:Some(Pc(0,0x1000)),block:Some(0),kind:SiteKind::ComputedCall,
        origin:SiteOrigin::Field,completeness:Completeness::Open,location:None,reason:None,targets:vec![],evidence:Default::default() };
    let dispatch = IndirectRecord { source:Some(Pc(0,0x1004)),block:Some(1),origin:SiteOrigin::TableRun,
        completeness:Completeness::Corroborated,targets:vec![linked],evidence:ir_index::IndirectEvidence {
            slot:Some(ir_index::DispatchSlot { offset:0,vptr:Some(0) }), linked_table:Some(0x2000),
            conditions:ir_index::CodePtrConditions { linked_library:true,..Default::default() }, ..Default::default()
        },..open.clone() };
    Index { header:Header { semantic_contract:contract,..Default::default() },
        functions:vec![FunctionSummary { entry:Pc(0,0x1000), name:"owner".into(), blocks:2, ops:2,
            transitive_globals: ir_index::GlobalFootprint::unknown(),
            indirect_sites:Some(vec![open,dispatch]),..Default::default() },
            FunctionSummary { entry:Pc(0,0x1100), name:"target".into(), blocks:1, ops:1,
                returns:vec![ir_index::RegisterFact { register:0,bits:32,unsigned:(42,42),signed:(42,42),known_zero:0,known_one:0 }],
                method_slots:vec![(0x3000,0)],..Default::default() }],
        linked_dispatch:vec![ir_index::DispatchTable { base:0x2000,bits:32,big_endian:false,targets:vec![linked] }],
        linked_dispatch_entries:vec![linked],..Default::default()
    }.write(fs::File::create(&index).expect("index")).expect("archive");
    fs::write(&trace,json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":[
        {"kind":"call_sample","site_rva":4096,"site_context":0,"callee_rva":4352,"regs":{"r1":0},"return_reg":41},
        {"kind":"call_sample","site_rva":4096,"site_context":0,"callee_rva":4352,"callee_context":0,"regs":{"r1":0},"return_reg":41},
        {"kind":"vptr_sample","site_rva":4100,"site_context":0,"owner_rva":4096,"owner_context":0,"receiver_addr":8,
         "vptr_rva":12288,"vptr_offset":0,"vptr_at_load":true}
    ]}).to_string()).expect("trace");
    let run = fixture::invoke(&["trace-audit",path(&index),path(&trace),"--format","json"]);
    let report: Value = serde_json::from_slice(&run.stdout).expect("audit");
    assert_eq!(report["counts"]["ambiguous"],1,"{report}");
    assert_eq!(report["counts"]["discrepancies"],2,"{report}");
    assert!(report.to_string().contains("callee register bound"));
    assert!(report.to_string().contains("linked-image dispatch table"));
    fs::write(&trace,json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":[
        {"kind":"edge","src_rva":4100,"src_context":0,"owner_rva":4096,"owner_context":0,
         "edge_kind":"indirect_call","dst_rva":linked.1,"dst_context":0,"count":1}
    ]}).to_string()).expect("collision");
    let run = fixture::invoke(&["why","--indirect-site","--site","0x1004","--index",path(&index),"--trace",path(&trace),"--verify","--format","json"]);
    let report: Value = serde_json::from_slice(&run.stdout).expect("linked verdict");
    assert_eq!(report["observations"][0]["verification"]["verdicts"][0]["blocker"], "unbound_linked_image_placement");
    fs::write(&trace,json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":[
        {"kind":"edge","src_rva":4100,"src_context":0,"owner_rva":linked.1,"owner_context":0,
         "edge_kind":"indirect_jump","dst_rva":linked.1,"dst_context":0,"count":1},
        {"kind":"call_sample","site_rva":4100,"site_context":0,"callee_rva":linked.1,"callee_context":0,"regs":{"r1":7}},
        {"kind":"hit","rva":linked.1,"context":0,"count":1},
        {"kind":"snapshot","id":"s","entry_rva":linked.1,"regs":{"t":"0x0"},"memory":[]}
    ]}).to_string()).expect("linked observations");
    let run = fixture::invoke(&["trace-diff","--include",path(&trace),"--index",path(&index),"--format","json"]);
    let diff: Value = serde_json::from_slice(&run.stdout).expect("diff");
    assert_eq!(diff["functions"],json!([]));
    assert_eq!(diff["block_pcs"][0]["pc"],linked.1);
    assert_eq!(diff["indirect_edges"][0]["target"]["pc"],linked.1);
    let records = [0x1ffc,0x2000,0x2ffc,0x3000,0x5000,0x50fc,0x5100].map(|dst| json!({
        "kind":"edge","src_rva":4100,"src_context":0,"edge_kind":"direct_call","dst_rva":dst,"dst_context":0,"count":1
    }));
    fs::write(&trace,json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":records}).to_string()).expect("boundaries");
    let run = fixture::invoke(&["trace-diff","--include",path(&trace),"--index",path(&index),"--format","json"]);
    let diff: Value = serde_json::from_slice(&run.stdout).expect("window boundaries");
    let entries: Vec<_> = diff["functions"].as_array().expect("functions").iter().map(|f| f["pc"].as_u64().expect("pc")).collect();
    assert_eq!(entries, [0x1ffc,0x3000,0x5100]);
}

#[test]
fn immutable_vptr_contradictions_require_a_grounded_load_at_the_proven_offset() {
    for installed in [0, 24] { audit_installation(installed); }
}

fn audit_installation(installed: i64) {
    let scratch = Scratch::new();
    let index = scratch.0.join("immutable.index");
    let trace = scratch.0.join("runtime.json");
    let sha = "a".repeat(40);
    let mut contract = ir_index::SemanticContract::new(&sha, "x86", "win64", Default::default());
    assert!(!contract.assumptions.vptr_immutable_post_ctor);
    contract.assumptions.vptr_immutable_post_ctor = true;
    contract.immutable_vtables.push(0x4000);
    let stamp = ir_analysis::codeptr::flow::Stamp { returned: false, register: 1, offset: installed, table: 0x4000,
        writer: Pc(0,0x2000), store: Pc(0,0x2001), stack_frame: false, open_call_preservation: false };
    let target = Pc(0,0x3000);
    let witness = ir_index::FieldWriter { function: stamp.writer, source: Some(stamp.store), block: 0, instruction: 1,
        target, base: stamp.table, stride: 0, count: Some(1), parameter: None, conditions: Default::default() };
    let site = IndirectRecord { source:Some(Pc(0,0x1010)), block:Some(2), kind:SiteKind::ComputedCall,
        origin: SiteOrigin::TableRun, completeness: Completeness::Corroborated, location: None,
        reason: Some("vptr_immutable_post_ctor".into()), targets:vec![target], evidence: ir_index::IndirectEvidence {
            writers: vec![witness], slot:Some(ir_index::DispatchSlot { offset:0, vptr: Some(installed) }),
            vptr_immutable_post_ctor:Some(ir_index::VptrPreservation { installation:stamp, factory:None,
                origin_call:(0,Pc(0,0x1000)), barrier:Some(((1,Pc(0,0x1008)),Pc(0,0x2500))) }),
            ..Default::default()
        } };
    let direct = |pc, to| ir_index::CallEdge { target: Pc(0,to), source: Pc(0,pc), kind: ir_index::EdgeKind::Direct,
        args: vec![], reads: None, location: None };
    let mut snapshot = Index { header: Header { semantic_contract: contract, ..Default::default() },
        objects: vec![ir_index::ObjectName { base: 0x4000, size: 0, name:"type".into(), provenance:Some(ir_index::ObjectProvenance::Rtti) }],
        functions: vec![FunctionSummary { entry:Pc(0,0x1000), name:"owner".into(), blocks:3,ops:3,
            calls: vec![direct(0x1000,0x2000), direct(0x1008,0x2500)],
            call_facts: ir_index::trace::CallFacts { direct: vec![(0,stamp.writer,Some(Pc(0,0x1000))),
                (1,Pc(0,0x2500),Some(Pc(0,0x1008)))], ..Default::default() },
            vptr_checks:vec![ir_index::VptrCheck::new(Pc(0,0x1000), &site, (0,Pc(0,0x1000)),
                ir_index::VptrTrace::direct(Pc(0,0x1000),site.evidence.vptr_immutable_post_ctor.expect("proof").barrier.expect("helper")))],
            transitive_globals:ir_index::GlobalFootprint::unknown(), indirect_sites:Some(vec![site]), ..Default::default() },
            FunctionSummary { entry:stamp.writer, name:"ctor".into(), blocks:1,ops:2,inputs:vec![1],
                receiver_stores:vec![ir_index::FreshStore { block:0,instruction:1,source:stamp.store,table:stamp.table,receiver_offset:installed }],
                input_types: [(1,"ptr -> S0".into())].into(), receiver_stamps:vec![stamp], ..Default::default() },
            FunctionSummary { entry:Pc(0,0x2500), name:"barrier".into(), blocks:1,ops:1, ..Default::default() },
            FunctionSummary { entry:target,name:"member".into(),blocks:1,ops:1,method_slots:vec![(0x4000,0)],..Default::default() }],
        ..Default::default() };
    snapshot.write(fs::File::create(&index).expect("index")).expect("archive");
    snapshot.header.semantic_contract.assumptions.vptr_immutable_post_ctor = false;
    snapshot.header.semantic_contract.immutable_vtables.clear();
    assert!(snapshot.write(Vec::new()).is_err());
    for (table,offset,load,bad) in [(0x4000,installed,true,false), (0x4100,installed,true,true),
        (0x4100,24-installed,true,false), (0x4100,installed,false,false)] {
        fs::write(&trace, json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":[
            {"kind":"vptr_sample","site_rva":4112,"owner_rva":4096,"receiver_addr":8,
             "vptr_rva":table,"vptr_offset":offset,"vptr_at_load":load}]}).to_string()).expect("trace");
        let run = fixture::invoke(&["trace-audit",path(&index),path(&trace),"--base","0","--format","json"]);
        let report: Value = serde_json::from_slice(&run.stdout).expect("audit");
        assert_eq!(report.to_string().contains("vptr_immutable_post_ctor violated"),bad,"{report}");
        assert_eq!(run.status.code(),Some(i32::from(bad)));
    }
}

#[test]
fn conditional_imports_distinguish_runtime_words_from_module_addresses() {
    let scratch = Scratch::new();
    let index = scratch.0.join("linked.index");
    let trace = scratch.0.join("trace.json");
    let sha = "e".repeat(40);
    let mut contract = ir_index::SemanticContract::new(&sha,"x86","win64",Default::default());
    contract.assumptions.vptr_immutable_post_ctor = true;
    contract.linked_exports.push(ir_index::whole::LinkedLibrary { name:"library".into(), declared:false,
        sha1:"b".repeat(40), exports_sha256:"c".repeat(64), bound:1,
        placement:ir_analysis::effects::Placement { start:0,end:0x1000,window:0x8000 } });
    let (owner,binding,target) = (Pc(0,0x1000),Pc(0,0x1500),Pc(0,0x8400));
    let stamp = ir_analysis::codeptr::flow::Stamp { returned:true, register:0, offset:0, table:0x8800,
        writer:Pc(0,0x8200), store:Pc(0,0x8204), stack_frame:false, open_call_preservation:true };
    let link = ir_index::LinkedStamp { binding, vptr_immutable_post_ctor:true, entry:Pc(0,0x8100), stamp };
    contract.conditional_imports.push(link);
    let site = IndirectRecord { source:Some(Pc(0,0x1010)), block:Some(1), kind:SiteKind::ComputedCall, origin:SiteOrigin::Field,
        completeness:Completeness::Corroborated, location:None, reason:Some("linked_factory_vptr_immutable_post_ctor".into()),
        targets:vec![target], evidence:ir_index::IndirectEvidence {
            linked_exports:vec![link], slot:Some(ir_index::DispatchSlot { offset:0,vptr:Some(0) }),
            conditions:ir_index::CodePtrConditions { linked_library:true, open_call_preservation:true, ..Default::default() },
            ..Default::default() } };
    Index { header:Header { semantic_contract:contract, ..Default::default() },
        objects:vec![ir_index::ObjectName { base:binding.1, size:0, name:"library!factory".into(), provenance:Some(ir_index::ObjectProvenance::PeImport) }],
        functions:vec![FunctionSummary { entry:owner, name:"owner".into(), blocks:2, ops:3, linked_library:true,
            calls:vec![ir_index::CallEdge { target:binding, source:owner, kind:ir_index::EdgeKind::Direct, args:vec![], reads:None, location:None }],
            call_facts:ir_index::trace::CallFacts { direct:vec![(0,binding,Some(owner))], ..Default::default() },
            vptr_checks:vec![ir_index::VptrCheck::new(owner,&site,(0,owner),Default::default())],
            transitive_globals:ir_index::GlobalFootprint::unknown(), indirect_sites:Some(vec![site]), ..Default::default() }],
        linked_dispatch:vec![ir_index::DispatchTable { base:stamp.table,bits:64,big_endian:false,targets:vec![target] }],
        linked_dispatch_entries:vec![target], ..Default::default() }.write(fs::File::create(&index).expect("index")).expect("archive");
    for (field,word,bad) in [("vptr_value",0x8800,false),("vptr_value",0xab00,false),("vptr_rva",0x4400,true)] {
        fs::write(&trace,json!({"trace_version":2,"image_sha1":sha,"module_base":0,"records":[
            {"kind":"vptr_sample","site_rva":4112,"owner_rva":4096,"receiver_addr":8,
             (field):word,"vptr_offset":0,"vptr_at_load":true}]}).to_string()).expect("trace");
        let run = fixture::invoke(&["trace-audit",path(&index),path(&trace),"--base","0","--format","json"]);
        let report: Value = serde_json::from_slice(&run.stdout).expect("audit");
        assert_eq!(report.to_string().contains("vptr_immutable_post_ctor violated"),bad,"{report}");
        assert_eq!(run.status.code(),Some(i32::from(bad)));
    }
}

#[test]
fn audit_comparison_budget_rejects_large_cross_products() {
    let scratch = Scratch::new();
    let index = scratch.0.join("bounded.index");
    let trace = scratch.0.join("bounded.trace");
    let sha = "e".repeat(40);
    let sites = (0..256).map(|i| IndirectRecord { block: Some(i), source: Some(Pc(0,0x1000)),
        kind:SiteKind::ComputedCall, origin:SiteOrigin::Field, completeness:Completeness::Open,
        location:None, reason:None, targets:vec![], evidence:Default::default() }).collect();
    Index { header: Header { semantic_contract:ir_index::SemanticContract::new(&sha,"gba",arch_gba::AAPCS.name,
        ir_index::ImagePlacement::Cartridge { load_base:0x1000 }), ..Default::default() },
        functions:vec![FunctionSummary { name:"owner".into(), entry:Pc(0,0x1000), blocks:256, ops:512,
            transitive_globals: ir_index::GlobalFootprint::unknown(),
            indirect_sites:Some(sites), ..Default::default() }], ..Default::default() }
        .write(fs::File::create(&index).expect("index")).expect("write");
    let header = json!({"trace_version":2,"image_sha1":sha,"module_base":4096});
    let sample = json!({"kind":"call_sample","site_rva":0,"callee_rva":16,"regs":{"r0":1}});
    fs::write(&trace,format!("{header}\n{}",format!("{sample}\n").repeat(16_000))).expect("trace");
    let run = fixture::invoke(&["trace-audit",path(&index),path(&trace)]);
    assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains("comparison budget"),"{run:?}");
}

#[test]
fn an_imported_register_hypothesis_can_be_refuted_by_check() {
    use ir_index::overlay::{HypothesisStatus, Overlay, OverlayProvenance};
    let scratch = Scratch::new();
    let image = scratch.0.join("fixture.elf");
    let trace = scratch.0.join("observations.json");
    let overlay = scratch.0.join("overlay.json");
    let bytes = fixture::image();
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&image, bytes).expect("image");
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
        "kind":"observation","entry_rva":"0x401180","site_rva":"0x401183","reg_ranges":{"rax":[11,19]},"non_null_regs":["rax"]
    }]}).to_string()).expect("trace");
    let args = ["overlay", "import-trace", "--trace", path(&trace), "--overlay", path(&overlay), "--image-sha1", &sha,
        "--base", "0", "--overlay-base", "0"];
    let import = fixture::invoke(&args);
    assert!(import.status.success(), "{}", String::from_utf8_lossy(&import.stderr));
    let second = fixture::invoke(&args);
    assert!(String::from_utf8_lossy(&second.stdout).contains("imported 0 observed-hypothesis"));
    let metadata = Overlay::read(&overlay).expect("imported overlay");
    assert_eq!(metadata.hypotheses.len(), 2);
    for hypothesis in &metadata.hypotheses {
        assert_eq!(hypothesis.status, HypothesisStatus::Hypothesis);
        assert_eq!(hypothesis.provenance, OverlayProvenance::ObservedHypothesis);
        assert_eq!(hypothesis.claim["site"], "0x401183");
        let reg = hypothesis.claim["reg"].as_str().expect("register");
        let query = if hypothesis.kind == "non-null" { format!("return:{reg}!=0") } else {
            let min = hypothesis.claim["min"].as_str().expect("min");
            let max = hypothesis.claim["max"].as_str().expect("max");
            format!("return:{reg}>={min} && {reg}<={max}")
        };
        let check = fixture::invoke(&["check", "--elf", path(&image), "--entry", &hypothesis.entry,
            "--assert", &query, "--format", "json"]);
        let report: Value = serde_json::from_slice(&check.stdout).expect("check JSON");
        assert_eq!(check.status.code(), Some(1), "{report}");
        assert_eq!(report["verdict"], "refuted", "{report}");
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
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&rom, bytes).expect("ROM");
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":"0x08000000","records":[{
        "kind":"observation","entry_rva":"0x100","reg_ranges":{},"non_null_regs":["r0"]
    }]}).to_string()).expect("trace");
    let common = ["overlay","import-trace","--trace",path(&trace),"--overlay",path(&overlay)];
    for (extra, placement) in [
        (&["--image-sha1",&sha,"--base","08000000","--overlay-base","0"][..], Some(0)),
        (&["--real",path(&rom)][..], Some(0)),
    ] {
        let run = fixture::invoke(&[&common[..], extra].concat());
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        let imported = ir_index::overlay::Overlay::read(&overlay).expect("overlay");
        assert_eq!(imported.image_base, placement);
        assert_eq!(imported.hypotheses[0].entry, "0x8000100");
    }
    for args in [
        &["mcp","--real",path(&rom),"--overlay",path(&overlay)][..],
        &["inspect","--rom",path(&rom),"--thumb","--entry","0x08000100","--format","pseudo","--overlay",path(&overlay)][..],
    ] {
        let run = fixture::invoke(args);
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    }
}

#[test]
fn sha_only_trace_import_cannot_mix_overlay_placements() {
    let scratch = Scratch::new();
    let trace = scratch.0.join("trace.json");
    let overlay = scratch.0.join("overlay.json");
    let sha = "a".repeat(40);
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":"0x9000","records":[{
        "kind":"observation","entry_rva":"0x100","reg_ranges":{},"non_null_regs":["rax"]
    }]}).to_string()).expect("trace");
    let common = ["overlay","import-trace","--trace",path(&trace),"--overlay",path(&overlay),"--image-sha1",&sha];
    let call = |extra: &[&str]| fixture::invoke(&[&common[..], extra].concat());
    let missing = call(&["--base","5000"]);
    assert!(!missing.status.success() && String::from_utf8_lossy(&missing.stderr).contains("--overlay-base HEX"));
    assert!(!overlay.exists());
    let first = call(&["--base","5000","--overlay-base","5000"]);
    assert!(first.status.success(), "{}", String::from_utf8_lossy(&first.stderr));
    let before = fs::read(&overlay).expect("bound overlay");
    for extra in [&["--base","6000"][..], &["--base","6000","--overlay-base","5000"][..],
        &["--base","6000","--overlay-base","6000"][..], &["--base","6000","--overlay-base","0"][..]] {
        let wrong = call(extra);
        assert!(!wrong.status.success(), "mixed two placements: {extra:?}");
        assert_eq!(fs::read(&overlay).expect("unchanged overlay"), before);
    }
    let same = call(&["--base","5000","--overlay-base","5000"]);
    assert!(same.status.success(), "{}", String::from_utf8_lossy(&same.stderr));
    let bound = ir_index::overlay::Overlay::read(&overlay).expect("bound overlay");
    assert_eq!(bound.image_base, Some(0x5000));
    assert_eq!(bound.hypotheses[0].entry, "0x5100");
    assert_eq!(bound.hypotheses.len(), 1);
}
