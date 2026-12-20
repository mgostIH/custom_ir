use std::fs::{self, File};

use ir_analysis::Pc;
use ir_index::{PublishedSummary, Header, Index};
use serde_json::{Value, json};

use super::eval_elf;
use super::helpers::{Client, TempDir, assert_tool_bytes, cli_output, output, path_text};

#[test]
fn trace_diff_subtracts_keys_after_rebasing_and_merges_sample_channels_once() {
    let dir = TempDir::new();
    let (a, b, x) = (dir.join("a"), dir.join("b"), dir.join("x"));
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
    let mut ndjson = format!("{}\n",json!({"trace_version":2,"image_sha1":sha,"arch":"x86","module_base":12288}));
    for record in records.iter().filter(|v| v["rva"] != 45 && v["kind"] != "edge") {
        ndjson.push_str(&format!("{record}\n"));
    }
    fs::write(&a, doc.to_string()).expect("A");
    fs::write(&b, &ndjson).expect("B");
    fs::write(&x, exclude.to_string()).expect("exclude");
    let (a, b, x) = (path_text(&a), path_text(&b), path_text(&x));
    let mut mcp = Client::start(&[]);
    let run = |first, second, format| cli_output(&["trace-diff","--include",first,second,"--exclude",x,"--min-hits","2","--format",format]);
    for format in ["json","text"] {
        let cli = run(a,b,format);
        assert_eq!(cli, run(b,a,format));
        assert_tool_bytes(&mcp.tool("trace_diff", json!({"include":[doc,ndjson],"exclude":[exclude],"min_hits":2,"format":format}), false), &cli);
        if format == "json" {
            let v: Value = serde_json::from_str(&cli).expect("trace difference");
            assert_eq!(v["functions"],json!([{"pc":89,"context":0,"hits":2}]));
            assert_eq!(v["block_pcs"],json!([{"pc":44,"context":0,"hits":4}]));
            assert_eq!(v["indirect_edges"],json!([]));
            assert_eq!(v["call_samples"][0]["hits"],2);
            assert_eq!(v["call_samples"][0]["target"]["pc"],89);
            assert_eq!(v["vptr_samples"][0]["vptr"],json!({"external":166}));
            assert_eq!(v["mem_ranges"][0]["write"],true);
            for k in ["call_samples","vptr_samples","mem_ranges"] { assert_eq!(v[k].as_array().expect("group").len(),1); }
        }
    }
    for args in [json!({"include":[a]}),json!({"include":[{"path":b}]}),json!({"include":[doc],"index":a}),
        json!({"include":[doc],"exclude":[x]}),json!({"include":[doc],"min_hits":0})] {
        assert_eq!(mcp.request("tools/call",json!({"name":"trace_diff","arguments":args}))["error"]["code"], -32602);
    }
    for (field, value) in [("arch",json!("gba")),("image_sha1",json!("2".repeat(40))),("module_base",json!(u64::MAX)),
        ("records",json!([{"kind":"hit","rva":42,"count":0}]))] {
        let mut bad = exclude.clone();
        bad[field] = value;
        fs::write(x,bad.to_string()).expect("invalid exclusion");
        let cli = eval_elf::invoke(&["trace-diff","--include",a,"--exclude",x]);
        assert!(!cli.status.success() && cli.stdout.is_empty(), "{field}: {cli:?}");
        mcp.tool("trace_diff",json!({"include":[doc],"exclude":[bad]}),true);
    }
    mcp.finish();
}

#[test]
fn trace_diff_rejects_a_report_over_the_transport_budget() {
    let hits: Vec<_> = (0..2200).map(|pc| json!({"kind":"hit","rva":pc,"count":1})).collect();
    let trace = json!({"trace_version":2,"image_sha1":"a".repeat(40),"module_base":0,"arch":"x86","records":hits});
    let mut client = Client::start(&[]);
    let error = client.tool("trace_diff", json!({"include":[trace],"format":"json"}), true);
    assert_eq!(error["truncated"], false);
    assert_eq!(error["output"], "trace-diff aggregate output budget exceeded");
    client.finish();
}

#[test]
fn folded_machine_calls_do_not_change_trace_keys_or_pass_a_false_threshold() {
    let dir = TempDir::new();
    let (index, trace, excluded) = (dir.join("index"), dir.join("trace"), dir.join("excluded"));
    let sha = "e".repeat(40);
    let owner = Pc(0,0x100);
    let pc = Pc(0,0x108);
    let target = Pc(0,0x200);
    let site = ir_index::IndirectRecord { source:Some(pc),block:Some(0),kind:ir_index::SiteKind::ComputedCall,
        origin:ir_index::SiteOrigin::Constant,completeness:ir_index::Completeness::Exhaustive,
        location:None,reason:None,targets:vec![target],
        evidence:ir_index::IndirectEvidence { derivation:Some(ir_index::TargetDerivation::FoldedCall),..Default::default() } };
    let archive = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&sha,"x86","sysv",
        ir_index::ImagePlacement::Elf64 { mode:ir_index::ElfPlacement::PositionIndependent,load_base:0,
            relro:ir_index::RelroModel::NotAssumed,pltgot:ir_index::PltGotModel::BoundPltMutableResolverSlots }), ..Default::default() },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = owner;
            fixture.edit_identity().name = "owner".into();
            fixture.edit_identity().blocks = 2;
            fixture.edit_identity().ops = 3;
            fixture.edit_joined().calls = vec![ir_index::CallEdge { source:pc,target,kind:ir_index::EdgeKind::Direct,reads:None,location:None,args:vec![] }];
            *fixture.edit_call_facts() = ir_index::trace::CallFacts { direct:vec![(0,target,Some(pc))],..Default::default() };
            fixture.edit_joined().indirect_sites = Some(vec![site.clone(),ir_index::IndirectRecord { source:None,block:Some(1),evidence:Default::default(),..site }]);
            fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            fixture
        },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = target;
                fixture.edit_identity().name = "callee".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 1;
                fixture
            }], ..Default::default() };
    archive.write(File::create(&index).expect("index")).expect("folded index");
    let sample = json!({"kind":"call_sample","site_rva":pc.1,"callee_rva":target.1,"regs":{"rdi":42}});
    let sample_only = json!({"trace_version":2,"arch":"x86","image_sha1":sha,"module_base":0,"records":[sample]});
    let mut capture = sample_only.clone();
    capture["records"].as_array_mut().expect("observations").push(json!({"kind":"edge","src_rva":pc.1,"dst_rva":target.1,
        "edge_kind":"indirect_call","owner_rva":owner.1,"count":1}));
    fs::write(&trace,capture.to_string()).expect("capture");
    fs::write(&excluded,sample_only.to_string()).expect("exclusion");
    let (index,trace,excluded) = (path_text(&index),path_text(&trace),path_text(&excluded));
    let mut mcp = Client::start(&["--index",index]);
    let plain: Value = serde_json::from_str(&cli_output(&["trace-diff","--include",trace,"--format","json"])).expect("plain");
    for (min, subtract) in [(1,false),(2,false),(1,true)] {
        let n = min.to_string();
        let mut args = vec!["trace-diff","--index",index,"--include",trace,"--format","json","--min-hits",&n];
        let mut params = json!({"include":[capture],"format":"json","min_hits":min});
        if subtract { args.extend(["--exclude",excluded]); params["exclude"] = json!([sample_only]); }
        let cli = cli_output(&args);
        assert_tool_bytes(&mcp.tool("trace_diff",params,false), &cli);
        let report: Value = serde_json::from_str(&cli).expect("folded");
        if min == 1 && !subtract {
            assert_eq!(report["indirect_edges"], plain["indirect_edges"]);
            assert_eq!(report["indirect_edges"][0]["hits"],1);
            assert_eq!(report["functions"][0]["static"]["call_sites"],2);
            assert_eq!(report["functions"][0]["static"]["unsourced_call_sites"],1);
            assert_eq!(report["functions"][1]["hits"],1);
        } else {
            assert_eq!(report["call_samples"],json!([]));
            assert_eq!(report["indirect_edges"].as_array().expect("typed calls").len(),usize::from(subtract));
            assert!(!report["functions"].as_array().expect("functions").iter().any(|f| f["pc"] == target.1));
        }
    }
    capture["records"][1]["edge_kind"] = json!("direct_call");
    fs::write(trace,capture.to_string()).expect("explicit direct call");
    let cli = cli_output(&["trace-diff","--index",index,"--include",excluded,"--exclude",trace,"--format","json"]);
    assert_tool_bytes(&mcp.tool("trace_diff",json!({"include":[sample_only],"exclude":[capture],"format":"json"}),false), &cli);
    let diff: Value = serde_json::from_str(&cli).expect("sample minus direct");
    for key in ["functions","indirect_edges","call_samples"] { assert_eq!(diff[key],json!([])); }
    mcp.finish();
}

#[test]
fn trace_feedback_is_presentation_only_and_identical_in_mcp() {
    use ir_index::{Completeness, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let (index, trace, snap) = (dir.join("index"), dir.join("trace"), dir.join("snapshot"));
    let sha = "c".repeat(40);
    let pc = |rva: u64| Pc(0, 0x5000 + rva);
    let mut sites = Vec::new();
    let mut records = vec![json!({"kind":"hit","rva":0,"count":7})];
    for (offset, completeness) in [(16,Completeness::Corroborated),(32,Completeness::Open),(48,Completeness::Exhaustive)] {
        let mut site = IndirectRecord { block: None, source: Some(pc(offset)), kind: SiteKind::ComputedCall,
            origin: SiteOrigin::Field, completeness, location: None, reason: None,
            targets: if completeness == Completeness::Open { vec![] } else { vec![pc(256)] }, evidence: Default::default() };
        if offset == 16 { site.evidence.conditions.stack_frame = true; }
        sites.push(site);
        records.push(json!({"kind":"edge","src_rva":offset,"dst_rva":if offset == 48 { 272 } else { 256 },
            "edge_kind":"indirect_call","owner_rva":0,"count":1}));
    }
    records.push(json!({"kind":"edge","src_rva":48,"dst_rva":280,"edge_kind":"indirect_call","count":1}));
    let loss = ir_index::FlowLoss { source:Some(pc(32)),block:None,kind:SiteKind::ComputedCall,
        blocker:ir_analysis::codeptr::flow::Blocker::UnknownAddressStore,owner:pc(0),at_block:Some(0),instruction:Some(0),
        receiver:None,field:None,publications:0,coordinate:None,callee:None,store:Some(pc(8)),stack_interval:None,budget:None };
    let archive = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&sha, "x86", "sysv",
        ir_index::ImagePlacement::Elf64 { mode:ir_index::ElfPlacement::PositionIndependent,load_base:0x5000,
            relro:ir_index::RelroModel::NotAssumed,pltgot:ir_index::PltGotModel::BoundPltMutableResolverSlots }), ..Default::default() },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = pc(0);
            fixture.edit_identity().name = "owner".into();
            fixture.edit_identity().blocks = 1;
            fixture.edit_identity().ops = 3;
            fixture.edit_joined().indirect_sites = Some(sites);
            fixture.edit_joined().calls = vec![ir_index::CallEdge { source:pc(16),target:pc(256),kind:ir_index::EdgeKind::IndirectField,
                args:vec![],location:None,reads:None }];
            fixture.edit_joined().flow_losses = vec![loss];
            fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            fixture
        },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = pc(128);
                fixture.edit_identity().name = "supplement_only".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 1;
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = pc(256);
                fixture.edit_identity().name = "method".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 2;
                fixture.edit_local().inputs = vec![7];
                fixture.edit_joined().method_slots = vec![(0x6000,0)];
                fixture.edit_local().param_fields = vec![ir_index::ParamField { site:(0,0),register:7,offset:8,width:32,write:false,
                    arithmetic:Default::default(),source:Some(pc(260)),type_hint:Some(ir_index::FieldType::Ptr),
                    guarded:false,guards:vec![] }, ir_index::ParamField { site:(0,1),register:7,offset:16,width:32,write:true,
                    arithmetic:Default::default(),source:Some(pc(264)),type_hint:None,guarded:false,guards:vec![] }];
                fixture.edit_local().field_deps = vec![ir_index::FieldDep { write:ir_index::FieldRef::Parameter(1),read:Some(ir_index::FieldRef::Parameter(0)),
                    effect:ir_index::Mutation::AffineDec,amount:2 }];
                fixture
            }], ..Default::default() };
    archive.write(File::create(&index).expect("archive")).expect("write fixture");
    let original = fs::read(&index).expect("original");
    records.push(json!({"kind":"hit","rva":260,"count":9}));
    for base in [0x8000,0x9000] {
        records.push(json!({"kind":"vptr_sample","site_rva":16,"receiver_addr":base,"vptr_rva":4096,"vptr_offset":0}));
        records.push(json!({"kind":"mem_range","pc_rva":260,"min_addr":base+8,"max_addr":base+11,"write":base==0x9000}));
    }
    records.push(json!({"kind":"mem_range","pc_rva":260,"min_addr":32768,"max_addr":32784,"stride":16,"write":false}));
    let capture = json!({"trace_version":2,"arch":"x86_64","image_sha1":sha,"module_base":65536,"truncated":true,"records":records});
    fs::write(&trace,capture.to_string()).expect("capture");
    let snapshot = json!({"trace_version":2,"image_sha1":sha,"module_base":65536,"truncated":true,"records":[
        {"kind":"snapshot","entry_rva":128,"id":"s","regs":{},"memory":[
            {"addr":"0x8008","bytes_hex":"1122","writable":true},{"addr":"0x800a","bytes_hex":"3344","writable":false},
            {"addr":"0x9008","bytes_hex":"aabbccdd","writable":true}]}]});
    fs::write(&snap,snapshot.to_string()).expect("snapshot");
    let (index,trace,snap) = (path_text(&index),path_text(&trace),path_text(&snap));
    let mut mcp = Client::start(&["--index",index,"--trace",trace,"--snapshot",snap]);
    let touches = cli_output(&["query",index,"--trace",trace,"--touches","supplement_only","--hops","0","--format","json"]);
    assert_eq!(serde_json::from_str::<Value>(&touches).expect("coverage")["candidates"],json!([]));
    assert_tool_bytes(&mcp.tool("query_touches",json!({"landmarks":["supplement_only"],"hops":0,"format":"json"}),false), &touches);
    let diff = cli_output(&["trace-diff","--index",index,"--include",trace,"--format","json"]);
    assert_tool_bytes(&mcp.tool("trace_diff",json!({"include":[capture],"format":"json"}),false), &diff);
    let diff: Value = serde_json::from_str(&diff).expect("diff");
    assert_eq!(diff["functions"][0]["pc"],0x5000);
    let facts = &diff["functions"][0]["static"];
    assert_eq!(facts["name"],"owner");
    assert_eq!(facts["indirect_sites"],3);
    assert_eq!(facts["call_sites"],3);
    let dep = &diff["functions"][1]["static"]["field_deps"][0];
    assert_eq!(dep["effect"],"AffineDec");
    assert_eq!(dep["amount"],2);
    assert_eq!(dep["may_wrap"],true);
    assert_eq!(dep["read"]["offset"],8);
    assert_eq!(dep["write"]["offset"],16);
    assert_eq!(dep["write_site"],json!([[0,1],32,pc(264)]));
    for field in ["direct_globals","transitive_globals","callback_stores","writer_accounting","field_writers"] { assert!(!facts[field].is_null()); }
    for (field, bad) in [("arch",json!("gba")),("image_sha1",json!("e".repeat(40)))] {
        let mut wrong = capture.clone();
        wrong[field] = bad;
        mcp.tool("trace_diff",json!({"include":[wrong]}),true);
        let invalid = dir.join("wrong.trace");
        fs::write(&invalid,wrong.to_string()).expect("wrong image");
        let file = path_text(&invalid);
        for cmd in [vec!["why","--indirect-site","--index",index,"--site","0x5010","--trace",file,"--verify"],
            vec!["query",index,"--layout","method","--trace",file],vec!["trace-diff","--include",file,"--index",index]] {
            let r = eval_elf::invoke(&cmd);
            assert!(!r.status.success() && r.stdout.is_empty(),"{field}: {r:?}");
        }
    }
    for format in ["text","json"] {
        for (site,kind) in [("0x5010","CorroboratedWithPremise"),("0x5020","BlockedBy"),("0x5030","StaticConflict")] {
            let cli = cli_output(&["why","--indirect-site","--index",index,"--site",site,"--trace",trace,"--verify","--format",format]);
            assert_tool_bytes(&mcp.tool("explain_why",json!({"kind":"indirect_site","site":site,"verify":true,"format":format}),false), &cli);
            assert!(cli.contains(kind),"{cli}");
            if format == "text" { assert!(cli.contains("trace_truncated: true"),"{cli}"); continue; }
            let row = &serde_json::from_str::<Value>(&cli).expect("why")["observations"][0];
            assert_eq!(row["trace_truncated"],true);
            let verdicts = &row["verification"]["verdicts"];
            assert_eq!(verdicts[0]["kind"],kind);
            match site {
                "0x5010" => {
                    assert_eq!(verdicts[0]["premise"],json!({"stack_frame":true}));
                    assert_eq!(row["site"]["completeness"],"corroborated");
                    assert_eq!(verdicts[1]["kind"],"BlockedBy");
                }
                "0x5020" => {
                    assert_eq!(verdicts[0]["blocker"],"unknown_address_store");
                    assert_eq!(verdicts[0]["pc"],json!(pc(8)));
                    assert_eq!(row["site"]["completeness"],"open");
                }
                _ => {
                    assert_eq!(verdicts[0]["target"],json!(pc(272)));
                    assert_eq!(verdicts[1]["kind"],"BlockedBy");
                    assert_eq!(verdicts[1]["blocker"],"unwitnessed_owner");
                }
            }
        }
        let cli = cli_output(&["query",index,"--layout","method","--trace",trace,"--snapshot",snap,"--format",format]);
        assert_tool_bytes(&mcp.tool("query_layout",json!({"selector":"method","format":format}),false), &cli);
        assert!(cli.contains("observed-runtime") && cli.contains("11223344") && cli.contains("aabbccdd"),"{cli}");
        if format == "json" {
            let mut report = serde_json::from_str::<Value>(&cli).expect("layout");
            assert_eq!(report["runtime"]["truncated"],true);
            let mut field = report["fields"][0].take();
            let live = field.as_object_mut().expect("field").remove("runtime").expect("runtime");
            assert_eq!(live["provenance"],"observed-runtime");
            assert_eq!(live["hits"],9);
            assert_eq!(live["instances"],2);
            assert_eq!(live["read_ranges"],1);
            assert_eq!(live["write_ranges"],1);
            let unchanged = cli_output(&["query",index,"--layout","method","--format","json"]);
            assert_eq!(field,serde_json::from_str::<Value>(&unchanged).expect("static")["fields"][0]);
            let complete = dir.join("complete.trace");
            let mut primary = capture.clone();
            primary["truncated"] = json!(false);
            fs::write(&complete,primary.to_string()).expect("complete capture");
            let primary = path_text(&complete);
            let supplemental = cli_output(&["query",index,"--layout","method","--trace",primary,"--snapshot",snap,"--format","json"]);
            assert_eq!(serde_json::from_str::<Value>(&supplemental).expect("layout")["runtime"]["truncated"],true);
            let verification = cli_output(&["why","--indirect-site","--index",index,"--site","0x5010",
                "--trace",primary,"--verify","--format","json"]);
            assert_eq!(serde_json::from_str::<Value>(&verification).expect("why")["observations"][0]["trace_truncated"],false);
        }
    }
    for (name,args) in [("query_layout",json!({"selector":"method","snapshot":snap})),
        ("explain_why",json!({"kind":"indirect_site","site":"0x5010","verify":true,"trace":trace}))] {
        assert_eq!(mcp.request("tools/call",json!({"name":name,"arguments":args}))["error"]["code"],-32602);
    }
    mcp.finish();
    assert_eq!(fs::read(index).expect("after"),original);
    for key in ["module_base","image_sha1","arch","bytes_hex"] {
        let mut bad = snapshot.clone();
        match key {
            "bytes_hex" => bad["records"][0]["memory"][1][key] = json!("ab1"),
            "module_base" => bad[key] = json!(0),
            "image_sha1" => bad[key] = json!("d".repeat(40)),
            _ => bad[key] = json!("mips"),
        }
        fs::write(snap,bad.to_string()).expect("bad snapshot");
        assert!(!eval_elf::invoke(&["query",index,"--layout","method","--trace",trace,"--snapshot",snap]).status.success());
    }
}

#[test]
fn v2_premise_discrepancies_are_identical_through_the_sandbox() {
    use ir_index::{CallEdge, CallSiteArg, CallArgValue, Completeness, DispatchSlot, EdgeKind, FieldWriter, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let (index, trace) = (dir.join("dispatch.index"), dir.join("dispatch.json"));
    let sha = "a".repeat(40);
    let pc = |addr| Pc(0, addr);
    let mut sites: Vec<_> = [Completeness::Corroborated, Completeness::Exhaustive].into_iter().enumerate().map(|(i, completeness)| {
        let mut site = IndirectRecord { block: None, source: Some(pc(0x1010 + i as u64 * 4)), kind: SiteKind::ComputedCall,
            origin: SiteOrigin::TableRun, completeness, location: None, reason: None, targets: vec![pc(0x1100), pc(0x1104)], evidence: Default::default() };
        site.evidence.slot = Some(DispatchSlot { offset: 4, vptr: Some(8) });
        site.evidence.installation_witnesses_coalesced = completeness == Completeness::Corroborated;
        site.evidence.writers.push(FieldWriter { function: pc(0x1000), source: Some(pc(0x1004)), block: 0, instruction: 0,
            target: pc(0x1100), base: 0x2004, stride: 0, count: Some(1), parameter: None, conditions: Default::default() });
        site
    }).collect();
    sites.push(IndirectRecord { block:None,source:Some(pc(0x1020)),kind:SiteKind::TrampolineCall,
        origin:SiteOrigin::Constant, completeness:Completeness::Exhaustive, location:None, reason:None,
        targets:vec![Pc(1,0x1140)],evidence:Default::default() });
    let archive = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&sha, "gba", arch_common::abi::AAPCS.name,
        ir_index::ImagePlacement::Cartridge { load_base: 0x1000 }), ..Default::default() },
        functions: vec![{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = pc(0x1000);
            fixture.edit_identity().name = "owner".into();
            fixture.edit_identity().blocks = 1;
            fixture.edit_identity().ops = 4;
            fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
            fixture.edit_joined().calls = vec![CallEdge { source: pc(0x1010), target: pc(0x1104), kind: EdgeKind::IndirectTableRun,
                location: None, reads: None, args: vec![] },
                CallEdge { source: pc(0x1014), target: pc(0x1104), kind: EdgeKind::StaticCall,
                    location: None, reads: None, args: vec![] },
                CallEdge { source: pc(0x1020), target: pc(0x1100), kind: EdgeKind::Direct, location: None, reads: None,
                args: vec![CallSiteArg { register: 1, value: CallArgValue::Const { v: 42 } }] }];
            fixture.edit_joined().indirect_sites = Some(sites);
            fixture
        },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = pc(0x1100);
                fixture.edit_identity().name = "callee".into();
                fixture.edit_identity().blocks = 1;
                fixture.edit_identity().ops = 1;
                fixture.edit_local().inputs = vec![1];
                fixture.edit_joined().method_slots = vec![(0x4000,1)];
                fixture
            }],
        ..Default::default() };
    archive.write(File::create(&index).expect("archive")).expect("index");
    let (index, trace) = (path_text(&index), path_text(&trace));
    for bad in [false, true] {
        let mut records = vec![json!({"kind":"call_sample","owner_rva":0,"site_rva":32,"callee_rva":256,"regs":{"r1":if bad { 41 } else { 42 }}})];
        for site in [16,20] {
            records.extend([json!({"kind":"vptr_sample","site_rva":site,"receiver_addr":"0x9000","vptr_rva":4096,"vptr_offset":8}),
                json!({"kind":"edge","src_rva":site,"dst_rva":if bad { 260 } else { 256 },"vptr_rva":4096,"vptr_offset":8,"vptr_at_load":true,"edge_kind":"indirect_call","count":1}),
                // A retained local method slot, without a displayed writer.
                json!({"kind":"edge","src_rva":site,"dst_rva":if bad { 260 } else { 256 },"vptr_rva":12288,"vptr_offset":8,"vptr_at_load":true,"edge_kind":"indirect_call","count":1}),
                // Generic and wrong-displacement probes do not contradict slot 8.
                json!({"kind":"edge","src_rva":site,"dst_rva":260,"vptr_rva":4096,"edge_kind":"indirect_call","count":1}),
                json!({"kind":"edge","src_rva":site,"dst_rva":260,"vptr_rva":4096,"vptr_offset":0,"edge_kind":"indirect_call","count":1}),
                // Missing table B in the writer prefix is not an exclusion.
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
                if r["kind"] == "call_sample" { r["callee_context"] = json!(0); }
            }
        }
        fs::write(trace, json!({"trace_version":2,"image_sha1":sha,"module_base":"0x1000","records":records}).to_string()).expect("trace");
        let mut mcp = Client::start(&["--index",index,"--trace",trace]);
        for site in ["0x1010","0x1014"] {
            let cli = cli_output(&["why","--indirect-site","--index",index,"--site",site,"--trace",trace,"--format","json"]);
            assert_tool_bytes(&mcp.tool("explain_why",json!({"kind":"indirect_site","site":site,"format":"json"}),false), &cli);
            let row = &serde_json::from_str::<Value>(&cli).expect("report")["observations"][0];
            assert_eq!(row["trace_consistency"], if bad { "discrepancy" } else { "newly_witnessed" });
            // The displayed writer at 0x2000 alone does not certify immutable contents.
            assert_eq!(row["discrepancies"].as_array().expect("issues").len(), if !bad { 0 } else if site == "0x1010" { 1 } else { 2 });
            assert_eq!(row["site"]["targets"], json!([pc(0x1100),pc(0x1104)]));
        }
        let cli = eval_elf::invoke(&["trace-audit",index,trace,"--format","json"]);
        assert_eq!(cli.status.code(), Some(i32::from(bad)), "{cli:?}");
        let text = String::from_utf8(cli.stdout).expect("json");
        assert_tool_bytes(&mcp.tool("trace_audit",json!({"format":"json"}),bad), &text);
        let audit: Value = serde_json::from_str(&text).expect("audit");
        assert_eq!(audit["counts"]["discrepancies"], if bad { 4 } else { 0 });
        // Neither receiver probe attests to the load. A disagreeing call
        // sample is an additional open witness on the non-exhaustive site.
        assert_eq!(audit["counts"]["newly_witnessed_open"], 2 + usize::from(bad));
        if bad { assert!(text.contains("vptr disagrees") && text.contains("argument r1=")); }
        mcp.finish();
    }
    let records = [json!({"kind":"edge","owner_rva":0,"owner_context":0,"src_rva":20,"dst_rva":256,"edge_kind":"indirect_call","src_context":0,"dst_context":1,"count":1}),
        json!({"kind":"call_sample","owner_rva":0,"owner_context":0,"site_rva":20,"site_context":0,"callee_rva":257,"regs":{"r1":7}}),
        // The transfer was already loaded when a new table was installed.
        json!({"kind":"edge","owner_rva":0,"owner_context":0,"src_rva":20,"src_context":0,"dst_context":0,"dst_rva":260,"vptr_rva":12288,"vptr_offset":8,"edge_kind":"indirect_call","count":1}),
        json!({"kind":"call_sample","owner_rva":0,"site_rva":32,"callee_rva":256,"regs":{"r1":7}}),
        json!({"kind":"call_sample","owner_rva":0,"owner_context":0,"site_rva":32,"site_context":0,"callee_rva":256,"regs":{"r1":41}}),
        json!({"kind":"call_sample","site_rva":32,"site_context":0,"callee_rva":256,"callee_context":0,"regs":{"r1":7}}),
        json!({"kind":"call_sample","site_rva":20,"site_context":1,"callee_rva":256,"regs":{"r1":7}})];
    fs::write(trace,json!({"trace_version":2,"image_sha1":sha,"module_base":4096,"records":records}).to_string()).expect("contexts");
    let run = eval_elf::invoke(&["trace-audit",index,trace,"--format","json"]);
    let report: Value = serde_json::from_slice(&run.stdout).expect("context checks");
    assert_eq!(report["counts"]["discrepancies"],3);
    assert!(report.to_string().contains("argument r1=0x29"));
    assert_eq!(report["counts"]["ambiguous"],1);
    assert_eq!(report["counts"]["unmatched_site"],1);
    let touches = cli_output(&["query",index,"--trace",trace,"--touches","callee","--hops","0","--format","json"]);
    assert_eq!(serde_json::from_str::<Value>(&touches).expect("touches")["candidates"].as_array().expect("entries").len(),1);
    fs::write(trace,json!({"trace_version":2,"image_sha1":sha,"module_base":4096,"records":[records[0]]}).to_string()).expect("thumb");
    let touches = cli_output(&["query",index,"--trace",trace,"--touches","callee","--hops","0","--format","json"]);
    assert_eq!(serde_json::from_str::<Value>(&touches).expect("touches")["candidates"],json!([]));
    for (sample,expected) in [
        (json!({"kind":"hit","rva":256,"count":1}), 0),
        (json!({"kind":"hit","rva":256,"context":0,"count":1}), 1),
        (json!({"kind":"snapshot","id":"T","entry_rva":256,"regs":{"t":"0x1"},"memory":[]}), 0),
        (json!({"kind":"snapshot","id":"A","entry_rva":257,"regs":{"t":"0x0"},"memory":[]}), 1),
        (json!({"kind":"mem_range","pc_rva":256,"context":1,"min_addr":4,"max_addr":7,"write":false}), 0),
    ] {
        fs::write(trace,json!({"trace_version":2,"image_sha1":sha,"module_base":4096,"records":[sample]}).to_string()).expect("mode");
        let result = cli_output(&["query",index,"--trace",trace,"--touches","callee","--hops","0","--format","json"]);
        assert_eq!(serde_json::from_str::<Value>(&result).expect("touches")["candidates"].as_array().expect("entries").len(),expected);
    }
}

#[test]
fn unplaced_index_uses_startup_trace_base_and_does_not_compare_relocated_words() {
    use ir_index::{CallEdge, CallSiteArg, CallArgValue, EdgeKind, RegisterFact};
    let dir = TempDir::new();
    let (index,trace) = (dir.join("raw.index"),dir.join("aslr.json"));
    let sha = "b".repeat(40);
    let mut caller = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().name = "caller".into();
        fixture.edit_identity().entry = Pc(0,0x5000);
        fixture.edit_identity().blocks = 1;
        fixture.edit_identity().ops = 4;
        fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
        fixture
    };
    caller.edit_joined().calls.push(CallEdge { source:Pc(0,0x5008),target:Pc(0,0x5100),kind:EdgeKind::Direct,location:None,reads:None,
        args:vec![CallSiteArg { register:arch_common::abi::SYSV.args[0].0,value:CallArgValue::Const { v:0x5200 } }] });
    caller.edit_joined().indirect_sites = Some(vec![ir_index::IndirectRecord { block:None, source:Some(Pc(0,0x5010)),
        kind:ir_index::SiteKind::ComputedCall, origin:ir_index::SiteOrigin::Field, completeness:ir_index::Completeness::Open,
        location:None, reason:None, targets:vec![], evidence:Default::default() }]);
    let callee = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().name = "callee".into();
        fixture.edit_identity().entry = Pc(0,0x5100);
        fixture.edit_identity().blocks = 1;
        fixture.edit_identity().ops = 2;
        fixture.edit_local().outputs = vec![0];
        fixture.edit_transfers().returns = vec![RegisterFact { register:0,bits:64,unsigned:(0x5200,0x5200),signed:(0x5200,0x5200),known_zero:0,known_one:0 }];
        fixture
    };
    Index { header:Header { semantic_contract:ir_index::SemanticContract::new(&sha,"x86","sysv",ir_index::ImagePlacement::Unmapped),
        ..Default::default() }, functions:vec![caller,callee], ..Default::default() }.write(File::create(&index).expect("index")).expect("write");
    let (index,trace) = (path_text(&index),path_text(&trace));
    for (base, bad) in [(0x9000,false),(0x5000,true)] {
        fs::write(trace,json!({"trace_version":2,"image_sha1":sha,"module_base":base,"records":[
            {"kind":"call_sample","owner_rva":0,"site_rva":8,"callee_rva":256,"regs":{"rdi":"0x9200"}},
            {"kind":"call_sample","site_rva":16,"callee_rva":256,"regs":{"rdi":"0x9200"},"return_reg":"0x9200"}]}).to_string()).expect("trace");
        let cli = eval_elf::invoke(&["trace-audit",index,trace,"--base","0x5000","--format","json"]);
        assert_eq!(cli.status.code(),Some(i32::from(bad)),"{cli:?}");
        let mut mcp = Client::start(&["--index",index,"--trace",trace,"--trace-base","0x5000"]);
        let text = String::from_utf8(cli.stdout).expect("report");
        assert_tool_bytes(&mcp.tool("trace_audit",json!({"format":"json"}),bad),&text);
        assert_eq!(text.contains("argument rdi="),bad);
        assert_eq!(text.contains("return 0x9200"),bad);
        let why = cli_output(&["why","--indirect-site","--index",index,"--trace",trace,"--trace-base","5000","--site","0x5010","--format","json"]);
        assert_tool_bytes(&mcp.tool("explain_why",json!({"kind":"indirect_site","site":"0x5010","format":"json"}),false), &why);
        assert_eq!(why.contains("return 0x9200"),bad);
        let touched = cli_output(&["query",index,"--trace",trace,"--trace-base","0x5000","--touches","callee","--format","json"]);
        assert_tool_bytes(&mcp.tool("query_touches",json!({"landmarks":["callee"],"format":"json"}),false), &touched);
        assert_eq!(mcp.request("tools/call",json!({"name":"trace_audit","arguments":{"trace_base":"0x5000"}}))["error"]["code"],-32602);
        mcp.finish();
    }
}

#[test]
fn mcp_snapshot_and_trace_are_startup_bound() {
    let dir = TempDir::new();
    let image = dir.join("fixture.elf");
    let trace = dir.join("capture.json");
    let wrong_index = dir.join("wrong.jsonl");
    let bytes = eval_elf::image();
    let digest: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&image, bytes).expect("image");
    fs::write(&trace, json!({"trace_version":1,"image_sha1":digest,"module_base":0,"records":[
        {"kind":"hit","rva":"0x401180","count":142},
        {"kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008","rdi":"0x17"},
         "memory":[{"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}]}
    ]}).to_string()).expect("trace");
    Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&"0".repeat(40), "x86", "sysv", Default::default()),
        ..Default::default() }, ..Default::default() }.write(File::create(&wrong_index).expect("index")).expect("write index");
    let args = ["--elf", path_text(&image), "--trace", path_text(&trace)];
    let startup = eval_elf::invoke(&[&["mcp"][..], &args, &["--index", path_text(&wrong_index)]].concat());
    assert!(!startup.status.success());
    let mut mcp = Client::start(&args);
    mcp.initialize("2025-11-25");
    let failure = mcp.request("tools/call", json!({"name":"open_index","arguments":{"index_path":wrong_index}}));
    assert_eq!(failure["error"]["code"], -32602, "{failure}");
    let result = mcp.tool("eval_snapshot", json!({"snapshot_id":"entry","regs":{"rdi":"0x25"}}), false);
    let replay: Value = serde_json::from_str(output(&result)).expect("snapshot result");
    assert_eq!(replay["final_regs"]["rax"], "0x25");
    let expected = cli_output(&["eval","--elf",path_text(&image),"--snapshot",path_text(&trace),"--snapshot-id","entry",
        "--entry","input_dependent","--assume-default-mxcsr","--format","json"]);
    assert_tool_bytes(&mcp.tool("eval_snapshot", json!({"snapshot_id":"entry","entry":"input_dependent",
        "assume_default_mxcsr":true}), false), &expected);
    let mismatch = mcp.tool("eval_snapshot", json!({"snapshot_id":"entry","entry":"decrypt"}), true);
    assert!(output(&mismatch).contains("--entry does not match the captured snapshot entry"));
    for args in [json!({"snapshot_id":"entry","path":path_text(&trace)}), json!({"snapshot_id":null}),
        json!({"snapshot_id":"entry","stop_at":null})] {
        let response = mcp.request("tools/call", json!({"name":"eval_snapshot","arguments":args}));
        assert_eq!(response["error"]["code"], -32602, "{response}");
    }
    let pseudo = mcp.tool("decompile_pseudo", json!({"target":"input_dependent", "strict":true}), false);
    assert!(output(&pseudo).contains("/* trace: hit 142× */"));
    mcp.finish();

    let mut bytes = eval_elf::image();
    bytes[16] = 3; // ET_DYN: snapshot determines placement.
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b|format!("{b:02x}")).collect();
    fs::write(&image,bytes).expect("PIE");
    fs::write(&trace,json!({"trace_version":2,"image_sha1":sha,"module_base":"0x10000000","records":[
        {"kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008","rdi":"0x17"},
         "memory":[{"addr":"0x800008","bytes_hex":"1000401000000000","writable":true}]}]}).to_string()).expect("snapshot");
    let expected = cli_output(&["eval","--elf",path_text(&image),"--snapshot",path_text(&trace),"--snapshot-id","entry","--format","json"]);
    let mut client = Client::start(&args);
    assert_tool_bytes(&client.tool("eval_snapshot",json!({"snapshot_id":"entry"}),false),&expected);
    client.finish();
}
