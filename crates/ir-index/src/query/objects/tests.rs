use super::*;
use crate::{Access, CallSiteArg, DelegatedAccess, EdgeKind, Header, ObjectName, SemanticContract};
use serde_json::{Value, json};

fn pc(at: u64) -> Pc { Pc(0, at) }

fn function(at: u64, name: &str) -> PublishedSummary {
    {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = pc(at);
        fixture.edit_identity().name = name.into();
        fixture.edit_identity().blocks = 2;
        fixture.edit_identity().ops = 4;
        fixture.edit_local().inputs = vec![0, 1, 2];
        fixture
    }
}

fn index(functions: Vec<PublishedSummary>) -> Index {
    Index { header: Header { semantic_contract: SemanticContract::new(&"a".repeat(40), "gba", arch_common::abi::AAPCS.name,
        Default::default()), ..Default::default() }, functions, ..Default::default() }
}

fn field(register: u16, offset: i64) -> ParamField {
    ParamField { site: (1, 0), register, offset, arithmetic: Default::default(), width: 32, write: true, source: Some(pc(0x108)),
        guarded: false, type_hint: None, guards: Vec::new() }
}

fn global(base: u64, offset: i64) -> Access {
    Access { base, offset, width: 32, address_bits: 32, write: true, ..Default::default() }
}

fn edge(source: u64, target: u64, args: Vec<CallSiteArg>) -> CallEdge {
    CallEdge { source: pc(source), target: pc(target), kind: EdgeKind::Direct, location: None, reads: None, args }
}

fn query(index: &Index, option: &str, name: &str, hops: usize) -> Result<Value, String> {
    let mut out = Vec::new();
    index.query_with_options(option, Some(name), &mut out, None, None,
        QueryOptions { json: true, hops: Some(hops), ..Default::default() })?;
    serde_json::from_slice(&out).map_err(|e| e.to_string())
}

#[test]
fn live_fields_bound_probes_and_do_not_mix_unrelated_tables_or_relocate_receivers() -> Result<(), String> {
    let mut method = function(0x100, "Method");
    method.edit_joined().method_slots.push((0x7000, 0));
    method.edit_local().param_fields = vec![field(0, 0), field(0, -4)];
    method.edit_local().accesses.push(global(0x4000, 0));
    let index = index(vec![method]);
    let mut rows: Vec<_> = (0..10).map(|i| json!({"kind":"vptr_sample","site_rva":16,"receiver_addr":0x8000+i*16,
        "vptr_rva":0x7000,"vptr_offset":0})).collect();
    rows.extend([
        json!({"kind":"vptr_sample","site_rva":16,"receiver_addr":0xa000,"vptr_rva":0x7010}),
        json!({"kind":"mem_range","pc_rva":264,"min_addr":0x7ffc,"max_addr":0x7fff,"write":false}),
        json!({"kind":"mem_range","pc_rva":264,"min_addr":0x9ffc,"max_addr":0x9fff,"write":true}),
        json!({"kind":"mem_range","pc_rva":264,"min_addr":0x5000,"max_addr":0x5003,"write":true}),
        json!({"kind":"hit","rva":264,"context":1,"count":22}),
        json!({"kind":"hit","rva":264,"context":0,"count":5}),
    ]);
    let sha = &index.header.semantic_contract.sha1;
    let doc = json!({"trace_version":2,"image_sha1":sha,"arch":"gba","module_base":0x1000,"records":rows});
    let trace = crate::trace::Trace::parse(&doc.to_string(),sha,0)?.bind_isa("gba")?;
    let run = |subject| -> Result<Value,String> {
        let mut out = Vec::new();
        index.query_with_options("--layout", Some(subject), &mut out, None, None,
            QueryOptions { json:true, trace:Some(&trace), ..Default::default() })?;
        serde_json::from_slice(&out).map_err(|e| e.to_string())
    };
    let layout = run("Method")?;
    let negative = &layout["fields"][0]["runtime"];
    assert_eq!(negative["hits"],5);
    assert_eq!(negative["read_ranges"],1);
    assert_eq!(negative["write_ranges"],0);
    let at_zero = &layout["fields"][1]["runtime"];
    assert_eq!(at_zero["instances"],10);
    assert_eq!(at_zero["vptr_samples"],10);
    assert_eq!(at_zero["samples"].as_array().expect("samples").len(),8);
    assert_eq!(at_zero["samples_truncated"],true);
    assert_eq!(run("Method:r0")?["fields"][1]["runtime"],*at_zero);
    assert_eq!(run("0x4000")?["fields"][0]["runtime"]["write_ranges"],1);
    Ok(())
}

#[test]
fn shared_methods_do_not_import_foreign_or_unplaced_receivers() -> Result<(), String> {
    let mut method = function(0x100, "Method");
    method.edit_joined().method_slots = vec![(0x500, 0), (0x600, 0)];
    method.edit_local().param_fields = vec![field(0, 4)];
    let idx = index(vec![method]);
    let layout = live(&idx, "0x500", json!([
        {"kind":"vptr_sample","site_rva":8,"receiver_addr":4096,"vptr_rva":1280,"vptr_offset":0},
        {"kind":"vptr_sample","site_rva":8,"receiver_addr":8192,"vptr_rva":1536,"vptr_offset":0},
        {"kind":"vptr_sample","site_rva":8,"receiver_addr":12288,"vptr_rva":1280},
        {"kind":"mem_range","pc_rva":8,"min_addr":4100,"max_addr":12295,"write":false},
        {"kind":"snapshot","entry_rva":256,"id":"s","regs":{"r0":"0x2000"},"memory":[
            {"addr":4100,"bytes_hex":"11223344","writable":true},{"addr":8196,"bytes_hex":"aabbccdd","writable":true},
            {"addr":12292,"bytes_hex":"55667788","writable":true}]}
    ]))?;
    let runtime = &layout["fields"][0]["runtime"];
    assert_eq!(layout["runtime"]["unbound_vptr_samples"], 2);
    assert_eq!(runtime["instances"], 1);
    let samples = runtime["samples"].as_array().expect("projected values");
    assert_eq!(samples.len(), 2);
    assert_eq!(samples[1]["bytes_hex"], "11223344");
    for sample in samples {
        assert_eq!(sample["binding"]["table"], 0x500);
        assert_eq!(sample["binding"]["vptr_offset"], 0);
    }
    Ok(())
}

fn live(index: &Index, selector: &str, records: Value) -> Result<Value,String> {
    let c = &index.header.semantic_contract;
    let doc = json!({"trace_version":2,"image_sha1":c.sha1,"module_base":0x1000,"records":records});
    let trace = crate::trace::Trace::parse(&doc.to_string(),&c.sha1,c.placement.load_base())?.bind_isa(&c.isa)?;
    let mut out = Vec::new();
    index.query_with_options("--layout",Some(selector),&mut out,None,None,
        QueryOptions { json:true,trace:Some(&trace),..Default::default() })?;
    serde_json::from_slice(&out).map_err(|e| e.to_string())
}

#[test]
fn cartridge_ram_is_fixed_and_snapshot_reads_require_contiguous_coverage() -> Result<(),String> {
    let mut f = function(0x0800_0100,"Read");
    f.edit_local().accesses = vec![global(0x0200_0000,4),global(0x0300_0010,0),global(0x0800_0200,0)];
    let mut idx = index(vec![f]);
    idx.header.semantic_contract.placement = crate::ImagePlacement::Cartridge { load_base:0x0800_0000 };
    idx.header.semantic_contract.memory_regions = crate::GlobalRegion::gba().to_vec();
    for (selector,addr) in [("0x2000004",0x0200_0004),("0x3000010",0x0300_0010),("0x8000200",0x1200)] {
        let layout = live(&idx,selector,json!([
            {"kind":"mem_range","pc_rva":260,"min_addr":addr,"max_addr":addr+3,"write":false},
            {"kind":"snapshot","id":"adjacent","entry_rva":0,"regs":{},"memory":[
                {"addr":addr,"bytes_hex":"01","writable":true},{"addr":addr+1,"bytes_hex":"020304","writable":true}]},
            {"kind":"snapshot","id":"gap","entry_rva":0,"regs":{},"memory":[
                {"addr":addr,"bytes_hex":"aa","writable":true},{"addr":addr+2,"bytes_hex":"bbccdd","writable":true}]}
        ]))?;
        let activity = &layout["fields"][0]["runtime"];
        assert_eq!(activity["read_ranges"],1,"{layout}");
        assert_eq!(activity["samples"][1]["bytes_hex"],"01020304");
        assert_eq!(activity["samples"][1]["address"],addr);
        assert_eq!(activity["samples"].as_array().expect("samples").len(),2);
    }
    Ok(())
}

#[test]
fn unbound_receiver_and_pc_coincidence_are_not_field_intersections() -> Result<(),String> {
    let mut f = function(0x100,"Method");
    f.edit_local().param_fields = vec![field(0,0),field(1,0)];
    f.edit_joined().method_slots = vec![(0x500,0)];
    f.edit_joined().indirect_sites = Some(vec![crate::IndirectRecord { source:Some(pc(0x108)),block:Some(1),kind:crate::SiteKind::ComputedCall,
        origin:crate::SiteOrigin::Unclassified,completeness:crate::Completeness::Open,location:None,reason:None,
        targets:vec![],evidence:Default::default() }]);
    let idx = index(vec![f]);
    for selector in ["Method:r0","Method:r1"] {
        let layout = live(&idx,selector,json!([
            {"kind":"vptr_sample","site_rva":264,"site_context":0,"receiver_addr":4096,"vptr_rva":1280,"vptr_offset":0},
            {"kind":"vptr_sample","site_rva":264,"site_context":0,"receiver_addr":"0xffffffff","vptr_rva":1280,"vptr_offset":0},
            {"kind":"mem_range","pc_rva":264,"context":0,"min_addr":4096,"max_addr":4099,"write":false},
            {"kind":"mem_range","pc_rva":264,"context":0,"min_addr":42,"max_addr":45,"write":true}
        ]))?;
        let activity = &layout["fields"][0]["runtime"];
        let expected = usize::from(selector == "Method:r0");
        assert_eq!(activity["vptr_samples"],expected);
        assert_eq!(layout["runtime"]["unbound_vptr_samples"],2-expected);
        assert_eq!(activity["read_ranges"],expected);
        assert_eq!(activity["write_ranges"],0);
        assert_eq!(activity["pc_only_ranges"],2-expected);
    }
    Ok(())
}

#[test]
fn strided_storage_never_displays_unwitnessed_element_zero() -> Result<(),String> {
    let mut f = function(0x100,"Array");
    f.edit_local().accesses.push(Access { stride:8,bounds:Some((1,2)),..global(0x4000,0) });
    let layout = live(&index(vec![f]),"0x4000",json!([
        {"kind":"snapshot","id":"s","entry_rva":0,"regs":{},"memory":[{"addr":20480,"bytes_hex":"00010203","writable":true}]},
        {"kind":"mem_range","pc_rva":264,"context":0,"min_addr":20480,"max_addr":20483,"write":true}
    ]))?;
    let field = &layout["fields"][0];
    assert_eq!(field["stride"],8,"{layout}");
    assert!(field["runtime"]["projection_withheld"].is_string());
    assert_eq!(field["runtime"]["samples"],json!([]));
    Ok(())
}

#[test]
fn global_fields_preserve_word_arithmetic_and_respect_cell_regions() -> Result<(), String> {
    let mut f = function(0x100, "Writer");
    f.edit_local().accesses.push(Access { address_bits: 64, arithmetic: crate::AddressArithmetic::SignExtended {
        word: ir_core::ast::Width::B32, outer_offset: 4 }, ..global(0x4000, 0) });
    f.edit_local().accesses.push(Access { cell: true, ..global(0x450, 8) });
    let mut idx = index(vec![f]);
    let arithmetic = crate::AddressArithmetic::SignExtended { word: ir_core::ast::Width::B32, outer_offset: 4 };
    for (option, key) in [("--field-accesses", "accesses"), ("--layout", "fields")] {
        assert_eq!(query(&idx, option, "0x4004", 0)?[key][0]["arithmetic"], json!(arithmetic));
    }
    idx.header.semantic_contract.memory_regions = vec![crate::GlobalRegion { start: 0x1000, end: 0x5000 }];
    assert_eq!(query(&idx, "--field-accesses", "0x450", 0)?["accesses"], json!([]));
    assert_eq!(query(&idx, "--global-struct", "0x450", 0)?["fields"][0]["unmapped_cell"], true);
    idx.header.semantic_contract.memory_regions = crate::GlobalRegion::gba().to_vec();
    assert_eq!(query(&idx, "--field-accesses", "0x450", 0)?["accesses"][0]["root"], "pointee");
    idx.functions[0].edit_local().accesses[1].base = 0x3ffe;
    assert_eq!(query(&idx, "--field-accesses", "0x3ffe", 0)?["accesses"], json!([]));
    assert_eq!(query(&idx, "--global-struct", "0x3ffe", 0)?["fields"][0]["partially_mapped_cell"], true);
    Ok(())
}

#[test]
fn mips_field_uses_sign_extended_inner_sum_before_outer_displacement() -> Result<(),String> {
    let mut f = function(0x100,"Receiver");
    f.edit_local().inputs = vec![4];
    f.edit_local().param_fields = vec![ParamField { arithmetic:crate::AddressArithmetic::SignExtended {
        word:ir_core::ast::Width::B32,outer_offset:4 },..field(4,8) }];
    let mut idx = index(vec![f]);
    idx.header.semantic_contract = SemanticContract::new(&"a".repeat(40),"mips",arch_common::abi::O32.name,Default::default());
    let name = idx.query_names(None,None).register(4).to_string();
    let layout = live(&idx,"Receiver:r4",json!([
        {"kind":"call_sample","site_rva":4,"callee_rva":256,"callee_context":0,"regs":{(name):"0x7ffffffc"}},
        {"kind":"mem_range","pc_rva":264,"min_addr":"0xffffffff80000004","max_addr":"0xffffffff80000007","write":true},
        {"kind":"snapshot","id":"s","entry_rva":0,"regs":{},"memory":[
            {"addr":"0x80000004","bytes_hex":"00010203","writable":true},
            {"addr":"0xffffffff80000004","bytes_hex":"f0f1f2f3","writable":true}]}
    ]))?;
    let activity = &layout["fields"][0]["runtime"];
    assert_eq!(activity["write_ranges"],1,"{layout}");
    assert_eq!(activity["samples"][1]["bytes_hex"],"f0f1f2f3");
    Ok(())
}
#[test]
fn symbol_identity_never_expands_physical_query_coverage() -> Result<(), String> {
    let mut writer = function(0x1000, "Writer");
    writer.edit_local().accesses = [100, 104, 112].map(|base| global(base, 0)).to_vec();
    let mut idx = index(vec![writer]);
    idx.header.semantic_contract.memory_regions = vec![crate::GlobalRegion { start: 100, end: 110 }, crate::GlobalRegion { start: 110, end: 120 }];
    idx.objects = vec![ObjectName { base: 90, size: 20, name: "Hole".into(), ..Default::default() },
        ObjectName { base: 104, size: 12, name: "Cross".into(), ..Default::default() }];
    for (name, count) in [("Hole", 0), ("Cross", 1)] {
        let fields = query(&idx, "--field-accesses", name, 0)?;
        assert_eq!(fields["accesses"].as_array().expect("accesses").len(), count, "{fields}");
        let touched = query(&idx, "--touches", name, 0)?;
        assert_eq!(touched["candidates"].as_array().expect("candidates").len(), count, "{touched}");
    }
    idx.functions[0].edit_local().accesses = vec![global(112, 0)];
    assert_eq!(query(&idx, "--touches", "Cross", 0)?["candidates"], json!([]));
    Ok(())
}

#[test]
fn touches_uses_the_same_lossless_pc_encoding_as_object_reports() -> Result<(), String> {
    let high = 0xffff_ffff_8000_4200;
    let idx = index(vec![function(high, "High")]);
    let found = query(&idx, "--touches", "fn:High", 1)?;
    assert_eq!(found["candidates"][0]["entry"][1], "0xffffffff80004200");
    Ok(())
}

#[test]
fn signed_fields_and_abi_names_survive_text_and_json() -> Result<(), String> {
    let mut f = function(0x100, "Writer");
    f.edit_local().inputs = vec![1];
    f.edit_local().param_fields = vec![field(1, -40)];
    let mut idx = index(vec![f]);
    idx.header.semantic_contract = SemanticContract::new(&"a".repeat(40), "x86", arch_common::abi::WIN64.name, Default::default());
    for option in ["--layout", "--field-accesses"] {
        let mut out = Vec::new();
        idx.query_with_options(option, Some("Writer"), &mut out, None, None, QueryOptions::default())?;
        let text = String::from_utf8(out).expect("UTF-8");
        assert!(text.contains("-0x28") && text.contains("rcx"), "{text}");
    }
    let hit = &query(&idx, "--field-accesses", "Writer", 0)?["accesses"][0];
    assert_eq!(hit["offset"], -40);
    assert_eq!(hit["register_name"], "rcx");
    Ok(())
}

#[test]
fn exact_lane_binding_and_forwarding_suffix_control_distance() -> Result<(), String> {
    let mut leaf = function(0x100, "Accessor");
    leaf.edit_local().param_fields = vec![field(0, 4), field(2, 4)];
    leaf.edit_local().field_deps = [0,1].map(|i| crate::FieldDep { write:crate::FieldRef::Parameter(i),read:None,
        effect:crate::Mutation::Computed,amount:0 }).to_vec();
    let bind = |caller: u64, name, base, tail: Vec<(Pc, u32, Option<Pc>)>| {
        let mut f = function(caller, name);
        let callee = if tail.is_empty() { 0x100 } else { 0x500 };
        let call = caller + 8;
        f.edit_joined().calls.push(edge(call, callee, vec![CallSiteArg { register: 2, value: CallArgValue::Const { v: base } }]));
        f.edit_call_facts().direct.push((0,pc(callee),Some(pc(call))));
        f.edit_joined().transitive_globals.writes.push(crate::GlobalSpan::ExactRange { start:base+4,end:base+8 });
        f.edit_local().delegated_accesses.push(DelegatedAccess { access: Access { source: Some(pc(call)), ..global(base, 4) },
            block: 0, callee: pc(callee), leaf: pc(0x100), leaf_site: (1, 0), leaf_source: Some(pc(0x108)),
            leaf_field: Some((2, 4)), tail });
        f
    };
    let mut relay = function(0x500, "Relay");
    relay.edit_joined().calls.push(edge(0x508, 0x100, vec![CallSiteArg { register: 2, value: CallArgValue::Param { reg: 2, off: 0, arithmetic: Default::default() } }]));
    relay.edit_call_facts().direct.push((0,pc(0x100),Some(pc(0x508))));
    let idx = index(vec![leaf, bind(0x200, "First", 0x9000, vec![]), bind(0x300, "Second", 0xa000, vec![]),
        bind(0x400, "Nested", 0x9000, vec![(pc(0x100), 0, Some(pc(0x508)))]), relay]);
    let mut bytes = vec![];
    idx.write(&mut bytes)?;
    let idx = Index::read(bytes.as_slice())?;
    let layout = live(&idx,"0x9000",json!([
        {"kind":"hit","rva":264,"context":0,"count":3},
        {"kind":"hit","rva":520,"context":0,"count":9}
    ]))?;
    assert_eq!(layout["fields"][0]["runtime"]["hits"],3);
    assert_eq!(layout["fields"][0]["runtime"]["instances"],0);
    let hits = query(&idx, "--field-accesses", "0x9000", 0)?;
    assert_eq!(hits["accesses"][0]["register"], 2);
    let paths = |hops| query(&idx, "--touches", "0x9000+0x4", hops).map(|mut v| v["candidates"].take());
    assert_eq!(paths(0)?, json!([]));
    let one = paths(1)?;
    assert_eq!(one.as_array().expect("witnesses").len(), 1);
    assert_eq!(one[0]["witnesses"][0]["path"], json!([pc(0x200), pc(0x100)]));
    let two = paths(2)?;
    assert_eq!(two.as_array().expect("witnesses").len(), 2);
    assert_eq!(two[1]["witnesses"][0]["calls"], json!([pc(0x408), pc(0x508)]));
    let mut missing = idx.clone();
    missing.functions[0].edit_local().param_fields.pop();
    missing.functions[0].edit_local().field_deps.pop();
    assert!(missing.validate(1).is_err());
    missing.functions[0].edit_local().param_fields_truncated = true;
    missing.validate(1)?;
    assert_eq!(query(&missing,"--touches","0x9000+0x4",2)?["candidates"], json!([]));
    Ok(())
}

#[test]
fn forwarding_uses_native_displacements_and_exact_selector_edge() -> Result<(), String> {
    let mut leaf = function(0x100, "Setter");
    let mut guarded = field(0, -0x8000_0000);
    guarded.guards.push(FieldGuard { block: 0, register: 1, width: 8, equal: true, value: 7 });
    leaf.edit_local().param_fields.push(guarded);
    let call = |at, value: Option<u64>| {
        let mut args = vec![CallSiteArg { register: 0, value: CallArgValue::Param { reg: 0, off: -0x8000_0000, arithmetic: Default::default() } }];
        if let Some(v) = value { args.push(CallSiteArg { register: 1, value: CallArgValue::Const { v } }); }
        edge(at, 0x100, args)
    };
    let mut forward = function(0x200, "Forward");
    forward.edit_joined().calls = vec![call(0x208, None)];
    let mut wrong = function(0x300, "Other");
    wrong.edit_joined().calls = vec![call(0x308, Some(9))];
    let mut known = function(0x400, "Known");
    known.edit_joined().calls = vec![call(0x408, Some(5)), call(0x408, Some(0x107))];
    let idx = index(vec![leaf, forward, wrong, known]);
    let hits = query(&idx, "--field-accesses", "Forward", 1)?;
    let hits = hits["accesses"].as_array().expect("direct conditional placement");
    assert_eq!(hits.len(), 1);
    assert_eq!(hits[0]["offset"], 0);
    assert_eq!(hits[0]["provenance"], "direct");
    assert_eq!(query(&idx, "--layout", "Forward", 0)?["fields"][0]["offset"], 0);
    assert_eq!(query(&idx, "--field-accesses", "Other", 0)?["accesses"], json!([]));
    let matched = query(&idx, "--field-accesses", "Known", 1)?;
    assert_eq!(matched["accesses"][1]["selector_constants"], json!([[1, 0x107]]));
    let paths = query(&idx, "--touches", "Setter-0x80000000", 1)?;
    let paths = paths["candidates"].as_array().expect("callers");
    assert_eq!(paths.len(), 2);
    assert_eq!(paths[1]["entry"], json!(pc(0x400)));
    assert_eq!(paths[1]["total_hops"], 1);
    let word = ir_analysis::stride::AddressArithmetic::SignExtended { word: ir_core::ast::Width::B32, outer_offset: 0 };
    let base = ir_analysis::effects::Place { base: ir_analysis::effects::RegionBase::Register(ir_core::ast::RegId(4)),
        offset: i64::from(i32::MAX), arithmetic: word, width: arch_common::abi::O32.pointer_width, stride: None };
    assert_eq!(base.project_field(Default::default(), 1), None);
    assert_eq!(base.project_field(word, 1), Some(i64::from(i32::MIN)));
    Ok(())
}

#[test]
fn vptr_is_storage_not_adjustment_and_slot_ordinals_survive() -> Result<(), String> {
    let mut ctor = function(0x200, "Ctor");
    let entry = ctor.entry;
    ctor.edit_joined().receiver_stamps.push(Stamp { register: 0, offset: 8, writer: entry, store: pc(0x208), table: 0x7000,
        returned: false, stack_frame: false, open_call_preservation: false });
    ctor.edit_local().input_types.insert(0, crate::PortType { scalar: crate::PortScalar::Pointer,
        shape: Some(crate::ShapeRef(0)), ..Default::default() });
    ctor.edit_local().shapes = vec![crate::Shape {
        fields: vec![crate::ShapeFieldGroup::Field(crate::ShapeField {
            offset: 8, width: 32, reads: Vec::new(),
            writes: vec![crate::PortType { scalar: crate::PortScalar::Pointer, ..Default::default() }],
        })],
        ..Default::default()
    }];
    let mut method = function(0x100, "Method");
    method.edit_joined().method_slots.push((0x7000, 3));
    method.edit_local().param_fields.push(field(0, 4));
    method.edit_local().field_deps.push(crate::FieldDep { write:crate::FieldRef::Parameter(0),read:None,
        effect:crate::Mutation::Computed,amount:0 });
    let mut idx = index(vec![method, ctor]);
    let layout = query(&idx, "--layout", "Ctor", 0)?;
    assert_eq!(layout["methods"], json!([[0x7000, 3, pc(0x100)]]));
    assert_eq!(layout["fields"][0]["offset"], 4);
    assert_eq!(layout["fields"][1]["offset"], 8);
    let selected = live(&idx,"0x7000", json!([
        {"kind":"vptr_sample","site_rva":8,"receiver_addr":4096,"vptr_rva":0x7000,"vptr_offset":8},
        {"kind":"vptr_sample","site_rva":8,"receiver_addr":8192,"vptr_rva":0x7000,"vptr_offset":12}
    ]))?;
    assert_eq!(selected["runtime"]["unbound_vptr_samples"], 1);
    assert_eq!(selected["fields"][1]["runtime"]["vptr_samples"], 1);
    assert_eq!(selected["fields"][1]["runtime"]["samples"][0]["binding"]["vptr_offset"], 8);
    assert_eq!(selected["fields"][0]["runtime"]["instances"], 0);
    for slots in [true, false] {
        idx.functions[0].edit_joined().method_slots_truncated = slots;
        idx.functions[0].edit_local().param_fields_truncated = !slots;
        let mut bytes = vec![];
        idx.write(&mut bytes)?;
        let decoded = Index::read(bytes.as_slice())?;
        for option in ["--layout", "--field-accesses", "--touches"] {
            assert_eq!(query(&decoded, option, "Ctor", 0)?["truncated"], true);
        }
    }
    Ok(())
}

#[test]
fn pointer_cells_do_not_inherit_the_enclosing_symbol_or_shadow_hex_names() -> Result<(), String> {
    let mut owner = function(0x100, "fade");
    owner.edit_local().param_fields.push(field(0, 4));
    for (base, offset) in [(0x9000, 8), (0x9008, 24)] {
        owner.edit_local().accesses.push(Access { cell: true, cell_width: Some(32), ..global(base, offset) });
    }
    let mut idx = index(vec![owner, function(0xfade, "Different")]);
    idx.objects.push(ObjectName { base: 0x9000, size: 16, name: "beef".into(), ..Default::default() });
    for (name, offset) in [("0x9000", 8), ("0x9008", 24), ("fade", 4)] {
        let layout = query(&idx, "--layout", name, 0)?;
        let fields = layout["fields"].as_array().expect("fields");
        assert_eq!(fields.len(), 1, "{name}");
        assert_eq!(fields[0]["offset"], offset);
    }
    assert_eq!(query(&idx, "--touches", "fade", 0)?["candidates"][0]["entry"], json!(pc(0x100)));
    idx.objects[0].name = "fade".into();
    assert!(query(&idx, "--layout", "fade", 0).is_err());
    assert_eq!(query(&idx, "--layout", "global:fade", 0)?["fields"].as_array().expect("fields").len(), 2);
    assert_eq!(query(&idx, "--layout", "fn:fade", 0)?["fields"][0]["offset"], 4);
    idx.functions[0].edit_local().accesses[1].offset = 8;
    let fields = query(&idx, "--layout", "global:fade", 0)?["fields"].take();
    for (i, base) in [0x9000, 0x9008].into_iter().enumerate() {
        assert_eq!(fields[i]["cell"], json!({"address":base,"width":32}));
        assert_eq!(fields[i]["writers"][0]["cell"], fields[i]["cell"]);
    }
    Ok(())
}

#[test]
fn typed_call_targets_do_not_union_with_jumps_or_require_a_source() -> Result<(), String> {
    use crate::{Completeness, IndirectRecord, SiteKind, SiteOrigin};
    let mut owner = function(0x100, "Owner");
    let record = |kind, source, target| IndirectRecord { block: None, source, kind, origin: SiteOrigin::Field,
        completeness: Completeness::Corroborated, location: None, reason: None, targets: vec![pc(target)],
        evidence: crate::IndirectEvidence { conditions: crate::CodePtrConditions { stack_frame: true, ..Default::default() },
            ..Default::default() } };
    owner.edit_joined().indirect_sites = Some(vec![record(SiteKind::ComputedCall, Some(pc(0x108)), 0x200),
        record(SiteKind::IndirectJump, Some(pc(0x108)), 0x300), record(SiteKind::ComputedCall, None, 0x400)]);
    for target in [0x200, 0x300] { owner.edit_joined().calls.push(CallEdge { kind: EdgeKind::IndirectField, ..edge(0x108, target, vec![]) }); }
    let idx = index(vec![owner, function(0x200, "Called"), function(0x300, "Jumped"), function(0x400, "Unsourced")]);
    let paths = |name| query(&idx, "--touches", name, 1).map(|mut result| result["candidates"].take());
    assert_eq!(paths("Called")?[1]["entry"], json!(pc(0x100)));
    assert_eq!(paths("Jumped")?.as_array().expect("targets").len(), 1);
    let path = paths("Unsourced")?;
    assert_eq!(path[1]["witnesses"][0]["calls"], json!([null]));
    assert_eq!(path[1]["witnesses"][0]["call_conditions"][0]["stack_frame"], true);
    Ok(())
}

#[test]
fn explicit_names_precede_coordinates_and_observed_lane_precedes_scalar_input() -> Result<(), String> {
    for name in ["1234", "0x1000"] {
        let mut owner = function(0x100, name);
        owner.edit_local().param_fields.push(field(1, 4));
        let idx = index(vec![owner, function(0x1000, "Different"), function(0x1234, "Other")]);
        for selector in [format!("fn:{name}"), format!("fn:{name}:r1"), format!("{name}:r1")] {
            let result = query(&idx, "--field-accesses", &selector, 0)?;
            assert_eq!(result["accesses"][0]["register"], 1, "{selector}");
        }
        assert_eq!(query(&idx, "--touches", &format!("fn:{name}"), 0)?["candidates"][0]["entry"], json!(pc(0x100)));
    }
    Ok(())
}
