use super::*;
use ir_index::{Completeness, SiteKind, SiteOrigin};
use serde_json::{Value, json};

fn function(name: &str, context: u32, entry: u64) -> FunctionSummary {
    FunctionSummary { name: name.into(), entry: Pc(context, entry), indirect_sites: Some(Vec::new()), ..Default::default() }
}

fn image(id: char, functions: Vec<FunctionSummary>) -> Index {
    let header = Header { sha1: id.to_string().repeat(40), isa: "test".into(), abi: "test".into(), view: "canonical".into(), contracts: Vec::new() };
    Index { header, functions, ..Default::default() }
}

fn report(left: &Index, right: &Index) -> Value {
    serde_json::to_value(compare(left, right).expect("compatible snapshots")).expect("serializable diff")
}

#[test]
fn unique_names_beat_entries_and_stripped_entries_keep_context() {
    let left = image('a', vec![
        function("dup", 1, 0x40), function("moved", 1, 0x10), function("sub_1_30", 1, 0x30),
        function("sub_0_30", 0, 0x30), function("dup", 1, 0x50), function("old", 1, 0x60),
    ]);
    let right = image('b', vec![
        function("sub_1_10", 1, 0x10), function("sub_1_30", 1, 0x30), function("dup", 1, 0x40),
        function("moved", 1, 0x20), function("dup", 1, 0x55), function("new", 1, 0x60),
    ]);
    let raw = report(&left, &right);
    assert_eq!(raw["matched_functions"], 3);
    assert_eq!(raw["removed_functions"], json!([
        {"name":"sub_0_30","entry":[0,0x30]}, {"name":"dup","entry":[1,0x50]}, {"name":"old","entry":[1,0x60]},
    ]));
    assert_eq!(raw["added_functions"], json!([
        {"name":"sub_1_10","entry":[1,0x10]}, {"name":"dup","entry":[1,0x55]}, {"name":"new","entry":[1,0x60]},
    ]));
    assert_eq!(raw["changed_functions"], json!([]));
    let mut reversed = right.clone();
    reversed.functions.reverse();
    assert_eq!(report(&left, &reversed), raw);
    reversed.header.sha1.clone_from(&left.header.sha1);
    assert_eq!(report(&left, &reversed)["matched_functions"], 4);
}

#[test]
fn address_only_root_labels_match_named_entries_by_address() {
    let a = image('a', vec![function("0xffffffff80001000", 0, 0xffff_ffff_8000_1000)]);
    let mut b = image('b', vec![function("entry", 0, 0xffff_ffff_8000_1000)]);
    b.functions[0].inputs.push(4);
    let raw = report(&a, &b);
    assert_eq!(raw["matched_functions"], 1);
    assert_eq!(raw["changed_functions"][0]["matched_by"], "entry");
}

fn dispatch(start: u64, base: u64, targets: Vec<Pc>) -> FunctionSummary {
    let mut function = function("dispatch", 1, start);
    function.inputs = vec![2, 0];
    function.outputs = vec![0];
    function.preserved = vec![3];
    let plain = Access { base, width: 32, address_bits: 32, arithmetic: "native".into(), source: Some(Pc(1, start + 2)), ..Default::default() };
    let cell = Access { cell: true, offset: 12, field_offset: Some(12), cell_width: Some(32), ..plain.clone() };
    let indexed = Access { stride: 8, bounds: Some((0, 3)), index_kind: Some("value".into()), ..cell.clone() };
    function.accesses = vec![plain, cell, indexed];
    function.indirect_sites = Some(vec![IndirectRecord {
        block: Some(0), source: Some(Pc(1, start + 4)), kind: SiteKind::TrampolineCall,
        origin: SiteOrigin::Field, completeness: Completeness::Corroborated, location: Some(base),
        reason: None, targets, evidence: Default::default(),
    }]);
    function
}

#[test]
fn touch_and_target_matches_ignore_relocation_but_keep_structural_deltas() {
    let mut a = image('a', vec![dispatch(0x10, 0x100, vec![Pc(1, 0x40), Pc(1, 0x50)]),
        function("helper", 1, 0x40), function("alternate", 1, 0x50)]);
    let mut b = image('b', vec![dispatch(0x90, 0x200, vec![Pc(1, 0xc0), Pc(1, 0xd0)]),
        function("helper", 1, 0xc0), function("alternate", 1, 0xd0)]);
    a.objects.push(ObjectName { base: 0x100, size: 4, name: "slot".into() });
    b.objects.push(ObjectName { base: 0x200, size: 4, name: "slot".into() });
    b.functions[0].inputs.reverse();
    b.functions[0].indirect_sites.as_mut().expect("fixture has sites")[0].targets.reverse();
    assert_eq!(report(&a, &b)["changed_functions"], json!([]));

    let f = &mut b.functions[0];
    f.inputs.push(1);
    f.outputs.clear();
    f.preserved = vec![3, 5];
    f.accesses[0].write = true;
    f.accesses[1].offset = -4;
    f.accesses[2].stride = 16;
    let site = &mut f.indirect_sites.as_mut().expect("fixture has sites")[0];
    site.targets = vec![Pc(1, 0xc0), Pc(1, 0xe0)];
    site.source = Some(Pc(1, 0x98));
    let raw = report(&a, &b);
    let f = &raw["changed_functions"][0];
    assert_eq!(f["inputs"], json!({"before":[0,2],"after":[0,1,2]}));
    assert_eq!(f["outputs"], json!({"before":[0],"after":[]}));
    assert_eq!(f["preserved"], json!({"before":[3],"after":[3,5]}));
    let added = f["touches"]["added"].as_array().expect("added touches array");
    assert_eq!(added.len(), 3);
    assert!(added.iter().all(|t| t["location"]["object"] == "slot"));
    assert!(added.iter().any(|t| t["write"] == true && t["cell"] == false));
    assert!(added.iter().any(|t| t["offset"] == -4 && t["cell"] == true));
    assert!(added.iter().any(|t| t["stride"] == 16 && t["bounds"] == json!([0,3])));
    let site = &f["indirect_sites"]["changed"][0];
    assert_eq!(site["targets"]["added"], json!([{"entry":[1,0xe0],"name":null}]));
    assert_eq!(site["targets"]["removed"], json!([{"entry":[1,0x50],"name":"alternate"}]));
    b.functions[0].indirect_sites = None;
    let unavailable = &report(&a, &b)["changed_functions"][0]["indirect_sites"];
    assert_eq!(unavailable, &json!({"available":{"before":true,"after":false},"removed":[],"added":[],"changed":[]}));
}

#[test]
fn a_row_that_gains_an_unmodeled_instruction_is_a_changed_function() {
    let left = image('a', vec![function("wrapper", 1, 0x10), function("same", 1, 0x20)]);
    let mut right = left.clone();
    right.functions[0].unmodeled = true;
    let raw = report(&left, &right);
    assert_eq!(raw["changed_functions"].as_array().map(Vec::len), Some(1), "{raw}");
    assert_eq!(raw["changed_functions"][0]["unmodeled"], json!({"before": false, "after": true}));
    let mut text = Vec::new();
    compare(&left, &right).expect("compatible snapshots").text(&mut text).expect("rendered diff");
    let text = String::from_utf8(text).expect("UTF-8 diff");
    assert!(text.contains("Functions: 2 matched, 0 added, 0 removed, 1 changed") && text.contains("  holds an unmodeled instruction: false -> true"), "{text}");
}
