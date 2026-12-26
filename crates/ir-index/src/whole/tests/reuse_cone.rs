//! Derive the SCC partition and replay cone from the generated calls alone.
use super::*;
use crate::{Header, Index, ReuseTable, SemanticContract};
use std::fmt::Write as _;

const N: usize = 10;
const KEY: &str = "cone-aapcs";
const MARK: &str = "replay provenance probe";

type Graph = [Vec<usize>; N];

fn graph(seed: usize) -> Graph {
    // 0 fans out into a diamond ending in the 3 <-> 4 SCC. 6 reaches
    // only a shared dependency, not the diamond. 8 -> 9 is independent.
    let mut edges = [vec![1, 2], vec![3], vec![3], vec![4], vec![3, 5], vec![],
        vec![7], vec![], vec![9], vec![]];
    edges[1 + seed % 2].push(7);
    if seed & 2 != 0 { edges[2].push(5); }
    edges
}

fn address(node: usize) -> Address {
    Address { context: ARM, pc: 0x1000 + node as u64 * 0x100 }
}

fn bodies(graph: &Graph, seed: usize, edit: Option<usize>) -> Result<Vec<Function>, String> {
    graph.iter().enumerate().map(|(node, callees)| {
        let mut text = format!("fn @n{node}() -> () {{\nentry:\n");
        for (i, &callee) in callees.iter().enumerate() {
            writeln!(text, "call 0:bv32, {}:bv32, b{i}\nb{i}:", address(callee).pc).expect("IR");
        }
        let delta = usize::from(edit == Some(node));
        let base = 0x8000 + 16 * node + if node == 7 { 4 * delta } else { 0 };
        let value = seed + node + 1 + if node == 4 { delta } else { 0 };
        writeln!(text, "write_mem[bv32, le, align=4] {base}:bv32, {value}:bv32").expect("IR");
        writeln!(text, "write_reg[0, bv32] {}:bv32\nret\n}}", node + 10 + usize::from(node == 5) * delta).expect("IR");
        parse(&text)
    }).collect()
}

fn run(bodies: &[Function], jobs: usize, reuse: Option<&ReuseTable>) -> Result<(Index, RunProfile), String> {
    run_exporting(bodies, jobs, reuse, None)
}

fn run_exporting(bodies: &[Function], jobs: usize, reuse: Option<&ReuseTable>, exports: Option<&BTreeSet<Address>>) -> Result<(Index, RunProfile), String> {
    let entries: BTreeMap<_,_> = (0..N).map(|i| (address(i),format!("n{i}"))).collect();
    let limits = Limits { max_functions: N, ..Default::default() };
    let options = BuildOptions { jobs, reusable: Some(KEY), reuse, exports, ..Default::default() };
    let (functions, profile, products) = build_exporting(&entries, &AAPCS, &[], limits, options, |entry| {
        discover(&[entry], &AAPCS, &[], Limits { max_functions: 1, ..limits }, |a| {
            let node = ((a.pc - address(0).pc) / 0x100) as usize;
            Ok(Some(Lifted::new(bodies[node].clone(), Provenance::new(), 4)))
        }, None)
    })?;
    assert_eq!(profile.failed_functions, 0, "{:?}", functions.iter().filter_map(|f| f.failure()).collect::<Vec<_>>());
    assert!(!profile.reuse_fallback);
    let table = ReuseTable { fingerprint: KEY.into(), schedule: products.schedule, components: products.components,
        evicted: products.evicted, evaluations_refused: products.evaluations_refused, ..Default::default() };
    let header = Header { semantic_contract: SemanticContract::new(&"a".repeat(40), "gba", AAPCS.name, Default::default()),
        ..Default::default() };
    let exports = exports.map(|entries| crate::ExportTable {
        image: (0x1000, 0x2000), summaries_included: true, tables: Vec::new(),
        symbols: entries.iter().enumerate().map(|(i, entry)| crate::Export {
            ordinal: Some(i as u32 + 1), name: None, entry: Some((*entry).into()), forward: None,
            summary: Some(products.exports[entry].clone()),
        }).collect(),
    });
    Ok((Index { functions, header, exports, reuse: Some(table), ..Default::default() }, profile))
}

fn bytes(index: &Index) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    index.write(&mut out)?;
    Ok(out)
}

fn forge_member(wire: &[u8], edit: impl Fn(&mut serde_json::Value) -> bool) -> Result<String, String> {
    let mut forged = Vec::new();
    let mut changed = false;
    for line in wire.split_inclusive(|&byte| byte == b'\n') {
        if !changed && line.starts_with(br#"{"kind":"component","#) {
            let mut record: serde_json::Value = serde_json::from_slice(line).map_err(|e| e.to_string())?;
            if record["data"]["members"].as_array_mut().expect("members").iter_mut().any(&edit) {
                serde_json::to_writer(&mut forged, &record).map_err(|e| e.to_string())?;
                forged.push(b'\n');
                changed = true;
                continue;
            }
        }
        forged.extend_from_slice(line);
    }
    assert!(changed);
    Ok(Index::read(forged.as_slice()).expect_err("forged shared member"))
}

#[test]
fn shared_prejoin_rows_are_bound_to_their_member() -> Result<(), String> {
    let exports = BTreeSet::from([address(7), address(9)]);
    let (index, _) = run_exporting(&bodies(&graph(0), 0, None)?, 1, None, Some(&exports))?;
    let wire = bytes(&index)?;
    assert_eq!(Index::read(wire.as_slice())?.reuse, index.reuse);
    let missing = forge_member(&wire, |m| {
        if !m["row"]["shared"].is_array() { return false; }
        m["row"]["shared"] = serde_json::json!([0, 0xdead]);
        true
    })?;
    assert!(missing.contains("missing shared replay row"), "{missing}");
    let duplicate = forge_member(&wire, |m| {
        if !m["row"]["shared"].is_array() || m["row"]["shared"] == serde_json::json!(Pc::from(address(9))) { return false; }
        m["row"]["shared"] = serde_json::json!(Pc::from(address(9)));
        true
    })?;
    assert!(duplicate.contains("two component records list member"), "{duplicate}");
    let redirected = forge_member(&wire, |m| {
        if m["export"]["shared"] != 0 { return false; }
        m["export"]["shared"] = serde_json::json!(1);
        true
    })?;
    assert!(redirected.contains("missing shared replay export"), "{redirected}");
    Ok(())
}

#[test]
fn shared_requires_exact_name_notes_and_payload() -> Result<(), String> {
    let (original, _) = run(&bodies(&graph(0), 0, None)?, 1, None)?;
    let entry = Pc::from(address(9));
    for field in ["name", "notes", "payload"] {
        let mut index = original.clone();
        let components = &mut index.reuse.as_mut().expect("reusable").components;
        let record = components.iter_mut().find(|c| c.members[0].row.entry == entry).expect("leaf record");
        let row = &mut record.members[0].row;
        match field {
            "name" => row.edit_identity().name.push_str("_local"),
            "notes" => row.edit_diagnostics().push("local note".into()),
            _ => *row.edit_delegation_truncated() = !row.delegation_truncated(),
        }
        record.summary_digest = record.summary_digest();
        let wire = bytes(&index)?;
        assert_eq!(Index::read(wire.as_slice())?.reuse, index.reuse);
        let err = forge_member(&wire, |member| {
            if member["row"]["inline"]["entry"] != serde_json::json!(entry) { return false; }
            member["row"] = serde_json::json!({"shared":entry});
            true
        })?;
        assert!(err.contains("invalid component summary digest"), "{field}: {err}");
    }
    Ok(())
}

fn check_cone(edges: &Graph, changed: usize, marked: &Index, profile: &RunProfile) {
    let mut reach = [[false; N]; N];
    for (i, children) in edges.iter().enumerate() {
        reach[i][i] = true;
        for &j in children { reach[i][j] = true; }
    }
    for k in 0..N {
        for i in 0..N {
            for j in 0..N { reach[i][j] |= reach[i][k] && reach[k][j]; }
        }
    }
    let mut expected = ReuseMisses::default();
    let mut hits = 0;
    for i in 0..N {
        // Re-analysis needs live callee schemes. Include dependencies of
        // ancestors, but *not* additional callers of those dependencies.
        let ancestor = reach[i][changed];
        let affected = reach.iter().any(|r| r[changed] && r[i]);
        let row = &marked.functions[i];
        assert_eq!(row.entry, address(i).into());
        assert_eq!(row.diagnostics().iter().any(|d| d == MARK), !affected, "change n{changed}, row n{i}: {edges:?}");
        if (0..i).any(|j| reach[i][j] && reach[j][i]) { continue; }
        if !affected { hits += 1; }
        else if !ancestor { expected.unavailable += 1; }
        else if reach[changed][i] { expected.body_changed += 1; }
        else { expected.callee_summary_changed += 1; }
    }
    assert_eq!(profile.reuse_misses, expected, "change n{changed}: {edges:?}");
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs),
        (hits, expected.body_changed + expected.callee_summary_changed + expected.unavailable));
}

#[test]
fn impact_closes_unpublished_replay_edges_before_live_callee_schemes() -> Result<(), String> {
    // The archive saw 0 <-> 1. Only 0 -> 1 survives publication. 2 calls
    // sibling 1, 3 consumes its proof without a call, and both have callers.
    let edges = [vec![1], vec![0], vec![1], vec![], vec![3], vec![2], vec![7], vec![], vec![9], vec![]];
    let (mut index, _) = run(&bodies(&edges, 0, None)?, 1, None)?;
    index.functions[1].edit_call_facts().direct.clear();
    index.functions[1].edit_joined().calls.clear();
    index.functions[3].edit_local().delegated_accesses.push(crate::DelegatedAccess {
        callee: address(1).into(), leaf: address(1).into(), tail: Vec::new(), block: 0, leaf_site: (0, 0),
        leaf_source: None, leaf_field: None, access: crate::Access { base: 500, width: 8, address_bits: 32, ..Default::default() },
    });
    let check = |report: serde_json::Value, merged: bool| {
        let groups = report["reuse_cone_sccs"].as_array().expect("cone");
        let names = |group: &serde_json::Value| group.as_array().expect("members").iter()
            .map(|f| f["name"].as_str().expect("function").to_owned()).collect::<Vec<_>>();
        assert_eq!(groups.iter().flat_map(names).collect::<Vec<_>>(), ["n0", "n1", "n2", "n3", "n4", "n5"], "{report}");
        assert_eq!(names(&groups[0]), if merged { vec!["n0", "n1", "n2"] } else { vec!["n0", "n1"] });
        assert_eq!(report["transitive_callers"], serde_json::json!([]));
        assert_eq!(report["evidence_dependents"], serde_json::json!([]));
    };
    let start = address(0).pc;
    let scopes: Vec<_> = (0..N).map(|i| (address(i).into(), address(i).pc, address(i).pc + 4)).collect();
    let impact = |index: &Index, edit, merged: bool| -> Result<serde_json::Value, String> {
        let mut discover = |pc: Pc| {
            let i = (0..N).find(|&i| pc == address(i).into()).expect("fixture entry");
            // Only published direct transfers are visible. The 1 -> 0
            // replay-only link must still come from the component ring.
            let mut targets: Vec<_> = index.functions[i].global_callees().collect();
            if merged && i == 0 { targets.push(address(2).into()); }
            Ok(targets)
        };
        let report = index.patch_impact_with_probe(&[edit], &scopes, &[], Some(crate::ImpactProbe {
            admission: Ok(()), loader_root: None, initial_bytes: Default::default(), discover: &mut discover,
        }))?;
        Ok(serde_json::to_value(report).expect("impact"))
    };
    for merged in [false, true] {
        check(impact(&index, (start, start + 1, true), merged)?, merged);
    }
    // A site-less export loss starts the unwitnessed walk from scratch.
    index.functions[0].edit_local().unknown_causes.read.insert(crate::UnknownCause::ExportTruncation);
    let report = impact(&index, (900, 901, false), false)?;
    assert_eq!(report["conservative_widening"][0]["reason"], "unknown_read");
    assert_eq!(report["conservative_widening"][0]["functions"][0]["name"], "n0");
    check(report, false);
    Ok(())
}

#[test]
fn seeded_dags_replay_exactly_outside_the_cone_and_match_cold_bytes() -> Result<(), String> {
    for seed in [2, 5] {
        let graph = graph(seed);
        let original = bodies(&graph, seed, None)?;
        let (cold, _) = run(&original, 1, None)?;
        let archive = bytes(&cold)?;
        assert_eq!(bytes(&run(&original, 4, None)?.0)?, archive);
        let old = Index::read(archive.as_slice())?.reuse.expect("archived SCC records");
        // A separate replay with a benign diagnostic identifies actual hits,
        // even if two SCCs were mistakenly interchanged in the profile.
        let mut tagged = old.clone();
        for record in &mut tagged.components {
            for member in &mut record.members { member.row.edit_diagnostics().push(MARK.into()); }
            record.summary_digest = record.summary_digest();
        }
        for changed in [5, 4, 7, 0] {
            let mut edges = graph.clone();
            if changed == 0 { edges[0].swap(0, 1); }
            let updated = bodies(&edges, seed, Some(changed))?;
            let fresh = bytes(&run(&updated, 1, None)?.0)?;
            let (warm, profile) = run(&updated, 4, Some(&old))?;
            assert!(fresh != archive && bytes(&warm)? == fresh, "seed {seed}, change n{changed}");
            let (probe, _) = run(&updated, 1, Some(&tagged))?;
            check_cone(&edges, changed, &probe, &profile);
        }
    }
    Ok(())
}
