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
        let Some(fields) = m["row"]["shared"].as_array_mut() else { return false };
        fields[0] = serde_json::json!([0, 0xdead]);
        true
    })?;
    assert!(missing.contains("missing shared replay row"), "{missing}");
    let renamed = forge_member(&wire, |m| {
        let Some(fields) = m["row"]["shared"].as_array_mut() else { return false };
        fields[1] = serde_json::json!("unsealed name");
        true
    })?;
    assert!(renamed.contains("invalid component summary digest"), "{renamed}");
    let redirected = forge_member(&wire, |m| {
        if m["export"]["shared"] != 0 { return false; }
        m["export"]["shared"] = serde_json::json!(1);
        true
    })?;
    assert!(redirected.contains("missing shared replay export"), "{redirected}");
    Ok(())
}

#[test]
fn reusable_trailer_only_delegation_marker_round_trips() -> Result<(), String> {
    let mut functions = bodies(&graph(0), 0, None)?;
    // No optional payload other than the marker may be dropped to make room.
    functions[9] = parse("fn @n9() -> () {\nentry:\nret\n}")?;
    let (mut index, _) = run(&functions, 1, None)?;
    let row = index.functions.iter_mut().find(|f| f.entry == address(9).into()).expect("leaf");
    assert!(row.local().delegated_accesses.is_empty());
    row.edit_identity().name.clear();
    let bare = crate::record_bytes(row).expect("leaf row");
    row.edit_identity().name = "x".repeat(crate::MAX_RECORD_BYTES - 1 - bare);
    *row.edit_delegation_truncated() = true;
    let entry = row.entry;
    let components = &mut index.reuse.as_mut().expect("reusable").components;
    let record = components.iter_mut().find(|c| c.members[0].row.entry == entry).expect("leaf record");
    *record.members[0].row.edit_delegation_truncated() = true;
    record.summary_digest = record.summary_digest();
    let wire = bytes(&index)?;
    let text = std::str::from_utf8(&wire).expect("JSONL");
    let key = serde_json::to_string(&entry).expect("entry");
    let end = text.lines().last().expect("trailer");
    assert!(end.contains(&format!("\"delegation_truncated\":[{key}]")), "{end}");
    assert!(text.contains(&format!("\"row\":{{\"shared\":[{key},")));
    let decoded = Index::read(wire.as_slice())?;
    assert!(decoded.functions.iter().any(|f| f.entry == entry && f.delegation_truncated()));
    assert_eq!(decoded.reuse, index.reuse);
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
