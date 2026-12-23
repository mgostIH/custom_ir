use super::*;
use ir_analysis::project::{FieldAnnotation, FieldDirection, FunctionAnnotation, ObjectAnnotation, ObjectKind, Project, StructAnnotation};
use super::{driver::{HardwareNames, IndexOptions}, query::{Direction, QueryOptions, WitnessOptions}};
use std::{io::Cursor, path::Path};

fn make_index() -> Index {
    Index {
        header: Header {
            semantic_contract: SemanticContract::new("0123456789abcdef0123456789abcdef01234567", "gba", "aapcs", Default::default()),
            contracts: vec!["abi-v1".into()],
        },
        ..Index::default()
    }
}

fn wire(index: &Index) -> Vec<u8> {
    let mut buffer = Vec::new();
    index.write(&mut buffer).expect("valid test fixture");
    buffer
}

fn query(index: &Index, option: &str, arg: Option<&str>) -> Result<String, String> {
    let mut buffer = Vec::new();
    index.query(option, arg, &mut buffer)?;
    Ok(String::from_utf8(buffer).expect("UTF-8 index records"))
}

fn query_json(index: &Index, option: &str, arg: &str, filters: WitnessOptions) -> Result<serde_json::Value, String> {
    let mut buffer = Vec::new();
    index.query_with_options(option, Some(arg), &mut buffer, None, None, QueryOptions { witnesses: filters, json: true, ..Default::default() })?;
    serde_json::from_slice(&buffer).map_err(|error| error.to_string())
}

fn witnesses(index: &Index, option: &str, arg: &str, filters: WitnessOptions) -> Result<String, String> {
    let mut buffer = Vec::new();
    index.query_with_options(option, Some(arg), &mut buffer, None, None, QueryOptions { witnesses: filters, ..Default::default() })?;
    Ok(String::from_utf8(buffer).expect("UTF-8 witnesses"))
}

fn access(base: u64, offset: i64, width: u16, write: bool, source: Option<Pc>) -> Access {
    Access { base, offset, width, address_bits: 32, write, source, ..Access::default() }
}

fn function(entry: Pc, name: &str, accesses: Vec<Access>) -> PublishedSummary {
    {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = entry;
        fixture.edit_identity().name = name.into();
        fixture.edit_local().accesses = accesses;
        fixture.edit_joined().direct_globals = GlobalFootprint::unknown();
        fixture.edit_joined().transitive_globals = GlobalFootprint::unknown();
        fixture
    }
}

fn object(base: u64, size: u64, name: &str) -> ObjectName {
    ObjectName { base, size, name: name.into(), provenance: Some(crate::ObjectProvenance::Elf) }
}

#[test]
fn direct_inputs_wire_requires_sorted_subset_of_analyzed_inputs() -> Result<(), String> {
    let mut index = make_index();
    index.functions.push({
        let mut fixture = function(Pc(0, 0x100), "reader", Vec::new());
        fixture.edit_local().inputs = vec![1, 2, 4];
        fixture.edit_local().direct_inputs = vec![1, 4];
        fixture.edit_machine().effects = EffectFlags { host_observer: true, ..Default::default() };
        fixture.edit_local().direct_inputs_incomplete = true;
        fixture
    });
    assert_eq!(Index::read(wire(&index).as_slice())?.functions, index.functions);
    for invalid in [vec![4, 1], vec![1, 1], vec![1, 3]] {
        index.functions[0].edit_local().direct_inputs = invalid;
        assert!(index.write(Vec::new()).is_err_and(|error| error.contains("invalid direct inputs")));
    }
    index.functions[0].edit_local().direct_inputs.clear();
    let mut invalid = serde_json::to_value(&index.functions[0]).expect("row");
    invalid["component"]["result"]["kind"] = "failed".into();
    invalid["component"]["result"]["failure"] = "unavailable".into();
    assert!(serde_json::from_value::<PublishedSummary>(invalid).expect_err("failed row").to_string().contains("unknown field"));
    Ok(())
}

#[test]
fn host_observer_must_cover_visible_effects_in_each_mode() -> Result<(), String> {
    let mut index = make_index();
    index.functions.push(function(Pc(0, 0x100), "observer", Vec::new()));
    for effects in [
        EffectFlags { unresolved_indirect: true, ..Default::default() },
        EffectFlags { unknown_call: true, ..Default::default() },
        EffectFlags { arch_host_observer: true, ..Default::default() },
        EffectFlags { device_read: true, arch_host_observer: true, ..Default::default() },
        EffectFlags { device_write: true, arch_host_observer: true, ..Default::default() },
        EffectFlags { barrier: true, arch_host_observer: true, ..Default::default() },
        EffectFlags { trap: true, trap_resumes: true, arch_host_observer: true, ..Default::default() },
    ] {
        index.functions[0].edit_machine().effects = effects;
        assert!(index.write(Vec::new()).is_err_and(|error| error.contains("omit host observations")));
    }
    for mut effects in [
        EffectFlags { device_read: true, ..Default::default() },
        EffectFlags { device_write: true, ..Default::default() },
        EffectFlags { barrier: true, ..Default::default() },
        EffectFlags { trap: true, trap_resumes: true, ..Default::default() },
    ] {
        effects.host_observer = true;
        index.functions[0].edit_machine().effects = effects;
        assert!(index.write(Vec::new()).is_err_and(|error| error.contains("omit architectural host observations")));
    }
    index.functions[0].edit_machine().effects = EffectFlags { trap: true, ..Default::default() };
    assert_eq!(Index::read(wire(&index).as_slice())?.functions, index.functions);

    let row = &mut index.functions[0];
    row.edit_machine().effects = EffectFlags { unresolved_indirect: true, unknown_read: true, unknown_write: true, barrier: true,
        host_observer: true, arch_host_observer: true, ..Default::default() };
    row.edit_local().effects_mode = Some(LinkModeEffects { bit: true, ..Default::default() });
    assert!(index.write(Vec::new()).is_err_and(|error| error.contains("link-mode effects")));
    let mode = index.functions[0].edit_local().effects_mode.as_mut().expect("fixed mode");
    mode.host_observer = true;
    assert!(index.write(Vec::new()).is_err_and(|error| error.contains("disagree on architectural host observations")));
    index.functions[0].edit_local().effects_mode.as_mut().expect("fixed mode").arch_host_observer = true;
    assert_eq!(Index::read(wire(&index).as_slice())?.functions, index.functions);

    let row = &mut index.functions[0];
    row.edit_machine().effects.barrier = false;
    row.edit_machine().effects.arch_host_observer = false;
    assert!(index.write(Vec::new()).is_err_and(|error| error.contains("disagree on architectural host observations")));
    let row = &mut index.functions[0];
    row.edit_local().effects_mode = Some(LinkModeEffects { bit: true, ..Default::default() });
    assert_eq!(Index::read(wire(&index).as_slice())?.functions, index.functions);

    index.functions[0].edit_local().effects_mode = Some(LinkModeEffects {
        bit: true, unresolved_indirect: true, ..Default::default()
    });
    assert!(index.write(Vec::new()).is_err_and(|error| error.contains("link-mode effects") && error.contains("omit host observations")));
    index.functions[0].edit_local().effects_mode.as_mut().expect("fixed mode").host_observer = true;
    let bytes = wire(&index);
    assert_eq!(Index::read(bytes.as_slice())?.functions, index.functions);
    let text = String::from_utf8(bytes).expect("UTF-8 index records");
    let bad = text.replacen("\"unresolved_indirect\":true,\"host_observer\":true,\"arch_host_observer\":false}",
        "\"unresolved_indirect\":true,\"arch_host_observer\":false}", 1);
    assert!(Index::read(bad.as_bytes()).is_err_and(|error| error.contains("link-mode effects") && error.contains("omit host observations")));
    let field = ",\"arch_host_observer\":false";
    assert_eq!(text.matches(field).count(), 2);
    for (offset, _) in text.match_indices(field) {
        let mut bad = text.clone();
        bad.replace_range(offset..offset + field.len(), "");
        assert!(Index::read(bad.as_bytes()).is_err_and(|error| error.contains("missing field `arch_host_observer`")));
    }
    Ok(())
}

#[test]
fn unmodeled_rows_require_the_host_union_but_only_conservative_contracts_require_the_architectural_bit() -> Result<(), String> {
    let mut index = make_index();
    index.functions.push({
        let mut fixture = function(Pc(0, 0x100), "unmodeled", Vec::new());
        fixture.edit_local().unmodeled = true;
        fixture.edit_local().unmodeled_here = true;
        fixture.edit_machine().effects = EffectFlags { trap: true, ..Default::default() };
        fixture
    });
    assert!(index.write(Vec::new()).is_err_and(|error| error.contains("omit host observations")));
    index.functions[0].edit_machine().effects.host_observer = true;
    assert_eq!(Index::read(wire(&index).as_slice())?.functions, index.functions);
    for (frame, memory) in [
        (ir_analysis::frame::FrameContract::StrictFlatMemory, ir_core::MemoryContract::Normal),
        (ir_analysis::frame::FrameContract::AbiPrivateLocals, ir_core::MemoryContract::PreciseFaults),
    ] {
        index.header.semantic_contract.assumptions.frame = frame;
        index.header.semantic_contract.assumptions.memory = memory;
        index.functions[0].edit_machine().effects.arch_host_observer = false;
        assert!(index.write(Vec::new()).is_err_and(|error| error.contains("omit architectural host observations")));
        index.functions[0].edit_machine().effects.arch_host_observer = true;
        assert_eq!(Index::read(wire(&index).as_slice())?.functions, index.functions);
    }
    Ok(())
}

#[test]
fn declared_here_requires_the_rows_own_local_declaration() -> Result<(), String> {
    let mut index = make_index();
    let entry = Pc(1, 0x100);
    index.functions.push({
        let mut fixture = function(entry, "declared", Vec::new());
        fixture.edit_machine().declared = true;
        fixture.edit_joined().declared_here = true;
        fixture
    });
    index.header.semantic_contract.declared.push(EntryIdentity { entry: Pc(0, entry.1), sha1: "ff".repeat(20) });
    assert!(index.write(Vec::new()).is_err_and(|error| error.contains("without its declaration")));
    index.header.semantic_contract.declared.clear();
    index.header.semantic_contract.linked_exports.push(whole::LinkedLibrary {
        name: "dependency".into(), sha1: "ab".repeat(20), exports_sha256: "ab".repeat(32), bound: 1, declared: true,
        placement: ir_analysis::effects::Placement { start: 0x1000, end: 0x2000, window: 0x4000 },
    });
    assert!(index.write(Vec::new()).is_err_and(|error| error.contains("without its declaration")));
    index.functions[0].edit_joined().declared_here = false;
    assert_eq!(Index::read(wire(&index).as_slice())?.functions, index.functions);
    index.functions[0].edit_joined().declared_here = true;
    index.header.semantic_contract.declared.push(EntryIdentity { entry, sha1: "ff".repeat(20) });
    assert_eq!(Index::read(wire(&index).as_slice())?.functions, index.functions);
    Ok(())
}

#[test]
fn unknown_causes_deduplicate_cycles_diamonds_and_overlapping_roots() -> Result<(), String> {
    let pcs = [Pc(0, 0x100), Pc(0, 0x200), Pc(0, 0x300), Pc(0, 0x400)];
    let mut index = make_index();
    index.functions = pcs.into_iter().zip(["both", "left", "right", "orphan"]).map(|(entry, name)| {
        let mut row = function(entry, name, Vec::new());
        row.edit_machine().effects.unknown_write = true;
        row
    }).collect();
    let cause = UnknownCause::NonAffineAddress;
    for (row, reason) in index.functions.iter_mut().zip([UnknownCause::UnresolvedTransfer, cause, cause]) {
        row.edit_local().unknown_causes.write.insert(reason);
    }
    for (from, to, site, kind) in [(0, 1, 0, EdgeKind::Direct), (0, 1, 4, EdgeKind::Direct),
        (0, 2, 8, EdgeKind::Direct), (1, 2, 0, EdgeKind::Direct), (2, 1, 0, EdgeKind::Direct),
        (3, 1, 0, EdgeKind::TraceCall)]
    {
        index.functions[from].edit_joined().calls.push(CallEdge { target: pcs[to], source: Pc(0, pcs[from].1 + site), kind, reads: None, location: None, args: Vec::new() });
    }
    let site = |complete, reason: IndirectReason| IndirectRecord { block: None, source: None, kind: SiteKind::ComputedCall,
        origin: SiteOrigin::Unclassified, completeness: complete, location: None, reason: Some(reason),
        targets: Vec::new(), evidence: IndirectEvidence::default() };
    index.functions[0].edit_joined().indirect_sites = Some(vec![site(Completeness::Open, IndirectReason::UnclassifiedOrigin),
        site(Completeness::Exhaustive, IndirectReason::CandidatesNotExhaustive), site(Completeness::Corroborated, IndirectReason::UnclassifiedOrigin)]);
    let report = query(&index, "--unknown-causes", None)?;
    for line in ["Unknown writes: 4 blocked functions (0 whose analysis failed, 1 unattributed)", "non_affine_address: 3 distinct consumers",
        "unresolved_transfer: 1 distinct consumers", "left@0x200/ctx0: non_affine_address (3 consumers)",
        "right@0x300/ctx0: non_affine_address (3 consumers)", "unclassified_origin: 2 sites"]
    {
        assert!(report.contains(line), "missing {line:?}: {report}");
    }
    assert!(!report.contains("candidates_not_exhaustive"), "{report}");
    Ok(())
}

#[test]
fn explain_unknown_keeps_local_causes_and_follows_only_unknown_direct_rows() -> Result<(), String> {
    use serde_json::json;
    let pc = |n: usize| Pc(0, 0x100 * (n as u64 + 1));
    let mut index = make_index();
    index.functions = ["focus", "left", "right", "clean", "cut", "indirect", "blocked"].into_iter()
        .enumerate().map(|(i, name)| function(pc(i), name, vec![])).collect();
    for i in [0, 1, 2, 5, 6] { index.functions[i].edit_machine().effects.unknown_write = true; }
    index.functions[0].edit_machine().effects.unknown_read = true;
    index.functions[0].edit_local().unknown_causes.read.insert(UnknownCause::LoadDepthLimit);
    index.functions[4].edit_local().unknown_causes.write.insert(UnknownCause::ExportTruncation);
    for i in [5, 6] { index.functions[i].edit_local().unknown_causes.write.insert(UnknownCause::UnknownCall); }
    for (from, to, off, kind) in [(0, 2, 2, EdgeKind::Direct), (0, 1, 10, EdgeKind::Direct), (0, 1, 4, EdgeKind::Direct),
        (0, 3, 6, EdgeKind::Direct), (0, 5, 8, EdgeKind::IndirectConstant), (1, 4, 2, EdgeKind::DirectExternal),
        (2, 4, 2, EdgeKind::Direct), (2, 0, 4, EdgeKind::Direct), (3, 6, 2, EdgeKind::Direct)]
    {
        index.functions[from].edit_joined().calls.push(CallEdge { target: pc(to), source: Pc(0, pc(from).1 + off), kind, reads: None, location: None, args: Vec::new() });
    }
    let text = query(&index, "--explain-unknown", Some("focus"))?;
    assert!(text.contains("Local causes: load_depth_limit") && text.contains("with their first 4 sites in this body"), "{text}");
    assert!(text.contains("focus@0x100/ctx0 --0x104/ctx0--> left@0x200/ctx0 --0x202/ctx0--> cut@0x500/ctx0"), "{text}");
    assert!(text.contains("local causes: none recorded; call sites: 0x104/ctx0 0x10a/ctx0"), "{text}");
    assert!(!text.contains("indirect@") && !text.contains("blocked@"), "{text}");
    let json = query_json(&index, "--explain-unknown", "focus@0x100/ctx0", WitnessOptions::default())?;
    assert_eq!(json["local_cause_sites_recorded"], true);
    assert_eq!(json["reads"]["local_cause_sites"], json!([]));
    assert_eq!(json["reads"]["local_causes"], json!(["load_depth_limit"]));
    assert_eq!(json["reads"]["transitive_roots"], json!([]));
    let direct = json["writes"]["direct_callees"].as_array().expect("direct callers");
    assert_eq!(direct.len(), 2);
    assert_eq!(direct[0]["sites"], json!([[0, 0x104], [0, 0x10a]]));
    let roots = json["writes"]["transitive_roots"].as_array().expect("transitive roots");
    assert_eq!(roots.len(), 1);
    assert_eq!(roots[0]["function"]["entry"], json!([0, 0x500]));
    assert_eq!(roots[0]["causes"], json!(["export_truncation"]));
    assert_eq!(roots[0]["path"], json!([
        {"caller": [0, 0x100], "site": [0, 0x104], "callee": [0, 0x200]},
        {"caller": [0, 0x200], "site": [0, 0x202], "callee": [0, 0x500]},
    ]));
    Ok(())
}

#[test]
fn explain_unknown_bounds_paths_and_handles_no_local_cause() -> Result<(), String> {
    let mut index = make_index();
    for i in 0..21 {
        let mut row = function(Pc(0, 0x100 + i * 0x10), &format!("f{i}"), vec![]);
        row.edit_machine().effects.unknown_write = true;
        if i < 20 {
            let entry = row.entry;
            row.edit_joined().calls.push(CallEdge { target: Pc(0, entry.1 + 0x10), source: entry, kind: EdgeKind::Direct, reads: None, location: None, args: Vec::new() });
        } else {
            row.edit_local().unknown_causes.write.insert(UnknownCause::OriginSetLimit);
        }
        index.functions.push(row);
    }
    let json = query_json(&index, "--explain-unknown", "f0", WitnessOptions::default())?;
    let root = &json["writes"]["transitive_roots"][0];
    assert_eq!(root["distance"], 20);
    let path = root["path"].as_array().expect("path prefix");
    assert_eq!(path.len(), 16);
    assert_eq!(path[15]["callee"], serde_json::json!([0, 0x200]));

    index.functions[20].edit_local().unknown_causes = Default::default();
    let cold = Index::read(wire(&index).as_slice())?;
    let json = query_json(&cold, "--explain-unknown", "f0", WitnessOptions::default())?;
    assert_eq!(json["writes"]["local_causes"], serde_json::json!([]));
    assert_eq!(json["writes"]["direct_callees"][0]["unknown"], true);
    assert_eq!(json["writes"]["transitive_roots"], serde_json::json!([]));
    Ok(())
}

/// Round 16: a link-mode-fixed callee (`mode_fixed_return`) blocks only the
/// calls that do not establish its mode, which record `link_mode`
/// themselves; a caller that establishes it imports the mode's coverage, and
/// a real cause under the callee, a nested `link_mode` too, still reaches it.
#[test]
fn link_mode_reaches_only_callers_that_record_it() -> Result<(), String> {
    let pcs = [Pc(1, 0x100), Pc(1, 0x200), Pc(1, 0x300), Pc(1, 0x400), Pc(1, 0x500)];
    let mut index = make_index();
    index.functions = pcs.into_iter().zip(["fixed", "matched", "mismatched", "above", "leaky"]).map(|(entry, name)| {
        let mut row = function(entry, name, Vec::new());
        row.edit_machine().effects.unknown_write = true;
        row
    }).collect();
    // Publishing a return fixed to one mode makes the unconditional flags unknown.
    for row in [0, 4] {
        (index.functions[row].edit_machine().effects.unresolved_indirect, index.functions[row].edit_machine().effects.unknown_read) = (true, true);
        index.functions[row].edit_machine().effects.host_observer = true;
    }
    // `fixed` is closed at a call that establishes link bit 1.
    index.functions[0].edit_local().effects_mode = Some(LinkModeEffects { bit: true, ..LinkModeEffects::default() });
    index.functions[0].edit_local().unknown_causes.write.insert(UnknownCause::ModeFixedReturn);
    // `matched` is unknown for its own reason; `mismatched` records the cause.
    index.functions[1].edit_local().unknown_causes.write.insert(UnknownCause::NonAffineAddress);
    index.functions[2].edit_local().unknown_causes.write.insert(UnknownCause::LinkMode);
    // `leaky` returns in one mode too, and stays unknown when the mode is established.
    index.functions[4].edit_local().effects_mode = Some(LinkModeEffects { bit: true, unknown_write: true, ..LinkModeEffects::default() });
    for cause in [UnknownCause::ModeFixedReturn, UnknownCause::LinkMode, UnknownCause::UnresolvedTransfer] {
        index.functions[4].edit_local().unknown_causes.write.insert(cause);
    }
    for (from, to) in [(1, 0), (2, 0), (3, 2), (1, 4)] {
        index.functions[from].edit_joined().calls.push(CallEdge { target: pcs[to], source: Pc(1, pcs[from].1 + 4), kind: EdgeKind::Direct, reads: None, location: None, args: Vec::new() });
    }
    let report = query(&index, "--unknown-causes", None)?;
    // `leaky` stays unknown at a call that establishes its mode: its nested
    // `link_mode` and its other causes reach `matched`; its own publication does not.
    for line in ["Unknown writes: 5 blocked functions (0 whose analysis failed, 0 unattributed)",
        "link_mode: 4 distinct consumers", "mode_fixed_return: 2 distinct consumers", "fixed@0x100/ctx1: mode_fixed_return (1 consumers)",
        "mismatched@0x300/ctx1: link_mode (2 consumers)", "leaky@0x500/ctx1: unresolved_transfer (2 consumers)",
        "leaky@0x500/ctx1: link_mode (2 consumers)", "leaky@0x500/ctx1: mode_fixed_return (1 consumers)"]
    {
        assert!(report.contains(line), "missing {line:?}: {report}");
    }
    let fixed = query(&index, "--function", Some("fixed"))?;
    assert!(fixed.contains("at a call that establishes link bit 1: no unresolved transfer or unknown memory"), "{fixed}");
    let expanded = query_json(&index, "--explain-unknown", "matched", WitnessOptions::default())?;
    assert_eq!(expanded["writes"]["direct_callees"][0]["unknown_when_link_mode_matches"], false);
    assert_eq!(expanded["writes"]["direct_callees"][0]["local_causes"], serde_json::json!(["mode_fixed_return"]));
    assert_eq!(expanded["writes"]["transitive_roots"].as_array().map(Vec::len), Some(1));
    assert_eq!(expanded["writes"]["transitive_roots"][0]["causes"], serde_json::json!(["unresolved_transfer", "link_mode"]));
    let stats = query(&index, "--stats", None)?;
    assert!(stats.contains("of them returning in one link mode only: 2 (1 with no unresolved transfer"), "{stats}");
    Ok(())
}

#[test]
fn cold_snapshot_merges_site_fields_and_keeps_real_witnesses() -> Result<(), String> {
    let mut index = make_index();
    let cell = |offset, write, source| Access {
        cell: true, cell_width: Some(32), ..access(0x3020, offset, 16, write, source)
    };
    let table = |offset, width, write, source| Access {
        stride: 8, index_kind: Some(AccessIndexKind::Value), bounds: Some((0, 3)), ..access(0x8040, offset, width, write, source)
    };
    index.objects = vec![object(0x8040, 32, "gRows"), object(0x3020, 4, "gPointer"), object(0x3020, 4, "gPointerAlias")];
    index.functions = vec![
        function(Pc(1, 0x104), "Writer", vec![
            cell(0, true, Some(Pc(1, 0x108))), cell(2, true, Some(Pc(1, 0x10a))),
            table(4, 16, true, Some(Pc(1, 0x10c))), access(0x8040, 0, 32, true, Some(Pc(1, 0x10e))),
        ]),
        function(Pc(0, 0x100), "Reader", vec![
            access(0x3020, 0, 32, false, Some(Pc(0, 0x110))),
            cell(0, false, Some(Pc(0, 0x112))), cell(2, false, None),
            table(0, 32, false, Some(Pc(0, 0x116))), table(4, 16, false, Some(Pc(0, 0x118))),
            access(0x8040, 2, 16, false, Some(Pc(0, 0x11a))),
        ]),
    ];
    let bytes = wire(&index);
    index.functions.reverse();
    index.objects.reverse();
    assert_eq!(wire(&index), bytes);
    drop(index);
    // Only the compact bytes survive: no lifter, image or inference context is available here.
    let cold = Index::read(Cursor::new(&bytes))?;
    assert_eq!(wire(&cold), bytes);
    let cell = query(&cold, "--global-struct", Some("gPointerAlias"))?;
    assert!(cell.contains("gPointer [ELF]"), "{cell}");
    assert!(cell.contains("pointer-cell 0x3020 bv32"), "{cell}");
    assert!(cell.contains("field +0x0 bv16 R1 W1"), "{cell}");
    assert!(cell.contains("field +0x2 bv16 R1 W1"), "{cell}");
    assert!(cell.contains("Reader@0x100/ctx0 witness=0x112/ctx0"), "{cell}");
    assert!(cell.contains("Writer@0x104/ctx1 witness=0x10a/ctx1"), "{cell}");
    assert!(cell.contains("Reader@0x100/ctx0 witness=unavailable"), "{cell}");

    let rows = query(&cold, "--global-struct", Some("gRows"))?;
    assert!(rows.contains("object-bytes=[0x8040, 0x8060)"), "{rows}");
    assert!(rows.contains("observed direct bytes [0x8040, 0x8044)"), "{rows}");
    assert!(rows.contains("field +0x2 bv16 R1 W0"), "{rows}");
    assert!(rows.contains("field +0x4 bv16 R1 W1 stride=8 table=0x8040"), "{rows}");
    assert!(rows.contains("index [0..3]"), "{rows}");
    assert!(rows.contains("not every byte necessarily accessed"), "{rows}");

    let default_touches = query(&cold, "--who-touches", Some("0x804c"))?;
    assert!(default_touches.contains("Strided observations withheld: R1 W1"), "{default_touches}");
    assert!(!default_touches.contains("witness="), "{default_touches}");
    let possible = WitnessOptions { include_possible: true, ..Default::default() };
    let touches = witnesses(&cold, "--who-touches", "0x804c", possible)?;
    assert!(touches.contains("R bv16 possible strided access"), "{touches}");
    assert!(touches.contains("W bv16 possible strided access"), "{touches}");
    let hole = witnesses(&cold, "--who-touches", "0x804e", possible)?;
    assert!(hole.contains("no matching observed access"), "{hole}");
    let cell_accesses = query(&cold, "--who-touches", Some("gPointer"))?;
    assert!(cell_accesses.contains("not a touch of the cell's bytes"), "{cell_accesses}");
    assert!(cell_accesses.contains("R bv32 observed direct access"), "{cell_accesses}");
    // The cell's storage load and its pointee fields are one object.
    let top = query(&cold, "--top-globals", Some("2"))?;
    assert!(top.contains("R3 W2 (2 functions) global 0x8040"), "{top}");
    assert!(top.contains("R3 W2 (2 functions) pointer-cell 0x3020"), "{top}");
    assert!(top.contains("    pointee R2 W2; via_call R0 W0\n"), "{top}");
    assert!(top.contains("    cell storage R1 W0 (1 functions) global 0x3020 gPointer [ELF] gPointerAlias [ELF]"), "{top}");
    assert_eq!(top.lines().filter(|line| line.starts_with("  R") && line.contains("0x3020")).count(), 1, "{top}");
    Ok(())
}

#[test]
fn overlap_and_ambiguous_names_are_not_resolved_by_order() -> Result<(), String> {
    let mut index = make_index();
    index.objects = vec![object(0x200, 8, "shared"), object(0x204, 2, "nested"), object(0x300, 8, "shared")];
    let mut caller = function(Pc(1, 0x100), "same", vec![access(0x204, 0, 16, false, None)]);
    caller.edit_joined().calls = [EdgeKind::Direct, EdgeKind::StaticLocal, EdgeKind::HumanCall, EdgeKind::TraceProjectCall].into_iter().enumerate().map(|(i, kind)| CallEdge {
        target: Pc(0, 0x100), kind, source: Pc(1, 0x108 + 2 * i as u64), reads: Some(vec![1]), location: None, args: Vec::new(),
    }).collect();
    let mut target = function(Pc(0, 0x100), "same", vec![]);
    target.edit_joined().unknown_callers = true;
    target.edit_machine().local_unresolved = true;
    target.edit_joined().caller_dead = vec![0];
    index.functions = vec![caller, target];
    // A symbol that looks like a literal must not choose one of two code modes.
    index.annotations.functions.push(FunctionAnnotation { address: Pc(1, 0x100), name: "0x100".into() });
    assert!(query(&index, "--callers", Some("same")).expect_err("invalid or ambiguous request").contains("ambiguous function"));
    assert!(query(&index, "--callers", Some("0x100")).expect_err("invalid or ambiguous request").contains("ambiguous function"));
    assert!(query(&index, "--callers", Some("sam")).expect_err("ambiguous substring").contains("ambiguous function"));
    for bad in ["0x100/ctx+1", "same@0x100/ctx+1", "0x100/ctx1/ctx0", "10000000000000000", "same@1ffffffffffffffff"] {
        index.annotations.functions.push(FunctionAnnotation { address: Pc(1, 0x100), name: bad.into() });
        let err = query(&index, "--function", Some(bad)).expect_err("malformed coordinates cannot select a name");
        assert!(err.contains("invalid function coordinate"), "{err}");
    }
    assert!(query(&index, "--global-struct", Some("shared")).expect_err("invalid or ambiguous request").contains("ambiguous global"));
    let callers = query(&index, "--callers", Some("same@0x100/ctx0"))?;
    assert!(callers.contains("direct (proved) at 0x108/ctx1 continuation-reads=[r1]"), "{callers}");
    assert!(callers.contains("human:call (hint, not proved)"), "{callers}");
    assert!(callers.contains("project-reported observation, not proved"), "{callers}");
    assert!(!callers.contains("0x10a"), "{callers}");
    assert!(callers.contains("among known callers only"), "{callers}");
    assert!(callers.contains("not exhaustive"), "{callers}");
    let stats = query(&index, "--stats", None)?;
    assert!(stats.contains("contracts: abi-v1"), "{stats}");
    assert!(stats.contains("proved direct calls: 1"), "{stats}");
    assert!(stats.contains("caller-dead outputs: 0 (plus 1 among known callers only)"), "{stats}");
    let callees = query(&index, "--callees", Some("0x100/ctx1"))?;
    assert!(callees.contains("1 non-call transfer") && !callees.contains("0x10a"), "{callees}");
    let layout = query(&index, "--global-struct", Some("0x204"))?;
    assert!(layout.contains("global 0x200 shared [ELF]"), "{layout}");
    assert!(layout.contains("global 0x204 nested [ELF]"), "{layout}");
    assert_eq!(layout.matches("R bv16 observed").count(), 1, "{layout}");
    Ok(())
}

#[test]
fn scoped_cxx_names_select_mangled_functions_by_whole_components() -> Result<(), String> {
    let mut index = make_index();
    index.functions = vec![
        function(Pc(0, 0x100), "?setPosition@Node@ns@@UEAAXAEBVPoint@2@@Z", vec![]),
        function(Pc(0, 0x200), "?offsetPosition@Node@ns@@QEAAXXZ", vec![]),
        function(Pc(0, 0x300), "_ZN2ns4Node6updateEf", vec![]),
        function(Pc(0, 0x400), "?update@Node@ns@@UEAAXM@Z", vec![]),
        function(Pc(0, 0x500), "?setPosition@NodeRGBA@ns@@UEAAXAEBVPoint@2@@Z", vec![]),
    ];
    let set = query(&index, "--function", Some("Node::setPosition"))?;
    assert!(set.contains("0x100") && !set.contains("0x200") && !set.contains("0x500"), "{set}");
    let qualified = query(&index, "--function", Some("ns::Node::setPosition"))?;
    assert!(qualified.contains("0x100"), "{qualified}");
    // MSVC and Itanium overloads of one method are both candidates.
    let ambiguous = query(&index, "--function", Some("Node::update")).expect_err("two matching methods");
    assert!(ambiguous.contains("ambiguous function") && ambiguous.contains("0x300") && ambiguous.contains("0x400"), "{ambiguous}");
    // Raw substrings of the mangled names still work, and a scope must match whole components.
    assert!(query(&index, "--function", Some("offsetPosition@Node"))?.contains("0x200"));
    assert!(query(&index, "--function", Some("ode::setPosition")).is_err());
    // A literal name takes precedence over decoded scope matches.
    index.functions.push(function(Pc(0, 0x600), "Node::update", vec![]));
    assert!(query(&index, "--function", Some("Node::update"))?.contains("0x600"));
    Ok(())
}

#[test]
fn scoped_rust_v0_names_win_over_substring_matches() -> Result<(), String> {
    let mut index = make_index();
    let name = "_RNvMsa_NtCs8uuN1nrGffB_4core3fmtNtB5_9Formatter25debug_tuple_field1_finish";
    let scope = "Formatter::debug_tuple_field1_finish";
    index.functions = vec![
        function(Pc(0, 0x100), name, vec![]),
        function(Pc(0, 0x200), &format!("foreign text containing {scope}"), vec![]),
    ];
    let cold = Index::read(wire(&index).as_slice())?;
    let result = query_json(&cold, "--function", scope, WitnessOptions::default())?;
    assert_eq!(result["function"]["name"], name);
    assert_eq!(result["function"]["entry"], serde_json::json!([0, 0x100]));
    assert_eq!(query_json(&cold, "--function", "ormatter::debug_tuple_field1_finish", WitnessOptions::default())?["function"]["entry"],
        serde_json::json!([0, 0x200]), "a partial scope only matches the literal substring");
    Ok(())
}

#[test]
fn annotation_labels_do_not_turn_conflicts_or_missing_fields_into_facts() -> Result<(), String> {
    let mut index = make_index();
    index.functions.push(function(Pc(0, 0x100), "ElfName", vec![access(0x800, 4, 16, true, None)]));
    index.annotations = Annotations {
        functions: vec![FunctionAnnotation { address: Pc(0, 0x100), name: "WriterHint".into() }],
        objects: vec![ObjectAnnotation { base: 0x800, kind: ObjectKind::Global, name: "ObjectHint".into() }],
        structs: vec![StructAnnotation { base: 0x800, kind: ObjectKind::Global, name: "LayoutHint".into() }],
        fields: vec![
            FieldAnnotation { base: 0x800, kind: ObjectKind::Global, offset: 4, name: "ConflictField".into(), width: Some(32), direction: Some(FieldDirection::Read) },
            FieldAnnotation { base: 0x800, kind: ObjectKind::Global, offset: 6, name: "MissingField".into(), width: None, direction: None },
        ],
    };
    let cold = Index::read(Cursor::new(wire(&index)))?;
    let layout = query(&cold, "--global-struct", Some("LayoutHint"))?;
    assert!(layout.contains("ObjectHint@0x800 [human object]"), "{layout}");
    assert!(layout.contains("ConflictField [human field; conflict with observed width or direction]"), "{layout}");
    assert!(layout.contains("MissingField at 0x800+0x6 [human field; unobserved]"), "{layout}");
    let touches = query(&cold, "--who-touches", Some("ObjectHint"))?;
    assert!(touches.contains("WriterHint@0x100/ctx0 [human]"), "{touches}");
    assert!(!layout.contains("object-bytes="), "{layout}");
    Ok(())
}

#[test]
fn query_time_overlay_must_match_image() -> Result<(), String> {
    let mut index = make_index();
    let project = Project::load(&Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/project"))?;
    let mut output = Vec::new();
    assert!(index.query_with_project("--stats", None, &mut output, Some(&project)).expect_err("invalid or ambiguous request").contains("SHA-1 mismatch"));
    assert!(output.is_empty());
    index.header.semantic_contract.sha1.clone_from(&project.manifest.sha1);
    let annotation = &project.annotations.functions[0];
    index.functions.push(function(annotation.address, "IndexName", vec![]));
    index.query_with_project("--callees", Some(&annotation.name), &mut output, Some(&project))?;
    let output = String::from_utf8(output).expect("UTF-8 index records");
    assert!(output.contains(&format!("{}@{} [human]", annotation.name, annotation.address)), "{output}");
    Ok(())
}

#[test]
fn signed_and_wrapping_addresses_preserve_access_certainty() -> Result<(), String> {
    let mut index = make_index();
    index.header.semantic_contract.isa = "mips".into();
    index.header.semantic_contract.abi = "o32".into();
    let finite = Access {
        stride: -8, address_bits: 64, arithmetic: AddressArithmetic::SignExtended { word: Width::B32, outer_offset: 2 },
        bounds: Some((0, 2)),
        ..access(0xffff_ffff_8000_2010, 0, 16, false, Some(Pc(0, 0xffff_ffff_8000_1004)))
    };
    let wrapped = Access {
        stride: i64::MIN, address_bits: 64, bounds: Some((0, u64::MAX)),
        ..access(u64::MAX, 0, 16, true, None)
    };
    index.functions.push(function(Pc(0, 0xffff_ffff_8000_1000), "Sub", vec![finite, wrapped]));
    let cold = Index::read(Cursor::new(wire(&index)))?;
    let possible = WitnessOptions { include_possible: true, ..Default::default() };
    let strided = witnesses(&cold, "--who-touches", "0x8000200b", possible)?;
    assert!(strided.contains("possible strided access"), "{strided}");
    assert!(strided.contains("[0xffffffff80002002, 0xffffffff80002014)"), "{strided}");
    let max = witnesses(&cold, "--who-touches", "0xffffffffffffffff", possible)?;
    assert!(max.contains("address relation unknown"), "{max}");
    assert!(max.contains("no single linear byte envelope"), "{max}");
    assert!(query(&cold, "--callees", Some("0x80001000"))?.contains("Sub@0xffffffff80001000/ctx0"));
    Ok(())
}

#[test]
fn narrow_address_arithmetic_does_not_clip_memory_bytes() -> Result<(), String> {
    let mut index = make_index();
    let direct = access(0xffff_ffff, 0, 16, false, Some(Pc(0, 0x104)));
    let indexed = Access {
        stride: 2, bounds: Some((0, 1)), ..access(0xffff_fffd, 0, 16, true, Some(Pc(0, 0x108)))
    };
    index.functions.push(function(Pc(0, 0x100), "Touches", vec![direct, indexed]));
    let cold = Index::read(wire(&index).as_slice())?;
    let filters = WitnessOptions { include_possible: true, ..Default::default() };
    let touches = witnesses(&cold, "--who-touches", "0x100000000", filters)?;
    assert!(touches.contains("[0xffffffff, 0x100000001)"), "{touches}");
    assert!(touches.contains("possible strided access") && touches.contains("[0xfffffffd, 0x100000001)"), "{touches}");
    Ok(())
}

#[test]
fn malformed_records_and_invalid_geometry_are_rejected() {
    let mut index = make_index();
    index.functions.push(function(Pc(1, 0x100), "A", vec![Access {
        stride: 8, bounds: Some((0, 2)), ..access(0x800, 0, 16, false, None)
    }]));
    index.objects.push(object(u64::MAX, 1, "last"));
    let bytes = wire(&index);
    let as_text = std::str::from_utf8(&bytes).expect("UTF-8 index records");
    for (old, new, error) in [
        ("\"functions\":1", "\"functions\":2", "trailer counts"),
        ("\"width\":16", "\"width\":0", "invalid address or access width"),
        ("\"address_bits\":32", "\"address_bits\":65", "invalid address or access width"),
        ("\"base\":2048", "\"base\":4294967296", "base outside"),
        ("\"bounds\":[0,2]", "\"bounds\":[4,2]", "invalid index bounds"),
        ("\"arithmetic\":\"Native\"", "\"arithmetic\":{\"SignExtended\":{\"word\":32,\"outer_offset\":2}}", "invalid address arithmetic"),
        ("\"arithmetic\":\"Native\"", "\"arithmetic\":\"native\"", "unknown variant"),
        ("\"size\":1", "\"size\":2", "invalid object label or extent"),
        ("\"width\":16", "\"width\":16,\"unexpected\":2", "unknown field"),
    ] {
        assert!(as_text.contains(old), "fixture does not contain {old}");
        let text = as_text.replacen(old, new, 1);
        let failure = Index::read(Cursor::new(text)).expect_err("invalid or ambiguous request");
        assert!(failure.contains(error), "expected {error:?}; got {failure:?}");
    }
    let cutoff = as_text.rfind("{\"kind\":\"end\"").expect("index fixture trailer");
    assert!(Index::read(Cursor::new(&bytes[..cutoff])).expect_err("invalid or ambiguous request").contains("missing index trailer"));
    assert!(Index::read(Cursor::new(&bytes[..bytes.len() - 1])).expect_err("invalid or ambiguous request").contains("unterminated index record"));
    let trailing = format!("{as_text}\n");
    assert!(Index::read(Cursor::new(trailing)).expect_err("invalid or ambiguous request").contains("after index trailer"));
    let overlong = vec![b' '; MAX_RECORD_BYTES + 1];
    assert!(Index::read(Cursor::new(overlong)).expect_err("invalid or ambiguous request").contains("byte limit"));
    let limited = |remaining, line| {
        let mut records = Records::<_>::new(Cursor::new(&bytes));
        (records.remaining, records.line) = (remaining, line);
        records.next().map(|_| ()).expect_err("oversized record")
    };
    let failure = limited(1, 1);
    assert!(failure.contains("total byte limit"), "{failure}");
    let failure = limited(MAX_INDEX_BYTES, MAX_INDEX_RECORDS + 1);
    assert!(failure.contains("total record limit"), "{failure}");
    index.functions.push(index.functions[0].clone());
    assert!(index.write(Vec::new()).expect_err("invalid or ambiguous request").contains("duplicate index function entry"));
}

/// An export table travels as a head and one record per symbol; a reader
/// holds the records to the head's count, order and version.
#[test]
fn export_tables_round_trip_and_reject_malformed_records() {
    let mut index = make_index();
    index.exports = Some(ExportTable { image: (0x1000, 0x2000), summaries_included: false, symbols: vec![
        Export { name: None, ordinal: Some(2), entry: None, forward: Some("other.b".into()), summary: None },
        Export { name: Some("a".into()), ordinal: Some(1), entry: Some(Pc(0, 0x1100)), forward: None, summary: None },
    ], tables: Vec::new() });
    let bytes = wire(&index);
    assert_eq!(Index::read(Cursor::new(&bytes)).expect("round trip").exports, index.exports);
    let as_text = std::str::from_utf8(&bytes).expect("UTF-8 index records");
    let head = as_text.lines().find(|line| line.starts_with("{\"kind\":\"exports\"")).expect("export table head");
    for (old, new, error) in [
        ("\"symbols\":2", "\"symbols\":3", "trailer counts"),
        ("\"symbols\":2", "\"symbols\":1", "more export records"),
        ("\"image\":[4096,8192]", "\"image\":[8192,8192]", "image range is empty"),
        ("\"forward\":\"other.b\"", "\"forward\":\"other.b\",\"entry\":[0,4352]", "one function or forwarder"),
        ("\"name\":\"a\",", "", "not sorted"),
        (head, "", "precedes its table's head"),
    ] {
        assert!(as_text.contains(old), "fixture does not contain {old}");
        let text = as_text.replacen(old, new, 1).replace("\n\n", "\n");
        let failure = Index::read(Cursor::new(text)).expect_err("malformed export table");
        assert!(failure.contains(error), "expected {error:?}; got {failure:?}");
    }
}

#[test]
fn malformed_v17_dispatch_layouts_are_rejected_on_read() {
    let mut index = make_index();
    index.header.semantic_contract = SemanticContract::new(&"a".repeat(40), "x86", "sysv", Default::default());
    index.functions.push(function(Pc(0, 0x1100), "method", vec![]));
    index.exports = Some(ExportTable { image: (0x1000, 0x2000), summaries_included: true, symbols: Vec::new(), tables: vec![
        DispatchTable { base: 0x1800, bits: 64, big_endian: false, targets: vec![Pc(0, 0x1100)] },
    ] });
    let current = wire(&index);
    let cold = Index::read(current.as_slice()).expect("valid dispatch layout");
    assert_eq!(cold.exports, index.exports);
    let text = std::str::from_utf8(&current).expect("JSONL");
    for (old, new, error) in [
        ("\"bits\":64", "\"bits\":16", "malformed exported dispatch table"),
        ("\"bits\":64", "\"bits\":32", "malformed exported dispatch table"),
        ("\"bits\":64", "\"bits\":64,\"big_endian\":true", "malformed exported dispatch table"),
        ("\"base\":6144", "\"base\":6145", "malformed exported dispatch table"),
        ("\"targets\":[[0,4352]]", "\"targets\":[]", "malformed exported dispatch table"),
        ("\"targets\":[[0,4352]]", "\"targets\":[[0,4353]]", "out-of-range table or target"),
        ("\"targets\":[[0,4352]]", "\"targets\":[[0,8192]]", "out-of-range table or target"),
    ] {
        let changed = text.replacen(old, new, 1);
        assert_ne!(changed, text);
        assert!(Index::read(changed.as_bytes()).expect_err("tampered layout").contains(error));
    }
}

/// The preflight agrees with the writer: a header that fits writes, one
/// that does not (here by the slack alone) is refused before any analysis.
#[test]
fn the_header_preflight_agrees_with_the_writer() {
    let mut index = make_index();
    index.header.contracts.push(String::new());
    let written = {
        let row: BorrowedRecord<'_> = Record::Header { version: CURRENT_SCHEMA_VERSION, header: &index.header, annotations: &index.annotations, query_digest:index.query_digest(1).expect("query digest") };
        serde_json::to_vec(&row).expect("serializable header").len()
    };
    *index.header.contracts.last_mut().expect("padding") = "x".repeat(MAX_RECORD_BYTES - 1 - written);
    assert!(Index::header_fits(&index.header, &index.annotations, 0).is_ok());
    index.write(Vec::new()).expect("a header that fits writes");
    assert!(Index::header_fits(&index.header, &index.annotations, 1).expect_err("slack overflows").contains("fewer than"));
    index.header.contracts.last_mut().expect("padding").push('x');
    assert!(index.write(Vec::new()).expect_err("too long").contains("byte limit"));
    assert!(Index::header_fits(&index.header, &index.annotations, 0).is_err());
}

#[test]
fn groups_keep_exact_counts_and_sample_each_field() -> Result<(), String> {
    let mut index = make_index();
    index.objects.push(object(0x500, 4, "Pointer"));
    index.annotations.objects.push(ObjectAnnotation { base: 0x500, kind: ObjectKind::Cell, name: "CellHint".into() });
    let mut sites: Vec<_> = (0..5).map(|i| access(0x500, 0, 32, false, Some(Pc(0, 0x110 + i)))).collect();
    sites.extend([
        access(0x500, 2, 8, true, Some(Pc(0, 0x120))),
        Access { cell: true, ..access(0x500, 0, 16, false, Some(Pc(0, 0x124))) },
        Access { cell: true, stride: 8, field_offset: Some(2), ..access(0x500, 0x12, 16, true, Some(Pc(0, 0x128))) },
        Access { stride: 8, bounds: Some((0, 3)), ..access(0x500, 2, 16, true, Some(Pc(0, 0x12c))) },
        Access { cell: true, ..access(0x900, 0, 16, false, Some(Pc(0, 0x130))) },
        Access { stride: 8, bounds: Some((1, 1)), ..access(0x600, 0, 16, false, Some(Pc(0, 0x134))) },
    ]);
    let mut owner = function(Pc(0, 0x100), "Owner", sites);
    owner.edit_machine().effects.unknown_write = true;
    index.functions.push(owner);

    let default = query(&index, "--who-touches", Some("Pointer"))?;
    assert!(default.contains("field +0x0 bv32 R5 W0") && default.contains("2 more witnesses omitted"), "{default}");
    assert!(default.contains("Strided observations withheld: R0 W1") && !default.contains("witness=0x12c"), "{default}");
    assert!(default.contains("witness=0x120") && default.contains("witness=0x128"), "{default}");
    assert!(!default.contains("witness=0x113") && !default.contains("witness=0x130"), "{default}");

    let all = WitnessOptions { all: true, include_possible: true, ..Default::default() };
    let output = witnesses(&index, "--who-touches", "Pointer", all)?;
    let direct = output.find("Direct byte observations").expect("direct group");
    let pointee = output.find("Pointer cells and pointee observations").expect("pointee group");
    let strided = output.find("Strided observations").expect("strided group");
    assert!(direct < pointee && pointee < strided, "{output}");
    assert!(output.contains("witness=0x114") && output.contains("witness=0x12c"), "{output}");
    assert!(!output.contains("omitted"), "{output}");

    let counts_only = WitnessOptions { limit: Some(0), all: false, ..all };
    let counts = witnesses(&index, "--who-touches", "Pointer", counts_only)?;
    assert!(counts.contains("field +0x0 bv32 R5 W0") && !counts.contains("witness="), "{counts}");

    let writes = WitnessOptions { direction: Direction::Writes, offset: Some(2), limit: Some(1), ..Default::default() };
    for (option, selector) in [("--who-touches", "Pointer"), ("--global-struct", "Pointer"), ("--who-touches", "CellHint")] {
        let output = witnesses(&index, option, selector, writes)?;
        assert!(output.contains("field +0x2 bv8 R0 W1") && output.contains("field +0x2 bv16 R0 W1 stride=8"), "{output}");
        assert!(output.contains("at 0x502 bytes=") && output.contains("pointee(loaded from 0x500)+0x12"), "{output}");
        assert!(!output.contains("witness=0x110") && !output.contains("witness=0x124"), "{output}");
        assert!(!output.contains("observed direct bytes ["), "{output}");
    }
    let read = WitnessOptions { direction: Direction::Reads, offset: Some(2), ..Default::default() };
    let output = witnesses(&index, "--who-touches", "Pointer", read)?;
    assert!(output.contains("no matching observed access") && !output.contains("witness="), "{output}");
    let output = witnesses(&index, "--who-touches", "Pointer", WitnessOptions { offset: Some(0x20), ..all })?;
    assert!(!output.contains("witness="), "{output}");

    let crossing = witnesses(&index, "--who-touches", "0x503..0x504", all)?;
    assert!(crossing.contains("at 0x500 bytes=") && crossing.contains("witness=0x12c"), "{crossing}");
    assert!(!crossing.contains("witness=0x120") && !crossing.contains("witness=0x130"), "{crossing}");
    for (option, span) in [
        ("--who-touches", "0x504..0x505"),
        ("--global-struct", "0x522..0x524"),
        ("--global-struct", "0x600..0x601"),
    ] {
        let missing = witnesses(&index, option, span, all)?;
        assert!(!missing.contains("witness="), "{missing}");
    }
    // `--function` shows both the field coordinate and the displacement the address adds.
    let owner = query(&index, "--function", Some("Owner"))?;
    assert!(owner.contains("W pointer-cell 0x500 (Pointer+0x0) +0x2 (address displacement +0x12) bv16 stride 8 @0x128/ctx0"), "{owner}");
    Ok(())
}

pub(crate) fn delegation_fixture() -> Index {
    let mut index = make_index();
    index.objects.push(object(0x500, 4, "Pointer"));
    let cell = |base, offset, write, source| Access {
        cell: true, cell_width: Some(32), ..access(base, offset, 16, write, source)
    };
    let mut caller = function(Pc(0, 0x100), "Caller", vec![cell(0x500, 2, false, Some(Pc(0, 0x104)))]);
    caller.edit_identity().blocks = 2;
    let mut callee = function(Pc(0, 0x200), "Relay", Vec::new());
    callee.edit_identity().blocks = 1;
    caller.edit_joined().calls.push(CallEdge { target: callee.entry, source: Pc(0, 0x110), kind: EdgeKind::Direct,
        reads: None, location: None, args: vec![] });
    let mut leaf = function(Pc(1, 0x300), "Leaf", Vec::new());
    leaf.edit_identity().blocks = 1;
    leaf.edit_identity().ops = 4;
    caller.edit_call_facts().direct = vec![(0,callee.entry,Some(Pc(0,0x110))),(1,callee.entry,Some(Pc(0,0x110)))];
    callee.edit_call_facts().direct = vec![(0,leaf.entry,None)];
    let read = DelegatedAccess {
        access: cell(0x500, 2, false, Some(Pc(0, 0x110))),
        block: 0,
        callee: callee.entry,
        leaf: leaf.entry,
        leaf_site: (0, 0),
        leaf_source: Some(Pc(1, 0x304)),
        leaf_field: None, tail: vec![(leaf.entry, 0, None)],
    };
    caller.edit_local().delegated_accesses = vec![
        read.clone(),
        DelegatedAccess { block: 1, ..read.clone() },
        DelegatedAccess {
            access: cell(0x500, 2, true, Some(Pc(0, 0x110))), leaf_site: (0, 1),
            leaf_source: Some(Pc(1, 0x306)), ..read.clone()
        },
        DelegatedAccess {
            access: cell(0x500, 4, false, None), leaf_site: (0, 2), leaf_source: None, ..read.clone()
        },
        DelegatedAccess { access: cell(0x600, 2, true, None), leaf_site: (0, 3), leaf_source: None, ..read },
    ];
    index.functions = vec![caller, callee, leaf];
    index
}

#[test]
fn cold_delegated_witnesses_keep_separate_counts_and_provenance() -> Result<(), String> {
    let original = delegation_fixture();
    let bytes = wire(&original);
    let cold = Index::read(Cursor::new(&bytes))?;
    assert_eq!(cold.functions, original.functions);
    assert_eq!(wire(&cold), bytes);
    assert_eq!(cold.functions[0].local().accesses.len(), 1);

    for option in ["--global-struct", "--who-touches"] {
        let all = witnesses(&cold, option, "Pointer", WitnessOptions { all: true, ..Default::default() })?;
        assert!(all.contains("field +0x2 bv16 R1 W0; via_call R2 W1"), "{all}");
        assert!(all.contains("field +0x4 bv16 R0 W0; via_call R1 W0"), "{all}");
        assert!(all.contains("in Caller@0x100/ctx0 witness=0x104/ctx0"), "{all}");
        assert_eq!(all.matches("via_call caller=Caller@0x100/ctx0 callee=Relay@0x200/ctx0").count(), 4, "{all}");
        assert!(all.contains("caller block 0; call witness=0x110/ctx0") && all.contains("caller block 1; call witness=0x110/ctx0"), "{all}");
        assert!(all.contains("leaf=Leaf@0x300/ctx1 (block 0, op 0; leaf witness=0x304/ctx1)"), "{all}");
        assert!(all.contains("caller block 0; call witness=unavailable") && all.contains("op 2; leaf witness=unavailable"), "{all}");
        assert!(all.contains("not a touch of the cell's bytes"), "{all}");

        let writes = WitnessOptions { direction: Direction::Writes, offset: Some(2), limit: Some(1), ..Default::default() };
        let filtered = witnesses(&cold, option, "Pointer", writes)?;
        assert!(filtered.contains("field +0x2 bv16 R0 W0; via_call R0 W1"), "{filtered}");
        assert!(filtered.contains("leaf=Leaf@0x300/ctx1 (block 0, op 1; leaf witness=0x306/ctx1)"), "{filtered}");
        assert!(!filtered.contains("field +0x4") && !filtered.contains("witness=0x104") && !filtered.contains("witness=0x304"), "{filtered}");

        let reads = WitnessOptions { direction: Direction::Reads, offset: Some(2), ..writes };
        let limited = witnesses(&cold, option, "Pointer", reads)?;
        assert!(limited.contains("field +0x2 bv16 R1 W0; via_call R2 W0") && limited.contains("2 more witnesses omitted"), "{limited}");
        assert_eq!(limited.lines().filter(|line| line.contains("witness=")).count(), 1, "{limited}");
        let counts = witnesses(&cold, option, "Pointer", WitnessOptions { limit: Some(0), ..reads })?;
        assert!(counts.contains("field +0x2 bv16 R1 W0; via_call R2 W0") && !counts.contains("witness="), "{counts}");
    }

    let top = query(&cold, "--top-globals", None)?;
    assert!(top.contains("R1 W0 (1 functions); via_call R3 W1 (1 callers) pointer-cell 0x500"), "{top}");
    assert!(top.contains("R0 W0 (0 functions); via_call R0 W1 (1 callers) pointer-cell 0x600"), "{top}");
    let top_one = query(&cold, "--top-globals", Some("1"))?;
    assert!(top_one.contains("pointer-cell 0x500") && !top_one.contains("pointer-cell 0x600"), "{top_one}");
    let stats = query(&cold, "--stats", None)?;
    assert!(stats.contains("observed global layouts: 0; pointer-cell layouts: 1; strided tables: 0"), "{stats}");
    assert!(stats.contains("observations: direct 0, through pointer cells 1, strided 0"), "{stats}");
    assert!(stats.contains("delegated observations: via_call R3 W2 (pointer-cell layouts: 2)"), "{stats}");
    Ok(())
}

#[test]
fn selector_breakdown_reports_callee_constants_without_assigning_to_sites() -> Result<(), String> {
    let mut index = delegation_fixture();
    let arg = |register, constants| CallerArgument {
        register, sites: 3, value: None, constants, constants_truncated: false,
        nonconstant_sites: 1, origins: vec![], origins_truncated: false,
    };
    index.functions[0].edit_joined().caller_arguments.push(arg(3, vec![99]));
    index.functions[1].edit_joined().caller_arguments = vec![arg(1, vec![2, 5]), arg(2, vec![77])];
    index.functions[1].edit_local().inputs.push(2);
    index.functions[1].edit_local().input_types.insert(2, PortType { scalar: PortScalar::Pointer, ..Default::default() });
    index.functions[2].edit_joined().caller_arguments.push(arg(0, vec![88]));
    for option in ["--global-struct", "--who-touches"] {
        let base = query(&index, option, Some("Pointer"))?;
        assert!(!base.contains("constant-selector evidence"), "{base}");
        let filters = WitnessOptions { selector_breakdown: true, direction: Direction::Writes, offset: Some(2), limit: Some(0), ..Default::default() };
        let text = witnesses(&index, option, "Pointer", filters)?;
        assert!(text.contains("known direct callers; unpaired by site; not exhaustive"), "{text}");
        assert!(text.contains("Relay@0x200/ctx0 r1={0x2, 0x5} (3 known direct sites, 1 nonconstant); via_call evidence"), "{text}");
        assert!(!text.contains("0x4d") && !text.contains("0x58") && !text.contains("0x63") && !text.contains("witness="), "{text}");
        let json = query_json(&index, option, "Pointer", filters)?;
        assert!(json["scope"].as_str().is_some_and(|s| s.contains("unpaired by site; not exhaustive")));
        let fields = json["fields"].as_array().expect("selector evidence fields");
        assert_eq!(fields.len(), 1);
        let group = &fields[0]["evidence"]["groups"][0];
        assert_eq!(group["function"], serde_json::json!([0, 0x200]));
        assert_eq!(group["constants"], serde_json::json!([2, 5]));
        assert_eq!(group["field_association"]["via_call"], true);
        assert_eq!(group["field_association"]["local"], false);
    }
    let local = witnesses(&index, "--global-struct", "Pointer", WitnessOptions { selector_breakdown: true, ..Default::default() })?;
    assert!(local.contains("Caller@0x100/ctx0 r3={0x63} (3 known direct sites, 1 nonconstant); local field evidence"), "{local}");

    // The delegate has no constant arguments in a mutant index. Do not
    // substitute unrelated observations of the caller or the remote leaf.
    index.functions[1].edit_joined().caller_arguments.clear();
    let filtered = witnesses(&index, "--who-touches", "Pointer", WitnessOptions {
        selector_breakdown: true, direction: Direction::Writes, ..Default::default()
    })?;
    assert!(!filtered.contains("constant-selector evidence"), "{filtered}");
    Ok(())
}

#[test]
fn selector_breakdown_keeps_abi_arguments_and_ranks_scalar_selectors_first() -> Result<(), String> {
    let mut index = delegation_fixture();
    let arg = |register, constants: Vec<u64>, sites, nonconstant_sites, constants_truncated| CallerArgument {
        register, sites, value: None, constants, constants_truncated,
        nonconstant_sites, origins: vec![], origins_truncated: false,
    };
    index.functions[1].edit_joined().caller_arguments = vec![
        arg(0, vec![7], 4, 2, false),
        arg(1, vec![0x0200_0000], 9, 0, false),
        arg(2, vec![1, 2], 9, 0, true),
        arg(3, vec![0, 1, 2, 3, 4, 5, 0xe], 6, 0, false),
        // Not an AAPCS argument register: a callee-saved value, never a selector.
        arg(4, vec![1], 9, 0, false),
    ];
    let text = witnesses(&index, "--who-touches", "Pointer", WitnessOptions {
        selector_breakdown: true, direction: Direction::Writes, limit: Some(0), ..Default::default()
    })?;
    let at = |needle: &str| text.find(needle).unwrap_or_else(|| panic!("{needle} missing: {text}"));
    assert!(!text.contains("r4="), "{text}");
    let order = [at("r3={0x0, 0x1"), at("r0={0x7}"), at("r2={0x1, 0x2, …}"), at("r1={0x2000000}")];
    assert!(order.windows(2).all(|pair| pair[0] < pair[1]), "{text}");
    Ok(())
}

#[test]
fn boundary_symbol_keeps_alias_identity_and_clips_at_the_bank() -> Result<(), String> {
    let mut idx = make_index();
    idx.header.semantic_contract.memory_regions = GlobalRegion::gba().to_vec();
    idx.objects = ["Boundary", "Alias"].into_iter().map(|name| ObjectName {
        base: 0x0203_fffc, size: 16, name: name.into(), ..Default::default()
    }).collect();
    let text = query(&idx, "--global-struct", Some("Boundary"))?;
    assert!(text.contains("Alias") && text.contains("Boundary") && text.contains("0x2040000"), "{text}");
    Ok(())
}

#[test]
fn selector_json_and_physical_witnesses_use_clipped_spans_and_lossless_addresses() -> Result<(), String> {
    let mut idx = make_index();
    let high = 0xffff_ffff_8000_4200;
    idx.objects = vec![object(high, 16, "Cross")];
    idx.header.semantic_contract.memory_regions = vec![GlobalRegion { start: high, end: high + 8 },
        GlobalRegion { start: high + 8, end: high + 16 }];
    idx.functions = [0, 8].into_iter().map(|n| function(Pc(0, high + n), if n == 0 { "First" } else { "Second" },
        vec![Access { address_bits: 64, ..access(high + n, 0, 32, false, Some(Pc(0, high + n))) }])).collect();
    for row in &mut idx.functions {
        row.edit_joined().caller_arguments.push(CallerArgument { register: 0, sites: 1, value: None, constants: vec![high],
            constants_truncated: false, nonconstant_sites: 0, origins: vec![], origins_truncated: false });
    }
    for flag in ["--global-struct", "--who-touches"] {
        let result = query_json(&idx, flag, "Cross", WitnessOptions { selector_breakdown: true, ..Default::default() })?;
        assert_eq!(result["fields"][0]["layout_base"], "0xffffffff80004200");
        assert_eq!(result["fields"].as_array().expect("fields").len(), 1);
        let text = result.to_string();
        assert!(!text.contains(&high.to_string()) && text.contains("First") && !text.contains("Second"), "{text}");
    }
    Ok(())
}

#[test]
fn boot_inventory_is_required_and_full_payload_cannot_be_a_subset() -> Result<(), String> {
    let entry = 0xffff_ffff_8000_1000;
    let mut c = SemanticContract::new(&"a".repeat(40), "mips", "o32", ImagePlacement::MappedBoot {
        entry, memory: BootMemory::ImmutableRanges { ranges_sha1: arch_common::image_sha1(&[]) },
    });
    c.memory_regions.push(GlobalRegion { start: entry, end: entry + 16 });
    c.admission = ImageAdmission::from_ranges(&[], &[(entry, &[0; 16])]);
    assert!(c.validate(&[]).is_err());
    c.placement = ImagePlacement::MappedBoot { entry, memory: BootMemory::ImmutablePayload };
    c.boot_rodata.push((entry, entry + 8));
    assert!(c.validate(&[]).is_err());
    c.boot_rodata[0].1 = entry + 16;
    c.validate(&[])
}

#[test]
fn semantic_header_requires_the_normalized_observation_descriptor() {
    let mut contract = make_index().header.semantic_contract;
    for bus in [MemoryBusPolicy::PlainRam, MemoryBusPolicy::GenericBus] {
        contract.assumptions.memory_bus = bus;
        let mut wire = serde_json::to_value(&contract).expect("encode contract");
        assert_eq!(wire["observation_descriptor"], serde_json::json!(contract.assumptions.observation_descriptor()));
        assert_eq!(serde_json::from_value::<SemanticContract>(wire.clone()).expect("decode contract"), contract);
        wire["observation_descriptor"] = serde_json::json!([]);
        assert!(serde_json::from_value::<SemanticContract>(wire.clone()).is_err());
        wire.as_object_mut().expect("contract object").remove("observation_descriptor");
        assert!(serde_json::from_value::<SemanticContract>(wire).is_err());
    }
}

#[test]
fn only_the_current_schema_reads() -> Result<(), String> {
    let v19 = r#"{"kind":"header","version":19,"header":{"sha1":"0123456789abcdef0123456789abcdef01234567","isa":"gba","abi":"aapcs","view":"canonical","contracts":[]},"annotations":{}}"#;
    assert_eq!(Index::read(format!("{v19}\n").as_bytes()).expect_err("V19 header"),
        format!("unsupported index version 19 (expected {CURRENT_SCHEMA_VERSION})"));
    let current = wire(&make_index());
    let text = std::str::from_utf8(&current).expect("UTF-8 index records");
    let version = format!("\"version\":{CURRENT_SCHEMA_VERSION}");
    for rejected in (0..CURRENT_SCHEMA_VERSION).chain([CURRENT_SCHEMA_VERSION + 1, u32::MAX]) {
        let bytes = text.replacen(&version, &format!("\"version\":{rejected}"), 1);
        assert_eq!(Index::read(bytes.as_bytes()).expect_err("wrong schema"),
            format!("unsupported index version {rejected} (expected {CURRENT_SCHEMA_VERSION})"));
    }
    let foreign = r#"{"kind":"header","version":18,"new_header":{"anything":true}}"#;
    assert_eq!(Index::read(format!("{foreign}\n").as_bytes()).expect_err("foreign header"),
        format!("unsupported index version 18 (expected {CURRENT_SCHEMA_VERSION})"));
    let read = Index::read(current.as_slice())?;
    assert_eq!(read.version, CURRENT_SCHEMA_VERSION);
    assert_eq!(wire(&read), current);
    Ok(())
}

#[test]
fn typed_port_shape_references_must_stay_inside_the_row() -> Result<(), String> {
    let mut index = make_index();
    let mut row = function(Pc(1, 0x100), "shaped", vec![]);
    let ty = PortType { scalar: PortScalar::Pointer,
        shape: Some(ShapeRef(0)), offset: Some(-8), ..Default::default() };
    row.edit_local().shapes = vec![Shape {
        fields: vec![ShapeFieldGroup::Field(ShapeField {
            offset: 8, width: 32, writes: Vec::new(),
            reads: vec![PortType { scalar: PortScalar::Unknown, width: Some(32), ..Default::default() }],
        })],
        ..Default::default()
    }];
    row.edit_local().inputs.push(0);
    row.edit_local().outputs.push(0);
    row.edit_local().input_types.insert(0, ty.clone());
    row.edit_local().output_types.insert(0, ty);
    index.functions.push(row);
    let valid = String::from_utf8(wire(&index)).map_err(|error| error.to_string())?;
    assert_eq!(Index::read(valid.as_bytes())?.functions[0].local().input_types[&0].offset, Some(-8));
    for field in ["input_types", "output_types"] {
        let start = valid.find(&format!("\"{field}\"")).expect("typed port in record");
        let bad = format!("{}{}", &valid[..start], valid[start..].replacen("\"shape\":0", "\"shape\":1", 1));
        assert!(Index::read(bad.as_bytes()).expect_err("out-of-bounds shape").contains("out-of-bounds port shape reference"));
    }
    Ok(())
}

#[test]
fn persisted_port_types_require_the_corresponding_inventory() -> Result<(), String> {
    let mut index = make_index();
    let port = PortType { scalar: PortScalar::Unknown, width: Some(32), ..Default::default() };
    index.functions.push({
        let mut fixture = function(Pc(0, 0x100), "typed", Vec::new());
        fixture.edit_local().inputs = vec![0, 1];
        fixture.edit_local().outputs = vec![0, 2];
        fixture.edit_local().input_types = [(0, port.clone())].into();
        fixture.edit_local().output_types = [(0, port)].into();
        fixture
    });
    let wire = String::from_utf8(wire(&index)).map_err(|error| error.to_string())?;
    for (direction, foreign) in [("input", 2), ("output", 1)] {
        let key = format!(r#""{direction}_types":[[0,"#);
        let bad = wire.replacen(&key, &format!(r#""{direction}_types":[[{foreign},"#), 1);
        assert!(Index::read(bad.as_bytes()).expect_err("port type from the opposite inventory")
            .contains(&format!("{direction} type outside the {direction} inventory")));
    }
    Ok(())
}

#[test]
fn port_types_reject_contradictory_shape_coordinates() -> Result<(), String> {
    let mut row = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_local().shapes = vec![Shape {
            fields: vec![ShapeFieldGroup::Field(ShapeField {
                offset: 8, width: 32, writes: Vec::new(),
                reads: vec![PortType { scalar: PortScalar::Unknown, width: Some(32), ..Default::default() }],
            })],
            ..Default::default()
        }];
        fixture.edit_local().inputs = vec![0];
        fixture.edit_local().outputs = vec![0];
        fixture
    };
    let conflict = PortType { scalar: PortScalar::Conflict(vec![ir_analysis::Tag::Signed, ir_analysis::Tag::Pointer]),
        shape: Some(ShapeRef(0)), ..Default::default() };
    row.edit_local().input_types.insert(0, conflict);
    row.component().validate_types()?;

    let shape = Some(ShapeRef(0));
    for (case, ty) in [
        ("code shape", PortType { shape, scalar: PortScalar::CodePointer, ..Default::default() }),
        ("code interior", PortType { shape, offset: Some(8), scalar: PortScalar::CodePointer, ..Default::default() }),
        ("missing root", PortType { offset: Some(8), scalar: PortScalar::Pointer, ..Default::default() }),
        ("non-pointer interior", PortType { shape, offset: Some(8), ..Default::default() }),
        ("zero offset", PortType { shape, offset: Some(0), scalar: PortScalar::Pointer, ..Default::default() }),
    ] {
        row.edit_local().output_types.insert(0, ty);
        assert!(row.component().validate_types().expect_err(case).contains("invalid port type"), "{case}");
    }
    Ok(())
}

#[test]
fn current_wire_preserves_provenance_fields_and_rejects_malformed_evidence() -> Result<(), String> {
    let mut index = make_index();
    let entry = Pc(0, 0x100);
    let mut row = function(entry, "init", vec![access(0x4000, 0, 32, true, Some(Pc(0, 0x104)))]);
    row.edit_local().partial_types = true;
    row.edit_local().data_refs = vec![
        DataRef { addr: 0x4000, source: Some(entry) },
        DataRef { addr: 0x4008, source: Some(Pc(1, u64::MAX - 4)) },
        DataRef { addr: 0x4008, source: Some(Pc(2, 0x80)) },
        DataRef { addr: 0x4010, source: None },
    ];
    row.edit_joined().calls = vec![CallEdge {
        target: Pc(0, 0x200), source: Pc(0, 0x110), kind: EdgeKind::DirectExternal, reads: None, location: None,
        args: vec![CallSiteArg { register: 0, value: CallArgValue::Const { v: 0x4000 } },
            CallSiteArg { register: 1, value: CallArgValue::Frame { off: -12 } },
            CallSiteArg { register: 2, value: CallArgValue::GlobalWord { base: 0x5000, off: 0 } },
            CallSiteArg { register: 3, value: CallArgValue::Param { reg: 3, off: 0, arithmetic: Default::default() } }],
    }];
    index.functions.push(row);
    index.objects = vec![object(0x4000, 0, "Type"), ObjectName { provenance: Some(ObjectProvenance::Rtti), ..object(0x4000, 0, "Type") }];
    let encoded = wire(&index);
    let decoded = Index::read(encoded.as_slice())?;
    assert_eq!(decoded.objects, index.objects);
    assert_eq!(decoded.functions, index.functions);
    assert!(decoded.functions[0].flags().contains(&("partial-types", true)));
    let conditions = CodePtrConditions { initial_data_section: true, ..Default::default() };
    assert!(!conditions.is_empty());
    assert_eq!(conditions.to_string(), "initial_data_section_not_exhaustive (candidate from writable initial data section)");
    let refs = query_json(&decoded, "--xrefs", "Type", WitnessOptions::default())?;
    assert_eq!(refs["address"], 0x4000);
    let kinds: BTreeSet<_> = refs["references"].as_array().expect("references").iter().filter_map(|row| row["kind"].as_str()).collect();
    assert_eq!(kinds, BTreeSet::from(["write", "operand", "call_argument_value"]));
    let encoded = std::str::from_utf8(&encoded).expect("index NDJSON");
    let original: Vec<serde_json::Value> = encoded.lines().map(|line| serde_json::from_str(line).expect("valid record")).collect();
    let reject = |i: usize, edit: &dyn Fn(&mut serde_json::Value)| {
        let mut rows = original.clone();
        edit(&mut rows[i]["data"]);
        let text = rows.into_iter().map(|row| format!("{row}\n")).collect::<String>();
        Index::read(text.as_bytes()).expect_err("malformed evidence")
    };
    for bad in [serde_json::json!([[2],[0]]), serde_json::json!([[2,null,1]]),
        serde_json::json!((0..=MAX_DATA_REFS).map(|_| [1]).collect::<Vec<_>>())] {
        assert!(reject(3, &|row| row["component"]["result"]["body"]["local"]["data_refs"] = bad.clone())
            .contains("invalid exact data references"));
    }
    assert!(reject(3, &|row| {
        row["component"]["result"] = serde_json::json!({"kind":"failed", "failure":"unavailable", "retained":{"partial_types":true}});
    }).contains("unknown field `partial_types`"));
    for (field, invalid) in [
        (2, serde_json::json!("static_local")),
        (2, serde_json::json!(2)), // unknown compact edge kind
        (5, serde_json::json!([[0,1],[0,2]])), // duplicate r0
        (5, serde_json::json!([[53,-8]])), // frame value assigned to non-argument SP
        (5, serde_json::json!([[0,4294967296u64]])), // constant too wide for r0
        (5, serde_json::json!([[0,1,2]])), // extra operand on a constant
    ] {
        assert!(reject(3, &|row| row["joined"]["calls"][0][field] = invalid.clone()).contains("call-site"));
    }
    reject(2, &|row| row["provenance"] = serde_json::json!("typo"));
    reject(2, &|row| row["size"] = serde_json::json!(8));
    Ok(())
}

#[test]
fn ambiguous_import_selectors_list_raw_ids_and_addresses() {
    let mut index = make_index();
    index.header.semantic_contract.isa = "x86".into();
    index.header.semantic_contract.abi = "win64".into();
    for (base, name) in [(0x2000, "first.dll!?create@Widget@@YAXXZ"), (0x3000, "second.dll!?create@Widget@@YAXXZ")] {
        index.objects.push(ObjectName { provenance: Some(ObjectProvenance::PeImport), ..object(base, 0, name) });
    }
    for flag in ["--callers", "--who-touches", "--xrefs", "--call-sites"] {
        let error = query(&index, flag, Some("Widget::create")).expect_err("two imports with the same demangled name");
        assert!(error.contains("ambiguous"), "{error}");
        for object in &index.objects {
            assert!(error.contains(&object.name) && error.contains(&format!("{:#x}", object.base)), "{error}");
        }
    }
}

#[test]
fn current_index_without_delegation_decodes_and_queries() -> Result<(), String> {
    let mut index = delegation_fixture();
    index.functions[0].edit_local().delegated_accesses.clear();
    let current = wire(&index);
    let text = std::str::from_utf8(&current).expect("UTF-8 index records");
    assert!(!text.contains("delegated_accesses"), "{text}");
    let cold = Index::read(current.as_slice())?;
    assert!(cold.functions.iter().all(|f| f.local().delegated_accesses.is_empty()));
    assert_eq!(wire(&cold), current);
    let output = query(&cold, "--who-touches", Some("Pointer"))?;
    assert!(output.contains("field +0x2 bv16 R1 W0") && !output.contains("via_call"), "{output}");
    Ok(())
}

#[test]
fn indirect_call_locations_round_trip() -> Result<(), String> {
    let mut index = delegation_fixture();
    let source = index.functions[0].entry;
    index.functions[0].edit_joined().calls.push(CallEdge {
        target: source, kind: EdgeKind::IndirectTable, source, reads: None, location: Some(0x0800_0100), args: Vec::new(),
    });
    let located = wire(&index);
    assert_eq!(Index::read(Cursor::new(&located))?.functions[0].joined().calls, index.functions[0].joined().calls);
    Ok(())
}

#[test]
fn dependency_exports_reject_slot_targets_inside_other_tables() -> Result<(), String> {
    let mut index = make_index();
    index.header.semantic_contract = SemanticContract::new(&"a".repeat(40), "x86", "sysv", Default::default());
    let outside = Pc(0, 0x1308);
    let inside = Pc(0, 0x1304);
    let method = Pc(0, 0x1100);
    index.functions = vec![
        function(outside, "after_table", vec![]),
        function(inside, "inside_table", vec![]),
        function(method, "method", vec![]),
    ];
    let table = |base, target| DispatchTable { base, bits: 64, big_endian: false, targets: vec![target] };
    index.exports = Some(ExportTable {
        image: (0x1000, 0x2000), summaries_included: true, symbols: Vec::new(), tables: vec![table(0x1200, outside), table(0x1300, method)],
    });
    let bytes = wire(&index);
    assert_eq!(Index::read(bytes.as_slice())?.exports, index.exports);

    index.exports.as_mut().expect("exports").tables[0].targets[0] = inside;
    let error = index.write(Vec::new()).expect_err("table A targets table B's data");
    assert!(error.contains("exported dispatch layout"), "{error}");
    let target = |pc: Pc| format!("\"targets\":[[{},{}]]", pc.0, pc.1);
    let invalid = String::from_utf8(bytes).expect("index JSON").replacen(&target(outside), &target(inside), 1);
    let error = Index::read(invalid.as_bytes()).expect_err("malformed dependency archive");
    assert!(error.contains("exported dispatch layout"), "{error}");
    Ok(())
}

#[test]
fn linked_dispatch_reexports_require_code_entries_outside_all_table_spans() -> Result<(), String> {
    let mut index = make_index();
    let window = 0x4000;
    let dependency = whole::LinkedLibrary {
        name: "dependency".into(), sha1: "aa".repeat(20), bound: 1,
        exports_sha256: "0".repeat(64), declared: false,
        placement: ir_analysis::effects::Placement { start: 0x1000, end: 0x2000, window },
    };
    index.header.contracts.extend([
        whole::LINKED_LIBRARY_CONTRACT.into(), format!("{}{}", whole::LINKED_LIBRARY_PREFIX, dependency.line()),
    ]);
    index.header.semantic_contract.linked_exports.push(dependency);
    let method = Pc(0, window + 0x100);
    let table = |base| DispatchTable { base, bits: 32, big_endian: false, targets: vec![method] };
    index.linked_dispatch = vec![table(window + 0x200), table(window + 0x300)];
    index.linked_dispatch_entries = vec![method];
    index.exports = Some(ExportTable { image: (0x1000, 0x2000), summaries_included: true, symbols: Vec::new(), tables: index.linked_dispatch.clone() });
    let bytes = wire(&index);
    let archive = Index::read(bytes.as_slice())?;
    assert_eq!(archive.linked_dispatch_entries, vec![method]);
    for (bits,big_endian) in [(64,false), (32,true)] {
        let mut invalid = archive.clone();
        invalid.linked_dispatch[0].bits = bits;
        invalid.linked_dispatch[0].big_endian = big_endian;
        invalid.exports = None;
        assert!(invalid.write(Vec::new()).expect_err("foreign pointer format").contains("invalid linked dispatch layout"));
    }

    for (bad_target, claim_entry) in [(Pc(1, method.1), false), (Pc(0, window + 0x302), true)] {
        let mut invalid = archive.clone();
        invalid.linked_dispatch[0].targets[0] = bad_target;
        invalid.exports.as_mut().expect("re-exports").tables.clone_from(&invalid.linked_dispatch);
        if claim_entry { invalid.linked_dispatch_entries.push(bad_target); }
        assert!(invalid.write(Vec::new()).expect_err("contradictory dependency evidence").contains("invalid linked dispatch layout"));
    }
    Ok(())
}

#[test]
fn linked_dispatch_record_budget_covers_full_width_tables_and_entry_witnesses() -> Result<(), String> {
    let mut index = make_index();
    index.header.semantic_contract = SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default());
    // Both components of every PC and every table base take their max decimal width.
    let window = u64::MAX - 0xff_ffff;
    let dependency = whole::LinkedLibrary {
        name: "dependency".into(), sha1: "aa".repeat(20), bound: 1,
        exports_sha256: "0".repeat(64), declared: false,
        placement: ir_analysis::effects::Placement { start: 0, end: 0x80_0000, window },
    };
    index.header.contracts.extend([
        whole::LINKED_LIBRARY_CONTRACT.into(), format!("{}{}", whole::LINKED_LIBRARY_PREFIX, dependency.line()),
    ]);
    index.header.semantic_contract.linked_exports.push(dependency);
    let add_tables = |index: &mut Index, range: Range<u64>| {
        for i in range {
            let targets: Vec<_> = (0..128).map(|j| Pc(u32::MAX, window + 0x40_0000 + (128 * i + j) * 8)).collect();
            index.linked_dispatch_entries.extend_from_slice(&targets);
            index.linked_dispatch.push(DispatchTable { base: window + i * 1024, bits: 64, big_endian: false, targets });
        }
    };
    let mut compact = index.clone();
    let witness = Pc(0, window + 0x40_0000);
    compact.linked_dispatch_entries.push(witness);
    compact.linked_dispatch = (0..4096).map(|i| DispatchTable {
        base: window + i * 1024, bits: 64, big_endian: false, targets: vec![witness; 128],
    }).collect();
    let bytes = wire(&compact);
    assert!(bytes.len() < MAX_RECORD_BYTES);
    let decoded = Index::read(bytes.as_slice())?;
    assert_eq!(decoded.linked_dispatch, compact.linked_dispatch);
    assert_eq!(decoded.linked_dispatch_entries, vec![witness]);

    add_tables(&mut index, 0..1902);
    let bytes = wire(&index);
    let largest = bytes.split_inclusive(|&byte| byte == b'\n').map(<[u8]>::len).max().expect("archive records");
    assert!((MAX_RECORD_BYTES - 128 * 1024..=MAX_RECORD_BYTES).contains(&largest), "{largest}");
    let decoded = Index::read(bytes.as_slice())?;
    assert_eq!(decoded.linked_dispatch, index.linked_dispatch);
    assert_eq!(decoded.linked_dispatch_entries, index.linked_dispatch_entries);

    // A small increase still fits the geometry caps, but not the combined budget.
    add_tables(&mut index, 1902..1920);
    let mut output = Vec::new();
    let error = index.write(&mut output).expect_err("oversized dispatch layout");
    assert!(error.contains("linked dispatch record exceeds byte budget") && output.is_empty(), "{error}");
    Ok(())
}

#[test]
fn retained_leaf_direction_cannot_be_overridden_by_truncation() {
    let mut index = delegation_fixture();
    let owner = &mut index.functions[0];
    owner.edit_local().delegated_accesses.truncate(1);
    owner.edit_local().delegated_accesses[0].leaf_field = Some((0,2));
    let leaf = &mut index.functions[2];
    leaf.edit_local().param_fields_truncated = true;
    leaf.edit_local().inputs = vec![0];
    leaf.edit_local().param_fields.push(ParamField { site:(0,0), register:0, offset:2, width:16, write:false,
        arithmetic:Default::default(), source:Some(Pc(1,0x304)), type_hint:None, guarded:false, guards:Vec::new() });
    let validate = |index: &Index| index.functions[0].validate_delegations(|pc| index.functions.iter().find(|f| f.entry == pc));
    validate(&index).expect("matching retained field");
    index.functions[2].edit_local().param_fields[0].write = true;
    assert!(validate(&index).is_err());
    index.functions[0].edit_local().delegated_accesses[0].leaf_field = Some((0,8));
    assert!(validate(&index).is_err());
    index.functions[2].edit_local().param_fields[0].write = false;
    validate(&index).expect("missing key, consistent retained instruction");
    index.functions[2].edit_local().param_fields.clear();
    validate(&index).expect("missing truncated certificate");
}

#[test]
fn malformed_delegation_is_rejected_on_write_and_read() {
    let valid = delegation_fixture();
    let bytes = wire(&valid);
    let text = std::str::from_utf8(&bytes).expect("UTF-8 index records");
    let row = &valid.functions[0];
    let encoded = serde_json::to_string(row).expect("row");
    for case in 0..5 {
        let mut forged = row.clone();
        let via = &mut forged.edit_local().delegated_accesses[0];
        match case {
            0 => via.block = 2,
            1 => via.callee = Pc(0, 513),
            2 => via.leaf_site = (0, 4),
            3 => via.leaf_source = Some(Pc(1, 773)),
            _ => { via.access.stride = 1; via.access.bounds = Some((3, 1)); }
        }
        let mut replacement = serde_json::to_string(&forged).expect("row");
        if case == 3 {
            // The source is required on the wire, even when its value is null.
            assert!(replacement.contains("[1,773]"));
            replacement = replacement.replacen("[1,773]", "{}", 1);
        }
        let invalid = text.replacen(&encoded, &replacement, 1);
        let err = Index::read(Cursor::new(invalid)).expect_err("malformed delegation");
        assert!(!err.contains("digest disagrees"), "{case}: {err}");
    }
    // Both strided and global-based delegation are valid geometry.
    let strided = |access: &mut Access| access.stride = 1;
    let global = |access: &mut Access| (access.cell, access.cell_width) = (false, None);
    for change in [&strided as &dyn Fn(&mut Access), &global] {
        let mut general = valid.clone();
        change(&mut general.functions[0].edit_local().delegated_accesses[0].access);
        let bytes = wire(&general);
        let text = std::str::from_utf8(&bytes).expect("UTF-8 index records");
        assert_eq!(Index::read(Cursor::new(text)).expect("general delegated geometry").functions, general.functions);
    }
    let mut duplicate = valid;
    let record = duplicate.functions[0].local().delegated_accesses[0].clone();
    duplicate.functions[0].edit_local().delegated_accesses.push(record);
    let error = duplicate.write(Vec::new()).expect_err("duplicate delegation");
    assert!(error.contains("duplicate delegation"), "{error}");
}

#[test]
fn driver_applies_witness_options_to_relevant_queries_only() {
    let peel = |args: &[&str]| IndexOptions::peel(args.iter().map(|arg| (*arg).to_owned()));
    assert!(peel(&["--reads-only"]).is_err());
    assert!(peel(&["--query-index", "file", "--stats", "--all-witnesses"]).is_err());
    for filters in [
        &["--reads-only", "--writes-only"][..],
        &["--all-witnesses", "--witness-limit", "1"],
        &["--witness-limit", "-1"],
        &["--offset", "+0x"],
        &["--offset", "+0x+1"],
        &["--offset", "4"],
    ] {
        let mut args = vec!["--query-index", "file", "--who-touches", "0x500"];
        args.extend_from_slice(filters);
        assert!(peel(&args).is_err(), "{args:?}");
    }
    assert!(peel(&["--query-index", "file", "--stats", "--who-touches", "Name", "--offset", "-0x4", "--witness-limit", "0"]).is_ok());
    assert!(peel(&["--query-index", "file", "--unknown-causes"]).is_ok());
    assert!(peel(&["--query-index", "file", "--explain-unknown", "SomeFn", "--format", "json"]).is_ok());
    assert!(peel(&["--query-index", "file", "--explain-unknown", "--format", "json"]).is_err());
    assert!(peel(&["--query-index", "file", "--who-touches", "Obj", "--selector-breakdown", "--format", "json"]).is_ok());
    assert!(peel(&["--query-index", "file", "--who-touches", "Obj", "--format", "json"]).is_err());
    assert!(peel(&["--query-index", "file", "--explain-unknown", "SomeFn", "--selector-breakdown"]).is_err());
}

#[test]
fn a_function_query_without_an_index_names_the_live_selector() {
    let peel = |args: &[&str]| IndexOptions::peel(args.iter().map(|arg| (*arg).to_owned()));
    let Err(function) = peel(&["--real", "--function", "Foo"]) else { panic!("a query needs an index") };
    assert!(function.starts_with("index queries require --query-index FILE: "), "{function}");
    for hint in ["--query-index FILE --function Foo", "custom-ir query FILE --function Foo", "--symbol Foo", "--entry HEX"] {
        assert!(function.contains(hint), "missing {hint:?} in {function}");
    }
    // Other queries have no live counterpart to suggest.
    assert_eq!(peel(&["--real", "--stats"]).err().as_deref(), Some("index queries require --query-index FILE"));
}

#[test]
fn indirect_tables_never_cross_product_partial_dispatch_evidence() -> Result<(), String> {
    let mut index = make_index();
    let owner = Pc(1, 0x100);
    let mut f = function(owner, "dispatch", vec![]);
    let [a, b, missing, c, d] = [0x200, 0x300, 0x400, 0x500, 0x600].map(|p| Pc(1, p));
    let writer = |word, target| FieldWriter {
        function: owner, source: None, block: 0, instruction: 0, target, base: word,
        stride: 0, count: Some(1), parameter: None, conditions: Default::default(),
    };
    let run = |block, source, offset, vptr, targets, writers| IndirectRecord {
        block: Some(block), source, kind: SiteKind::ComputedCall, origin: SiteOrigin::TableRun,
        completeness: Completeness::Corroborated, location: None, reason: None, targets,
        evidence: IndirectEvidence { slot: Some(DispatchSlot { offset, vptr }), writers, ..Default::default() },
    };
    let mut partial = run(0, Some(Pc(1, 0x104)), 8, Some(0), vec![a, b, missing],
        vec![writer(0x1008, a), writer(0x2008, b), writer(0x1008, a)]);
    partial.evidence.installation_witnesses_coalesced = true;
    partial.evidence.scan_incomplete = true;
    let mut jump = run(1, None, -8, Some(16), vec![c], vec![writer(0x2ff8, c)]);
    jump.kind = SiteKind::IndirectJump;
    let flow = run(2, Some(Pc(1, 0x108)), 8, Some(0), vec![b], vec![writer(0x2008, b)]);
    let mut linked = run(3, Some(Pc(1, 0x10c)), 8, None, vec![d], vec![]);
    linked.evidence.linked_table = Some(0x4000);
    index.linked_dispatch.push(DispatchTable { base: 0x4000, bits: 64, big_endian: false, targets: vec![a, d] });
    let secondary = run(4, None, 8, Some(16), vec![a], vec![writer(0x1008, a)]);
    let mut rejected = run(5, None, 8, None, vec![], vec![]);
    rejected.completeness = Completeness::Open;
    rejected.reason = Some(IndirectReason::TargetBudgetCapped);
    rejected.evidence.target_set_incomplete = true;
    f.edit_joined().indirect_sites = Some(vec![partial, jump, flow, linked, secondary, rejected]);
    f.edit_joined().calls = vec![
        CallEdge { kind: EdgeKind::IndirectTableRun, source: Pc(1, 0x108), location: Some(0x2008), target: b, reads: None, args: vec![] },
        CallEdge { kind: EdgeKind::IndirectTable, source: Pc(1, 0x110), location: Some(0x5000), target: a, reads: None, args: vec![] },
    ];
    index.functions.push(f);
    let all = query_json(&index, "--indirect-tables", "0x1000..0x6000", WitnessOptions { all: true, ..Default::default() })?;
    assert!(all.get("open_dispatch_limits").is_none());
    let text = query(&index, "--indirect-tables", None)?;
    assert!(text.contains("Open dispatch limits") && text.contains("capped target sets: 1 site"), "{text}");
    let locations = all["locations"].as_array().expect("locations");
    assert_eq!(locations.len(), 1);
    assert_eq!(locations[0]["address"], 0x5000);
    assert_eq!(locations[0]["sites"][0]["completeness"], "exhaustive");
    let dispatch = &all["corroborated_dispatch"];
    assert_eq!(dispatch["unattributed_site_targets"], 1);
    assert_eq!(dispatch["installation_coalesced_sites"], 1);
    assert_eq!(dispatch["placement_omitted_sites"], 0);
    assert_eq!(dispatch["placement_witnesses_omitted"], 0);
    assert_eq!(dispatch["scan_incomplete_sites"], 1);
    assert_eq!(dispatch["target_set_incomplete_sites"], 0);
    assert_eq!(dispatch["call_sites"], 4);
    assert_eq!(dispatch["jump_sites"], 1);
    assert_eq!(dispatch["distinct_slot_addresses"], 4);
    assert_eq!(dispatch["call_slot_addresses"], 3);
    assert_eq!(dispatch["jump_slot_addresses"], 1);
    assert_eq!(dispatch["unattributed_call_targets"], 1);
    assert_eq!(dispatch["unattributed_jump_targets"], 0);
    let mut observed = Vec::new();
    for row in dispatch["slots"].as_array().expect("slots") {
        let base = row["table_base"].as_u64().expect("base");
        let word = row["slot_address"].as_u64().expect("word");
        let slot = DispatchSlot { offset: row["slot_offset"].as_i64().expect("offset"), vptr: row["vptr_offset"].as_i64() };
        assert_eq!(slot.table(word), Some(base));
        for witness in row["witnesses"].as_array().expect("witnesses") {
            let target: Pc = serde_json::from_value(witness["target"].clone()).expect("target");
            let block = witness["block"].as_u64().expect("block");
            let site = &index.functions[0].joined().indirect_sites.as_ref().expect("sites")[block as usize];
            assert_eq!(Some(slot), site.evidence.slot);
            assert!(site.evidence.writers.iter().any(|w| w.base == word && w.target == target)
                || site.evidence.linked_table == Some(base) && dispatch::layout(&index.linked_dispatch, base)
                    .and_then(|t| t.slot(slot.offset)) == Some(target));
            observed.push((base, word, block, target));
        }
    }
    assert_eq!(observed, [(0x1000, 0x1008, 0, a), (0x1000, 0x1008, 4, a), (0x2000, 0x2008, 0, b),
        (0x2000, 0x2008, 2, b), (0x3000, 0x2ff8, 1, c), (0x4000, 0x4008, 3, d)]);
    let text = query(&index, "--indirect-tables", Some("0x2ff8"))?;
    assert!(text.contains("table=0x3000 slot=-0x8") && text.contains("jump dispatch@0x100/ctx1 at no_pc bb1"), "{text}");
    let cap = WitnessOptions { limit: Some(1), ..Default::default() };
    let selected = query_json(&index, "--indirect-tables", "0x2000", cap)?;
    let slots = selected["corroborated_dispatch"]["slots"].as_array().expect("slots");
    assert_eq!(slots.len(), 1);
    assert_eq!(slots[0]["witness_count"], 2);
    assert_eq!(slots[0]["witnesses"].as_array().expect("limited").len(), 1);
    assert_eq!(selected["corroborated_dispatch"]["unattributed_site_targets"], 1);
    let mut other = index.functions[0].clone();
    other.edit_identity().entry = Pc(1, 0x800);
    index.functions.push(other);
    let canonical = query_json(&index, "--indirect-tables", "0x2000", cap)?;
    index.functions.reverse();
    for row in &mut index.functions { row.edit_joined().indirect_sites.as_mut().expect("records").reverse(); }
    assert_eq!(canonical, query_json(&index, "--indirect-tables", "0x2000", cap)?);
    Ok(())
}

#[test]
fn dispatch_placement_never_wraps() -> Result<(), String> {
    let slot = |offset| DispatchSlot { offset, vptr: None };
    assert_eq!(slot(i64::MIN).table(0), Some(1 << 63));
    assert_eq!(slot(i64::MIN).table(1 << 63), None);
    assert_eq!(slot(-1).table(u64::MAX), None);
    assert_eq!(slot(1).table(0), None);
    let mut index = make_index();
    let owner = Pc(1, 0x100);
    let target = Pc(1, 0x200);
    let mut row = function(owner, "dispatcher", vec![]);
    row.edit_joined().indirect_sites = Some(vec![IndirectRecord {
        block: Some(0), source: None, kind: SiteKind::ComputedCall, origin: SiteOrigin::TableRun,
        completeness: Completeness::Corroborated, location: None, targets: vec![target], reason: None,
        evidence: IndirectEvidence { slot: Some(slot(1)), writers: vec![FieldWriter {
            function: owner, source: None, block: 0, instruction: 0, target, base: 0,
            stride: 0, count: Some(1), parameter: None, conditions: Default::default(),
        }], ..Default::default() },
    }]);
    index.functions.push(row);
    let text = query(&index, "--indirect-tables", None)?;
    assert!(text.contains("0 groups") && text.contains("1 unattributed site-target") && !text.contains("0xffff"), "{text}");
    Ok(())
}

#[test]
fn sibling_transfers_do_not_borrow_each_others_slot_words() -> Result<(), String> {
    let mut index = make_index();
    let owner = Pc(1, 0x100);
    let target = Pc(1, 0x200);
    let mut row = function(owner, "siblings", vec![]);
    let mut records = Vec::new();
    for (block, word) in [(0, 0x1008), (1, 0x2008)] {
        let writer = FieldWriter { function: owner, source: None, block, instruction: 0, target, base: word,
            stride: 0, count: Some(1), parameter: None, conditions: Default::default() };
        records.push(IndirectRecord {
            block: Some(block), source: Some(owner), kind: SiteKind::ComputedCall, origin: SiteOrigin::TableRun,
            completeness: Completeness::Corroborated, location: None, targets: vec![target], reason: None,
            evidence: IndirectEvidence { slot: Some(DispatchSlot { offset: 8, vptr: Some(0) }),
                writers: vec![writer], ..Default::default() },
        });
        row.edit_joined().calls.push(CallEdge { source: owner, target, location: Some(word), kind: EdgeKind::IndirectTableRun,
            reads: None, args: vec![] });
    }
    row.edit_joined().indirect_sites = Some(records);
    index.functions.push(row);
    let report = query_json(&index, "--indirect-tables", "0x1000..0x3000", WitnessOptions::default())?;
    assert_eq!(report["locations"], serde_json::json!([]));
    let slots = report["corroborated_dispatch"]["slots"].as_array().expect("slots");
    assert_eq!(slots.len(), 2);
    for (block, slot) in slots.iter().enumerate() {
        assert_eq!(slot["slot_address"], 0x1008 + block * 0x1000);
        assert_eq!(slot["witnesses"][0]["block"], block);
    }
    Ok(())
}

#[test]
fn located_edges_exclude_discovery_only_candidates() -> Result<(), String> {
    let mut index = make_index();
    let owner = Pc(1, 0x100);
    let [local, discovered, traced] = [Pc(1, 0x200), Pc(1, 0x300), Pc(1, 0x400)];
    let mut row = function(owner, "mixed", vec![]);
    for (target, kind, location) in [(local, EdgeKind::IndirectField, Some(0x1000)),
        (discovered, EdgeKind::StaticCall, None), (traced, EdgeKind::TraceCall, None)] {
        row.edit_joined().calls.push(CallEdge { source: owner, target, kind, location, reads: None, args: vec![] });
    }
    row.edit_joined().indirect_sites = Some(vec![IndirectRecord {
        block: Some(0), source: Some(owner), kind: SiteKind::ComputedCall, origin: SiteOrigin::Field,
        completeness: Completeness::Corroborated, location: Some(0x1000), targets: vec![local, discovered, traced], reason: None,
        evidence: IndirectEvidence { derivation: Some(TargetDerivation::Subset(vec![local, discovered])), ..Default::default() },
    }]);
    index.functions.push(row);
    let report = query_json(&index, "--indirect-tables", "0x1000", WitnessOptions { all: true, ..Default::default() })?;
    let location = &report["locations"][0];
    assert_eq!(location["targets"], serde_json::json!([local]));
    assert_eq!(location["sites"][0]["targets"], serde_json::json!([local]));
    Ok(())
}

#[test]
fn trace_only_sibling_cannot_steal_flow_edge_or_hide_native_jump() -> Result<(), String> {
    let mut index = make_index();
    let owner = Pc(1, 0x100);
    let [a, b] = [Pc(1, 0x200), Pc(1, 0x300)];
    let mut row = function(owner, "siblings", vec![]);
    row.edit_joined().calls.push(CallEdge { source: owner, target: b, kind: EdgeKind::IndirectTableRun, location: Some(0x1000),
        reads: None, args: vec![] });
    row.edit_joined().indirect_sites = Some(vec![
        IndirectRecord {
            block: Some(0), source: Some(owner), kind: SiteKind::IndirectJump, origin: SiteOrigin::Table,
            completeness: Completeness::Corroborated, location: Some(0x1000), targets: vec![a, b], reason: None,
            evidence: IndirectEvidence { derivation: Some(TargetDerivation::All), ..Default::default() },
        },
        IndirectRecord {
            block: Some(1), source: Some(owner), kind: SiteKind::ComputedCall, origin: SiteOrigin::TableRun,
            completeness: Completeness::Corroborated, location: None, targets: vec![b], reason: None,
            evidence: IndirectEvidence { slot: Some(DispatchSlot { offset: 8, vptr: None }), ..Default::default() },
        },
        IndirectRecord {
            block: Some(2), source: None, kind: SiteKind::ComputedCall, origin: SiteOrigin::Field,
            completeness: Completeness::Corroborated, location: Some(0x2000), targets: vec![a, b], reason: None,
            evidence: IndirectEvidence { derivation: Some(TargetDerivation::Subset(vec![a])), ..Default::default() },
        },
        IndirectRecord {
            block: Some(3), source: None, kind: SiteKind::ComputedCall, origin: SiteOrigin::Field,
            completeness: Completeness::Corroborated, location: Some(0x2080), targets: vec![a], reason: None,
            evidence: IndirectEvidence::default(),
        },
    ]);
    index.functions.push(row);
    let report = query_json(&index, "--indirect-tables", "0x1000..0x2100", WitnessOptions { all: true, ..Default::default() })?;
    let locations = report["locations"].as_array().expect("locations");
    assert_eq!(locations.len(), 2);
    assert!(locations.iter().all(|loc| loc["address"] == 0x1000));
    let table = locations.iter().find(|loc| loc["kind"] == "table").expect("native jump table");
    let flow = locations.iter().find(|loc| loc["kind"] == "table_run").expect("flow edge");
    assert_eq!(table["sites"][0]["block"], 0);
    assert_eq!(table["sites"][0]["targets"], serde_json::json!([a, b]));
    assert_eq!(flow["sites"][0]["block"], 1);
    assert_eq!(flow["sites"][0]["targets"], serde_json::json!([b]));
    Ok(())
}

#[test]
fn located_transfers_keep_their_kind_and_individual_bounds() -> Result<(), String> {
    let mut index = make_index();
    let owner = Pc(1, 0x100);
    let [a, b] = [Pc(1, 0x200), Pc(1, 0x300)];
    let mut row = function(owner, "dispatch", vec![]);
    let bounded = |block, targets| IndirectRecord {
        block: Some(block), source: None, kind: SiteKind::IndirectJump, origin: SiteOrigin::Table,
        completeness: Completeness::Exhaustive, location: Some(0x1000), targets, reason: None, evidence: Default::default(),
    };
    let mut flow = bounded(2, vec![b]);
    flow.source = Some(owner);
    flow.location = None;
    flow.origin = SiteOrigin::TableRun;
    flow.completeness = Completeness::Corroborated;
    flow.evidence.slot = Some(DispatchSlot { offset: 8, vptr: None });
    row.edit_joined().calls.push(CallEdge { source: owner, target: b, location: Some(0x2008), kind: EdgeKind::IndirectTableRun,
        reads: None, args: vec![] });
    let mut independent = flow.clone();
    independent.source = None;
    independent.block = Some(3);
    independent.location = Some(0x3000);
    independent.evidence.writers.push(FieldWriter {
        function: owner, source: None, block: 0, instruction: 0, target: b, base: 0x4008,
        stride: 0, count: Some(1), parameter: None, conditions: Default::default(),
    });
    row.edit_joined().indirect_sites = Some(vec![bounded(0, vec![a]), bounded(1, vec![a,b]), flow, independent]);
    index.functions.push(row);
    let text = query(&index, "--indirect-tables", None)?;
    assert!(text.contains("bb0 Exhaustive targets=1 0x200/ctx1") && text.contains("bb1 Exhaustive targets=2 0x200/ctx1 0x300/ctx1"), "{text}");
    assert!(text.contains("Selected sites: 0 calls, 1 indirect jumps") && text.contains("0 unattributed site-target"), "{text}");
    let json = query_json(&index, "--indirect-tables", "0x1000..0x5000", WitnessOptions::default())?;
    let locations = json["locations"].as_array().expect("locations");
    assert_eq!(locations.len(), 3);
    assert_eq!(locations[0]["sites"][0]["targets"], serde_json::json!([a]));
    assert_eq!(locations[0]["sites"][1]["targets"], serde_json::json!([a,b]));
    assert_eq!(locations[1]["jump_sites"], 1);
    assert_eq!(locations[1]["sites"][0]["block"], 2);
    assert_eq!(locations[2]["address"], 0x3000);
    assert_eq!(locations[2]["sites"][0]["targets"], serde_json::json!([b]));
    Ok(())
}

#[test]
fn indirect_tables_show_labeled_locations_owning_callers_and_witness_limits() -> Result<(), String> {
    let mut index = make_index();
    index.objects = vec![object(0x1000, 0x100, "TableOwner"), object(0x2000, 0, "IndirectSlot")];
    for i in 0..4 {
        let entry = Pc(1, 0x100 + i * 0x10);
        let mut caller = function(entry, &format!("Dispatcher{i}"), vec![]);
        caller.edit_joined().calls = (0..10).map(|target| CallEdge {
            target: Pc(1, 0x200 + target * 2), kind: EdgeKind::IndirectTable, source: Pc(1, entry.1 + 4),
            location: Some(0x10c0), reads: None, args: Vec::new(),
        }).collect();
        let calls = &mut caller.edit_joined().calls;
        calls.push(CallEdge {
            kind: EdgeKind::IndirectField, location: Some(0x2000), source: Pc(1, entry.1 + 6),
            ..calls[0].clone()
        });
        index.functions.push(caller);
    }
    let file = tempfile::NamedTempFile::new().map_err(|e| e.to_string())?;
    index.write(file.as_file())?;
    let path = file.path().to_str().ok_or("non-UTF8 index path")?;
    let run = |args: &[&str]| -> Result<String, String> {
        let (opts, _) = IndexOptions::peel(["--query-index", path].into_iter().chain(args.iter().copied()).map(str::to_owned))?;
        let mut buf = Vec::new();
        assert!(opts.run_query(&mut buf)?);
        String::from_utf8(buf).map_err(|e| e.to_string())
    };
    let label = "0x10c0 (TableOwner+0xc0) table: 4 call sites, 10 targets";
    let default = run(&["--indirect-tables", "TableOwner"])?;
    assert!(default.contains(label) && !default.contains("IndirectSlot"), "{default}");
    assert_eq!(default.matches("\n    caller ").count(), 3, "{default}");
    assert_eq!(default.matches("\n    target ").count(), 3, "{default}");
    assert!(default.contains("caller Dispatcher0@0x100/ctx1 at 0x104/ctx1"), "{default}");
    let limited = run(&["--indirect-tables", "0x10c0", "--witness-limit", "1"])?;
    assert!(limited.contains(label) && limited.contains("3 call sites and 9 targets omitted"), "{limited}");
    assert_eq!(limited.matches("\n    caller ").count(), 1, "{limited}");
    assert_eq!(limited.matches("\n    target ").count(), 1, "{limited}");
    let only_targets = run(&["--indirect-tables", "TableOwner", "--witness-limit", "9"])?;
    assert!(only_targets.contains("… 1 target omitted") && !only_targets.contains("… 0 call sites"), "{only_targets}");
    let only_sites = run(&["--indirect-tables", "IndirectSlot", "--witness-limit", "2"])?;
    assert!(only_sites.contains("… 2 call sites omitted") && !only_sites.contains("0 targets omitted"), "{only_sites}");
    let count = run(&["--indirect-tables", "0x10c0", "--witness-limit", "0"])?;
    assert!(count.contains(label) && !count.contains("\n    caller ") && !count.contains("\n    target "), "{count}");
    let all = run(&["--indirect-tables", "--all-witnesses"])?;
    assert!(all.contains("caller Dispatcher3@0x130/ctx1 at 0x134/ctx1"), "{all}");
    assert_eq!(all.matches("\n    caller ").count(), 8, "{all}");
    assert_eq!(all.matches("\n    target ").count(), 11, "{all}");
    assert!(all.contains("0x2000 (IndirectSlot) field: 4 call sites, 1 target"), "{all}");
    let callers = run(&["--callers", "0x200/ctx1"])?;
    assert!(callers.contains("from 0x10c0 (TableOwner+0xc0)") && callers.contains("from 0x2000 (IndirectSlot)"), "{callers}");
    assert!(run(&["--indirect-tables", "TableOwner", "--writes-only"]).is_err());
    Ok(())
}

#[test]
fn function_register_names_follow_snapshot_isa_and_abi() -> Result<(), String> {
    let entry = Pc(0, 0x100);
    let mut index = make_index();
    index.functions.push({
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = entry;
        fixture.edit_identity().name = "RegisterNames".into();
        fixture.edit_local().inputs = vec![4, 5, 6, 13];
        fixture.edit_local().outputs = vec![2, 15, 16, 17, 18, 19, 20];
        fixture.edit_transfers().preserved = vec![13];
        fixture.edit_transfers().must_write_regs = vec![15, 17];
        fixture.edit_local().input_types = BTreeMap::from([(13, PortType {
            scalar: PortScalar::Pointer, ..Default::default() })]);
        fixture.edit_joined().calls = vec![CallEdge { target: entry, kind: EdgeKind::Direct, source: entry, reads: Some(vec![2, 15]), location: None, args: Vec::new() }];
        fixture
    });
    let gba = query(&index, "--function", Some("RegisterNames"))?;
    for line in ["inputs: none", "outputs: none", "other register live-ins: r4, r5, r6, sp: ptr",
        "other register writes: r2, pc, n, z, c, v, t", "preserved [sp]; must-write [pc, z]", "continuation-reads=[2 regs]"] {
        assert!(gba.contains(line), "missing {line}: {gba}");
    }
    let mut gba_v = Vec::new();
    index.query_with_options("--function", Some("RegisterNames"), &mut gba_v, None, None,
        crate::query::QueryOptions { verbose: true, ..Default::default() })?;
    let gba_v = String::from_utf8(gba_v).map_err(|e| e.to_string())?;
    for line in ["inputs [] {}", "outputs [] {}", "other register live-ins [r4, r5, r6, sp] {sp: ptr}",
        "other register writes [r2, pc, n, z, c, v, t]", "preserved [sp]; must-write [pc, z]", "continuation-reads=[r2, pc]"] {
        assert!(gba_v.contains(line), "missing verbose {line}: {gba_v}");
    }
    index.header.semantic_contract.isa = "mips".into();
    index.header.semantic_contract.abi = "o32".into();
    let row = index.functions.last_mut().ok_or("missing register naming fixture")?;
    row.edit_local().inputs.extend([47, 49]); // $f12, $f14
    row.edit_local().outputs.push(35); // $f0
    let mut mips = Vec::new();
    index.query_with_options("--function", Some("RegisterNames"), &mut mips, None, None,
        crate::query::QueryOptions { verbose: true, ..Default::default() })?;
    let mips = String::from_utf8(mips).map_err(|e| e.to_string())?;
    assert!(mips.contains("inputs [$a0, $a1, $a2, $f12, $f14]") && mips.contains("outputs [$v0, $f0]")
        && mips.contains("other register live-ins [$t5]") && mips.contains("continuation-reads=[$v0, $t7]"), "{mips}");
    index.header.semantic_contract.isa = "x86".into();
    let row = index.functions.last_mut().ok_or("missing register naming fixture")?;
    row.edit_local().inputs.truncate(4);
    row.edit_local().inputs.extend(32..40);
    row.edit_local().outputs.pop();
    row.edit_local().outputs.extend([32, 33]);
    for (abi, inputs, outputs) in [
        ("sysv", "[rsi, xmm0, xmm1, xmm2, xmm3, xmm4, xmm5, xmm6, xmm7]", "[rdx, xmm0, xmm1]"),
        ("win64", "[xmm0, xmm1, xmm2, xmm3]", "[xmm0]"),
    ] {
        index.header.semantic_contract.abi = abi.into();
        let mut x86 = Vec::new();
        index.query_with_options("--function", Some("RegisterNames"), &mut x86, None, None,
            crate::query::QueryOptions { verbose: true, ..Default::default() })?;
        let x86 = String::from_utf8(x86).map_err(|e| e.to_string())?;
        assert!(x86.contains(&format!("inputs {inputs}")) && x86.contains(&format!("outputs {outputs}"))
            && x86.contains("continuation-reads=[rdx, r15]"), "{x86}");
    }
    Ok(())
}

#[test]
fn driver_only_expands_non_call_transfers_for_callees() -> Result<(), String> {
    let peel = |args: &[&str]| IndexOptions::peel(args.iter().copied().map(str::to_owned));
    for args in [
        &["--include-local"][..],
        &["--query-index", "file", "--include-local"],
        &["--query-index", "file", "--callers", "Root", "--include-local"],
        &["--query-index", "file", "--stats", "--include-local"],
        &["--query-index", "file", "--callees", "Root", "--include-local", "--include-local"],
    ] {
        assert!(peel(args).is_err(), "{args:?}");
    }

    let non_calls = [
        EdgeKind::StaticLocal, EdgeKind::SatLocal, EdgeKind::ResolverLocal, EdgeKind::HumanBranch, EdgeKind::HumanEntry,
        EdgeKind::TraceBranch, EdgeKind::TraceEntry, EdgeKind::TraceReturn, EdgeKind::TraceProjectBranch, EdgeKind::TraceProjectEntry,
        // Unknown wire variants must fail to decode, not masquerade as local edges.
    ];
    let calls = [EdgeKind::Direct, EdgeKind::DirectExternal, EdgeKind::HumanCall, EdgeKind::TraceCall, EdgeKind::TraceProjectCall];
    let mut index = make_index();
    let target = Pc(0, 0x300);
    assert!(serde_json::from_str::<EdgeKind>("\"future_kind\"").is_err());
    let edge = |source, kind| CallEdge { target, source: Pc(0, source), kind, reads: None, location: None, args: Vec::new() };
    let mut root = function(Pc(0, 0x100), "Root", vec![]);
    root.edit_joined().calls.extend(calls.into_iter().zip(0x100..).map(|(kind, source)| edge(source, kind)));
    root.edit_joined().calls.extend(non_calls.into_iter().zip(0x180..).map(|(kind, source)| edge(source, kind)));
    root.edit_machine().local_unresolved = true;
    root.edit_local().machine_returns = 1;
    root.edit_diagnostics().push("discovery diagnostic".into());
    let mut branch = function(Pc(0, 0x200), "BranchOnly", vec![]);
    branch.edit_joined().calls.push(edge(0x220, EdgeKind::StaticLocal));
    index.functions = vec![root, branch, function(target, "Target", vec![])];
    let file = tempfile::NamedTempFile::new().map_err(|e| e.to_string())?;
    index.write(file.as_file())?;
    let path = file.path().to_str().ok_or("expected UTF-8 test path")?;
    let render = |args: &[&str]| -> Result<String, String> {
        let args = ["--query-index", path].into_iter().chain(args.iter().copied());
        let (options, rest) = IndexOptions::peel(args.map(str::to_owned))?;
        assert!(rest.is_empty());
        let mut out = Vec::new();
        assert!(options.run_query(&mut out)?);
        Ok(String::from_utf8(out).expect("UTF-8 call query output"))
    };
    let default = render(&["--callees", "Root"])?;
    assert!(default.contains("10 non-call transfers") && default.contains("--include-local"), "{default}");
    assert_eq!(default.matches("continuation-reads=").count(), calls.len(), "{default}");
    assert!(!default.contains("0x180/ctx0"), "{default}");
    for diagnostic in ["not exhaustive", "machine returns: 1", "discovery diagnostic"] {
        assert!(default.contains(diagnostic), "{default}");
    }
    let expanded = render(&["--callers", "Target", "--include-local", "--callees", "Root"])?;
    let (incoming, outgoing) = expanded.split_once("Callees of").ok_or("missing outgoing query")?;
    assert_eq!(incoming.matches("continuation-reads=").count(), calls.len(), "{incoming}");
    assert!(!incoming.contains("not a call"), "{incoming}");
    for source in 0x180..0x180 + non_calls.len() {
        assert!(outgoing.lines().any(|line| line.ends_with(&format!("at {source:#x}/ctx0"))
            && line.contains("(not a call)") && !line.contains("continuation-reads=")), "{outgoing}");
    }
    assert!(!outgoing.contains("omitted"), "{outgoing}");
    let branch_only = render(&["--callees", "BranchOnly"])?;
    assert!(branch_only.contains("no recorded calls") && branch_only.contains("1 non-call transfer"), "{branch_only}");
    Ok(())
}

#[test]
fn cold_hardware_lookup_labels_spans_without_fabricating_accesses() -> Result<(), String> {
    use arch_gba::hardware::{Label, REGISTERS};

    let mut index = make_index();
    index.functions.push(function(Pc(0, 0x100), "Io", vec![
        access(0x0400_012f, 0, 32, false, Some(Pc(0, 0x104))),
        access(0x0400_0132, 0, 16, true, Some(Pc(0, 0x108))),
    ]));
    let file = tempfile::NamedTempFile::new().map_err(|e| e.to_string())?;
    index.write(file.as_file())?;
    let path = file.path().to_str().ok_or("expected UTF-8 test path")?;
    let label = |addr, width: ir_core::ast::Width| Some(Label(u32::try_from(addr).ok()?, width.bits().div_ceil(8)).to_string());
    let resolve = |name: &str| REGISTERS.iter().find(|r| r.name == name).map(|r| (r.address.into(), r.bytes.into()));
    let render = |args: &[&str]| -> Result<String, String> {
        let (options, _) = IndexOptions::peel(["--query-index", path].into_iter().chain(args.iter().copied()).map(str::to_owned))?;
        let mut out = Vec::new();
        assert!(options.run_query_with_names(&mut out, |isa| {
            assert_eq!(isa, "gba");
            Some(HardwareNames { label: &label, resolve_register: &resolve })
        })?);
        Ok(String::from_utf8(out).expect("UTF-8 hardware output"))
    };
    let touches = render(&["--who-touches", "KEYINPUT..KEYCNT"])?;
    assert!(touches.contains("KEYINPUT/KEYCNT [hardware]") && touches.contains("witness=0x104"), "{touches}");
    assert!(!touches.contains("witness=0x108") && !touches.contains("[ELF]"), "{touches}");
    let layout = render(&["--global-struct", "KEYINPUT..=KEYCNT", "--writes-only"])?;
    assert!(layout.contains("KEYCNT [hardware]") && layout.contains("witness=0x108"), "{layout}");
    assert!(!layout.contains("witness=0x104"), "{layout}");
    let missing = render(&["--who-touches", "KEYINPUT", "--writes-only"])?;
    assert!(missing.contains("no matching observed access") && !missing.contains("witness="), "{missing}");
    let top = render(&["--top-globals", "1"])?;
    assert!(top.contains("KEYINPUT/KEYCNT [hardware]") && !top.contains("[ELF]"), "{top}");
    index.functions[0].edit_local().accesses.extend([
        access(0x0400_0130, 0, 16, false, None),
        Access { cell:true, cell_width:Some(32), ..access(0x0400_0130,0,8,false,None) },
    ]);
    let mut buffer = Vec::new();
    index.query_with_options("--top-globals",Some("8"),&mut buffer,None,Some(HardwareNames {label:&label,resolve_register:&resolve}),QueryOptions::default())?;
    let ranked = String::from_utf8(buffer).expect("UTF-8");
    assert!(ranked.lines().any(|r| r.contains("cell storage") && r.contains("KEYINPUT [hardware]")), "{ranked}");
    Ok(())
}

#[test]
fn optional_via_call_evidence_never_blocks_publication() -> Result<(), String> {
    // Two fields with three delegated witnesses each, in witness order.
    let witness = |offset: i64, leaf: u32| DelegatedAccess {
        access: Access {
            base: 0x0300_5d8c, offset, width: 8, address_bits: 32,
            cell: true, cell_width: Some(32), ..Access::default()
        },
        block: 0,
        callee: Pc(0, 0x1000),
        leaf: Pc(0, 0x1000),
        leaf_site: (0, leaf),
        leaf_source: None,
        leaf_field: None, tail: Vec::new(),
    };
    let witnesses: Vec<_> = (0..3).flat_map(|n| [witness(4, n), witness(8, n)]).collect();
    let base = {
        let mut fixture = PublishedSummary::fixture();
        *fixture.edit_call_facts() = trace::CallFacts { direct: vec![(0,Pc(0,0x1000),None)], ..Default::default() };
        fixture.edit_joined().transitive_globals = GlobalFootprint { reads: vec![GlobalSpan::UnknownGlobal], writes: Vec::new() };
        fixture.edit_identity().entry = Pc(0, 0x2000);
        fixture.edit_identity().blocks = 1;
        fixture.edit_local().delegated_accesses = witnesses.clone();
        fixture
    };
    let bytes = |delegated_accesses: &[DelegatedAccess]| record_bytes(&{
        let mut fixture = base.clone();
        fixture.edit_local().delegated_accesses = delegated_accesses.to_vec();
        *fixture.edit_delegation_truncated() = true;
        fixture
    }).expect("serializable");
    let published = |summary: PublishedSummary| -> Result<PublishedSummary, String> {
        // The delegating callee is also the leaf of every witness.
        let callee = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x1000);
            fixture.edit_identity().blocks = 1;
            fixture.edit_identity().ops = 3;
            fixture
        };
        let index = Index { functions: vec![callee, summary], ..make_index() };
        let read = Index::read(wire(&index).as_slice())?;
        // The census sees exactly the published rows.
        assert_eq!(read.functions, index.fitted().functions);
        read.functions.last().cloned().ok_or_else(|| "missing function row".into())
    };
    // Two per field fit at the exact record limit. No note competes for space.
    let padding = MAX_RECORD_BYTES - 1 - bytes(&witnesses[..4]);
    let row = published({
        let mut fixture = base.clone();
        fixture.edit_identity().name = "n".repeat(padding);
        fixture
    })?;
    assert_eq!(row.local().delegated_accesses, witnesses[..4]);
    assert!(row.delegation_truncated() && row.diagnostics().is_empty());
    // The marker is required even if no witnesses fit.
    let bare = bytes(&[]);
    let summary = {
        let mut fixture = base.clone();
        fixture.edit_identity().name = "n".repeat(MAX_RECORD_BYTES - 1 - bare);
        fixture
    };
    let callee = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = Pc(0, 0x1000);
        fixture.edit_identity().blocks = 1;
        fixture.edit_identity().ops = 3;
        fixture
    };
    let index = Index { functions: vec![callee, summary.clone()], ..make_index() };
    let text = String::from_utf8(wire(&index)).expect("UTF-8 index records");
    let end = text.lines().last().expect("trailer");
    assert!(!end.contains("delegation_truncated"), "{end}");
    let forged = text.replace("\"functions\":2}", "\"functions\":2,\"delegation_truncated\":[]}");
    assert!(Index::read(forged.as_bytes()).expect_err("trailer field").contains("unknown field"));
    let row = published(summary)?;
    assert!(row.local().delegated_accesses.is_empty() && row.diagnostics().is_empty());
    assert!(row.delegation_truncated());
    // A row that fits is published unchanged.
    assert_eq!(published(base.clone())?, base);
    Ok(())
}

#[test]
fn optional_flow_diagnostics_never_evict_parameter_fields() {
    let mut f = function(Pc(0, 0x100), "", vec![]);
    f.edit_local().param_fields.push(ParamField { site:(0,0), register:0, offset:2, width:16, write:false,
        arithmetic:Default::default(), source:None, type_hint:None, guarded:false, guards:Vec::new() });
    let site = IndirectRecord { block: Some(0), source: Some(f.entry), kind: SiteKind::ComputedCall,
        origin: SiteOrigin::Unclassified, completeness: Completeness::Open, location: None,
        reason: None, targets: vec![], evidence: Default::default() };
    let loss = FlowLoss::limited(&site, f.entry, crate::BudgetKind::Work);
    f.edit_joined().flow_losses.push(loss.clone());
    f.edit_identity().name = "x".repeat(MAX_RECORD_BYTES - 1 - record_bytes(&f).expect("row"));
    f.edit_diagnostics().push("factory-reject bb0 fresh escape".into());
    let required = RequiredSlots::default();
    let fitted = fit_record(&f, &required);
    assert_eq!(fitted.joined().flow_losses, [loss]);
    assert_eq!(fitted.local().param_fields, f.local().param_fields);
    drop(fitted);
    f.edit_identity().name.push('x');
    let fitted = fit_record(&f, &required);
    assert!(fitted.diagnostics().is_empty() && fitted.joined().flow_losses.is_empty());
    assert!(!fitted.local().param_fields_truncated);
    assert_eq!(fitted.local().param_fields, f.local().param_fields);
}

#[test]
fn arbitrary_prose_cannot_truncate_semantic_fields() {
    let mut row = function(Pc(0, 0x100), "", vec![]);
    row.edit_local().param_fields.push(ParamField { site:(0,0), register:0, offset:2, width:16, write:false,
        arithmetic:Default::default(), source:None, type_hint:None, guarded:false, guards:Vec::new() });
    row.edit_identity().name = "x".repeat(MAX_RECORD_BYTES - 1 - record_bytes(&row).expect("row"));
    let expected = row.clone();
    row.edit_component_diagnostics().push("ordinary component note".into());
    row.add_publication_note("ordinary publication note".into());
    assert_eq!(*fit_record(&row, &RequiredSlots::default()), expected);
}

#[test]
fn capped_call_arguments_remain_marked_after_index_round_trip() -> Result<(), String> {
    let mut index = make_index();
    let target = Pc(0, 0x200);
    let mut caller = function(Pc(0, 0x100), "caller", vec![]);
    let mut edge = CallEdge { target, source: caller.entry, kind: EdgeKind::Direct, location: None, reads: None, args: Vec::new() };
    caller.edit_joined().calls.push(edge.clone());
    caller.edit_local().call_args_truncated = true;
    caller.edit_diagnostics().push(String::new());
    let bare = record_bytes(&caller).expect("serializable row");
    caller.edit_diagnostics()[0] = "x".repeat(MAX_RECORD_BYTES - 1 - bare);
    caller.edit_local().call_args_truncated = false;
    edge.args = (0..4).map(|register| CallSiteArg { register, value: CallArgValue::Const { v: 0xffff_ffff } }).collect();
    caller.edit_joined().calls[0] = edge;
    let mut with_notes = caller.clone();
    with_notes.edit_diagnostics()[0].truncate(MAX_RECORD_BYTES - 1 - bare - 1024);
    for prefix in ["return-site-encoding", "return-reject", "stack-reject", "factory-reject"] {
        with_notes.edit_diagnostics().push(format!("{prefix} {}", "x".repeat(1024)));
    }
    let fitted = fit_record(&with_notes, &RequiredSlots::default());
    assert!(!fitted.local().call_args_truncated);
    assert_eq!(fitted.joined().calls, caller.joined().calls);
    assert_eq!(fitted.diagnostics(), &with_notes.diagnostics()[..1]);
    // A large note alone cannot truncate arguments. Force semantic overflow
    // with required identity bytes for the truncation round trip.
    assert_eq!(fit_record(&caller, &RequiredSlots::default()).joined().calls, caller.joined().calls);
    caller.edit_diagnostics().clear();
    let padding = MAX_RECORD_BYTES - record_bytes(&caller).expect("row");
    caller.edit_identity().name.push_str(&"x".repeat(padding));
    index.functions = vec![caller, function(target, "destination", vec![])];
    let decoded = Index::read(wire(&index).as_slice())?;
    assert!(decoded.functions[0].local().call_args_truncated && decoded.functions[0].joined().calls[0].args.is_empty());
    let found = query_json(&decoded, "--call-sites", "destination", WitnessOptions::default())?;
    assert_eq!(found["call_args_truncated"], true);
    assert_eq!(found["call_sites"][0]["call_args_truncated"], true);
    assert!(query(&decoded, "--call-sites", Some("destination"))?.contains("call arguments truncated in caller"));
    assert_eq!(query_json(&decoded, "--xrefs", "destination", WitnessOptions::default())?["call_args_truncated_functions"], 1);
    assert!(query(&decoded, "--xrefs", Some("destination"))?.contains("functions omitted call arguments"));

    let mut invalid = make_index();
    invalid.functions.push({
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().name = "no-call".into();
        fixture
    });
    let text = String::from_utf8(wire(&invalid)).expect("UTF-8");
    let bad = text.replacen("\"local\":{}", "\"local\":{\"call_args_truncated\":true}", 1);
    assert!(Index::read(bad.as_bytes()).expect_err("no direct calls").contains("argument truncation"));
    Ok(())
}

#[test]
fn delegation_truncation_is_typed_and_counted() -> Result<(), String> {
    let mut index = delegation_fixture();
    *index.functions[0].edit_delegation_truncated() = true;
    let bytes = wire(&index);
    assert!(std::str::from_utf8(&bytes).expect("UTF-8").contains("\"delegation_truncated\":true"));
    let cold = Index::read(Cursor::new(&bytes))?;
    assert!(cold.functions[0].delegation_truncated() && !cold.functions[1].delegation_truncated());
    assert!(query(&cold, "--stats", None)?.contains("delegation-truncated functions: 1"));
    let mut notes_only = delegation_fixture();
    notes_only.functions[1].edit_diagnostics().push(format!("{VIA_CALL_TRUNCATED}: walk budget"));
    let decoded = Index::read(wire(&notes_only).as_slice())?;
    assert_eq!(decoded.functions,notes_only.fitted().functions);
    let notes_only = decoded;
    assert!(!notes_only.functions[0].delegation_truncated() && !notes_only.functions[1].delegation_truncated());
    assert!(query(&notes_only, "--stats", None)?.contains("delegation-truncated functions: 0"));
    assert!(query(&delegation_fixture(), "--stats", None)?.contains("delegation-truncated functions: 0"));
    Ok(())
}

#[test]
fn top_globals_lists_a_pointer_cell_once_with_storage_and_pointee() -> Result<(), String> {
    let mut index = delegation_fixture();
    // Two loads of the cell's own storage, besides the pointee field reads, and
    // one strided element at 0x508 of a table that starts at the cell's address.
    index.functions[1].edit_local().accesses = vec![
        access(0x500, 0, 32, false, Some(Pc(0, 0x204))), access(0x500, 0, 32, false, None),
        Access { stride: 8, bounds: Some((1, 1)), ..access(0x500, 0, 32, false, Some(Pc(0, 0x208))) },
    ];
    index.objects.push(object(0x700, 2, "Counter"));
    index.functions[2].edit_local().accesses = vec![access(0x700, 0, 16, true, Some(Pc(1, 0x308)))];
    let top = query(&index, "--top-globals", Some("3"))?;
    let rows: Vec<_> = top.lines().filter(|line| line.starts_with("  R")).collect();
    assert_eq!(rows.len(), 3, "{top}");
    assert!(rows[0].starts_with("  R3 W0 (2 functions); via_call R3 W1 (1 callers) pointer-cell 0x500"), "{top}");
    assert!(top.contains("    pointee R1 W0; via_call R3 W1\n"), "{top}");
    // The storage row keeps its own ELF label; the strided element is not cell storage.
    assert!(top.contains("    cell storage R2 W0 (1 functions) global 0x500 Pointer [ELF]"), "{top}");
    assert!(rows.iter().any(|row| row.starts_with("  R1 W0 (1 functions) global 0x500")), "{top}");
    assert!(rows.iter().any(|row| row.contains("global 0x700 Counter [ELF]")), "{top}");
    assert_eq!(rows.iter().filter(|row| row.contains("pointer-cell 0x500")).count(), 1, "one row per object: {top}");
    // Relabel the adjacent direct fields as one ELF object that contains, but
    // is larger than, the cell. The neighboring store must stay on the global.
    index.objects.retain(|o| o.base != 0x500);
    index.objects.push(object(0x4fc, 16, "Cluster"));
    index.functions[1].edit_local().accesses.push(access(0x4fc, 0, 32, true, None));
    let ranked = query(&index, "--top-globals", Some("8"))?;
    assert!(ranked.lines().any(|row| row.starts_with("  R3 W0") && row.contains("pointer-cell 0x500")), "{ranked}");
    assert!(ranked.lines().any(|row| row.starts_with("  R") && row.contains("W1") && row.contains("global 0x4fc")), "{ranked}");
    let mut overlapping = make_index();
    overlapping.functions = vec![function(Pc(1,0x100), "reader", vec![
        Access { cell:true, cell_width:Some(64), ..access(0x500,0,8,false,None) },
        Access { cell:true, cell_width:Some(16), ..access(0x504,0,8,false,None) },
        access(0x504,0,32,true,None),
    ])];
    let rows = query(&overlapping, "--top-globals", Some("8"))?;
    assert!(rows.lines().any(|r| r.starts_with("  R1 W1") && r.contains("pointer-cell 0x500")), "{rows}");
    Ok(())
}

#[test]
fn find_function_and_failures_read_only_the_snapshot() -> Result<(), String> {
    let mut index = delegation_fixture();
    let budget = "SCC analysis: field closure exceeds analysis relation budget";
    for (pc, name) in [(0x400, "Broken"), (0x480, "Shattered")] {
        index.functions.push({
            let mut fixture = function(Pc(0, pc), name, Vec::new());
            fixture.fixture_failure(budget.into());
            fixture
        });
    }
    index.functions[0].edit_local().inputs = vec![0];
    index.functions[0].edit_local().input_types = BTreeMap::from([(0, PortType {
        scalar: PortScalar::Pointer, ..Default::default() })]);
    index.functions[0].edit_transfers().preserved = vec![4];
    index.functions[0].edit_machine().effects.unknown_write = true;
    index.functions[0].edit_joined().calls[0].reads = Some(vec![0]);
    index.functions[0].edit_local().accesses.push(access(0x900, 2, 16, false, None));
    index.objects.push(object(0x900, 8, "sRelayState"));
    let cold = Index::read(Cursor::new(&wire(&index)))?;

    let found = query(&cold, "--find", Some("rElAy"))?;
    assert!(found.contains("1 functions, 1 objects"), "{found}");
    assert!(found.contains("function Relay@0x200/ctx0 [analyzed]"), "{found}");
    assert!(found.contains("object 0x900+0x8 sRelayState [ELF]"), "{found}");
    assert!(!found.contains("Caller"), "{found}");
    let none = query(&cold, "--find", Some("absent"))?;
    assert!(none.contains("0 functions, 0 objects"), "{none}");

    let caller = query(&cold, "--function", Some("Caller"))?;
    for line in [
        "Function Caller@0x100/ctx0 [analyzed, calls 1, unknown-write]",
        "inputs: r0: ptr", "preserved [r4]; must-write []", "effects: unknown-write",
        "local accesses (2):", "R pointer-cell 0x500 (Pointer+0x0):bv32 +0x2 bv16 @0x104/ctx0",
        "R global 0x902 (sRelayState+0x2) bv16",
        "delegated accesses (via_call; callee sites, not local operations) (5):",
        "via Relay@0x200/ctx0 leaf Leaf@0x300/ctx1 @0x304/ctx1 (call @0x110/ctx0)",
        "direct (proved) -> Relay@0x200/ctx0 at 0x110/ctx0 continuation-reads=[1 regs]",
    ] {
        assert!(caller.contains(line), "missing {line:?}:\n{caller}");
    }
    let mut caller_v = Vec::new();
    cold.query_with_options("--function", Some("Caller"), &mut caller_v, None, None,
        crate::query::QueryOptions { verbose: true, ..Default::default() })?;
    let caller_v = String::from_utf8(caller_v).map_err(|e| e.to_string())?;
    for line in [
        "inputs [r0] {r0: ptr}",
        "direct (proved) -> Relay@0x200/ctx0 at 0x110/ctx0 continuation-reads=[r0]",
    ] {
        assert!(caller_v.contains(line), "missing verbose {line:?}:\n{caller_v}");
    }
    let broken = query(&cold, "--function", Some("0x400/ctx0"))?;
    assert!(broken.contains("Function Broken@0x400/ctx0 [failed, unresolved-local, unknown-call, unknown-read, unknown-write]")
        && broken.contains("failure: SCC analysis: field closure"), "{broken}");
    assert!(query(&cold, "--function", Some("NoSuchFunction")).is_err());

    let failures = query(&cold, "--failures", None)?;
    assert!(failures.contains("Failed functions: 2 failed, 0 unsupported, 0 skipped_by_budget (2 of 5 in 1 reasons)"), "{failures}");
    assert!(failures.contains("  2 x [failed] SCC analysis: field closure exceeds analysis relation budget"), "{failures}");
    assert!(failures.contains("    Broken@0x400/ctx0\n    Shattered@0x480/ctx0"), "{failures}");
    assert!(query(&cold, "--failures", Some("x")).is_err());
    Ok(())
}

#[test]
fn mips_find_ids_round_trip_to_exact_indexed_addresses() -> Result<(), String> {
    let mut index = make_index();
    index.header.semantic_contract.isa = "mips".into();
    index.header.semantic_contract.abi = "o32".into();
    let short = function(Pc(0, 0x8000_0000), "mips_short", vec![]);
    let canonical = function(Pc(0, 0xffff_ffff_8000_0000), "mips_canonical", vec![]);
    index.functions.extend([short.clone(), canonical.clone()]);
    let cold = Index::read(wire(&index).as_slice())?;
    let found = query_json(&cold, "--find", "mips_", WitnessOptions::default())?;
    let rows = found["functions"].as_array().ok_or("missing find functions")?;
    assert_eq!(rows.len(), 2, "{found}");
    for (row, expected) in rows.iter().zip([short, canonical]) {
        let id = row["id"].as_str().ok_or("missing find ID")?;
        let entry = query_json(&cold, "--function", id, WitnessOptions::default())?;
        assert_eq!(entry["function"], serde_json::to_value(expected).map_err(|e| e.to_string())?, "{id}");
    }
    let canonical = query(&cold, "--function", Some("mips_canonical@0x80000000/ctx0"))?;
    assert!(canonical.contains("mips_canonical@0xffffffff80000000/ctx0"), "{canonical}");
    Ok(())
}

#[test]
fn site_inventory_stats_fall_back_to_edges_for_uninventoried_functions() -> Result<(), String> {
    let mut index = make_index();
    let mut uninventoried = function(Pc(0, 0x200), "uninventoried", vec![]);
    uninventoried.edit_joined().calls = vec![CallEdge {
        target: Pc(0, 0x300), source: Pc(0, 0x204), kind: EdgeKind::IndirectField,
        location: Some(0x3020), reads: None, args: Vec::new(),
    }];
    index.functions.push(uninventoried.clone());
    let text = String::from_utf8(wire(&index)).expect("UTF-8");
    let cold = Index::read(text.as_bytes())?;
    assert_eq!(cold.functions[0], uninventoried);
    let stats = query(&cold, "--stats", None)?;
    assert!(stats.contains("indirect call edges (sites):") && stats.contains("field 1 (1)"), "{stats}");
    let bad = text.replace("indirect:field", "third_party_kind");
    let error = Index::read(bad.as_bytes()).expect_err("unknown edge kind should fail closed");
    assert!(error.contains("index line 2") && error.contains("unknown variant `third_party_kind`"), "{error}");

    let mut caller = function(Pc(0, 0x100), "caller", vec![]);
    caller.edit_identity().blocks = 2;
    caller.edit_joined().indirect_sites = Some(vec![
        IndirectRecord { block: Some(0), source: Some(Pc(0, 0x100)), kind: SiteKind::TrampolineCall,
            origin: SiteOrigin::Field, completeness: Completeness::Open, location: Some(0x3020),
            reason: Some(IndirectReason::NoAdmittedStoredCodePointers), targets: Vec::new(), evidence: Default::default() },
        IndirectRecord { block: Some(1), source: None, kind: SiteKind::IndirectJump,
            origin: SiteOrigin::Unclassified, completeness: Completeness::Exhaustive, location: None,
            reason: None, targets: vec![Pc(0, 0x104)], evidence: Default::default() },
    ]);
    index.functions.push(caller);
    let cold = Index::read(wire(&index).as_slice())?;
    let stats = query(&cold, "--stats", None)?;
    assert!(stats.contains("indirect sites: 2 (closed 1, partially evidenced 0, open 1)"), "{stats}");
    assert!(stats.contains("trampoline calls 1, jumps 1; source PC unavailable 1"), "{stats}");
    assert!(stats.contains("1 additional sites have legacy edge evidence"), "{stats}");
    let sites = query(&cold, "--indirect-sites", Some("caller"))?;
    assert!(sites.contains("Field Open targets=0 from 0x3020"), "{sites}");
    assert!(sites.contains("bb1 no_pc IndirectJump Unclassified Exhaustive targets=1"), "{sites}");
    Ok(())
}

#[test]
fn sourced_initializer_calls_keep_abi_conditions_in_both_directions_and_stats() -> Result<(), String> {
    let mut index = make_index();
    let target = Pc(1, 0x300);
    let mut caller = function(Pc(1, 0x100), "reader", vec![]);
    caller.edit_joined().calls.push(CallEdge {
        target, source: Pc(1, 0x102), kind: EdgeKind::IndirectInitialData, reads: None,
        location: Some(0x3000), args: Vec::new(),
    });
    caller.edit_joined().indirect_sites = Some(vec![IndirectRecord {
        block: Some(0), source: Some(Pc(1, 0x102)), kind: SiteKind::TrampolineCall, origin: SiteOrigin::Field,
        completeness: Completeness::Corroborated, location: Some(0x3000), reason: None, targets: vec![target],
        evidence: IndirectEvidence {
            conditions: CodePtrConditions { initial_data_section: true, open_call_preservation: true, stack_frame: true, ..Default::default() },
            ..Default::default()
        },
    }]);
    index.functions.extend([caller, function(target, "callback", vec![])]);
    for (flag, target) in [("--callees", "reader"), ("--callers", "callback")] {
        let text = query(&index, flag, Some(target))?;
        assert!(text.contains("indirect:initial_data") && text.contains("stack frame") && text.contains("open-call preservation"), "{text}");
    }
    let tables = query(&index, "--indirect-tables", None)?;
    assert!(tables.contains("initial_data") && tables.contains("ABI-conditional (open-call preservation, stack frame)"), "{tables}");
    let stats = query(&index, "--stats", None)?;
    assert!(stats.contains("ABI-conditional: 1 edges, 1 sites"), "{stats}");
    Ok(())
}

#[test]
fn field_writer_witnesses_round_trip_and_render_without_inventing_a_source() -> Result<(), String> {
    let mut index = make_index();
    let mut caller = function(Pc(1, 0x100), "reader", vec![]);
    let writer = FieldWriter {
        function: Pc(1, 0x200), source: None, block: 1, instruction: 2, base: 0x3000, stride: 40,
        count: Some(5), target: Pc(1, 0x300), parameter: Some(0), conditions: CodePtrConditions { stack_frame: true, ..Default::default() },
    };
    caller.edit_joined().indirect_sites = Some(vec![IndirectRecord {
        block: Some(0), source: Some(caller.entry), kind: SiteKind::TrampolineCall, origin: SiteOrigin::Field,
        completeness: Completeness::Corroborated, location: Some(0x3000), reason: None, targets: vec![writer.target],
        evidence: IndirectEvidence {
            conditions: CodePtrConditions { open_call_preservation: true, ..Default::default() },
            writers: vec![writer], scan_incomplete: true, ..Default::default()
        },
    }]);
    index.functions.push(caller);
    let cold = Index::read(wire(&index).as_slice())?;
    assert_eq!(cold.functions, index.functions);
    let sites = query(&cold, "--indirect-sites", Some("reader"))?;
    assert!(sites.contains("Field Corroborated") && sites.contains("ABI-conditional (open-call preservation)"), "{sites}");
    assert!(sites.contains("bb1.2 at no_pc writing 0x3000 stride=40B from caller-supplied"), "{sites}");
    assert!(sites.contains("writer witnesses shown: 1 of 1 retained (scan incomplete)"), "{sites}");
    Ok(())
}

/// A slot site keeps its dispatch slot across a round trip, renders it with
/// each writer's table.
#[test]
fn dispatch_slots_round_trip_and_render() -> Result<(), String> {
    let mut index = make_index();
    let mut caller = function(Pc(1, 0x100), "dispatch", vec![]);
    let writer = FieldWriter {
        function: Pc(1, 0x200), source: None, block: 1, instruction: 0, base: 0x3030, stride: 0,
        count: Some(1), target: Pc(1, 0x300), parameter: None, conditions: CodePtrConditions::default(),
    };
    caller.edit_joined().indirect_sites = Some(vec![IndirectRecord {
        block: Some(0), source: Some(caller.entry), kind: SiteKind::ComputedCall, origin: SiteOrigin::TableRun,
        completeness: Completeness::Corroborated, location: None, reason: None, targets: vec![writer.target],
        evidence: IndirectEvidence { writers: vec![writer], slot: Some(DispatchSlot { offset: 0x30, vptr: Some(-8) }), ..Default::default() },
    }]);
    index.functions.push(caller);
    let bytes = wire(&index);
    let cold = Index::read(bytes.as_slice())?;
    assert_eq!(cold.functions, index.functions);
    let sites = query(&cold, "--indirect-sites", Some("dispatch"))?;
    assert!(sites.contains("TableRun Corroborated targets=1 slot=+0x30 vptr=-0x8"), "{sites}");
    assert!(sites.contains("slot candidate 0x300/ctx1 from table 0x3000 stored by") && sites.contains("read at slot 0x3030"), "{sites}");
    Ok(())
}

#[test]
fn unsourced_call_sites_are_queryable_without_a_synthetic_pc() -> Result<(), String> {
    let caller_pc = Pc(0, 0x100);
    let target = Pc(0, 0x200);
    let trampoline = Pc(1, 0x200);
    let local = Pc(0, 0x300);
    let source = Pc(0, 0x104);
    let row = |block, source, kind, origin, completeness, target| IndirectRecord {
        block: Some(block), source, kind, origin, completeness, targets: vec![target],
        location: None, reason: None, evidence: IndirectEvidence {
            conditions: CodePtrConditions {
                open_call_preservation: target == trampoline, initial_data_section: target == trampoline, ..Default::default()
            },
            ..Default::default()
        },
    };
    let mut index = make_index();
    index.functions.push({
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = caller_pc;
        fixture.edit_identity().name = "Caller".into();
        fixture.edit_identity().blocks = 4;
        fixture.edit_joined().transitive_globals = GlobalFootprint::unknown();
        fixture.edit_joined().calls = vec![CallEdge {
            target, source, kind: EdgeKind::IndirectConstant, reads: None, location: None, args: Vec::new(),
        }];
        fixture.edit_joined().indirect_sites = Some(vec![
            row(0, None, SiteKind::ComputedCall, SiteOrigin::Constant, Completeness::Exhaustive, target),
            row(1, Some(source), SiteKind::ComputedCall, SiteOrigin::Constant, Completeness::Exhaustive, target),
            row(2, None, SiteKind::TrampolineCall, SiteOrigin::Param, Completeness::Corroborated, trampoline),
            row(3, None, SiteKind::IndirectJump, SiteOrigin::Constant, Completeness::Exhaustive, local),
        ]);
        fixture
    });
    let cold = Index::read(wire(&index).as_slice())?;
    let incoming = query(&cold, "--callers", Some("0x200/ctx0"))?;
    assert_eq!(incoming.matches("via ").count(), 2, "{incoming}");
    assert!(incoming.contains("ComputedCall Constant Exhaustive at no_pc bb0"), "{incoming}");
    let trampoline = query(&cold, "--callers", Some("0x200/ctx1"))?;
    assert!(trampoline.contains("TrampolineCall Param Corroborated ABI-conditional initial_data_section_not_exhaustive"), "{trampoline}");
    assert!(trampoline.contains("at no_pc bb2"), "{trampoline}");
    assert!(!trampoline.contains("no recorded callers"), "{trampoline}");
    let outgoing = query(&cold, "--callees", Some("Caller"))?;
    assert_eq!(outgoing.matches(" -> ").count(), 3, "{outgoing}");
    assert!(outgoing.contains("ComputedCall Constant Exhaustive -> 0x200/ctx0 at no_pc bb0"), "{outgoing}");
    assert!(outgoing.contains("initial_data_section_not_exhaustive (candidate from writable initial data section) -> 0x200/ctx1 at no_pc bb2"), "{outgoing}");
    assert!(!outgoing.contains("0x300"), "{outgoing}");
    assert!(query(&cold, "--callers", Some("0x300")).is_err());
    let refs = query_json(&cold, "--xrefs", "0x200/ctx1", WitnessOptions::default())?;
    let refs = refs["references"].as_array().expect("references");
    assert_eq!(refs.len(), 1);
    assert_eq!(refs[0]["kind"], "indirect_call_target");
    assert!(refs[0]["source"].is_null());
    Ok(())
}

#[test]
fn xrefs_and_refs_from_preserve_strided_accesses_and_warn_about_truncation() -> Result<(), String> {
    let mut index = make_index();
    let mut row = function(Pc(0, 0x100), "tables", Vec::new());
    row.edit_local().accesses = vec![
        Access { base: 0x4000, offset: 2, stride: 8, width: 16, address_bits: 32, bounds: Some((1, 3)),
            source: Some(Pc(0, 0x104)), ..Default::default() },
        Access { base: 0x5000, offset: 4, stride: -8, width: 8, address_bits: 32,
            source: Some(Pc(0, 0x108)), ..Default::default() },
        Access { base: 0xffff_fffe, stride: 4, width: 8, address_bits: 32, bounds: Some((0, 3)),
            ..Default::default() },
    ];
    row.edit_local().data_refs_truncated = true;
    index.functions.push(row);
    for (point, count) in [("0x4002", 0), ("0x400b", 1), ("0x400d", 0), ("0x401a", 1), ("0x5004", 1),
        ("0x500c", 1), ("0x4ffc", 1), ("0x500d", 0),
        ("0xfffffffe", 1), ("0x2", 1), ("0x6", 1), ("0x3", 0), ("0xe", 0)] {
        let json = query_json(&index, "--xrefs", point, WitnessOptions::default())?;
        assert_eq!(json["references"].as_array().expect("references").len(), count, "{point}");
        assert_eq!(json["truncated_functions"], 1);
    }
    let refs = query_json(&index, "--refs-from", "tables", WitnessOptions::default())?;
    assert_eq!(refs["references"][0]["address"], 0x4002);
    assert_eq!(refs["references"][0]["references"][0]["stride"], 8);
    assert_eq!(refs["references"][0]["references"][0]["bounds"], serde_json::json!([1, 3]));
    assert_eq!(refs["references"][1]["address"], 0x5004);
    assert!(query(&index, "--xrefs", Some("0x400b"))?.contains("Incomplete: 1 functions"));
    let text = query(&index, "--refs-from", Some("tables"))?;
    assert!(text.contains("possible strided read (origin=0x4002, stride=8, index=1..=3)"), "{text}");
    assert!(text.contains("stride=-8, index=unbounded"), "{text}");
    assert!(query(&index, "--xrefs", Some("0x500c"))?.contains("possible strided read"));
    Ok(())
}

#[test]
fn xrefs_distinguish_direct_and_indirect_targets_from_numeric_argument_matches() -> Result<(), String> {
    let caller = Pc(0, 0x100);
    let target = Pc(0, 0x200);
    let mut f = function(caller, "caller", vec![]);
    let call = |kind, off, args| CallEdge { target, source: Pc(0, caller.1 + off), kind, args, reads: None, location: None };
    let constant = || vec![CallSiteArg { register: 0, value: CallArgValue::Const { v: target.1 } }];
    f.edit_joined().calls = vec![call(EdgeKind::Direct, 4, constant()), call(EdgeKind::IndirectConstant, 8, Vec::new()),
        call(EdgeKind::Direct, 12, constant())];
    f.edit_local().data_refs.push(DataRef { addr: target.1, source: Some(Pc(0, caller.1 + 12)) });
    let index = Index { functions: vec![f, function(target, "recipient", vec![])], ..make_index() };
    let refs = query_json(&index, "--xrefs", "recipient", WitnessOptions::default())?;
    let kinds: BTreeSet<_> = refs["references"].as_array().expect("references").iter().filter_map(|row| row["kind"].as_str()).collect();
    assert_eq!(kinds, BTreeSet::from(["call_target", "indirect_call_target", "call_argument_value", "call_argument", "operand"]));
    let refs = refs["references"].as_array().expect("references");
    assert!(refs.iter().any(|r| r["kind"] == "call_argument_value" && r["source"] == serde_json::json!([0, caller.1 + 4])));
    assert!(refs.iter().any(|r| r["kind"] == "call_argument" && r["source"] == serde_json::json!([0, caller.1 + 12])));
    let mut unindexed = index;
    unindexed.functions.pop();
    for (n, kind) in [EdgeKind::DirectExternal, EdgeKind::HumanCall, EdgeKind::StaticCall].into_iter().enumerate() {
        unindexed.functions[0].edit_joined().calls.push(call(kind, 16 + n as u64 * 4, vec![]));
    }
    let refs = query_json(&unindexed, "--xrefs", "0x200", WitnessOptions::default())?;
    let kinds: BTreeSet<_> = refs["references"].as_array().expect("references").iter().filter_map(|row| row["kind"].as_str()).collect();
    assert!(kinds.is_superset(&BTreeSet::from(["call_target", "human_call_hint", "static_call_candidate"])));
    Ok(())
}

#[test]
fn find_reports_incomplete_rtti_search_after_round_trip() -> Result<(), String> {
    let mut index = make_index();
    index.header.semantic_contract.assumptions.rtti_catalog_truncated = true;
    let index = Index::read(wire(&index).as_slice())?;
    assert_eq!(query_json(&index, "--find", "missing", WitnessOptions::default())?["rtti_truncated"], true);
    assert!(query(&index, "--find", Some("missing"))?.contains("RTTI search incomplete"));
    Ok(())
}

fn reach(index: &Index, option: &str, arg: &str, max_depth: Option<usize>, limit: Option<usize>) -> Result<String, String> {
    let mut buffer = Vec::new();
    let options = QueryOptions { witnesses: WitnessOptions { limit, ..Default::default() }, max_depth, ..Default::default() };
    index.query_with_options(option, Some(arg), &mut buffer, None, None, options)?;
    Ok(String::from_utf8(buffer).expect("UTF-8 call-graph report"))
}

/// Top calls Mid and Leaf directly (Leaf twice) and Hidden only through a
/// field; Mid calls Leaf, Deep and itself; Deep calls Leaf.
fn call_graph() -> Index {
    let pc = |n: u64| Pc(1, 0x1000 * n);
    let edge = |from: u64, at: u64, kind, target| CallEdge { target, kind, source: Pc(1, 0x1000 * from + at), reads: None, location: None, args: Vec::new() };
    let site = |completeness| IndirectRecord {
        block: Some(0), source: None, kind: SiteKind::ComputedCall, origin: SiteOrigin::Field, completeness,
        targets: vec![pc(5)], location: None, reason: None, evidence: IndirectEvidence::default(),
    };
    let mut index = make_index();
    index.objects = vec![object(0x3000, 8, "gState"), object(0x3020, 4, "gPointer")];
    let global = |offset, write| access(0x3000, offset, 32, write, None);
    index.functions = vec![
        {
            let mut fixture = function(pc(1), "Top", vec![global(0, false)]);
            fixture.edit_joined().calls = vec![edge(1, 4, EdgeKind::Direct, pc(2)), edge(1, 8, EdgeKind::Direct, pc(3)), edge(1, 12, EdgeKind::Direct, pc(3)),
                edge(1, 16, EdgeKind::IndirectField, pc(5)), edge(1, 20, EdgeKind::DirectExternal, pc(9))];
            fixture.edit_joined().indirect_sites = Some(vec![site(Completeness::Corroborated)]);
            fixture
        },
        {
            let mut fixture = function(pc(2), "Mid", vec![global(4, true)]);
            fixture.edit_joined().calls = vec![edge(2, 4, EdgeKind::Direct, pc(3)), edge(2, 8, EdgeKind::Direct, pc(4)), edge(2, 12, EdgeKind::Direct, pc(2))];
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        },
        {
            let mut fixture = function(pc(3), "Leaf", vec![Access { cell: true, cell_width: Some(32), ..access(0x3020, 8, 16, true, None) }]);
            fixture.edit_machine().effects = EffectFlags { device_write: true, host_observer: true, arch_host_observer: true, ..EffectFlags::default() };
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        },
        {
            let mut fixture = function(pc(4), "Deep", vec![]);
            fixture.edit_joined().calls = vec![edge(4, 4, EdgeKind::Direct, pc(3))];
            fixture.edit_machine().effects = EffectFlags { device_write: true, host_observer: true, arch_host_observer: true, ..EffectFlags::default() };
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        },
        {
            let mut fixture = function(pc(5), "Hidden", vec![access(0x4000, 0, 8, true, None)]);
            fixture.edit_machine().effects = EffectFlags { trap: true, unknown_write: true, ..EffectFlags::default() };
            fixture.edit_joined().indirect_sites = Some(vec![]);
            fixture
        },
    ];
    index
}

#[test]
fn call_paths_are_the_shortest_proved_direct_chains() -> Result<(), String> {
    let index = Index::read(wire(&call_graph()).as_slice())?;
    let shortest = reach(&index, "--call-paths", "Top\nLeaf", None, None)?;
    assert!(shortest.contains("shortest length 1: 1 path\n"), "{shortest}");
    // Both call sites of the one hop, ascending; the longer chain through Mid is not a shortest path.
    assert!(shortest.contains("Top@0x1000/ctx1 calls Leaf@0x3000/ctx1 at 0x1008/ctx1, 0x100c/ctx1"), "{shortest}");
    assert!(!shortest.contains("Mid"), "{shortest}");
    let two = reach(&index, "--call-paths", "Top\nDeep", None, None)?;
    assert!(two.contains("shortest length 2: 1 path") && two.contains("Mid@0x2000/ctx1 calls Deep@0x4000/ctx1 at 0x2008/ctx1"), "{two}");
    // The depth bound is a hop count: one call cannot reach Deep.
    let bounded = reach(&index, "--call-paths", "Top\nDeep", Some(1), None)?;
    assert!(bounded.contains("no such path: 2 functions are within 1 direct call of"), "{bounded}");
    assert!(bounded.contains("not a proof of unreachability"), "{bounded}");
    // A function reaches itself only around a cycle, never by the empty path.
    let cycle = reach(&index, "--call-paths", "Mid\nMid", None, None)?;
    assert!(cycle.contains("shortest length 1: 1 path") && cycle.contains("Mid@0x2000/ctx1 calls Mid@0x2000/ctx1 at 0x200c/ctx1"), "{cycle}");
    let none = reach(&index, "--call-paths", "Leaf\nLeaf", None, None)?;
    assert!(none.contains("no such path"), "{none}");
    // The indirect edge that really reaches Hidden is evidence, not a proved call.
    let hidden = reach(&index, "--call-paths", "Top\nHidden", None, None)?;
    assert!(hidden.contains("no such path: 3 functions") && hidden.contains("the target has 0 known direct callers"), "{hidden}");
    assert!(reach(&index, "--call-paths", "Top", None, None).expect_err("one endpoint").contains("FROM and TO"));
    Ok(())
}

#[test]
fn shortest_call_paths_are_counted_exactly_and_listed_in_callee_order() -> Result<(), String> {
    // Two layers of three functions between Start and End: nine shortest paths.
    let pc = |n: u64| Pc(0, 0x100 * n);
    let direct = |from: u64, targets: &[u64]| targets.iter().map(|&to| CallEdge {
        target: pc(to), kind: EdgeKind::Direct, source: Pc(0, 0x100 * from + to), reads: None, location: None, args: Vec::new(),
    }).collect::<Vec<_>>();
    let mut index = make_index();
    let node = |n: u64, targets: &[u64]| {
        let mut fixture = function(pc(n), &format!("F{n}"), vec![]);
        fixture.edit_joined().calls = direct(n, targets);
        fixture
    };
    index.functions = vec![node(1, &[2, 3, 4]), node(2, &[5, 6, 7]), node(3, &[5, 6, 7]), node(4, &[5, 6, 7]),
        node(5, &[8]), node(6, &[8]), node(7, &[8]), node(8, &[])];
    let index = Index::read(wire(&index).as_slice())?;
    let listed = reach(&index, "--call-paths", "F1\nF8", None, Some(2))?;
    assert!(listed.contains("shortest length 3: 9 paths, showing 2"), "{listed}");
    assert_eq!(listed.matches("  path ").count(), 2, "{listed}");
    let first = listed.find("F2@0x200/ctx0 calls F5@").expect("first path in callee order");
    let second = listed.find("F2@0x200/ctx0 calls F6@").expect("second path in callee order");
    assert!(first < second && !listed.contains("F3@0x300/ctx0 calls"), "{listed}");
    let all = reach(&index, "--call-paths", "F1\nF8", None, Some(100))?;
    assert_eq!(all.matches("  path ").count(), 9, "{all}");
    assert!(all.contains("shortest length 3: 9 paths\n"), "{all}");
    Ok(())
}

#[test]
fn transitive_effects_separate_the_proved_summary_from_subtree_observations() -> Result<(), String> {
    let index = Index::read(wire(&call_graph()).as_slice())?;
    let report = reach(&index, "--transitive-effects", "Top", None, None)?;
    assert!(report.contains("subtree: 3 functions reachable below it (deepest shortest path 2 calls)"), "{report}");
    // Hidden is reached only through the field: its trap, unknown write and global stay out.
    assert!(report.contains("not followed: 1 direct target without an analyzed body; 1 indirect site (closed 0, partially evidenced 1, open 0)"), "{report}");
    assert!(!report.contains("Hidden") && !report.contains("0x4000") && !report.contains("trap"), "{report}");
    assert!(report.contains("proved summary of the function (effect analysis, including every modeled callee): none flagged"), "{report}");
    // Deep has the device write only because Leaf does: Leaf alone is where it enters.
    assert!(report.contains("device-write enters in 1 function: Leaf@0x3000/ctx1\n"), "{report}");
    assert!(report.contains("direct globals: 1 (1 touched by the function itself, 0 only below it); R1 W1"), "{report}");
    assert!(report.contains("[local] 0x3000 (gState+0x0) R1 W1 in 2 functions (nearest at depth 0)"), "{report}");
    assert!(report.contains("[below] pointee of 0x3020 (gPointer+0x0) R0 W1 in 1 function (nearest at depth 1)"), "{report}");
    let shallow = reach(&index, "--transitive-effects", "Top", Some(1), None)?;
    assert!(shallow.contains("subtree: 2 functions reachable below it") && shallow.contains("depth limit 1: 1 further callee not followed"), "{shallow}");
    let leaf = reach(&index, "--transitive-effects", "Leaf", Some(4), None)?;
    assert!(leaf.contains("subtree: 0 functions reachable below it") && leaf.contains("depth limit 4 not reached"), "{leaf}");
    Ok(())
}

#[test]
fn transitive_effects_warn_about_discovery_only_unsupported_instructions() -> Result<(), String> {
    let mut index = call_graph();
    let leaf = &mut index.functions[2];
    leaf.edit_machine().local_unresolved = true;
    leaf.edit_machine().discovery_unsupported = true;
    leaf.edit_diagnostics().push("UnsupportedInstruction at 0x3008/ctx1 -> 0x3100/ctx1".into());
    let index = Index::read(wire(&index).as_slice())?;
    let report = reach(&index, "--transitive-effects", "Top", None, None)?;
    assert!(report.contains("discovery reported an unsupported instruction outside the analyzed body of 1 function: Leaf@0x3000/ctx1\n"), "{report}");
    assert!(!report.contains("an instruction the lifter does not model is in the body"), "{report}");
    // Clearing optional diagnostic prose must not change the typed classification.
    let mut stripped = index;
    stripped.functions[2].edit_diagnostics().clear();
    let stripped_report = reach(&stripped, "--transitive-effects", "Top", None, None)?;
    assert_eq!(report, stripped_report);
    Ok(())
}
#[test]
fn known_caller_arguments_rank_by_the_recorded_abi() -> Result<(), String> {
    let rows = |registers: [u16; 2]| registers.into_iter().map(|register| CallerArgument {
        register, sites: 1, value: None, constants: vec![1], constants_truncated: false, nonconstant_sites: 0,
        origins: vec![], origins_truncated: false,
    }).collect();
    let rdi = arch_common::abi::SYSV.args[0];
    let rcx = arch_common::abi::WIN64.args[0];
    let mut index = make_index();
    let row = {
        let mut fixture = function(Pc(0, 0x100), "rank", vec![]);
        fixture.edit_joined().caller_arguments = rows([rdi.0, rcx.0]);
        fixture
    };
    index.functions.push(row);
    for (abi, first, last) in [("sysv", "rdi", "rcx"), ("win64", "rcx", "rdi")] {
        index.header.semantic_contract = SemanticContract::new(&"a".repeat(40), "x86", abi, Default::default());
        let report = query(&index, "--function", Some("rank"))?;
        let section = report.split_once("known-caller arguments").expect("caller section").1;
        assert!(section.find(&format!("{first} at 1 site:")).expect(&report)
            < section.find(&format!("{last} at 1 site:")).expect(&report), "{report}");
    }
    Ok(())
}

#[test]
fn register_value_rows_are_validated_and_version_gated() -> Result<(), String> {
    let fact = |register, lo, hi| RegisterFact {
        register, bits: 32, unsigned: (lo, hi), signed: (lo as i64, hi as i64), known_zero: 0, known_one: 0,
    };
    let mut index = make_index();
    index.functions.push({
        let mut fixture = function(Pc(1, 0x100), "Values", vec![]);
        fixture.edit_local().inputs = vec![0, 1];
        fixture.edit_transfers().returns = vec![fact(0, 0, 3)];
        fixture.edit_transfers().returns_mode = Some(true);
        fixture.edit_joined().unknown_callers = true;
        fixture.edit_local().input_types = BTreeMap::from([(0, PortType { scalar: PortScalar::Pointer, ..Default::default() })]);
        fixture.edit_joined().caller_arguments = vec![
            CallerArgument {
                register: 0, sites: 4, value: None, constants: vec![0x0300_0000], constants_truncated: false, nonconstant_sites: 3,
                origins: vec![
                    ArgumentOrigin { kind: OriginKind::LoadedWord, base: 0x3020, register: 0, offset: 8, stride: 0, word: 0, bounds: None, sites: 1 },
                    ArgumentOrigin { kind: OriginKind::CallerParameter, base: 0, register: 2, offset: -4, stride: 0, word: 16, bounds: None, sites: 1 },
                    ArgumentOrigin { kind: OriginKind::GlobalElement, base: 0x3000, register: 0, offset: 0, stride: 12, word: 0, bounds: Some((0, 5)), sites: 1 },
                ],
                origins_truncated: false,
            },
            CallerArgument {
                register: 1, sites: 4, value: Some(fact(1, 2, 9)), constants: vec![2, 9], constants_truncated: false,
                nonconstant_sites: 1, origins: vec![], origins_truncated: false,
            },
        ];
        fixture.edit_joined().caller_arguments_incomplete = true;
        fixture
    });
    index.objects = vec![object(0x3000, 24, "gRows"), object(0x3020, 4, "gPointer")];
    let bytes = wire(&index);
    let text = std::str::from_utf8(&bytes).expect("UTF-8 index records");
    let cold = Index::read(Cursor::new(text))?;
    assert_eq!(cold.functions, index.functions);
    let report = query(&cold, "--function", Some("Values"))?;
    for line in [
        "return values (proved at every modeled return, only for calls whose link write establishes mode bit 1):",
        "    r0:bv32 unsigned [0x0, 0x3]\n",
        "known-caller arguments (among known direct callers only; unknown callers possible; some known callers were not analyzed",
        "    r0 at 4 sites: no joined bound; constants {0x3000000} (3 of them not one constant)\n",
        "      the word loaded from 0x3020 (gPointer+0x0) +0x8 (1 site)\n",
        "      element of 0x3000 (gRows+0x0) +0x0 stride 12 index 0..=5 (1 site)\n",
        "      the caller's entry r2 -0x4 added in the low 16 bits and sign-extended (1 site)\n",
        "    r1 at 4 sites: joined r1:bv32 unsigned [0x2, 0x9]; constants {0x2, 0x9} (1 of them not one constant)\n",
    ] {
        assert!(report.contains(line), "missing {line:?}: {report}");
    }

    let rejected = |change: &dyn Fn(&mut PublishedSummary), error: &str| {
        let mut bad = index.clone();
        change(&mut bad.functions[0]);
        let failure = bad.write(Vec::new()).expect_err("invalid register values");
        assert!(failure.contains(error), "expected {error:?}; got {failure:?}");
    };
    rejected(&|f| f.edit_transfers().returns[0].unsigned = (4, 3), "inconsistent register bounds");
    rejected(&|f| f.edit_transfers().returns[0].known_one = 1 << 40, "inconsistent register bounds");
    rejected(&|f| f.edit_transfers().returns.extend_from_within(..1), "returns are not one fact per register");
    rejected(&|f| f.edit_transfers().returns.clear(), "returns are not one fact per register");
    rejected(&|f| f.edit_joined().caller_arguments.swap(0, 1), "caller arguments are not one summary per register");
    rejected(&|f| f.edit_joined().caller_arguments[1].nonconstant_sites = 5, "inconsistent caller argument summary");
    rejected(&|f| f.edit_joined().caller_arguments[1].constants = vec![9, 2], "inconsistent caller argument summary");
    // Three exact sites cannot show four distinct constants, cut list or not.
    rejected(&|f| f.edit_joined().caller_arguments[1].constants = vec![2, 3, 4, 9], "inconsistent caller argument summary");
    rejected(&|f| (f.edit_joined().caller_arguments[1].constants, f.edit_joined().caller_arguments[1].constants_truncated) = (vec![2, 3, 4, 9], true),
        "inconsistent caller argument summary");
    // A cut list is a full one, a listed constant lies in the joined bound, and
    // origins account for no more sites than were not constant.
    rejected(&|f| f.edit_joined().caller_arguments[1].constants_truncated = true, "inconsistent caller argument summary");
    rejected(&|f| f.edit_joined().caller_arguments[1].constants = vec![2, 10], "inconsistent caller argument summary");
    rejected(&|f| f.edit_joined().caller_arguments[0].origins[0].sites = 3, "inconsistent caller argument summary");
    rejected(&|f| f.edit_joined().caller_arguments[0].origins[1].word = 64, "inconsistent caller argument summary");
    // An exact site with no constant listed, a cut list that kept every constant,
    // and a constant outside the signed bound alone.
    rejected(&|f| f.edit_joined().caller_arguments[1].constants.clear(), "inconsistent caller argument summary");
    rejected(&|f| {
        let argument = &mut f.edit_joined().caller_arguments[1];
        (argument.sites, argument.nonconstant_sites, argument.value) = (16, 0, None);
        (argument.constants, argument.constants_truncated) = ((0..16).collect(), true);
    }, "inconsistent caller argument summary");
    rejected(&|f| {
        let fact = RegisterFact { register: 1, bits: 8, unsigned: (0, 255), signed: (-2, 1), known_zero: 0, known_one: 0 };
        (f.edit_joined().caller_arguments[1].value, f.edit_joined().caller_arguments[1].constants) = (Some(fact), vec![1, 2]);
    }, "inconsistent caller argument summary");
    // Bounds that are each well formed but share no value.
    rejected(&|f| (f.edit_transfers().returns[0].unsigned, f.edit_transfers().returns[0].signed) = ((0, 0), (1, 1)), "register bounds admit no value");
    rejected(&|f| (f.edit_transfers().returns[0].known_one, f.edit_transfers().returns[0].known_zero) = (4, 0), "register bounds admit no value");
    rejected(&|f| f.edit_transfers().returns[0].signed = (0, 1 << 31), "inconsistent register bounds");
    rejected(&|f| f.edit_joined().caller_arguments[0].origins[2].bounds = Some((6, 5)), "inconsistent caller argument summary");
    rejected(&|f| f.edit_joined().caller_arguments[0].origins.swap(0, 1), "inconsistent caller argument summary");
    rejected(&|f| f.edit_joined().caller_arguments[0].value = Some(fact(1, 0, 1)), "inconsistent caller argument summary");
    rejected(&|f| f.fixture_failure("lift failed".into()), "a failed function certifies none");
    Ok(())
}

#[test]
fn register_facts_have_a_witness_exactly_when_their_bounds_meet() {
    let fact = |bits, unsigned, signed, known_zero, known_one| RegisterFact { register: 0, bits, unsigned, signed, known_zero, known_one };
    // Every value of the range checked against the fixed bits, for each small case.
    for bits in [3u16, 5] {
        let mask = (1u64 << bits) - 1;
        let sign = 1i64 << (bits - 1);
        let signed = |value: u64| if value & sign as u64 != 0 { value as i64 - (1 << bits) } else { value as i64 };
        for lo in 0..=mask { for hi in lo..=mask { for zero in 0..=mask { for one in 0..=mask {
            if zero & one != 0 { continue; }
            for (slo, shi) in [(-sign, sign - 1), (-sign, -1), (0, sign - 1), (-2, 1)] {
                let exists = (lo..=hi).any(|v| v & zero == 0 && v & one == one && (slo..=shi).contains(&signed(v)));
                let checked = fact(bits, (lo, hi), (slo, shi), zero, one).validate();
                assert_eq!(checked.is_ok(), exists, "bits {bits} [{lo}, {hi}] signed [{slo}, {shi}] zero {zero:#b} one {one:#b}: {checked:?}");
            }
        }}}}
    }
    // The widest register: the carry search and the display mask stay in range.
    let wide = fact(64, (0, 1 << 63), (i64::MIN, 0), (1 << 63) - 1, 0);
    assert_eq!(wide.validate(), Ok(()));
    let mut index = make_index();
    index.functions.push({
        let mut fixture = function(Pc(0, 0x100), "Wide", vec![]);
        fixture.edit_transfers().returns = vec![wide];
        fixture
    });
    let report = query(&index, "--function", Some("Wide")).expect("wide fact renders");
    assert!(report.contains("r0:bv64 unsigned [0x0, 0x8000000000000000] signed [-9223372036854775808, 0] known-zero 0x7fffffffffffffff known-one 0x0"), "{report}");
    assert!(fact(64, (1, u64::MAX), (i64::MIN, i64::MAX), u64::MAX, 0).validate().is_err());
}

/// Bytes, then an I/O failure where the stream should have ended.
struct Failing<'a>(&'a [u8]);

impl std::io::Read for Failing<'_> {
    fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
        unreachable!("the index reader frames lines through BufRead")
    }
}

impl BufRead for Failing<'_> {
    fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
        if self.0.is_empty() { Err(std::io::Error::other("stream broke")) } else { Ok(self.0) }
    }

    fn consume(&mut self, count: usize) {
        self.0 = &self.0[count..];
    }
}

#[test]
fn bytes_after_the_trailer_are_reported_before_a_later_stream_error() {
    let mut index = make_index();
    index.functions.push(function(Pc(0, 0x100), "Only", vec![]));
    let mut bytes = wire(&index);
    // A clean trailer, then the stream breaks: the stream error.
    assert!(Index::read(Failing(&bytes)).expect_err("broken stream").contains("stream broke"));
    // One stray byte after the trailer, then the break: the stray byte, as before batching.
    bytes.push(b'x');
    assert!(Index::read(Failing(&bytes)).expect_err("trailing byte").contains("unexpected bytes after index trailer"));
    // A whole stray line likewise.
    bytes.push(b'\n');
    assert!(Index::read(Failing(&bytes)).expect_err("trailing line").contains("unexpected bytes after index trailer"));
    // A trailer spelled with its fields in another order is still read ahead of
    // and still wins over the break that follows the stray byte.
    let text = String::from_utf8(wire(&index)).expect("UTF-8 index records");
    let canonical = &text[text.rfind("{\"kind\":\"end\"").expect("trailer")..];
    let other = text.replace(canonical, "{\"objects\":0,\"functions\":1,\"kind\":\"end\"}\nx");
    assert_ne!(other, text);
    assert!(Index::read(Failing(other.as_bytes())).expect_err("trailing byte").contains("unexpected bytes after index trailer"));
    assert!(Index::read(Failing(&other.as_bytes()[..other.len() - 1])).expect_err("broken stream").contains("stream broke"));
}

#[test]
fn stats_scope_mode_fixed_returns_and_partial_caller_inventories() -> Result<(), String> {
    let fact = RegisterFact { register: 0, bits: 32, unsigned: (0, 3), signed: (0, 3), known_zero: !3 & 0xffff_ffff, known_one: 0 };
    let argument = CallerArgument {
        register: 0, sites: 1, value: Some(RegisterFact { unsigned: (5, 5), signed: (5, 5), known_zero: !5 & 0xffff_ffff, known_one: 5, ..fact }),
        constants: vec![5], constants_truncated: false, nonconstant_sites: 0, origins: vec![], origins_truncated: false,
    };
    let mut index = make_index();
    index.functions = vec![
        {
            let mut fixture = function(Pc(0, 0x100), "Plain", vec![]);
            fixture.edit_transfers().returns = vec![fact];
            fixture
        },
        {
            let mut fixture = function(Pc(0, 0x200), "Fixed", vec![]);
            fixture.edit_transfers().returns = vec![fact];
            fixture.edit_transfers().returns_mode = Some(true);
            fixture
        },
        {
            let mut fixture = function(Pc(0, 0x300), "Partial", vec![]);
            fixture.edit_local().inputs = vec![0];
            fixture.edit_joined().caller_arguments = vec![argument];
            fixture.edit_joined().caller_arguments_incomplete = true;
            fixture
        },
    ];
    let stats = query(&Index::read(wire(&index).as_slice())?, "--stats", None)?;
    assert!(stats.contains("proved return values: 2 functions, 2 register facts at modeled returns (1 functions for any caller, \
        1 only at calls that establish their link mode)"), "{stats}");
    assert!(stats.contains("known-caller argument evidence: 1 functions, 1 registers (1 one constant at every included direct site); \
        1 functions also have known call sites the evidence leaves out (a caller that failed analysis, or a computed call); \
        not a proof about unknown callers"), "{stats}");
    Ok(())
}

#[test]
fn call_graph_walks_enter_only_analyzed_rows() -> Result<(), String> {
    let pc = |n: u64| Pc(1, 0x1000 * n);
    let mut index = call_graph();
    // Mid's analysis failed after discovery had found its direct calls.
    index.functions[1].fixture_failure("region budget".into());
    assert!(index.functions[1].local().accesses.is_empty());
    // Deep reaches a wrapped address: 0xfffffffc + 8 is 4 in its 32-bit space.
    index.functions[3].edit_local().accesses = vec![access(0xffff_fffc, 8, 32, true, None)];
    // Leaf holds an unmodeled instruction; Deep carries the mark only because it calls Leaf.
    (index.functions[2].edit_local().unmodeled, index.functions[3].edit_local().unmodeled, index.functions[0].edit_local().unmodeled) = (true, true, true);
    index.functions[2].edit_local().unmodeled_here = true;
    for row in index.functions.iter_mut().filter(|row| row.local().unmodeled) {
        row.edit_machine().effects.host_observer = true;
    }
    index.functions[0].edit_joined().calls.push(CallEdge { target: pc(4), kind: EdgeKind::Direct, source: Pc(1, 0x1024), reads: None, location: None, args: Vec::new() });
    index.objects.push(object(4, 4, "gLow"));
    let index = Index::read(wire(&index).as_slice())?;

    // The failed row is a boundary: counted, not entered, and nothing below it is attributed.
    let report = reach(&index, "--transitive-effects", "Top", None, None)?;
    assert!(report.contains("subtree: 2 functions reachable below it"), "{report}");
    assert!(report.contains("not followed: 2 direct targets without an analyzed body"), "{report}");
    assert!(!report.contains("Mid"), "{report}");
    assert!(report.contains("[below] 0x4 (gLow+0x0) R0 W1 in 1 function (nearest at depth 1)"), "{report}");
    assert!(report.contains("an instruction the lifter does not model is in the body of 1 function (its effects, and execution past it, are not described): Leaf@0x3000/ctx1\n"), "{report}");
    assert!(report.contains("reads beyond recorded regions: none among modeled instructions; the code below holds an unmodeled instruction; \
        writes beyond recorded regions: none among modeled instructions; the code below holds an unmodeled instruction"), "{report}");
    let described = query(&index, "--function", Some("Leaf"))?;
    assert!(described.contains("unmodeled-instruction") && described.contains("  this body holds an instruction the lifter does not model (present in the analyzed code; not a proof that it executes)"), "{described}");
    let above = query(&index, "--function", Some("Top"))?;
    assert!(above.contains("  a body this one calls, directly or below, holds an instruction the lifter does not model"), "{above}");
    let stats = query(&index, "--stats", None)?;
    assert!(stats.contains("functions holding an instruction the lifter does not model: 1 in their own body, 3 counting the bodies they call"), "{stats}");
    // The local mark implies the transitive one, and a marked row lists nothing preserved.
    let mut lone = index.clone();
    lone.functions.iter_mut().find(|f| f.name == "Leaf").expect("leaf").edit_local().unmodeled = false;
    assert!(lone.write(Vec::new()).expect_err("local mark alone").contains("an unmodeled instruction is marked inconsistently"));
    let mut kept = index.clone();
    kept.functions.iter_mut().find(|f| f.name == "Leaf").expect("leaf").edit_transfers().preserved = vec![4];
    assert!(kept.write(Vec::new()).expect_err("preserved on a marked row").contains("an unmodeled instruction is marked inconsistently"));
    // A row that carries the mark exports no return value.
    let mut claimed = index.clone();
    claimed.functions.iter_mut().find(|f| f.name == "Leaf").expect("leaf").edit_transfers().returns =
        vec![RegisterFact { register: 0, bits: 32, unsigned: (0, 1), signed: (0, 1), known_zero: 0xffff_fffe, known_one: 0 }];
    assert!(claimed.write(Vec::new()).expect_err("returns past an unmodeled instruction").contains("returns are not one fact per register"));
    let failed = reach(&index, "--transitive-effects", "Mid", None, None)?;
    assert_eq!(failed, "Transitive effects of Mid@0x2000/ctx1: its analysis failed (region budget); no summary and no call list is proved for it\n");
    // No path starts at or passes through the failed row, though it is a recorded caller.
    let from = reach(&index, "--call-paths", "Mid\nLeaf", None, None)?;
    assert!(from.contains("the source has no analyzed body: its calls are unknown") && !from.contains("path 1"), "{from}");
    let through = reach(&index, "--call-paths", "Top\nMid", None, None)?;
    assert!(through.contains("shortest length 1: 1 path") && through.contains("Top@0x1000/ctx1 calls Mid@0x2000/ctx1 at 0x1004/ctx1"), "{through}");
    // A target without any body still ends a path, and its direct callers are counted.
    let external = reach(&index, "--call-paths", "Top\n0x9000/ctx1", None, None)?;
    assert!(external.contains("shortest length 1: 1 path") && external.contains("calls 0x9000/ctx1 at 0x1014/ctx1"), "{external}");
    let unreached = reach(&index, "--call-paths", "Leaf\n0x9000/ctx1", None, None)?;
    assert!(unreached.contains("the target has 1 known direct caller"), "{unreached}");
    Ok(())
}

#[test]
fn a_depth_limit_counts_each_unvisited_callee_once_and_a_saturated_path_count_is_a_lower_bound() -> Result<(), String> {
    let pc = |n: u64| Pc(0, 0x100 * n);
    let node = |n: u64, targets: &[u64]| {
        let mut fixture = function(pc(n), &format!("F{n}"), vec![]);
        fixture.edit_joined().calls = targets.iter().map(|&to| CallEdge { target: pc(to), kind: EdgeKind::Direct, source: Pc(0, 0x100 * n + to % 0x100), reads: None, location: None, args: Vec::new() }).collect();
        fixture
    };
    // 1 -> {2, 3} -> 4: one callee beyond the limit, reached twice.
    let mut diamond = make_index();
    diamond.functions = vec![node(1, &[2, 3]), node(2, &[4]), node(3, &[4]), node(4, &[])];
    let report = reach(&Index::read(wire(&diamond).as_slice())?, "--transitive-effects", "F1", Some(1), None)?;
    assert!(report.contains("subtree: 2 functions reachable below it (deepest shortest path 1 call); depth limit 1: 1 further callee not followed"), "{report}");

    // 64 layers of two functions, every one calling both of the next layer: 2^64 shortest paths.
    let mut layered = make_index();
    let layer = |k: u64| [2 + 2 * k, 3 + 2 * k];
    layered.functions.push(node(1, &layer(0)));
    for k in 0..64 {
        for n in layer(k) {
            layered.functions.push(node(n, &if k == 63 { vec![200] } else { layer(k + 1).to_vec() }));
        }
    }
    layered.functions.push(node(200, &[]));
    let layered = Index::read(wire(&layered).as_slice())?;
    let report = reach(&layered, "--call-paths", "F1\nF200", Some(65), Some(1))?;
    assert!(report.contains("shortest length 65: at least 18446744073709551615 paths, showing 1"), "{report}");
    assert_eq!(report.matches("  path ").count(), 1, "{report}");
    // One layer fewer is counted exactly.
    let report = reach(&layered, "--call-paths", "F2\nF200", Some(65), Some(1))?;
    assert!(report.contains("shortest length 64: 9223372036854775808 paths, showing 1"), "{report}");
    Ok(())
}

#[test]
fn guarded_effects_need_their_contract() -> Result<(), String> {
    let mut index = make_index();
    index.functions = vec![function(Pc(1, 0x100), "Caller", Vec::new()), function(Pc(1, 0x200), "Plain", Vec::new())];
    index.functions[0].edit_machine().effects.guarded = true;
    assert!(index.write(Vec::new()).expect_err("no contract").contains("guarded effects of 0x100/ctx1 without the private-stack value contract"));
    index.header.contracts.push(whole::PRIVATE_STACK_VALUE_CONTRACT.to_owned());
    index.header.semantic_contract.assumptions.private_stack_values = true;
    let text = String::from_utf8(wire(&index)).expect("UTF-8 index records");
    let read = Index::read(Cursor::new(text.as_bytes()))?;
    assert_eq!((&read.functions, read.version, index.version), (&index.functions, CURRENT_SCHEMA_VERSION, 0));
    // The mark is a row tag, and the row says what it qualifies.
    let found = query(&index, "--find", Some("a"))?;
    assert!(found.contains("Caller@0x100/ctx1 [analyzed, guarded-effects]") && found.contains("Plain@0x200/ctx1 [analyzed]"), "{found}");
    let described = query(&index, "--function", Some("Caller"))?;
    assert!(described.contains("  effects: guarded-effects\n    guarded-effects: the memory effects use a callee summary for a proved call-site interval \
        or a callee out-write reloaded from a private frame slot \
        under the private-stack value contract; registers and return values do not\n"), "{described}");
    assert!(!query(&index, "--function", Some("Plain"))?.contains("guarded"));
    let stats = query(&index, "--stats", None)?;
    assert!(stats.contains("(guarded-effects; their registers and return values do not): 1\n"), "{stats}");

    // A witness a guarded row took from a callee carries the caveat wherever it is listed.
    let mut delegated = delegation_fixture();
    for option in ["--global-struct", "--who-touches"] {
        let plain = witnesses(&delegated, option, "Pointer", WitnessOptions { all: true, ..Default::default() })?;
        assert!(plain.contains("via_call caller=Caller") && !plain.contains("guarded"), "{plain}");
    }
    delegated.header.contracts.push(whole::PRIVATE_STACK_VALUE_CONTRACT.to_owned());
    delegated.header.semantic_contract.assumptions.private_stack_values = true;
    let caller = delegated.functions.iter_mut().find(|f| f.name == "Caller").expect("caller");
    caller.edit_machine().effects.guarded = true;
    caller.edit_local().accesses[0].guarded = true;
    for option in ["--global-struct", "--who-touches"] {
        let marked = witnesses(&delegated, option, "Pointer", WitnessOptions { all: true, ..Default::default() })?;
        let lines: Vec<_> = marked.lines().filter(|line| line.contains("via_call caller=Caller")).collect();
        assert!(!lines.is_empty() && lines.iter().all(|line| line.ends_with(" [guarded-effects: under the private-stack value contract]")), "{marked}");
        // The caller's own load rests on a callee out-write it reloaded.
        assert!(marked.lines().any(|line| line.contains("witness=0x104/ctx0")
            && line.contains("[guarded-effects: under the private-stack value contract]")), "{marked}");
    }
    // An unmarked local access of a guarded row is not labeled.
    let text = String::from_utf8(wire(&delegated)).expect("UTF-8");
    // Prose isn't a premise, but it is rendered by --stats. Reissuing the
    // archive must refresh its certificate; surgical text edits cannot.
    let stale = text.replace(whole::PRIVATE_STACK_VALUE_CONTRACT, "other description");
    assert!(Index::read(stale.as_bytes()).expect_err("stale stats").contains("digest disagrees"));
    *delegated.header.contracts.last_mut().expect("description") = "other description".into();
    let reworded = String::from_utf8(wire(&delegated)).expect("UTF-8");
    assert_eq!(Index::read(reworded.as_bytes())?.functions, delegated.functions);
    let without_contract = reworded.replace("\"private_stack_values\":true", "\"private_stack_values\":false");
    assert!(Index::read(without_contract.as_bytes()).expect_err("guarded row without contract").contains("private-stack value contract"));
    delegated.functions.iter_mut().find(|f| f.name == "Caller").expect("caller").edit_local().accesses[0].guarded = false;
    let unmarked = witnesses(&delegated, "--who-touches", "Pointer", WitnessOptions { all: true, ..Default::default() })?;
    assert!(unmarked.lines().any(|line| line.contains("witness=0x104/ctx0") && !line.contains("[guarded-effects")), "{unmarked}");
    Ok(())
}

#[test]
fn unknown_cause_sites_are_validated_and_shown() -> Result<(), String> {
    let mut index = make_index();
    let mut row = function(Pc(1, 0x100), "Sited", Vec::new());
    (row.edit_identity().blocks, row.edit_identity().ops) = (3, 8);
    row.edit_machine().effects.unknown_write = true;
    row.edit_local().unknown_causes.write.insert(UnknownCause::NonAffineAddress);
    row.edit_local().unknown_causes.write.insert(UnknownCause::CalleeRebase);
    row.edit_local().unknown_sites.write = vec![
        CauseSite { block: 0, op: Some(2), cause: UnknownCause::NonAffineAddress, source: Some(Pc(1, 0x104)) },
        CauseSite { block: 1, op: None, cause: UnknownCause::CalleeRebase, source: Some(Pc(1, 0x110)) },
    ];
    index.functions = vec![row];
    let text = String::from_utf8(wire(&index)).expect("UTF-8");
    let read = Index::read(Cursor::new(&text))?;
    assert_eq!(read.functions, index.functions);
    let shown = query(&read, "--explain-unknown", Some("Sited"))?;
    assert!(shown.contains("non_affine_address at block 0 op 2 @0x104/ctx1") && shown.contains("callee_rebase at block 1 (its call or transfer) @0x110/ctx1"), "{shown}");
    let function = query(&read, "--function", Some("Sited"))?;
    assert!(function.contains("sites: non_affine_address block 0 op 2 @0x104/ctx1; callee_rebase block 1 call/transfer @0x110/ctx1;"), "{function}");
    for (from, to, why) in [
        ("[1,\"callee_rebase\"", "[1,\"region_limit\"", "names a cause or site the row lacks"),
        ("[1,\"callee_rebase\"", "[3,\"callee_rebase\"", "names a cause or site the row lacks"),
        ("[0,\"non_affine_address\",2", "[2,\"non_affine_address\",2", "out of order"),
    ] {
        let error = Index::read(Cursor::new(text.replacen(from, to, 1))).expect_err(why);
        assert!(error.contains(why), "{from} -> {to}: {error}");
    }
    Ok(())
}

#[test]
fn return_places_and_declared_marks_are_validated_and_shown() -> Result<(), String> {
    let constant = |base| ReturnPlace {
        root: PlaceRoot::Constant, base, register: 0, offset: 0, stride: 0, word: 0, loaded_bits: 0, through: None, inner: Vec::new(), bounds: None,
    };
    let cell = PlaceCell { root: PlaceRoot::EntryRegister, base: 0, register: 0, offset: 8, step: 0, word: 0, bits: 32, loaded_bits: 0, repeated: false };
    let loaded = ReturnPlace { root: PlaceRoot::LoadedThrough, offset: 4, through: Some(cell), ..constant(0) };
    let word = ReturnPlace { root: PlaceRoot::LoadedWord, base: 0x500, offset: 8, loaded_bits: 16, ..constant(0) };
    let mut getter = function(Pc(1, 0x100), "Getter", Vec::new());
    getter.edit_transfers().return_origins = vec![ReturnOrigin { register: 0, places: vec![constant(0), word, loaded] }];
    getter.edit_transfers().return_remainders = vec![ReturnRemainder { register: 1, divisor: 2, scoped: None }];
    getter.edit_machine().declared = true;
    getter.edit_identity().blocks = 2;
    getter.edit_joined().calls = vec![CallEdge { target: Pc(1, 0x200), kind: EdgeKind::Direct, source: Pc(1, 0x104), reads: Some(vec![0]), location: None, args: Vec::new() }];
    let mut stub = function(Pc(1, 0x200), "Stub", Vec::new());
    (stub.edit_machine().declared, stub.edit_joined().declared_here, stub.edit_joined().declared_callers) = (true, true, true);
    (stub.edit_local().outputs, stub.edit_joined().caller_dead) = (vec![2], vec![2]);
    let mut index = make_index();
    index.header.contracts.push(whole::DECLARED_BODY_CONTRACT.to_owned());
    index.header.contracts.push(format!("{}{}: firmware manual", whole::DECLARED_BODY_PREFIX, Pc(1, 0x200)));
    index.header.semantic_contract.declared.push(EntryIdentity { entry: Pc(1, 0x200), sha1: "ff".repeat(20) });
    // A reader resting on nothing declared calls through a cell that a
    // declared row stored: only its site says what the candidate rests on.
    let mut reader = function(Pc(1, 0x300), "Reader", Vec::new());
    reader.edit_identity().blocks = 2;
    reader.edit_joined().indirect_sites = Some(vec![IndirectRecord {
        block: Some(0), source: Some(Pc(1, 0x304)), kind: SiteKind::ComputedCall, origin: SiteOrigin::Field,
        completeness: Completeness::Corroborated, location: Some(0x500), reason: Some(IndirectReason::CandidatesNotExhaustive),
        targets: vec![Pc(1, 0x200)],
        evidence: IndirectEvidence { conditions: CodePtrConditions { declared_body: true, ..Default::default() }, ..Default::default() },
    }]);
    reader.edit_joined().calls = vec![CallEdge { target: Pc(1, 0x200), kind: EdgeKind::IndirectField, source: Pc(1, 0x304), reads: None, location: Some(0x500), args: Vec::new() }];
    index.functions = vec![getter, stub, reader];
    let callers = query(&index, "--callers", Some("Stub"))?;
    assert!(callers.contains("continuation-reads=[r0] [declared-contract: rests on a function body the project declares]")
        && callers.contains("at 0x304/ctx1 [declared-contract: rests on a function body the project declares]")
        && callers.contains("caller-dead outputs (among recorded callers; observed in rows resting on a declared body): [r2]"), "{callers}");
    let callees = query(&index, "--callees", Some("Getter"))?;
    assert!(callees.contains("continuation-reads=[r0] [declared-contract: rests on"), "{callees}");
    let shown = query(&index, "--function", Some("Reader"))?;
    assert!(shown.contains("at 0x304/ctx1 [declared-contract: rests on") && !shown.contains("  declared-contract:"), "{shown}");
    let text = String::from_utf8(wire(&index)).expect("UTF-8 index records");
    let read = Index::read(Cursor::new(text.as_bytes()))?;
    assert_eq!(read.functions, index.functions);

    let shown = query(&index, "--function", Some("Getter"))?;
    for line in ["    r0 points at one of:\n      null\n      the bv16 word loaded from 0x500 +0x8\n      the word loaded through [entry r0 +0x8]:bv32 +0x4\n",
        "    exit(r1) <u entry(r2) when the entry divisor is nonzero (legacy; width and basis unavailable)\n",
        "  declared-contract: a function this one calls, directly or below, is analyzed as a body its project declares"]
    {
        assert!(shown.contains(line), "missing {line:?} in\n{shown}");
    }
    let shown = query(&index, "--function", Some("Stub"))?;
    assert!(shown.contains("  declared-contract: this function is analyzed as the body its project declares")
        && shown.contains("  known-caller evidence below (caller-dead outputs, caller arguments) was observed in rows that rest on a declared body")
        && shown.contains("  declared by the project, as evidence: firmware manual\n"), "{shown}");
    let stats = query(&index, "--stats", None)?;
    assert!(stats.contains("proved return origins: 1 functions, 1 registers holding an address at one of 3 described places")
        && stats.contains("scoped remainder claims: 0 returns, 0 call-site discharges; 1 legacy returns without scope or basis")
        && stats.contains("checked against nothing): 2, of them 1 analyzed as their own declared body; 1 functions have")
        && stats.contains("declared bodies (1): 0x200/ctx1\n") && !stats.contains("firmware manual"), "{stats}");

    let rejects = |edit: &dyn Fn(&mut Index), expected: &str| {
        let mut bad = index.clone();
        edit(&mut bad);
        let error = bad.write(Vec::new()).expect_err(expected);
        assert!(error.contains(expected), "{error} lacks {expected:?}");
    };
    rejects(&|bad| bad.header.semantic_contract.declared.clear(), "declared-body mark on 0x100/ctx1 without the declared-body contract");
    rejects(&|bad| bad.functions[1].edit_machine().declared = false, "a declared body is marked inconsistently");
    rejects(&|bad| {
        bad.functions[0].edit_local().unmodeled = true;
        bad.functions[0].edit_machine().effects.host_observer = true;
    }, "an unmodeled instruction leaves no proved return");
    let mut forged = serde_json::to_value(&index.functions[0]).expect("row");
    forged["component"]["result"]["failure"] = "budget".into();
    assert!(serde_json::from_value::<PublishedSummary>(forged).expect_err("failure field").to_string().contains("unknown field `failure`"));
    rejects(&|bad| bad.functions[0].edit_transfers().return_origins[0].places.reverse(), "inconsistent return origin");
    rejects(&|bad| bad.functions[0].edit_transfers().return_origins[0].places = (1..=9).map(constant).collect(), "inconsistent return origin");
    rejects(&|bad| bad.functions[0].edit_transfers().return_origins[0].places[2].through = None, "inconsistent return origin");
    // A loaded root names the width of its load; no other root has one.
    rejects(&|bad| bad.functions[0].edit_transfers().return_origins[0].places[1].loaded_bits = 0, "inconsistent return origin");
    rejects(&|bad| if let Some(cell) = &mut bad.functions[0].edit_transfers().return_origins[0].places[2].through { cell.loaded_bits = 32 }, "inconsistent return origin");
    rejects(&|bad| bad.functions[0].edit_transfers().return_remainders.push(ReturnRemainder { register: 1, divisor: 3, scoped: None }), "not one entry per register");
    Ok(())
}

#[test]
fn proof_receipt_provenance_is_distinct_from_declarations() -> Result<(), String> {
    let mut index = make_index();
    index.functions.push(function(Pc(1, 0x100), "leaf", vec![]));
    let plain = Index::read(wire(&index).as_slice())?;
    let f = &plain.functions[0];
    assert!(!f.local().proved_receipt && !f.joined().proved_receipt_here && !f.joined().proved_receipt_callers);

    let leaf = &mut index.functions[0];
    leaf.edit_local().proved_receipt = true;
    leaf.edit_joined().proved_receipt_here = true;
    leaf.edit_joined().proved_receipt_callers = true;
    // The marks are the header's claim: the contract, and the body's receipt.
    let mut bytes = Vec::new();
    let err = index.write(&mut bytes).expect_err("receipt marks without the contract");
    assert!(err.contains("without the proved-receipt contract"), "{err}");
    index.header.semantic_contract.proved.push(EntryIdentity { entry: Pc(1, 0x200), sha1: "ab".repeat(20) });
    let err = index.write(&mut bytes).expect_err("a receipt body without its receipt");
    assert!(err.contains("without its receipt in the header"), "{err}");
    index.header.semantic_contract.proved[0].entry = Pc(1, 0x100);
    index.header.semantic_contract.proved[0].sha1.push('a');
    let err = index.write(&mut bytes).expect_err("malformed receipt digest");
    assert!(err.contains("invalid proved identities"), "{err}");
    index.header.semantic_contract.proved[0].sha1.pop();
    let current = Index::read(wire(&index).as_slice())?;
    assert_eq!(current.version, CURRENT_SCHEMA_VERSION);
    assert_eq!(current.functions, index.functions);
    assert!(!current.functions[0].machine().declared);
    Ok(())
}

#[test]
fn range_specialization_marks_only_call_site_evidence() -> Result<(), String> {
    let mut index = make_index();
    index.functions = vec![function(Pc(1, 0x100), "Caller", Vec::new())];
    let plain = Index::read(wire(&index).as_slice())?;
    assert!(!plain.functions[0].machine().effects.range_specialized);

    index.functions[0].edit_machine().effects.range_specialized = true;
    let current = Index::read(wire(&index).as_slice())?;
    assert!(current.functions[0].machine().effects.range_specialized);
    let text = query(&index, "--function", Some("Caller"))?;
    assert!(text.contains(RANGE_SPECIALIZED_SCOPE), "{text}");
    Ok(())
}

#[test]
fn regular_paths_round_trip_and_render_without_inventing_fixed_fields() -> Result<(), String> {
    let mut index = make_index();
    index.objects.push(object(0x500, 32, "ListHead"));
    let mut f = function(Pc(1, 0x100), "Walker", Vec::new());
    let place = ReturnPlace {
        root: PlaceRoot::LoadedThrough, base: 0, register: 0, offset: 8, stride: 0,
        word: 0, loaded_bits: 0, inner: Vec::new(), bounds: None,
        through: Some(PlaceCell { root: PlaceRoot::Constant, base: 0x500, register: 0, offset: 4, step: 0,
            word: 0, bits: 32, loaded_bits: 0, repeated: true }),
    };
    f.edit_transfers().return_origins.push(ReturnOrigin { register: 0, places: vec![place.clone()] });
    f.edit_local().regular_accesses.push(RegularAccess { write: true, bits: 16, place });
    index.functions.push(f);
    let current = String::from_utf8(wire(&index)).expect("UTF-8");
    let round_trip = Index::read(current.as_bytes())?;
    assert_eq!(index.functions, round_trip.functions);
    for (option, target) in [("--function", "Walker"), ("--transitive-effects", "Walker"), ("--global-struct", "ListHead")] {
        let shown = query(&round_trip, option, Some(target))?;
        assert!(shown.contains("W bv16 at") && shown.contains("(+0x4)+:bv32 +0x8"), "{shown}");
        if option == "--global-struct" {
            assert!(shown.contains("not fixed fields") && !shown.contains("field +0x8"), "{shown}");
        }
    }
    let mut json = Vec::new();
    round_trip.query_with_options("--function", Some("Walker"), &mut json, None, None, QueryOptions { json: true, ..Default::default() })?;
    let row: serde_json::Value = serde_json::from_slice(&json).expect("function JSON");
    let result = &row["function"]["component"]["result"];
    assert_eq!(result["body"]["local"]["regular_accesses"][0]["place"]["through"]["repeated"], true);
    assert_eq!(result["transfers"]["return_origins"][0]["places"][0]["through"]["repeated"], true);

    index.functions[0].edit_local().regular_accesses.clear();
    let returns_only = String::from_utf8(wire(&index)).expect("UTF-8");
    let repeated = Index::read(returns_only.as_bytes())?;
    assert!(repeated.functions[0].transfers().return_origins[0].places[0].cells().next().expect("repeated link").repeated);
    assert!(Index::read(returns_only.replace(",\"repeated\":true", "").as_bytes()).is_err());
    index.functions[0].edit_transfers().return_origins[0].places[0].through.as_mut().expect("link").repeated = false;
    let single = Index::read(wire(&index).as_slice())?;
    assert!(!single.functions[0].transfers().return_origins[0].places[0].cells().next().expect("single link").repeated);
    Ok(())
}

#[test]
fn out_writes_require_a_valid_postcondition() -> Result<(), String> {
    use ir_analysis::value::AbsVal;
    use ir_core::ast::Width;

    let mut index = make_index();
    index.functions.push(function(Pc(1, 0x100), "fill", vec![]));
    let plain = Index::read(wire(&index).as_slice())?;
    assert!(plain.functions[0].out_writes().is_empty());
    let field = OutWrite { register: 0, offset: 4, bits: 32, big_endian: false,
        return_min_bytes: None,
        value: RegisterFact::new(0, AbsVal::constant(Width::B32, 7)), places: Vec::new(), dispatch_table: None };
    index.functions[0].edit_out_writes().push(field.clone());
    let cold = Index::read(wire(&index).as_slice())?;
    assert_eq!(cold.functions[0].out_writes(), std::slice::from_ref(&field));
    let shown = query(&index, "--function", Some("fill"))?;
    assert!(shown.contains("out-writes (proved at every modeled return, for any caller; each where its address is a multiple \
        of its size in plain RAM, one address per byte keeping what is written):\n    [entry r0 +0x4]:bv32 le = 0x7"), "{shown}");
    index.functions[0].edit_out_writes().push(field);
    assert!(index.write(Vec::new()).expect_err("duplicate fields").contains("sorted and unique"));
    index.functions[0].edit_out_writes().pop();
    index.functions[0].edit_machine().effects.unknown_write = true;
    assert!(index.write(Vec::new()).expect_err("open write footprint").contains("requires a closed write footprint"));
    Ok(())
}

#[test]
fn direct_publications_bind_the_sign_extended_write_address() {
    let store = Pc(0, 0x104);
    let publication = ir_analysis::memory::Publication {
        cell: 0x2000, buffer_offset: None, writer: Pc(0, 0x100), block: 0, instruction: 1, bits: 64, store,
    };
    let row = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = publication.writer;
        fixture.edit_local().accesses = vec![Access {
        base: 0x2000, width: 64, address_bits: 64, write: true, source: Some(store), site: Some((0, 1)),
        arithmetic: AddressArithmetic::SignExtended { word: Width::B32, outer_offset: 8 },
        ..Default::default()
    }];
        fixture
    };
    assert!(!row.binds_publication(&publication), "the base is not the physical address");
    assert!(row.binds_publication(&ir_analysis::memory::Publication { cell: 0x2008, ..publication }));
}

#[test]
fn local_fresh_witness_requires_one_sourced_matching_writer_and_an_aligned_slot() -> Result<(), String> {
    let mut header = make_index().header;
    let allocator = Pc(1, 0x200);
    header.semantic_contract.declared.push(EntryIdentity { entry: allocator, sha1: "ff".repeat(20) });
    header.semantic_contract.allocators.push((allocator, ir_analysis::project::Allocation::Allocate {
        bytes: 0, count: None, result: 0, nullable: true, zeroed: false, exclusive: true }));
    let mut caller = function(Pc(1, 0x100), "dispatch", vec![]);
    caller.edit_machine().declared = true;
    let conditions = CodePtrConditions { declared_body: true, fresh_unaliased: true, ..Default::default() };
    let writer = FieldWriter { function: caller.entry, source: Some(caller.entry), block: 0, instruction: 0, base: 0x3000,
        stride: 0, count: Some(1), target: Pc(1, 0x300), parameter: None, conditions };
    caller.edit_joined().indirect_sites = Some(vec![IndirectRecord {
        block: Some(0), source: Some(caller.entry), kind: SiteKind::ComputedCall, origin: SiteOrigin::Field,
        completeness: Completeness::Corroborated, location: None, reason: Some(IndirectReason::FreshObjectDeclaredContract),
        targets: vec![writer.target], evidence: IndirectEvidence { conditions, writers: vec![writer],
            slot: Some(DispatchSlot { offset: 0, vptr: Some(0) }),
            fresh: Some(ir_analysis::memory::Freshness { allocator, bits: 32, register: 0, min_bytes: 8,
                nullable: false, aliases: 0, depth: 0, fresh_unaliased: true, fresh_except_escaped_to: None }), ..Default::default() }
    }]);
    caller.validate_row(&header)?;
    for change in 0..6 {
        let mut altered = caller.clone();
        let evidence = &mut altered.edit_joined().indirect_sites.as_mut().expect("sites")[0].evidence;
        match change {
            0 => evidence.writers[0].target = Pc(1, 0x304),
            1 => evidence.writers[0].source = None,
            2 => evidence.slot.as_mut().expect("slot").offset = -4,
            3 => evidence.slot.as_mut().expect("slot").offset = 2,
            4 => evidence.conditions.fresh_unaliased = false,
            _ => evidence.fresh.as_mut().expect("origin").fresh_unaliased = false,
        }
        assert!(altered.validate_row(&header).is_err());
    }
    Ok(())
}

#[test]
fn leaf_membership_merge_is_unique_ordered_and_never_resets_a_cut() {
    let mut row = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_joined().method_slots = vec![(0x8000, 0)];
        fixture
    };
    row.merge_method_slots(&mut vec![(0x8000, 0), (0x7000, 3)], false);
    assert_eq!(row.joined().method_slots, [(0x7000, 3), (0x8000, 0)]);
    assert!(!row.joined().method_slots_truncated);
    row.merge_method_slots(&mut (0..MAX_METHOD_SLOTS as u16).map(|i| (0x5000, i)).collect(), false);
    assert!(row.joined().method_slots_truncated);
    assert_eq!(row.joined().method_slots.len(), MAX_METHOD_SLOTS);
    row.merge_method_slots(&mut vec![], false);
    assert!(row.joined().method_slots_truncated);
    let mut other = PublishedSummary::fixture();
    other.merge_method_slots(&mut vec![], true);
    assert!(other.joined().method_slots_truncated);
}

#[test]
fn conditional_dispatch_writer_never_creates_immutable_membership() {
    let mut index = make_index();
    let mut caller = function(Pc(0, 0x100), "Caller", vec![]);
    let target = Pc(0, 0x200);
    let writer = FieldWriter { function: caller.entry, source: Some(caller.entry), block: 0, instruction: 0,
        target, base: 0x7000, stride: 0, count: Some(1), parameter: None, conditions: Default::default() };
    caller.edit_joined().indirect_sites = Some(vec![IndirectRecord { source: Some(caller.entry), block: Some(0), targets: vec![target],
        kind: SiteKind::ComputedCall, origin: SiteOrigin::TableRun, completeness: Completeness::Corroborated,
        location: Some(0x7000), reason: None, evidence: IndirectEvidence { writers: vec![writer],
            slot: Some(DispatchSlot { offset: 0, vptr: Some(0) }), ..Default::default() } }]);
    index.functions = vec![caller, function(target, "Candidate", vec![])];
    assert!(index.slot_inventory().is_empty());
}

#[test]
fn ordered_map_matches_serial_at_chunk_thresholds() {
    for len in [0usize, 1, 63, 64, 65, 127, 128, 129, 257] {
        let serial = super::ordered_map(len, 1, |i| i.wrapping_mul(2654435761) ^ 0x5a5a);
        for jobs in [2usize, 4, 12, 32] {
            let parallel = super::ordered_map(len, jobs, |i| i.wrapping_mul(2654435761) ^ 0x5a5a);
            assert_eq!(parallel, serial, "len={len} jobs={jobs}");
        }
    }
}
