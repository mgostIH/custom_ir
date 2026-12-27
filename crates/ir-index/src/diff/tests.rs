use super::*;
use crate::{Completeness, SiteKind, SiteOrigin, UnknownCause};
use serde_json::{Value, json};

fn function(name: &str, context: u32, entry: u64) -> PublishedSummary {
    {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().name = name.into();
        fixture.edit_identity().entry = Pc(context, entry);
        fixture.edit_joined().indirect_sites = Some(Vec::new());
        fixture
    }
}

fn image(id: char, functions: Vec<PublishedSummary>) -> Index {
    let header = Header {
        semantic_contract: crate::SemanticContract::new(
            &id.to_string().repeat(40),
            "test",
            "test",
            Default::default(),
        ),
        contracts: Vec::new(),
    };
    Index {
        header,
        functions,
        ..Default::default()
    }
}

fn report(left: &Index, right: &Index) -> Value {
    serde_json::to_value(compare(left, right).expect("compatible snapshots"))
        .expect("serializable diff")
}

#[test]
fn unique_names_beat_entries_and_stripped_entries_keep_context() {
    let left = image(
        'a',
        vec![
            function("dup", 1, 0x40),
            function("moved", 1, 0x10),
            function("sub_1_30", 1, 0x30),
            function("sub_0_30", 0, 0x30),
            function("dup", 1, 0x50),
            function("old", 1, 0x60),
        ],
    );
    let right = image(
        'b',
        vec![
            function("sub_1_10", 1, 0x10),
            function("sub_1_30", 1, 0x30),
            function("dup", 1, 0x40),
            function("moved", 1, 0x20),
            function("dup", 1, 0x55),
            function("new", 1, 0x60),
        ],
    );
    let raw = report(&left, &right);
    assert_eq!(raw["matched_functions"], 3);
    assert_eq!(
        raw["removed_functions"],
        json!([
            {"name":"sub_0_30","entry":[0,0x30]}, {"name":"dup","entry":[1,0x50]}, {"name":"old","entry":[1,0x60]},
        ])
    );
    assert_eq!(
        raw["added_functions"],
        json!([
            {"name":"sub_1_10","entry":[1,0x10]}, {"name":"dup","entry":[1,0x55]}, {"name":"new","entry":[1,0x60]},
        ])
    );
    assert_eq!(raw["changed_functions"], json!([]));
    let mut reversed = right.clone();
    reversed.functions.reverse();
    assert_eq!(report(&left, &reversed), raw);
    reversed
        .header
        .semantic_contract
        .sha1
        .clone_from(&left.header.semantic_contract.sha1);
    assert_eq!(report(&left, &reversed)["matched_functions"], 4);
}

#[test]
fn address_only_root_labels_match_named_entries_by_address() {
    let a = image(
        'a',
        vec![function("0xffffffff80001000", 0, 0xffff_ffff_8000_1000)],
    );
    let mut b = image('b', vec![function("entry", 0, 0xffff_ffff_8000_1000)]);
    b.functions[0].edit_local().inputs.push(4);
    let raw = report(&a, &b);
    assert_eq!(raw["matched_functions"], 1);
    assert_eq!(raw["changed_functions"][0]["matched_by"], "entry");
}

fn dispatch(start: u64, base: u64, targets: Vec<Pc>) -> PublishedSummary {
    let mut function = function("dispatch", 1, start);
    function.edit_local().inputs = vec![2, 0];
    function.edit_local().outputs = vec![0];
    function.edit_transfers().preserved = vec![3];
    let plain = Access {
        base,
        width: 32,
        address_bits: 32,
        source: Some(Pc(1, start + 2)),
        ..Default::default()
    };
    let cell = Access {
        cell: true,
        offset: 12,
        field_offset: Some(12),
        cell_width: Some(32),
        ..plain.clone()
    };
    let indexed = Access {
        stride: 8,
        bounds: Some((0, 3)),
        index_kind: Some(crate::AccessIndexKind::Value),
        ..cell.clone()
    };
    function.edit_local().accesses = vec![plain, cell, indexed];
    function.edit_joined().indirect_sites = Some(vec![IndirectRecord {
        block: Some(0),
        source: Some(Pc(1, start + 4)),
        kind: SiteKind::TrampolineCall,
        origin: SiteOrigin::Field,
        completeness: Completeness::Corroborated,
        location: Some(base),
        reason: None,
        targets,
        evidence: Default::default(),
    }]);
    function
}

#[test]
fn touch_and_target_matches_ignore_relocation_but_keep_structural_deltas() {
    let mut a = image(
        'a',
        vec![
            dispatch(0x10, 0x100, vec![Pc(1, 0x40), Pc(1, 0x50)]),
            function("helper", 1, 0x40),
            function("alternate", 1, 0x50),
        ],
    );
    let mut b = image(
        'b',
        vec![
            dispatch(0x90, 0x200, vec![Pc(1, 0xc0), Pc(1, 0xd0)]),
            function("helper", 1, 0xc0),
            function("alternate", 1, 0xd0),
        ],
    );
    a.objects.push(ObjectName {
        base: 0x100,
        size: 4,
        name: "slot".into(),
        provenance: None,
    });
    b.objects.push(ObjectName {
        base: 0x200,
        size: 4,
        name: "slot".into(),
        provenance: None,
    });
    b.functions[0].edit_local().inputs.reverse();
    b.functions[0]
        .edit_joined()
        .indirect_sites
        .as_mut()
        .expect("fixture has sites")[0]
        .targets
        .reverse();
    assert_eq!(report(&a, &b)["changed_functions"], json!([]));

    let f = &mut b.functions[0];
    f.edit_local().inputs.push(1);
    f.edit_local().outputs.clear();
    f.edit_transfers().preserved = vec![3, 5];
    f.edit_local().accesses[0].write = true;
    f.edit_local().accesses[1].offset = -4;
    f.edit_local().accesses[2].stride = 16;
    let site = &mut f
        .edit_joined()
        .indirect_sites
        .as_mut()
        .expect("fixture has sites")[0];
    site.targets = vec![Pc(1, 0xc0), Pc(1, 0xe0)];
    site.source = Some(Pc(1, 0x98));
    let raw = report(&a, &b);
    let f = &raw["changed_functions"][0];
    assert_eq!(f["inputs"], json!({"before":[0,2],"after":[0,1,2]}));
    assert_eq!(f["outputs"], json!({"before":[0],"after":[]}));
    assert_eq!(f["preserved"], json!({"before":[3],"after":[3,5]}));
    let added = f["touches"]["added"]
        .as_array()
        .expect("added touches array");
    assert_eq!(added.len(), 3);
    assert!(added.iter().all(|t| t["location"]["object"] == "slot"));
    assert!(
        added
            .iter()
            .any(|t| t["write"] == true && t["cell"] == false)
    );
    assert!(added.iter().any(|t| t["offset"] == -4 && t["cell"] == true));
    assert!(
        added
            .iter()
            .any(|t| t["stride"] == 16 && t["bounds"] == json!([0, 3]))
    );
    let site = &f["indirect_sites"]["changed"][0];
    assert_eq!(
        site["targets"]["added"],
        json!([{"entry":[1,0xe0],"name":null}])
    );
    assert_eq!(
        site["targets"]["removed"],
        json!([{"entry":[1,0x50],"name":"alternate"}])
    );
    b.functions[0].edit_joined().indirect_sites = None;
    let unavailable = &report(&a, &b)["changed_functions"][0]["indirect_sites"];
    assert_eq!(
        unavailable,
        &json!({"available":{"before":true,"after":false},"removed":[],"added":[],"changed":[]})
    );
}

#[test]
fn indirect_site_abi_conditions_are_reported_as_changes() {
    let old = image('a', vec![dispatch(0x10, 0x80, vec![Pc(1, 0x20)])]);
    for (field, token, stack) in [
        ("stack_frame", "stack-frame", true),
        ("open_call_preservation", "open-call-preservation", false),
    ] {
        let mut new = old.clone();
        let conditions = &mut new.functions[0]
            .edit_joined()
            .indirect_sites
            .as_mut()
            .expect("inventory")[0]
            .evidence
            .conditions;
        conditions.stack_frame = stack;
        conditions.open_call_preservation = !stack;
        let changed = &report(&old, &new)["changed_functions"][0]["indirect_sites"]["changed"][0];
        assert_eq!(
            changed["after"][field], true,
            "missing indirect-site change for {field}"
        );
        assert!(changed["before"].get(field).is_none());
        let mut text = Vec::new();
        compare(&old, &new)
            .expect("compatible snapshots")
            .text(&mut text)
            .expect("text");
        assert!(
            String::from_utf8(text)
                .expect("UTF-8")
                .lines()
                .any(|line| line.starts_with("  ~ indirect ") && line.contains(token))
        );
    }
}

#[test]
fn indirect_site_declared_body_is_reported_as_a_change() {
    let old = image('a', vec![dispatch(0x10, 0x80, vec![Pc(1, 0x20)])]);
    let mut new = old.clone();
    new.functions[0]
        .edit_joined()
        .indirect_sites
        .as_mut()
        .expect("inventory")[0]
        .evidence
        .conditions
        .declared_body = true;
    let raw = report(&old, &new);
    assert_eq!(
        raw["changed_functions"][0]["indirect_sites"]["changed"][0]["after"]["declared_body"],
        true
    );
    let mut text = Vec::new();
    compare(&old, &new)
        .expect("compatible snapshots")
        .text(&mut text)
        .expect("text");
    assert!(
        String::from_utf8(text)
            .expect("UTF-8")
            .lines()
            .any(|line| line.starts_with("  ~ indirect ") && line.contains("declared-contract"))
    );
}

#[test]
fn local_unknown_cause_changes_are_reported() {
    let mut old = image('a', vec![function("writer", 1, 0x10)]);
    old.functions[0].edit_machine().effects.unknown_write = true;
    let mut new = old.clone();
    new.functions[0]
        .edit_local()
        .unknown_causes
        .write
        .insert(crate::UnknownCause::NonAffineAddress);
    let raw = report(&old, &new);
    assert_eq!(
        raw["changed_functions"][0]["unknown_causes"],
        json!({"before": {}, "after": {"write": ["non_affine_address"]}})
    );
    old.functions[0]
        .edit_local()
        .unknown_causes
        .read
        .insert(UnknownCause::ExportTruncation);
    old.functions[0]
        .edit_local()
        .unknown_causes
        .write
        .insert(UnknownCause::RegionLimit);
    let mut text = Vec::new();
    compare(&old, &new)
        .expect("compatible snapshots")
        .text(&mut text)
        .expect("text");
    let text = String::from_utf8(text).expect("UTF-8");
    assert!(text.contains("unknown memory causes: reads -export_truncation; writes -region_limit +non_affine_address"), "{text}");
}

#[test]
fn placed_accesses_unlisted_counts_and_link_mode_effects_are_compared() {
    let old = image('a', vec![dispatch(0x10, 0x80, vec![])]);
    let mut new = old.clone();
    new.functions[0].edit_local().accesses[0].places = 2;
    new.functions[0].edit_local().unlisted.entry = [2, 1];
    new.functions[0].edit_local().effects_mode = Some(LinkModeEffects {
        bit: true,
        unknown_read: true,
        ..Default::default()
    });

    let raw = report(&old, &new);
    let row = &raw["changed_functions"][0];
    assert_eq!(row["touches"]["added"][0]["places"], 2);
    assert_eq!(row["unlisted"]["after"]["entry"], json!([2, 1]));
    assert_eq!(row["effects_mode"]["after"]["unknown_read"], true);

    let diff = compare(&old, &new).expect("compatible snapshots");
    let mut text = Vec::new();
    diff.text(&mut text).expect("text");
    let text = String::from_utf8(text).expect("UTF-8");
    for fragment in [
        "places=2",
        "unlisted places (reads/writes): entry 0/0 -> 2/1",
        "link-mode effects: None -> Some(",
    ] {
        assert!(text.contains(fragment), "{text}");
    }
    let summary = Summary::new(&diff, &old, &new, 1);
    for (name, removed) in [
        ("local touches", 1),
        ("unlisted places", 0),
        ("link-mode effects", 0),
    ] {
        let fact = summary
            .facts
            .iter()
            .find(|f| f.fact == name)
            .expect("summary fact");
        assert_eq!(
            (fact.moved.functions, fact.moved.added, fact.moved.removed),
            (1, 1, removed),
            "{name}"
        );
    }
}

#[test]
fn link_mode_and_mode_fixed_return_are_distinct_causes() {
    let mut old = image('a', vec![function("conditional", 1, 0x10)]);
    old.functions[0].edit_machine().effects.unknown_read = true;
    old.functions[0]
        .edit_local()
        .unknown_causes
        .read
        .insert(UnknownCause::LinkMode);
    let mut new = old.clone();
    let read = &mut new.functions[0].edit_local().unknown_causes.read;
    read.remove(UnknownCause::LinkMode);
    read.insert(UnknownCause::ModeFixedReturn);

    let raw = report(&old, &new);
    assert_eq!(
        raw["changed_functions"][0]["unknown_causes"],
        json!({"before": {"read": ["link_mode"]}, "after": {"read": ["mode_fixed_return"]}})
    );
}

#[test]
fn a_row_that_gains_an_unmodeled_instruction_is_a_changed_function() {
    let left = image(
        'a',
        vec![function("wrapper", 1, 0x10), function("same", 1, 0x20)],
    );
    let mut right = left.clone();
    right.functions[0].edit_local().unmodeled = true;
    let raw = report(&left, &right);
    assert_eq!(
        raw["changed_functions"].as_array().map(Vec::len),
        Some(1),
        "{raw}"
    );
    assert_eq!(
        raw["changed_functions"][0]["unmodeled"],
        json!({"before": false, "after": true})
    );
    let mut text = Vec::new();
    compare(&left, &right)
        .expect("compatible snapshots")
        .text(&mut text)
        .expect("rendered diff");
    let text = String::from_utf8(text).expect("UTF-8 diff");
    assert!(
        text.contains("Functions: 2 matched, 0 added, 0 removed, 1 changed")
            && text.contains("  holds an unmodeled instruction: false -> true"),
        "{text}"
    );
}

fn fact(register: u16, hi: u64) -> RegisterFact {
    RegisterFact {
        register,
        bits: 32,
        unsigned: (0, hi),
        signed: (0, hi as i64),
        known_zero: !hi & 0xffff_ffff,
        known_one: 0,
    }
}

#[test]
fn return_values_and_their_link_mode_are_compared_per_register() {
    let mut left = image(
        'a',
        vec![function("getter", 1, 0x10), function("same", 1, 0x20)],
    );
    left.functions[0].edit_transfers().returns = vec![fact(0, 0xff), fact(1, 0xf)];
    left.functions[1].edit_transfers().returns = vec![fact(0, 1)];
    let mut right = left.clone();
    assert_eq!(report(&left, &right)["changed_functions"], json!([]));
    // One register's bound widens, one fact goes, one appears, and the
    // summary becomes conditional on the link mode.
    right.functions[0].edit_transfers().returns = vec![fact(0, 0xffff), fact(2, 0x3)];
    right.functions[0].edit_transfers().returns_mode = Some(true);
    let raw = report(&left, &right);
    assert_eq!(raw["format"], "custom-ir-index-diff-v3");
    let changes = raw["changed_functions"]
        .as_array()
        .expect("changed functions");
    assert_eq!(changes.len(), 1, "{raw}");
    let registers = |side: &str| -> Vec<u64> {
        changes[0]["returns"][side]
            .as_array()
            .expect("facts")
            .iter()
            .map(|f| f["register"].as_u64().expect("register"))
            .collect()
    };
    assert_eq!(
        (registers("removed"), registers("added")),
        (vec![0, 1], vec![0, 2])
    );
    assert_eq!(
        changes[0]["returns"]["added"][0]["unsigned"],
        json!([0, 0xffff])
    );
    assert_eq!(
        changes[0]["returns_mode"],
        json!({"before": null, "after": true})
    );
    let mut text = Vec::new();
    compare(&left, &right)
        .expect("compatible snapshots")
        .text(&mut text)
        .expect("rendered diff");
    let text = String::from_utf8(text).expect("UTF-8 diff");
    for line in [
        "  - return value r0:bv32 unsigned [0x0, 0xff] signed [0, 255] known-zero 0xffffff00 known-one 0x0\n",
        "  + return value r0:bv32 unsigned [0x0, 0xffff] signed [0, 65535] known-zero 0xffff0000 known-one 0x0\n",
        "  - return value r1:bv32",
        "  + return value r2:bv32",
        "  return values conditional on link mode: None -> Some(true)\n",
    ] {
        assert!(text.contains(line), "missing {line:?} in\n{text}");
    }
    // A failed side has no facts to compare: only the failure is a change.
    right.functions[0].fixture_failure("budget".into());
    let failed = &report(&left, &right)["changed_functions"][0];
    assert!(
        failed.get("returns").is_none() && failed.get("returns_mode").is_none(),
        "{failed}"
    );
}

#[test]
fn known_caller_arguments_compare_by_named_objects_across_images() {
    use crate::{ArgumentOrigin, CallerArgument, OriginKind};
    let argument = |base: u64| CallerArgument {
        register: 1,
        sites: 3,
        value: None,
        constants: vec![5, base + 8],
        constants_truncated: false,
        nonconstant_sites: 1,
        origins: vec![ArgumentOrigin {
            kind: OriginKind::LoadedWord,
            base,
            register: 0,
            offset: 4,
            stride: 0,
            word: 0,
            bounds: None,
            sites: 1,
        }],
        origins_truncated: false,
    };
    let mut a = image('a', vec![function("callee", 1, 0x10)]);
    let mut b = image('b', vec![function("callee", 1, 0x90)]);
    a.objects.push(ObjectName {
        base: 0x100,
        size: 16,
        name: "table".into(),
        provenance: None,
    });
    b.objects.push(ObjectName {
        base: 0x200,
        size: 16,
        name: "table".into(),
        provenance: None,
    });
    a.functions[0].edit_joined().caller_arguments = vec![argument(0x100)];
    b.functions[0].edit_joined().caller_arguments = vec![argument(0x200)];
    // The same evidence about a relocated object is not a change.
    assert_eq!(report(&a, &b)["changed_functions"], json!([]));

    b.functions[0].edit_joined().caller_arguments[0].constants = vec![6, 0x208];
    b.functions[0].edit_joined().caller_arguments[0].sites = 4;
    b.functions[0].edit_joined().caller_arguments_incomplete = true;
    let raw = report(&a, &b);
    let change = &raw["changed_functions"][0];
    assert_eq!(
        change["caller_arguments_incomplete"],
        json!({"before": false, "after": true})
    );
    let (removed, added) = (
        &change["caller_arguments"]["removed"][0],
        &change["caller_arguments"]["added"][0],
    );
    assert_eq!(
        removed["constants"],
        json!([{"object": "table", "displacement": 8}, {"address": 5}])
    );
    assert_eq!(
        added["constants"],
        json!([{"object": "table", "displacement": 8}, {"address": 6}])
    );
    assert_eq!(
        (removed["sites"].as_u64(), added["sites"].as_u64()),
        (Some(3), Some(4))
    );
    assert_eq!(
        added["origins"][0]["base"],
        json!({"object": "table", "displacement": 0})
    );
    let mut text = Vec::new();
    compare(&a, &b)
        .expect("compatible snapshots")
        .text(&mut text)
        .expect("rendered diff");
    let text = String::from_utf8(text).expect("UTF-8 diff");
    for line in [
        "  - known-caller argument r1 at 3 known sites; no joined bound; constants {table+0x8, 0x5}; 1 sites not one constant; origin loaded word table offset=+0x4 (1 sites)\n",
        "  + known-caller argument r1 at 4 known sites; no joined bound; constants {table+0x8, 0x6}; 1 sites not one constant; origin loaded word table offset=+0x4 (1 sites)\n",
        "  known-caller arguments incomplete: false -> true\n",
    ] {
        assert!(text.contains(line), "missing {line:?} in\n{text}");
    }
    // Within one image nothing is renamed: a moved constant is a change.
    let mut moved = a.clone();
    moved.functions[0].edit_joined().caller_arguments = vec![argument(0x200)];
    assert_eq!(
        report(&a, &moved)["changed_functions"]
            .as_array()
            .map(Vec::len),
        Some(1)
    );
}

#[test]
fn gained_register_values_are_reported() {
    let old = image('a', vec![function("f", 1, 0x10)]);
    let mut new = image('a', vec![function("f", 1, 0x10)]);
    new.functions[0].edit_transfers().returns = vec![fact(0, 0xff)];
    let raw = report(&old, &new);
    assert_eq!(
        raw["changed_functions"][0]["returns"]["added"][0]["register"],
        0
    );
}

fn place(root: PlaceRoot, base: u64, offset: i64) -> ReturnPlace {
    ReturnPlace {
        root,
        base,
        register: 0,
        offset,
        stride: 0,
        word: 0,
        loaded_bits: 0,
        through: None,
        inner: Vec::new(),
        bounds: None,
    }
}

#[test]
fn return_origins_compare_as_place_sets_and_remainders_per_register() {
    let mut left = image('a', vec![function("getter", 1, 0x10)]);
    left.functions[0].edit_transfers().return_origins = vec![crate::ReturnOrigin {
        register: 0,
        places: vec![place(PlaceRoot::Constant, 0x0300_0000, 0)],
    }];
    let mut right = left.clone();
    assert_eq!(report(&left, &right)["changed_functions"], json!([]));
    right.functions[0].edit_transfers().return_origins[0]
        .places
        .insert(0, place(PlaceRoot::Constant, 0, 0));
    right.functions[0].edit_transfers().return_remainders = vec![ReturnRemainder {
        register: 0,
        divisor: 1,
        scoped: None,
    }];
    let raw = report(&left, &right);
    let change = &raw["changed_functions"][0];
    assert_eq!(
        change["return_origins"]["removed"][0]["places"]
            .as_array()
            .map(Vec::len),
        Some(1),
        "{raw}"
    );
    assert_eq!(
        change["return_origins"]["added"][0]["places"]
            .as_array()
            .map(Vec::len),
        Some(2),
        "{raw}"
    );
    assert_eq!(
        change["return_remainders"]["added"],
        json!([{"register": 0, "divisor": 1}])
    );
    let mut text = Vec::new();
    compare(&left, &right)
        .expect("compatible snapshots")
        .text(&mut text)
        .expect("rendered diff");
    let text = String::from_utf8(text).expect("UTF-8 diff");
    for line in [
        "  - return origin r0 at 0x3000000\n",
        "  + return origin r0 at null | 0x3000000\n",
        "  + return remainder r0 by entry r1\n",
    ] {
        assert!(text.contains(line), "missing {line:?} in\n{text}");
    }
}

#[test]
fn scoped_remainder_basis_changes_are_reported() {
    use ir_analysis::value::{
        RemainderBasis, RemainderClaim, RemainderEvidence, RemainderExit, RemainderObligations,
        RemainderScope, RemainderTransport, RemainderTrust, ScopedRemainder,
    };
    let mut left = image('a', vec![function("caller", 0, 0x10)]);
    let claim = RemainderClaim {
        register: 0,
        divisor: 1,
        scoped: ScopedRemainder {
            bits: 64,
            scope: RemainderScope {
                exits: RemainderExit::NormalReturn,
                link_mode: None,
            },
            basis: RemainderBasis {
                trust: RemainderTrust::DerivedFromBody,
                evidence: RemainderEvidence::AbstractInterpretation,
                transport: RemainderTransport::Local,
                depends_on_declarations: false,
            },
            obligations: RemainderObligations::NonzeroEntryDivisor,
        },
    };
    left.functions[0]
        .edit_transfers()
        .remainder_uses
        .push(RemainderUse {
            block: 1,
            callee: Pc(0, 0x50),
            divisor_value: Some(3),
            claim,
        });
    let mut right = left.clone();
    let basis = &mut right.functions[0].edit_transfers().remainder_uses[0]
        .claim
        .scoped
        .basis;
    basis.trust = RemainderTrust::DeclaredContract;
    basis.transport = RemainderTransport::Linked {
        image_sha1: "ff".repeat(20).into(),
    };
    basis.depends_on_declarations = true;
    let diff = report(&left, &right);
    let delta = &diff["changed_functions"][0]["remainder_uses"];
    assert_eq!(
        delta["removed"][0]["claim"]["scoped"]["basis"]["trust"],
        "derived_from_body"
    );
    assert_eq!(
        delta["added"][0]["claim"]["scoped"]["basis"]["trust"],
        "declared_contract"
    );
    assert_eq!(
        delta["added"][0]["claim"]["scoped"]["basis"]["transport"]["linked"]["image_sha1"],
        "ff".repeat(20)
    );
}

#[test]
fn the_summary_totals_flags_and_facts_and_ranks_the_most_changed_rows() {
    let mut left = image(
        'a',
        vec![
            function("caller", 1, 0x10),
            function("firmware", 1, 0x20),
            function("other", 1, 0x30),
        ],
    );
    left.functions[0].edit_machine().effects.unknown_read = true;
    left.functions[2].edit_machine().effects.unknown_read = true;
    let mut right = left.clone();
    right.header.contracts.push("declared bodies".into());
    right.functions[0].edit_machine().effects.unknown_read = false;
    right.functions[0].edit_machine().declared = true;
    right.functions[0].edit_transfers().returns = vec![fact(0, 9)];
    right.functions[1].edit_machine().declared = true;
    right.functions[1].edit_joined().declared_here = true;
    right.functions[1].edit_transfers().return_remainders = vec![ReturnRemainder {
        register: 0,
        divisor: 1,
        scoped: None,
    }];
    let diff = compare(&left, &right).expect("compatible snapshots");
    let summary = Summary::new(&diff, &left, &right, 1);
    let raw = serde_json::to_value(&summary).expect("serializable summary");
    assert_eq!(
        (raw["format"].as_str(), raw["changed_functions"].as_u64()),
        (Some("custom-ir-index-diff-summary-v1"), Some(2))
    );
    let flag = |name: &str| {
        raw["flags"]
            .as_array()
            .expect("flags")
            .iter()
            .find(|f| f["flag"] == name)
            .cloned()
            .expect("flag total")
    };
    assert_eq!(
        flag("unknown-read"),
        json!({"flag": "unknown-read", "before": 2, "after": 1, "compared": true, "lost": 1, "gained": 0})
    );
    assert_eq!(
        flag("declared-contract"),
        json!({"flag": "declared-contract", "before": 0, "after": 2, "compared": true, "lost": 0, "gained": 2})
    );
    let fact = |name: &str| {
        raw["facts"]
            .as_array()
            .expect("facts")
            .iter()
            .find(|f| f["fact"] == name)
            .cloned()
            .expect("fact total")
    };
    assert_eq!(
        fact("return values"),
        json!({"fact": "return values", "functions": 1, "removed": 0, "added": 1})
    );
    assert_eq!(
        fact("return remainders"),
        json!({"fact": "return remainders", "functions": 1, "removed": 0, "added": 1})
    );
    // The caller gained a flag, lost one and gained a return value; the
    // declared body gained a flag and a remainder.
    assert_eq!(
        raw["top"],
        json!([{"function": {"name": "caller", "entry": [1, 0x10]}, "items": 3,
        "flags": {"removed": ["unknown-read"], "added": ["declared-contract"]}, "touches_removed": 0, "touches_added": 0}])
    );
    let mut text = Vec::new();
    summary.text(&mut text).expect("rendered summary");
    let text = String::from_utf8(text).expect("UTF-8 summary");
    for line in [
        "+ contract: declared bodies\n",
        "Functions: 3 matched, 0 added, 0 removed, 2 changed\n",
        "  caller@0x10/ctx1: 3 items; touches +0 / -0; +declared-contract; -unknown-read\n",
    ] {
        assert!(text.contains(line), "missing {line:?} in\n{text}");
    }
    let lines = |flag: &str| {
        text.lines()
            .filter(|line| line.split_whitespace().next() == Some(flag))
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    assert_eq!(
        lines("unknown-read")
            .iter()
            .map(|line| line.split_whitespace().collect::<Vec<_>>())
            .collect::<Vec<_>>(),
        [["unknown-read", "2", "->", "1", "+0", "/", "-1"]]
    );
    // Flags no row of either snapshot has are left out.
    assert!(lines("device-read").is_empty(), "{text}");
}

#[test]
fn flags_and_scope_only_changes_are_counted() {
    let old = image(
        'a',
        vec![function("host", 1, 0x10), function("getter", 1, 0x20)],
    );
    let mut new = old.clone();
    new.functions[0].edit_local().unmodeled = true;
    new.functions[0].edit_machine().effects.guarded = true;
    let raw = report(&old, &new);
    assert_eq!(
        raw["changed_functions"][0]["unmodeled"],
        json!({"before":false,"after":true})
    );
    assert_eq!(
        raw["changed_functions"][0]["flags"]["added"],
        json!(["guarded-effects"])
    );
    let diff = compare(&old, &new).expect("compatible snapshots");
    let summary =
        serde_json::to_value(Summary::new(&diff, &old, &new, 5)).expect("serializable summary");
    let unmodeled = summary["flags"]
        .as_array()
        .expect("flags")
        .iter()
        .find(|f| f["flag"] == "unmodeled-instruction")
        .cloned();
    assert_eq!(
        unmodeled,
        Some(
            json!({"flag": "unmodeled-instruction", "before": 0, "after": 1, "compared": true, "lost": 0, "gained": 1})
        )
    );

    // Facts that only change scope still count, and rank the row.
    let mut left = image('a', vec![function("getter", 1, 0x20)]);
    left.functions[0].edit_transfers().returns = vec![fact(0, 7)];
    let mut right = left.clone();
    right.functions[0].edit_transfers().returns_mode = Some(true);
    let diff = compare(&left, &right).expect("compatible snapshots");
    let summary =
        serde_json::to_value(Summary::new(&diff, &left, &right, 5)).expect("serializable summary");
    let scope = summary["facts"]
        .as_array()
        .expect("facts")
        .iter()
        .find(|f| {
            f["fact"]
                .as_str()
                .is_some_and(|f| f.starts_with("scope of facts"))
        })
        .cloned();
    assert_eq!(
        scope.map(|f| (f["functions"].clone(), f["added"].clone())),
        Some((json!(1), json!(1)))
    );
    assert_eq!(summary["top"][0]["items"], 2);
}

#[test]
fn proved_receipt_marks_are_compared_separately() {
    let left = image('a', vec![function("callee", 1, 0x10)]);
    let mut right = left.clone();
    let row = &mut right.functions[0];
    row.edit_local().proved_receipt = true;
    row.edit_joined().proved_receipt_here = true;
    row.edit_joined().proved_receipt_callers = true;
    let raw = report(&left, &right);
    let delta = &raw["changed_functions"][0];
    assert_eq!(delta["flags"]["added"], json!(["proved-receipt"]));
    assert_eq!(
        delta["proved_receipt_here"],
        json!({"before":false,"after":true})
    );
    assert_eq!(
        delta["proved_receipt_callers"],
        json!({"before":false,"after":true})
    );
}

#[test]
fn range_specialization_is_compared() {
    let left = image('a', vec![function("caller", 1, 0x10)]);
    let mut right = left.clone();
    right.functions[0].edit_machine().effects.range_specialized = true;
    let raw = report(&left, &right);
    assert_eq!(
        raw["changed_functions"][0]["flags"]["added"],
        json!(["range-specialized-effects"])
    );
}

#[test]
fn repeated_links_in_return_places_are_compared() {
    let mut before = image('a', vec![function("walk", 1, 0x10)]);
    let mut first = place(PlaceRoot::LoadedThrough, 0, 0);
    first.through = Some(crate::PlaceCell {
        root: PlaceRoot::EntryRegister,
        base: 0,
        register: 0,
        offset: 4,
        step: 0,
        bits: 32,
        word: 0,
        loaded_bits: 0,
        repeated: false,
    });
    before.functions[0].edit_transfers().return_origins = vec![crate::ReturnOrigin {
        register: 0,
        places: vec![first],
    }];
    let mut after = before.clone();
    after.functions[0].edit_transfers().return_origins[0].places[0]
        .through
        .as_mut()
        .expect("one link")
        .repeated = true;
    let raw = report(&before, &after);
    assert_eq!(
        raw["changed_functions"][0]["return_origins"]["added"][0]["places"][0]["through"]["repeated"],
        true
    );
}

#[test]
fn out_writes_are_compared() {
    let left = image('a', vec![function("callee", 1, 0x10)]);
    let mut right = left.clone();
    *right.functions[0].edit_out_writes() = vec![OutWrite {
        register: 0,
        offset: 8,
        bits: 32,
        big_endian: false,
        return_min_bytes: None,
        value: Some(fact(0, 7)),
        places: Vec::new(),
        dispatch_table: None,
    }];
    let raw = report(&left, &right);
    assert_eq!(
        raw["changed_functions"][0]["out_writes"]["added"][0]["offset"],
        json!(8)
    );
}

#[test]
fn dispatch_slot_and_vptr_are_compared() {
    let mut old = image('a', vec![dispatch(0x10, 0x80, vec![Pc(1, 0x20)])]);
    old.functions[0]
        .edit_joined()
        .indirect_sites
        .as_mut()
        .expect("inventory")[0]
        .origin = SiteOrigin::TableRun;
    let mut new = old.clone();
    new.functions[0]
        .edit_joined()
        .indirect_sites
        .as_mut()
        .expect("inventory")[0]
        .evidence
        .slot = Some(DispatchSlot {
        offset: 0x18,
        vptr: None,
    });
    let raw = report(&old, &new);
    assert_eq!(
        raw["changed_functions"][0]["indirect_sites"]["changed"][0]["after"]["slot"],
        json!({"offset": 0x18})
    );
    old.functions[0]
        .edit_joined()
        .indirect_sites
        .as_mut()
        .expect("inventory")[0]
        .evidence
        .slot = Some(DispatchSlot {
        offset: 0x18,
        vptr: Some(-0x40),
    });
    let raw = report(&old, &new);
    let changed = &raw["changed_functions"][0]["indirect_sites"]["changed"][0];
    assert_eq!(
        changed["before"]["slot"],
        json!({"offset": 0x18, "vptr": -0x40})
    );
    assert_eq!(changed["after"]["slot"], json!({"offset": 0x18}));
    let mut text = Vec::new();
    compare(&old, &new)
        .expect("compatible snapshots")
        .text(&mut text)
        .expect("text");
    let text = String::from_utf8(text).expect("UTF-8");
    assert!(
        text.contains("slot=+0x18 vptr=-0x40") && text.contains("slot=+0x18 vptr=?"),
        "{text}"
    );
}

#[test]
fn diff_rejects_an_old_index() {
    let path =
        std::env::temp_dir().join(format!("custom-ir-diff-old-{}.index", std::process::id()));
    let mut bytes = Vec::new();
    image('a', Vec::new())
        .write(&mut bytes)
        .expect("current snapshot");
    let current = String::from_utf8(bytes).expect("NDJSON");
    let version = crate::CURRENT_SCHEMA_VERSION;
    let old = version - 1;
    std::fs::write(
        &path,
        current.replacen(
            &format!("\"version\":{version}"),
            &format!("\"version\":{old}"),
            1,
        ),
    )
    .expect("fixture");
    let result = crate::WorkspaceSession::open(&path).map(|_| ());
    std::fs::remove_file(path).expect("remove fixture");
    assert!(result.expect_err("old snapshot").contains(&format!(
        "unsupported index version {old} (expected {version})"
    )));
}

#[test]
fn type_signature_changes_are_totaled_without_inflating_changed_functions() {
    let left = image(
        'a',
        vec![
            function("alpha", 1, 0x10),
            function("beta", 1, 0x20),
            function("failed", 1, 0x30),
        ],
    );
    let mut right = left.clone();
    let shape_with = |offset, width, write| crate::Shape {
        fields: vec![crate::ShapeFieldGroup::Field(crate::ShapeField {
            offset,
            width,
            reads: if write {
                Vec::new()
            } else {
                vec![crate::PortType::default()]
            },
            writes: if write {
                vec![crate::PortType::default()]
            } else {
                Vec::new()
            },
        })],
        ..Default::default()
    };
    right.functions[0].edit_local().shapes = vec![shape_with(0, 32, false)];
    let port = crate::PortType {
        scalar: crate::PortScalar::Pointer,
        shape: Some(crate::ShapeRef(0)),
        ..Default::default()
    };
    right.functions[0]
        .edit_local()
        .input_types
        .insert(0, port.clone());
    right.functions[1].edit_local().shapes = vec![shape_with(4, 64, true)];
    right.functions[1].edit_local().output_types.insert(0, port);
    right.functions[2].edit_local().shapes = vec![crate::Shape::default()];
    let mut left_with_fail = left;
    left_with_fail.functions[2].fixture_failure("budget".into());
    right.functions[2].fixture_failure("budget".into());

    let diff = compare(&left_with_fail, &right).expect("compatible snapshots");
    let raw = serde_json::to_value(&diff).expect("json");
    assert_eq!(raw["changed_functions"], json!([]));
    assert_eq!(
        raw["type_signatures"],
        json!({"functions": 2, "input_types": 1, "output_types": 1, "shapes": 2})
    );
    let summary = Summary::new(&diff, &left_with_fail, &right, 5);
    let summary_json = serde_json::to_value(&summary).expect("summary json");
    assert_eq!(summary_json["changed_functions"], 0);
    assert_eq!(
        summary_json["type_signatures"],
        json!({"functions": 2, "input_types": 1, "output_types": 1, "shapes": 2})
    );
    let expected = "Structural type signatures (not counted in changed functions): 2 matched rows (1 input_types, 1 output_types, 2 shapes)";
    let mut diff_text = Vec::new();
    diff.text(&mut diff_text).expect("diff text");
    assert!(
        String::from_utf8(diff_text)
            .expect("UTF-8")
            .contains(expected)
    );
    let mut summary_text = Vec::new();
    summary.text(&mut summary_text).expect("summary text");
    assert!(
        String::from_utf8(summary_text)
            .expect("UTF-8")
            .contains(expected)
    );
}
