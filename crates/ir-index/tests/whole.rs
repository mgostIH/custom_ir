use arch_common::{Lifted, Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use ir_analysis::{discover::{Discovery, Limits, ObservedTargetKind, ObservedTargets, discover, discover_with_observed}, effects::DelegationLimits, Pc};
use ir_index::{Completeness, PublishedSummary, Header, Index, SiteKind, SiteOrigin, VIA_CALL_TRUNCATED, whole};
use ir_core::{ast::BlockId, provenance::{Address, Site, SourceInst}, text::parse};
use std::collections::{BTreeMap, BTreeSet};

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

const MAIN: u64 = 4096;
const CALLEE: u64 = 8192;
const OTHER: u64 = 12288;

const CALLER: &str = "fn @caller() -> () {
entry:
    %base: bv32 = read_reg[1, bv32]
    write_reg[0, bv32] %base
    call 0:bv32, 8192:bv32, after_call
after_call:
    %kept: bv32 = read_reg[0, bv32]
    write_reg[2, bv32] %kept
    write_reg[1, bv32] 0:bv32
    ret
}";

const CALLER_WITH_UNKNOWN_NEXT_CALL: &str = "fn @caller() -> () {
entry:
    %base: bv32 = read_reg[1, bv32]
    write_reg[0, bv32] %base
    call 0:bv32, 8192:bv32, after_call
after_call:
    %target: bv32 = read_reg[4, bv32]
    call 0:bv32, %target, done
done:
    write_reg[0, bv32] 0:bv32
    write_reg[1, bv32] 0:bv32
    ret
}";

const BODY: &str = "fn @callee() -> () {
entry:
    %base: bv32 = read_reg[0, bv32]
    %field: bv32 = add %base, 4:bv32
    %payload: bv32 = read_mem[bv32, le, align=4] %field
    %input: bv32 = read_input[1, bv32]
    write_reg[0, bv32] %payload
    write_reg[1, bv32] %input
    ret
}";

const CELL: u64 = 0x0300_5d8c;
const CELL_CALLER: &str = "fn @cell_caller() -> () {
    entry:
        %p: bv32 = read_mem[bv32, le, align=4] 0x03005d8c:bv32
        write_reg[0, bv32] %p
        call 0:bv32, 8192:bv32, done
    done: ret
}";

fn decode(a: Address, programs: &[(u64, &str)]) -> Result<Option<Lifted>, String> {
    let Some((_, text)) = programs.iter().find(|(pc, _)| a == at(*pc)) else {
        return Ok(None);
    };
    Ok(Some(Lifted::new(parse(text)?, Default::default(), 4)))
}

fn root(entry: Address, programs: &[(u64, &str)]) -> Result<Discovery, String> {
    let limits = Limits { max_functions: 1, ..Limits::default() };
    discover(&[entry], &AAPCS, &[], limits, |a| decode(a, programs), None)
}

fn named(pc: u64, name: &str) -> (Address, String) {
    (at(pc), name.into())
}

fn summary(index: &[PublishedSummary], pc: u64) -> &PublishedSummary {
    index.iter().find(|f| f.entry == Pc::from(at(pc))).expect("function summary")
}

const UNKNOWN_WRITER: &str = "fn @writer() -> () {
    entry:
        %a: bv32 = read_input[1, bv32]
        %b: bv32 = read_input[2, bv32]
        %address: bv32 = mul %a, %b
        write_mem[bv8, le, align=1] %address, 0:bv8
        ret
}";

#[test]
fn unknown_causes_record_a_non_affine_write() -> Result<(), String> {
    let (functions, _) = whole::build(&BTreeMap::from([named(CALLEE, "writer")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(CALLEE, UNKNOWN_WRITER)]))?;
    let writer = summary(&functions, CALLEE);
    assert!(writer.machine().effects.unknown_write);
    assert!(writer.local().unknown_causes.read.is_empty());
    assert_eq!(writer.local().unknown_causes.write.iter().collect::<Vec<_>>(), [ir_index::UnknownCause::NonAffineAddress]);
    Ok(())
}

fn cause_index(functions: Vec<PublishedSummary>) -> Index {
    Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&"ab".repeat(20), "gba", "aapcs", Default::default()),
        contracts: vec![] }, functions, ..Index::default() }
}

#[test]
fn unknown_causes_rank_an_inherited_write_once_per_consumer() -> Result<(), String> {
    let caller = "fn @caller() -> () {
        entry: call 0:bv32, 8192:bv32, another
        another: call 0:bv32, 8192:bv32, done
        done: ret
    }";
    let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "caller"), named(CALLEE, "writer")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, caller), (CALLEE, UNKNOWN_WRITER)]))?;
    let index = cause_index(functions);
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let wire = String::from_utf8(bytes).expect("NDJSON");
    let cold = Index::read(wire.as_bytes())?;
    let caller = summary(&cold.functions, MAIN);
    assert!(caller.machine().effects.unknown_write && caller.local().unknown_causes.is_empty());
    assert!(caller.joined().calls.iter().any(|e| e.target == at(CALLEE).into()));
    let mut report = Vec::new();
    cold.query("--unknown-causes", None, &mut report)?;
    let report = String::from_utf8(report).expect("text");
    println!("{report}");
    for line in ["Unknown writes: 2 blocked functions (0 whose analysis failed, 0 unattributed)",
        "non_affine_address: 2 distinct consumers", "writer@0x2000/ctx0: non_affine_address (2 consumers)"]
    {
        assert!(report.contains(line), "missing {line:?}: {report}");
    }
    // Round 16: `--function` names the local causes, or says they come from a callee.
    let mut function = Vec::new();
    cold.query("--function", Some("caller"), &mut function)?;
    let function = String::from_utf8(function).expect("text");
    assert!(function.contains("unknown writes: no local cause; they come from a callee"), "{function}");
    let mut function = Vec::new();
    cold.query("--function", Some("writer"), &mut function)?;
    assert!(String::from_utf8(function).expect("text").contains("unknown writes: local causes non_affine_address"));
    let mut effects = Vec::new();
    cold.query("--transitive-effects", Some("caller"), &mut effects)?;
    let effects = String::from_utf8(effects).expect("text");
    assert!(effects.contains("unknown writes enter through local causes in the subtree:")
        && effects.contains("non_affine_address in 1 function: writer@0x2000/ctx0"), "{effects}");
    let old_wire = wire.replacen(&format!("\"version\":{}", ir_index::CURRENT_SCHEMA_VERSION), "\"version\":8", 1);
    assert_eq!(Index::read(old_wire.as_bytes()).expect_err("V8 index"), format!("unsupported index version 8 (expected {})", ir_index::CURRENT_SCHEMA_VERSION));
    Ok(())
}

/// Round 16: a callee the image holds no bytes for is an external target of
/// its caller's edge, not a failed row, and takes no slot of the function cap.
#[test]
fn a_bodiless_callee_is_external_and_free_of_the_function_cap() -> Result<(), String> {
    let caller = "fn @caller() -> () {
entry:
    call 0:bv32, 12288:bv32, second
second:
    call 0:bv32, 8192:bv32, done
done:
    ret
}";
    let (functions, profile) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[],
        Limits { max_functions: 2, ..Limits::default() }, |entry| root(entry, &[(MAIN, caller), (CALLEE, BODY)]))?;
    assert_eq!(profile.failed_functions, 0);
    let entries: Vec<_> = functions.iter().map(|f| f.entry).collect();
    assert_eq!(entries, [Pc::from(at(MAIN)), Pc::from(at(CALLEE))]);
    let edge = summary(&functions, MAIN).joined().calls.iter().find(|e| e.target == at(OTHER).into()).expect("external edge");
    assert_eq!(edge.kind, ir_index::EdgeKind::DirectExternal);
    Ok(())
}

#[test]
fn unknown_causes_record_export_truncation_without_an_unknown_body() -> Result<(), String> {
    use std::fmt::Write as _;
    let writes = |spacing: u32| {
        let mut writer = "fn @many() -> () {\nentry:\n".to_owned();
        for n in 0..129 {
            writeln!(writer, "write_mem[bv8, le, align=1] {}:bv32, 1:bv8", 0x0200_0000 + n * spacing).expect("string");
        }
        writer.push_str("ret\n}");
        writer
    };
    // Round 16: nearby regions past the export cap merge into one hull of
    // their bytes, so the caller imports them all and nothing is cut.
    let near = writes(4);
    let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "caller"), named(CALLEE, "many")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, CALLER), (CALLEE, &near)]))?;
    assert!(summary(&functions, CALLEE).local().unknown_causes.is_empty());
    assert!(!summary(&functions, MAIN).machine().effects.unknown_write);
    // Regions farther apart than a hull may span are still cut.
    let writer = writes(0x2_0000);
    let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "caller"), named(CALLEE, "many")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, CALLER), (CALLEE, &writer)]))?;
    let leaf = summary(&functions, CALLEE);
    assert!(!leaf.machine().effects.unknown_write);
    assert_eq!(leaf.local().unknown_causes.write.iter().collect::<Vec<_>>(), [ir_index::UnknownCause::ExportTruncation]);
    let caller = summary(&functions, MAIN);
    assert!(caller.machine().effects.unknown_write && caller.local().unknown_causes.is_empty());
    let mut report = Vec::new();
    cause_index(functions).query("--unknown-causes", None, &mut report)?;
    let report = String::from_utf8(report).expect("text");
    assert!(report.contains("many@0x2000/ctx0: export_truncation (1 consumers)"), "{report}");
    Ok(())
}

const PICK: &str = "fn @pick() -> () {
    entry:
        %which: bv1 = read_input[1, bv1]
        %p: bv32 = select %which, 0x02000000:bv32, 0x03000004:bv32
        write_reg[0, bv32] %p
        ret
}";
const STORE: &str = "fn @store() -> () {
    entry:
        call 0:bv32, 8192:bv32, done
    done:
        %p: bv32 = read_reg[0, bv32]
        write_mem[bv8, le, align=1] %p, 1:bv8
        ret
}";

/// Round 16 (live RE): a store through what a callee returns, one of two
/// places, is in the caller's row and in its displays, marked as placed by
/// the effect analysis and as a may-touch. A row whose writes are all
/// placed never shows no write while it claims every access has a region.
#[test]
fn a_store_through_a_two_place_return_is_recorded_and_shown() -> Result<(), String> {
    let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "store"), named(CALLEE, "pick")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, STORE), (CALLEE, PICK)]))?;
    let store = summary(&functions, MAIN);
    assert!(!store.machine().effects.unknown_write, "{store:?}");
    let mut writes: Vec<_> = store.local().accesses.iter().filter(|a| a.write).map(|a| (a.base.wrapping_add_signed(a.offset), a.places)).collect();
    writes.sort_unstable();
    assert_eq!(writes, [(0x0200_0000, 2), (0x0300_0004, 2)], "{store:?}");
    let (index, bytes) = snapshot(functions)?;
    let cold = Index::read(bytes.as_slice())?;
    assert_eq!(cold.functions, index.functions);
    let invalid = String::from_utf8(bytes).expect("NDJSON").replacen("\"places\":2", "\"places\":5", 1);
    assert!(Index::read(invalid.as_bytes()).expect_err("invalid placed count").contains("invalid placed access"));
    let mut function = Vec::new();
    cold.query("--function", Some("store"), &mut function)?;
    let function = String::from_utf8(function).expect("text");
    assert!(function.contains("local accesses (2):")
        && function.contains("W global 0x2000000 bv8 [placed by the effect analysis: one of 2 places, may touch]"), "{function}");
    let mut effects = Vec::new();
    cold.query("--transitive-effects", Some("store"), &mut effects)?;
    let effects = String::from_utf8(effects).expect("text");
    assert!(effects.contains("writes beyond recorded regions: none: every modeled access has a region")
        && effects.contains("direct globals: 2 (2 touched by the function itself, 0 only below it); R0 W2")
        && effects.contains("1 placed by the effect analysis, 1 of them at one of several places (may touch)"), "{effects}");
    let mut layout = Vec::new();
    cold.query("--global-struct", Some("0x3000004"), &mut layout)?;
    assert!(String::from_utf8(layout).expect("text").contains("in store@0x1000/ctx0 witness=unavailable [placed by the effect analysis: one of 2 places"));
    Ok(())
}

#[test]
fn display_omissions_and_unconstrained_stack_indices_never_prove_disjointness() -> Result<(), String> {
    let body = "fn @uncertain() -> () {
        entry:
            %x: bv32 = read_reg[0, bv32]
            %cond: bv1 = eq %x, 0:bv32
            %p: bv32 = select %cond, 0x20:bv32, 0x2000000:bv32
            %v: bv8 = read_mem[bv8, le, align=1] %p
            %sp: bv32 = read_reg[13, bv32]
            %scaled: bv32 = shl %x, 2:bv32
            %dst: bv32 = add %sp, %scaled
            write_mem[bv8, le, align=1] %dst, %v
            ret
        }";
    let (rows, _) = whole::build(&BTreeMap::from([named(MAIN, "uncertain")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, body)]))?;
    let f = summary(&rows, MAIN);
    assert!(f.failure().is_none());
    for fp in [&f.joined().direct_globals, &f.joined().transitive_globals] {
        assert!(fp.may_read(0x20..0x21) && fp.may_read(0x0200_0000..0x0200_0001));
        assert!(fp.may_write(0x0300_0010..0x0300_0011));
    }
    Ok(())
}

#[test]
fn unknown_causes_distinguish_load_depth_and_origin_set_caps() -> Result<(), String> {
    let deep = "fn @deep() -> () {
        entry:
            %a: bv32 = read_mem[bv32, le, align=4] 0x02000000:bv32
            %b: bv32 = read_mem[bv32, le, align=4] %a
            %nested: bv32 = add %b, 4:bv32
            %c: bv32 = read_mem[bv32, le, align=4] %nested
            %last: bv32 = add %c, 8:bv32
            %d: bv32 = read_mem[bv32, le, align=4] %last
            write_mem[bv8, le, align=1] %d, 0:bv8
            ret
    }";
    let wide = "fn @wide() -> () {
        entry:
            %a: bv32 = read_reg[0, bv32]
            %b: bv32 = read_reg[1, bv32]
            %c: bv32 = read_reg[2, bv32]
            %d: bv32 = read_reg[3, bv32]
            %e: bv32 = read_reg[13, bv32]
            %x: bv1 = read_input[1, bv1]
            %y: bv1 = read_input[2, bv1]
            %z: bv1 = read_input[3, bv1]
            %t: bv1 = read_input[4, bv1]
            %ab: bv32 = select %x, %a, %b
            %cd: bv32 = select %y, %c, %d
            %abcd: bv32 = select %z, %ab, %cd
            %abcde: bv32 = select %t, %abcd, %e
            jump after(%abcde)
        after(%ptr: bv32):
            write_mem[bv8, le, align=1] %ptr, 0:bv8
            ret
    }";
    let (rows, _) = whole::build(&BTreeMap::from([named(MAIN, "deep"), named(CALLEE, "wide")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, deep), (CALLEE, wide)]))?;
    for (pc, cause) in [(MAIN, ir_index::UnknownCause::LoadDepthLimit), (CALLEE, ir_index::UnknownCause::OriginSetLimit)] {
        let row = summary(&rows, pc);
        assert!(row.machine().effects.unknown_write);
        assert_eq!(row.local().unknown_causes.write.iter().collect::<Vec<_>>(), [cause], "{row:?}");
    }
    Ok(())
}

#[test]
fn streamed_fixed_return_export_is_closed_only_at_a_checked_call() -> Result<(), String> {
    let leaf = "fn @fixed() -> () {
        entry:
            %base: bv32 = read_reg[0, bv32]
            %field: bv32 = add %base, 4:bv32
            %payload: bv32 = read_mem[bv32, le, align=4] %field
            %extra: bv32 = read_reg[2, bv32]
            %other: bv8 = read_mem[bv8, le, align=1] %extra
            %link: bv32 = read_reg[14, bv32]
            %target: bv32 = and %link, 0xfffffffc:bv32
            indirect_jump 0:bv32, %target
    }";
    let entries = BTreeMap::from([named(MAIN, "caller")]);
    for (token, matched) in [("", false), ("write_reg[14, bv32] 4100:bv32", true),
        ("write_reg[14, bv32] 4101:bv32", false)]
    {
        let body = CELL_CALLER.replace("call 0:bv32", &format!("{token}\n        call 0:bv32"));
        let (index, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry|
            root(entry, &[(MAIN, &body), (CALLEE, leaf)]))?;
        assert_eq!(profile.failed_functions, 0);
        let callee = summary(&index, CALLEE);
        assert!(callee.machine().effects.unresolved_indirect);
        assert!(callee.machine().effects.host_observer);
        assert!(!callee.machine().effects.arch_host_observer);
        assert_eq!(callee.local().direct_inputs, [0, 2, 14]);
        assert!(!callee.local().input_types.contains_key(&14));
        // Closed at a call that establishes the even link bit, and only there.
        assert_eq!(callee.local().effects_mode, Some(ir_index::LinkModeEffects { bit: false, ..Default::default() }));
        // A snapshot keeps it; one whose row claims known effects beside it, or a
        // delegated witness with a placed-access count, is refused.
        let (mut cold, bytes) = snapshot(index.clone())?;
        assert_eq!(Index::read(bytes.as_slice())?.functions, cold.functions);
        let row = cold.functions.iter_mut().find(|f| f.entry == at(CALLEE).into()).expect("callee row");
        let mut forged = serde_json::to_value(&*row).expect("row");
        forged["component"]["result"]["body"]["machine"]["effects"]["unknown_read"] = false.into();
        *row = serde_json::from_value(forged).expect("wire shape");
        let refused = |index: &Index| {
            let mut tampered = Vec::new();
            index.write(&mut tampered).and_then(|()| Index::read(tampered.as_slice()).map(drop)).expect_err("a tampered snapshot")
        };
        assert!(refused(&cold).contains("link-mode effects"));
        if matched {
            let (mut cold, _) = snapshot(index.clone())?;
            let row = cold.functions.iter_mut().find(|f| !f.local().delegated_accesses.is_empty()).expect("a delegated witness");
            let mut forged = serde_json::to_value(&*row).expect("row");
            let mut access = row.local().delegated_accesses[0].access.clone();
            access.places = 2;
            forged["component"]["result"]["body"]["local"]["delegated_accesses"][0][4][0][0] = serde_json::json!({"A": access});
            *row = serde_json::from_value(forged).expect("wire shape");
            assert!(refused(&cold).contains("placed-access count"));
        }
        let caller = summary(&index, MAIN);
        assert_eq!(caller.machine().effects.unresolved_indirect, !matched);
        assert_eq!(caller.machine().effects.host_observer, !matched);
        assert!(!caller.machine().effects.arch_host_observer);
        assert_eq!(caller.local().direct_inputs.contains(&2), matched);
        assert_eq!(caller.local().delegated_accesses.iter().any(|d| d.access.offset == 4), matched);
    }
    Ok(())
}

#[test]
fn witnessed_post_barrier_input_is_published_without_a_type_port() -> Result<(), String> {
    let program = "fn @after_barrier() -> () {
        entry: %before: bv32 = read_reg[0, bv32]
               write_mem[bv32, le, align=4] 16388:bv32, %before
               barrier[fence]
               %value: bv32 = read_reg[2, bv32]
               write_mem[bv32, le, align=4] 16384:bv32, %value
               ret
    }";
    let (rows, profile) = whole::build(&BTreeMap::from([named(MAIN, "after_barrier")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, program)]))?;
    assert_eq!(profile.failed_functions, 0);
    let row = summary(&rows, MAIN);
    assert!(row.machine().effects.host_observer && row.machine().effects.arch_host_observer && row.machine().effects.barrier);
    assert_eq!(row.local().direct_inputs, [0, 2]);
    assert!(row.local().inputs.contains(&2));
    assert!(row.local().input_types.contains_key(&0));
    assert!(!row.local().input_types.contains_key(&2));
    Ok(())
}

#[test]
fn recursive_observations_and_closed_reads_survive_export_and_replay() -> Result<(), String> {
    use ir_analysis::effects::{ExportSummary, Placement};
    let programs = [
        (MAIN, "fn @first() -> () {
            entry: %a: bv32 = read_reg[0, bv32]
                   write_mem[bv32, le, align=4] 16384:bv32, %a
                   %choose: bv1 = read_input[1, bv1]
                   br_if %choose, recur, guarded
            recur: call 0:bv32, 8192:bv32, done
            done: ret
            guarded: trap_exit[1]
        }"),
        (CALLEE, "fn @second() -> () {
            entry: %b: bv32 = read_reg[2, bv32]
                   write_mem[bv32, le, align=4] 16388:bv32, %b
                   %choose: bv1 = read_input[1, bv1]
                   br_if %choose, recur, done
            recur: call 0:bv32, 4096:bv32, done
            done: barrier[fence]
                  ret
        }"),
        (OTHER, "fn @open() -> () {
            entry: %d: bv32 = read_reg[1, bv32]
                   write_mem[bv32, le, align=4] 16392:bv32, %d
                   %target: bv32 = read_reg[4, bv32]
                   call 0:bv32, %target, done
            done: ret
        }"),
    ];
    let exports = BTreeSet::from([at(MAIN), at(OTHER)]);
    let entries = BTreeMap::from([named(MAIN, "first"), named(OTHER, "open")]);
    let build = |reuse| whole::build_exporting(&entries, &AAPCS, &[], Limits::default(),
        whole::BuildOptions { exports: Some(&exports), reusable: Some("observations"), reuse, ..Default::default() },
        |entry| root(entry, &programs));
    let (rows, profile, products) = build(None)?;
    assert_eq!(profile.failed_functions, 0);
    for pc in [MAIN, CALLEE] {
        let row = summary(&rows, pc);
        assert!(row.machine().effects.host_observer && row.machine().effects.trap && row.machine().effects.barrier, "{row:?}");
        assert!(row.machine().effects.arch_host_observer, "{row:?}");
        assert_eq!(row.local().direct_inputs, [0, 2], "{row:?}");
    }
    let open = summary(&rows, OTHER);
    assert!(open.machine().effects.host_observer && open.machine().effects.unknown_call, "{open:?}");
    assert!(!open.machine().effects.arch_host_observer, "{open:?}");
    assert_eq!(open.local().direct_inputs, [1, 4], "{open:?}");
    assert!(open.local().inputs.contains(&0) && !open.local().direct_inputs.contains(&0), "{open:?}");

    let transport = serde_json::to_vec(&products.components).map_err(|error| error.to_string())?;
    let components = serde_json::from_slice(&transport).map_err(|error| error.to_string())?;
    let table = ir_index::ReuseTable { fingerprint: "observations".into(), schedule: products.schedule.clone(),
        components, evicted: products.evicted, evaluations_refused: products.evaluations_refused, leaf: None };
    let (again, replay, replayed) = build(Some(&table))?;
    assert_eq!(replay.reused_sccs, 2);
    assert_eq!(again, rows);
    assert_eq!(replayed.exports, products.exports);

    let closed = &replayed.exports[&at(MAIN)];
    let open = &replayed.exports[&at(OTHER)];
    let exported = serde_json::to_value(closed).map_err(|error| error.to_string())?;
    for registers in [vec![2, 0], vec![0, 0], vec![0, 5]] {
        let mut bad = exported.clone();
        bad["effects"]["direct_inputs"] = serde_json::json!(registers);
        let bad: ExportSummary = serde_json::from_value(bad).map_err(|error| error.to_string())?;
        assert!(bad.import(&[]).is_err_and(|error| error.contains("invalid direct inputs")));
    }
    let placement = Placement { start: MAIN, end: OTHER + 4, window: 0x10_0000 };
    let linked = BTreeMap::from([(at(0x6000), (closed.clone(), vec![placement])),
        (at(0x7000), (open.clone(), vec![placement]))]);
    let wrappers = [(0x8000, "fn @closed_wrapper() -> () {
        entry: call 0:bv32, 24576:bv32, done
        done: ret
    }"), (0x9000, "fn @open_wrapper() -> () {
        entry: call 0:bv32, 28672:bv32, done
        done: ret
    }")];
    let (rows, _) = whole::build_with_options(&BTreeMap::from([named(0x8000, "closed"), named(0x9000, "open")]),
        &AAPCS, &[], Limits::default(), whole::BuildOptions { linked: Some(&linked), ..Default::default() },
        |entry| root(entry, &wrappers))?;
    let closed = summary(&rows, 0x8000);
    assert!(closed.local().linked_library && closed.machine().effects.host_observer && !closed.machine().effects.unknown_call, "{closed:?}");
    assert!(closed.machine().effects.arch_host_observer, "{closed:?}");
    assert_eq!(closed.local().direct_inputs, [0, 2], "{closed:?}");
    let open = summary(&rows, 0x9000);
    assert!(open.local().linked_library && open.machine().effects.host_observer && open.local().inputs.contains(&1), "{open:?}");
    assert!(!open.machine().effects.arch_host_observer, "{open:?}");
    assert!(open.local().direct_inputs.is_empty(), "{open:?}");
    Ok(())
}

#[test]
fn unmodeled_host_union_survives_replay_export_and_link_without_an_architectural_observation() -> Result<(), String> {
    use ir_analysis::frame::FrameContract;
    let library = "fn @library() -> () { entry: trap[unimplemented]\ntrap_exit[unimplemented] }";
    let exports = BTreeSet::from([at(CALLEE)]);
    let entries = BTreeMap::from([named(CALLEE, "library")]);
    let build = |frame_contract, reuse| whole::build_exporting(&entries, &AAPCS, &[], Limits::default(),
        whole::BuildOptions { frame_contract, exports: Some(&exports), reusable: Some("unmodeled"), reuse, ..Default::default() },
        |entry| root(entry, &[(CALLEE, library)]));
    let compact = FrameContract::AbiPrivateLocals;
    let strict = FrameContract::StrictFlatMemory;
    let (rows, _, products) = build(compact, None)?;
    let local = summary(&rows, CALLEE);
    assert!(local.local().unmodeled_here && local.machine().effects.host_observer && !local.machine().effects.arch_host_observer, "{local:?}");
    let transport = serde_json::to_vec(&products.components).map_err(|error| error.to_string())?;
    let components = serde_json::from_slice(&transport).map_err(|error| error.to_string())?;
    let table = ir_index::ReuseTable { fingerprint: "unmodeled".into(), schedule: products.schedule.clone(),
        components, evicted: products.evicted, evaluations_refused: products.evaluations_refused, leaf: None };
    let (again, replay, replayed) = build(compact, Some(&table))?;
    assert_eq!(replay.reused_sccs, 1);
    assert_eq!(again, rows);
    assert_eq!(replayed.exports, products.exports);

    let (rows, run, conservative) = build(strict, Some(&table))?;
    assert_eq!(run.reused_sccs, 0);
    assert!(summary(&rows, CALLEE).machine().effects.arch_host_observer);
    let link = |frame_contract, export: &ir_analysis::effects::ExportSummary| {
        let linked = BTreeMap::from([(at(CALLEE), (export.clone(), Vec::new()))]);
        let options = whole::BuildOptions { frame_contract, linked: Some(&linked), ..Default::default() };
        whole::build_with_options(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[], Limits::default(),
            options, |entry| root(entry, &[(MAIN, "fn @caller() -> () {
                entry: call 0:bv32, 8192:bv32, done
                done: ret
            }")]))
    };
    let export = &replayed.exports[&at(CALLEE)];
    let (rows, _) = link(compact, export)?;
    let caller = summary(&rows, MAIN);
    assert!(caller.local().linked_library && caller.local().unmodeled && caller.machine().effects.host_observer && !caller.machine().effects.arch_host_observer, "{caller:?}");
    assert!(link(strict, export).is_err_and(|error| error.contains("omit architectural host observations")));
    let (rows, _) = link(strict, &conservative.exports[&at(CALLEE)])?;
    assert!(summary(&rows, MAIN).machine().effects.arch_host_observer);
    Ok(())
}

#[test]
fn a_fresh_callee_scheme_and_effects_are_visible_in_the_caller() -> Result<(), String> {
    let entries = BTreeMap::from([named(MAIN, "caller")]);
    let (index, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| {
        root(entry, &[(MAIN, CALLER), (CALLEE, BODY)])
    })?;
    assert_eq!((profile.analyzed_functions, profile.failed_functions, profile.largest_scc), (2, 0, 1));
    assert!(profile.largest_nodes > 0);
    assert_eq!(profile.requested_roots, 1);
    assert!(profile.shared_components.is_empty(), "both singleton solves are individually attributable");
    assert!(profile.functions.iter().all(|f| f.scc_members == 1 && f.materialized_nodes.is_some()));
    let caller = summary(&index, MAIN);
    let callee = summary(&index, CALLEE);
    assert!(!caller.machine().local_unresolved, "{caller:?}");
    assert_eq!(caller.local().inputs, [1]); // the callee really takes r0, not every ABI argument
    assert!(caller.local().input_types[&1].is_pointer(), "{caller:?}");
    assert!(caller.local().shapes.iter().enumerate().any(|(i, s)| s.display(ir_index::ShapeRef(i as u32)).to_string().contains("+4")), "{caller:?}");
    assert!(caller.machine().effects.read_input);
    assert!(!caller.machine().effects.unknown_read, "{caller:?}");
    assert!(caller.local().accesses.is_empty()); // inherited type evidence is not a caller observation
    assert!(caller.local().delegated_accesses.is_empty()); // Shape alone does not identify a pointer cell.
    let edge = caller.joined().calls.iter().find(|e| e.kind == ir_index::EdgeKind::Direct).expect("direct call");
    assert_eq!(edge.target, callee.entry);
    assert_eq!(edge.reads.as_deref(), Some([0].as_slice()));
    assert_eq!(callee.local().outputs, [0, 1]);
    assert_eq!(callee.transfers().must_write_regs, [1]);
    assert_eq!(callee.joined().caller_dead, [1]);
    assert!(callee.joined().unknown_callers); // an open image isn't proof about all callers

    let (repeat, _) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| {
        root(entry, &[(CALLEE, BODY), (MAIN, CALLER)])
    })?;
    assert_eq!(repeat, index);
    Ok(())
}

#[test]
fn a_later_unknown_call_can_observe_either_abi_result() -> Result<(), String> {
    let (index, _) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[], Limits::default(), |entry| {
        root(entry, &[(MAIN, CALLER_WITH_UNKNOWN_NEXT_CALL), (CALLEE, BODY)])
    })?;
    let caller = summary(&index, MAIN);
    let callee = summary(&index, CALLEE);
    assert!(caller.machine().effects.unknown_call && caller.machine().local_unresolved);
    assert_eq!(caller.joined().calls.iter().find(|e| e.kind == ir_index::EdgeKind::Direct).expect("direct call").reads.as_deref(), Some([0, 1].as_slice()));
    assert!(callee.joined().caller_dead.is_empty());
    Ok(())
}

#[test]
fn streamed_normal_return_kill_hides_the_earlier_call_result_and_survives_reload() -> Result<(), String> {
    let caller = "fn @caller() -> () {
        entry: call 0:bv32, 8192:bv32, next
        next: call 0:bv32, 12288:bv32, done
        done: write_reg[0, bv32] 0:bv32
            ret
    }";
    let killer = "fn @killer() -> () { entry: write_reg[1, bv32] 1:bv32\nret }";
    let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, caller), (CALLEE, BODY), (OTHER, killer)]))?;
    let index = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&"ab".repeat(20), "gba", "aapcs", Default::default()),
        contracts: vec![] }, functions, ..Index::default() };
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let restored = Index::read(bytes.as_slice())?;
    let caller = summary(&restored.functions, MAIN);
    assert_eq!(summary(&restored.functions, OTHER).transfers().must_write_regs, [1]);
    assert_eq!(caller.joined().calls.iter().find(|e| e.target == at(CALLEE).into()).and_then(|e| e.reads.as_deref()), Some([].as_slice()));
    assert_eq!(summary(&restored.functions, CALLEE).joined().caller_dead, [0, 1]);
    Ok(())
}

#[test]
fn streamed_opaque_call_demands_only_results_that_reach_its_observation() -> Result<(), String> {
    let caller = "fn @caller() -> () {
        entry: call 0:bv32, 8192:bv32, next
        next: call 0:bv32, 12288:bv32, done
        done: write_reg[0, bv32] 0:bv32
            write_reg[1, bv32] 0:bv32
            ret
    }";
    for (before, expected) in [("", &[0, 1][..]), ("write_reg[1, bv32] 1:bv32", &[0][..])] {
        let observer = format!("fn @observer() -> () {{
            entry: {before}
                %target: bv32 = read_reg[4, bv32]
                call 0:bv32, %target, done
            done: ret
        }}");
        let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[],
            Limits::default(), |entry| root(entry, &[(MAIN, caller), (CALLEE, BODY), (OTHER, &observer)]))?;
        assert!(summary(&functions, OTHER).machine().effects.unknown_call);
        assert_eq!(summary(&functions, MAIN).joined().calls.iter().find(|e| e.target == at(CALLEE).into())
            .and_then(|e| e.reads.as_deref()), Some(expected));
    }
    Ok(())
}

#[test]
fn a_failed_region_leaves_other_functions_and_an_explicit_external_call() -> Result<(), String> {
    let entries = BTreeMap::from([named(MAIN, "caller"), named(OTHER, "independent")]);
    let mut callee_loads = 0;
    let options = whole::BuildOptions { cache: whole::CacheLimits::DISABLED, ..Default::default() };
    let (index, profile) = whole::build_with_options(&entries, &AAPCS, &[], Limits::default(), options, |entry| {
        if entry == at(CALLEE) {
            callee_loads += 1;
            if callee_loads == 2 {
                return Err("lift unavailable on reload".into());
            }
        }
        root(entry, &[(MAIN, CELL_CALLER), (CALLEE, BODY), (OTHER, "fn @independent() -> () { entry: ret }")])
    })?;
    assert_eq!(callee_loads, 2);
    assert_eq!(profile.canonical_cache.reloads, 3);
    assert_eq!((profile.analyzed_functions, profile.failed_functions), (2, 1));
    assert!(summary(&index, CALLEE).failure().is_some_and(|s| s.contains("lift unavailable")));
    assert!(summary(&index, OTHER).failure().is_none());
    let caller = summary(&index, MAIN);
    assert!(caller.failure().is_none() && !caller.machine().local_unresolved && caller.machine().effects.unknown_call);
    assert!(caller.local().delegated_accesses.is_empty());
    assert!(caller.joined().calls.iter().any(|e| e.kind == ir_index::EdgeKind::DirectExternal && e.target == at(CALLEE).into()));
    assert!(caller.diagnostics().iter().any(|d| d.contains("not analyzed")));
    Ok(())
}

#[test]
fn image_admission_cap_retains_the_direct_target_and_diagnostic() -> Result<(), String> {
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let entries = BTreeMap::from([named(MAIN, "caller")]);
    let (index, _) = whole::build(&entries, &AAPCS, &[], limits, |entry| {
        assert_eq!(entry, at(MAIN));
        root(entry, &[(MAIN, CALLER), (CALLEE, BODY)])
    })?;
    assert_eq!(index.len(), 1);
    let caller = summary(&index, MAIN);
    assert!(!caller.machine().local_unresolved && caller.machine().effects.unknown_call);
    assert!(caller.joined().calls.iter().any(|e| e.kind == ir_index::EdgeKind::DirectExternal && e.target == at(CALLEE).into()));
    assert!(caller.diagnostics().iter().any(|d| d.starts_with("FunctionLimit")));
    Ok(())
}

#[test]
fn witnessed_entry_opens_a_root_without_proving_a_call() -> Result<(), String> {
    let entries = BTreeMap::from([named(MAIN, "dispatch")]);
    let mut observed = ObservedTargets::default();
    observed.insert(at(MAIN), at(CALLEE), ObservedTargetKind::ExternalEntry);
    let dispatch = "fn @dispatch() -> () {
    entry:
        %address: bv32 = read_reg[4, bv32]
        indirect_jump 0:bv32, %address
    }";
    let programs = [(MAIN, dispatch), (CALLEE, BODY)];
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let (index, _) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| {
        discover_with_observed(&[entry], &AAPCS, &[], limits, |a| decode(a, &programs), None, &observed)
    })?;
    assert_eq!(index.len(), 2);
    let dispatch = summary(&index, MAIN);
    assert!(dispatch.machine().local_unresolved && !dispatch.machine().effects.unknown_call);
    assert!(dispatch.joined().calls.iter().any(|e| e.kind == ir_index::EdgeKind::TraceEntry && e.target == at(CALLEE).into()));
    assert!(!dispatch.joined().calls.iter().any(|e| matches!(e.kind, ir_index::EdgeKind::Direct | ir_index::EdgeKind::DirectExternal)));
    assert!(summary(&index, CALLEE).joined().caller_dead.is_empty());
    Ok(())
}

#[test]
fn cold_index_separates_failed_empty_and_transitively_unknown_continuations() -> Result<(), String> {
    let run = |programs: &[(u64, &str)], block_limit| -> Result<Index, String> {
        let limits = Limits { max_blocks_per_function: block_limit, ..Limits::default() };
        let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[], limits,
            |entry| root(entry, programs))?;
        let index = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&"ab".repeat(20), "gba", "aapcs", Default::default()),
            contracts: vec![] }, functions, ..Index::default() };
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        Index::read(bytes.as_slice())
    };
    let callees = |index: &Index| -> Result<String, String> {
        let mut output = Vec::new();
        index.query("--callees", Some("caller"), &mut output)?;
        String::from_utf8(output).map_err(|e| e.to_string())
    };
    let failed = run(&[(MAIN, CALLER), (CALLEE, BODY)], 1)?;
    let caller = summary(&failed.functions, MAIN);
    assert!(caller.failure().is_some_and(|s| s.contains("block limit")));
    assert_eq!(caller.joined().calls.iter().find(|e| e.kind == ir_index::EdgeKind::Direct).expect("retained call").reads, None);
    let text = callees(&failed)?;
    assert!(text.contains("continuation-reads=unknown") && !text.contains("continuation-reads=[]"), "{text}");

    let parent = "fn @parent() -> () { entry: call 0:bv32, 8192:bv32, done
        done: write_reg[0, bv32] 1:bv32
              write_reg[1, bv32] 2:bv32
              ret }";
    let indirect = "fn @indirect() -> () { entry: %target: bv32 = read_reg[4, bv32]
        call 0:bv32, %target, done
        done: ret }";
    let known = run(&[(MAIN, parent), (CALLEE, indirect)], 10)?;
    let caller = summary(&known.functions, MAIN);
    assert!(!caller.machine().local_unresolved && caller.machine().effects.unknown_call);
    assert_eq!(caller.joined().calls[0].reads.as_deref(), Some([].as_slice()));
    let text = callees(&known)?;
    assert!(text.contains("continuation-reads=[]") && text.contains("transitive callees have unknown calls"), "{text}");
    assert!(!text.contains("outgoing list is not exhaustive"), "{text}");
    Ok(())
}

#[test]
fn mutual_recursion_uses_one_resident_region() -> Result<(), String> {
    let a = "fn @a() -> () {
        entry: call 0:bv32, 8192:bv32, done
        done: ret
    }";
    let b = "fn @b() -> () {
        entry:
            %input: bv32 = read_input[1, bv32]
            write_reg[0, bv32] %input
            call 0:bv32, 4096:bv32, done
        done: ret
    }";
    let (index, profile) = whole::build(&BTreeMap::from([named(MAIN, "a")]), &AAPCS, &[], Limits::default(), |entry| {
        root(entry, &[(MAIN, a), (CALLEE, b)])
    })?;
    assert_eq!(profile.largest_scc, 2);
    let [component] = profile.shared_components.as_slice() else { panic!("expected one shared solve") };
    assert_eq!(component.members, [Pc::from(at(MAIN)), Pc::from(at(CALLEE))]);
    assert!(profile.functions.iter().all(|f| f.scc_members == 2 && f.materialized_nodes == Some(profile.largest_nodes)));
    assert_eq!((profile.analyzed_functions, profile.failed_functions), (2, 0));
    assert!(index.iter().all(|f| f.machine().effects.read_input && !f.machine().effects.unknown_call));
    Ok(())
}

fn input_nodes(count: usize) -> String {
    use std::fmt::Write as _;
    let mut text = String::new();
    for i in 0..count {
        writeln!(text, "%input{i}: bv32 = read_input[1, bv32]").expect("writing to a string");
    }
    text
}

fn fallback_cycle(caller: &str) -> [(u64, String); 3] {
    // Opaque calls have more ports than resident ones. Give each body enough
    // local nodes that the joint solve is still bigger than either retry.
    let a = format!("fn @a() -> () {{
        entry: {}
               call 0:bv32, 12288:bv32, done
        done: write_reg[1, bv32] 1:bv32
              ret
    }}", input_nodes(64));
    let b = format!("fn @b() -> () {{
        entry: {}
               write_mem[bv8, le, align=1] 0x03005d8c:bv32, 1:bv8
               call 0:bv32, 8192:bv32, done
        done: write_reg[1, bv32] 2:bv32
              ret
    }}", input_nodes(96));
    [(MAIN, caller.into()), (CALLEE, a), (OTHER, b)]
}

fn fallback_programs(programs: &[(u64, String); 3]) -> [(u64, &str); 3] {
    programs.each_ref().map(|(pc, body)| (*pc, body.as_str()))
}

fn cycle_node_budget(programs: &[(u64, &str)]) -> Result<usize, String> {
    let (_, profile) = whole::build(&BTreeMap::from([named(MAIN, "outside")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, programs))?;
    assert_eq!((profile.largest_scc, profile.failed_functions, profile.scc_fallback_functions), (2, 0, 0));
    let members = profile.functions.iter().find(|f| f.scc_members == 2).ok_or("missing joint SCC profile")?;
    Ok(members.materialized_nodes.ok_or("missing joint node count")? - 1)
}

#[test]
fn scc_fallback_keeps_the_cycle_opaque_until_every_member_finishes() -> Result<(), String> {
    let programs = fallback_cycle("fn @outside() -> () {
        entry: write_reg[0, bv32] 3:bv32
               call 0:bv32, 8192:bv32, again
        again: write_reg[0, bv32] 4:bv32
               write_reg[1, bv32] 0:bv32
               call 0:bv32, 12288:bv32, done
        done: write_reg[0, bv32] 0:bv32
              write_reg[1, bv32] 0:bv32
              ret
    }");
    let programs = fallback_programs(&programs);
    let cap = cycle_node_budget(&programs)?;
    let entries = BTreeMap::from([named(MAIN, "outside")]);
    let options = whole::BuildOptions { max_region_nodes: Some(cap), ..Default::default() };
    let build = |programs| -> Result<_, String> {
        let mut loads = BTreeMap::<Address, usize>::new();
        let built = whole::build_with_options(&entries, &AAPCS, &[], Limits::default(), options, |entry| {
            *loads.entry(entry).or_default() += 1;
            root(entry, programs)
        })?;
        assert_eq!(loads, BTreeMap::from([(at(MAIN), 1), (at(CALLEE), 1), (at(OTHER), 1)]));
        Ok(built)
    };
    let (functions, profile) = build(&programs)?;
    assert_eq!((profile.scc_fallback_functions, profile.failed_functions), (2, 0), "{functions:?}");
    for pc in [CALLEE, OTHER] {
        let row = summary(&functions, pc);
        assert!(row.failure().is_none() && !row.machine().local_unresolved, "{row:?}");
        assert!(row.diagnostics().iter().any(|d| d.starts_with("SCC fallback:") && d.contains("node budget")), "{row:?}");
        assert!(row.machine().effects.unknown_call && row.machine().effects.unknown_read && row.machine().effects.unknown_write, "{row:?}");
        assert!(row.local().unknown_causes.read.contains(ir_index::UnknownCause::UnknownCall), "{row:?}");
        assert!(row.local().unknown_causes.write.contains(ir_index::UnknownCause::UnknownCall), "{row:?}");
        assert!(row.local().outputs.contains(&1) && row.joined().caller_dead.is_empty(), "{row:?}");
    }
    let outside = summary(&functions, MAIN);
    assert!(outside.machine().effects.unknown_call && outside.machine().effects.unknown_read && outside.machine().effects.unknown_write, "{outside:?}");
    assert!(outside.local().unknown_causes.is_empty(), "the outside caller imported those effects: {outside:?}");
    let mut reversed = programs;
    reversed.reverse();
    let mut first = Vec::new();
    cause_index(functions).write(&mut first)?;
    let mut repeat = Vec::new();
    cause_index(build(&reversed)?.0).write(&mut repeat)?;
    assert_eq!(first, repeat);
    Ok(())
}

#[test]
fn scc_fallback_never_closes_a_write_in_the_opaque_cyclic_callee() -> Result<(), String> {
    let programs = fallback_cycle("fn @outside() -> () {
        entry: call 0:bv32, 8192:bv32, done
        done: ret
    }");
    let programs = fallback_programs(&programs);
    let entries = BTreeMap::from([named(MAIN, "outside")]);
    let options = whole::BuildOptions { max_region_nodes: Some(cycle_node_budget(&programs)?), ..Default::default() };
    let (functions, profile) = whole::build_with_options(&entries, &AAPCS, &[], Limits::default(), options,
        |entry| root(entry, &programs))?;
    assert_eq!((profile.scc_fallback_functions, profile.failed_functions), (2, 0), "{functions:?}");
    let writer = summary(&functions, OTHER);
    assert!(writer.local().accesses.iter().any(|a| a.base == CELL && a.write), "{writer:?}");
    let a = summary(&functions, CALLEE);
    assert!(!a.local().accesses.iter().any(|access| access.write) && a.machine().effects.unknown_write, "{a:?}");
    let outside = summary(&functions, MAIN);
    assert_eq!(outside.joined().calls.iter().map(|edge| edge.target).collect::<Vec<_>>(), [a.entry]);
    assert!(outside.machine().effects.unknown_write && outside.local().unknown_causes.write.is_empty(), "{outside:?}");
    Ok(())
}

#[test]
fn scc_fallback_retains_effects_when_the_singleton_type_budget_also_runs_out() -> Result<(), String> {
    let programs = fallback_cycle("fn @outside() -> () {
        entry: call 0:bv32, 8192:bv32, done
        done: ret
    }");
    let programs = fallback_programs(&programs);
    let entries = BTreeMap::from([named(MAIN, "outside")]);
    let build = |cap| whole::build_with_options(&entries, &AAPCS, &[], Limits::default(),
        whole::BuildOptions { max_region_nodes: Some(cap), ..Default::default() }, |entry| root(entry, &programs));
    let (_, profile) = build(cycle_node_budget(&programs)?)?;
    assert_eq!((profile.scc_fallback_functions, profile.failed_functions), (2, 0));
    let a = profile.functions.iter().find(|f| f.entry == at(CALLEE).into()).ok_or("missing first member")?;
    let (functions, profile) = build(a.materialized_nodes.ok_or("missing singleton node count")?)?;
    assert_eq!((profile.scc_fallback_functions, profile.failed_functions), (2, 0), "{functions:?}");
    let row = summary(&functions, OTHER);
    assert!(row.failure().is_none() && row.local().partial_types, "{row:?}");
    assert!(row.diagnostics().iter().any(|d| d.starts_with("partial types:") && d.contains("node budget")));
    assert!(row.local().input_types.is_empty() && row.local().output_types.is_empty() && row.local().shapes.is_empty());
    assert!(row.blocks > 1 && row.joined().calls.iter().any(|edge| edge.target == at(CALLEE).into()));
    assert!(row.local().accesses.iter().any(|access| access.write && access.base == CELL));
    let a = summary(&functions, CALLEE);
    assert!(a.failure().is_none() && a.local().unknown_causes.write.contains(ir_index::UnknownCause::UnknownCall), "{a:?}");
    let outside = summary(&functions, MAIN);
    assert!(outside.failure().is_none() && outside.machine().effects.unknown_write, "{outside:?}");
    Ok(())
}

/// Singleton type fallbacks do not depend on the worker schedule.
#[test]
fn scc_fallback_rows_do_not_depend_on_jobs() -> Result<(), String> {
    let programs = fallback_cycle("fn @outside() -> () {
        entry: call 0:bv32, 8192:bv32, done
        done: ret
    }");
    let programs = fallback_programs(&programs);
    let entries = BTreeMap::from([named(MAIN, "outside")]);
    let build = |cap, jobs| whole::build_with_options(&entries, &AAPCS, &[], Limits::default(),
        whole::BuildOptions { max_region_nodes: Some(cap), jobs, ..Default::default() }, |entry| root(entry, &programs));
    let joint = cycle_node_budget(&programs)?;
    let (_, profile) = build(joint, 1)?;
    let alone = profile.functions.iter().find(|f| f.entry == at(CALLEE).into()).and_then(|f| f.materialized_nodes)
        .ok_or("missing singleton node count")?;
    for (cap, partial) in [(joint, false), (alone, true)] {
        let (serial, one) = build(cap, 1)?;
        for jobs in [4, 8, 12] {
            let (parallel, profile) = build(cap, jobs)?;
            assert_eq!(serial, parallel, "cap {cap}, jobs {jobs}");
            assert_eq!((profile.scc_fallback_functions, profile.failed_functions), (2, 0));
        }
        assert_eq!((one.scc_fallback_functions, one.failed_functions), (2, 0));
        assert_eq!(summary(&serial, OTHER).local().partial_types, partial);
    }
    Ok(())
}

#[test]
fn type_budget_fallback_rows_and_records_replay_byte_identically() -> Result<(), String> {
    let body = format!("fn @wide() -> () {{
        entry: {}
               %pointer: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
               %field: bv32 = add %pointer, 4:bv32
               write_mem[bv8, le, align=1] %field, 7:bv8
               write_mem[bv32, le, align=4] {CELL}:bv32, 1:bv32
               call 0:bv32, {OTHER}:bv32, done
        done: ret
    }}", input_nodes(96));
    let programs = [(CALLEE, body.as_str()), (OTHER, "fn @leaf() -> () {\nentry:\nret\n}")];
    let entries = BTreeMap::from([named(CALLEE, "wide"), named(OTHER, "leaf")]);
    let build = |jobs, reuse| whole::build_exporting(&entries, &AAPCS, &[], Limits::default(),
        whole::BuildOptions { max_region_nodes: Some(12), jobs, reusable: Some("partial types test"), reuse,
            ..Default::default() }, |entry| root(entry, &programs));
    let encode = |rows, products: whole::Products| -> Result<Vec<u8>, String> {
        let mut index = cause_index(rows);
        index.reuse = Some(ir_index::ReuseTable {
            fingerprint: "partial types test".into(), schedule: products.schedule, evicted: products.evicted,
            evaluations_refused: products.evaluations_refused, components: products.components,
            leaf: None,
        });
        let mut out = Vec::new();
        index.write(&mut out)?;
        Ok(out)
    };
    let (rows, _, products) = build(1, None)?;
    let wide = summary(&rows, CALLEE);
    assert!(wide.failure().is_none() && wide.local().partial_types && !wide.machine().effects.unknown_write, "{wide:?}");
    assert!(wide.joined().calls.iter().any(|edge| edge.target == at(OTHER).into()));
    assert!(wide.local().accesses.iter().any(|access| access.write && access.base == CELL));
    assert!(wide.local().accesses.iter().any(|access| !access.write && access.base == CELL));
    let cold = encode(rows, products)?;
    let prior = Index::read(cold.as_slice())?.reuse.ok_or("no reuse records")?;
    for jobs in [1, 4, 8, 12] {
        let (rows, profile, products) = build(jobs, Some(&prior))?;
        assert_eq!(encode(rows, products)?, cold);
        assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs, profile.reuse_fallback), (2, 0, false));
    }
    Ok(())
}

#[test]
fn writable_struct_initializers_corroborate_only_observed_callback_loads() -> Result<(), String> {
    let body = "fn @callbacks() -> () {
      entry:
        %direct: bv32 = read_mem[bv32, le, align=4] 0x03000008:bv32
        call 0:bv32, %direct, indirect
      indirect:
        %descriptor: bv32 = read_mem[bv32, le, align=4] 0x03000000:bv32
        %field: bv32 = add %descriptor, 8:bv32
        %method: bv32 = read_mem[bv32, le, align=4] %field
        call 0:bv32, %method, rejected
      rejected:
        %not_code: bv32 = read_mem[bv32, le, align=4] 0x03000004:bv32
        call 0:bv32, %not_code, done
      done:
        ret
    }";
    let leaf = "fn @method() -> () {\nentry:\nret\n}";
    let programs = [(MAIN, body), (CALLEE, leaf), (OTHER, leaf)];
    let entries = BTreeMap::from([named(MAIN, "callbacks"), named(CALLEE, "open"), named(OTHER, "close")]);
    let bytes = [0x03000010u32, 0x4444, CALLEE as u32, MAIN as u32, 1, 2, OTHER as u32]
        .map(u32::to_le_bytes).concat();
    let spans = [(0x03000000, bytes.as_slice())];
    let run = |readonly, initial_data| whole::build_with_options(&entries, &AAPCS, readonly, Limits::default(),
        whole::BuildOptions { initial_data, ..Default::default() }, |entry| root(entry, &programs));
    let baseline = run(&[], &[])?.0;
    let rows = run(&[], &spans)?.0;
    let row = summary(&rows, MAIN);
    let sites = row.joined().indirect_sites.as_ref().ok_or("missing computed calls")?;
    assert_eq!(sites.len(), 3);
    assert_eq!(sites[0].completeness, Completeness::Open, "singleton lacks whole-image closure");
    assert!(sites[0].targets.is_empty() && !sites[0].evidence.conditions.initial_data_section);
    assert_eq!(sites[1].completeness, Completeness::Corroborated);
    assert_eq!(sites[1].targets, [Pc::from(at(OTHER))]);
    assert!(sites[1].evidence.conditions.initial_data_section && sites[1].evidence.writers.is_empty());
    assert!(sites[2].targets.is_empty() && !sites[2].evidence.conditions.initial_data_section);
    assert!(sites.iter().all(|site| !site.targets.contains(&at(MAIN).into())), "unreferenced data word");
    let without_data = summary(&baseline, MAIN);
    assert_eq!(row.machine().effects, without_data.machine().effects, "initial bytes cannot change semantic effects");
    assert!(without_data.joined().indirect_sites.as_ref().is_some_and(|sites| sites.iter().all(|site| site.targets.is_empty())));
    assert!(run(&spans, &spans).is_err(), "initial data must not overlap immutable ranges");
    let mut wire = Vec::new();
    cause_index(rows).write(&mut wire)?;
    let decoded = Index::read(wire.as_slice())?;
    assert!(summary(&decoded.functions, MAIN).joined().indirect_sites.as_ref().ok_or("missing decoded sites")?[1]
        .evidence.conditions.initial_data_section);
    Ok(())
}

#[test]
fn runtime_head_joins_initialized_callbacks_and_replays_identically() -> Result<(), String> {
    const WRITER: u64 = 0x4800;
    const HEAD: u64 = 0x300_0000;
    const FIRST: u64 = HEAD + 0x10;
    const SECOND: u64 = FIRST + 0x80;
    let reader = |align| format!("fn @reader() -> () {{
        entry:
            %head: bv32 = read_mem[bv32, le, align=4] {HEAD}:bv32
            jump test(%head)
        test(%node: bv32):
            %pick: bv1 = read_input[1, bv1]
            br_if %pick, invoke, advance
        advance:
            %next_ptr: bv32 = add %node, 8:bv32
            %next: bv32 = read_mem[bv32, le, align=4] %next_ptr
            jump test(%next)
        invoke:
            %slot: bv32 = add %node, 112:bv32
            %method: bv32 = read_mem[bv32, le, align={align}] %slot
            call 0:bv32, %method, done
        done: ret
    }}");
    let writer = format!("fn @writer() -> () {{
        entry:
            write_mem[bv32, le, align=4] {HEAD}:bv32, {FIRST}:bv32
            ret
    }}");
    let leaf = "fn @method() -> () {\nentry:\nret\n}";
    let entries = BTreeMap::from([named(MAIN, "reader"), named(WRITER, "writer"),
        named(CALLEE, "first"), named(OTHER, "second")]);
    let encode = |rows, products: whole::Products| -> Result<Vec<u8>, String> {
        let mut index = cause_index(rows);
        index.reuse = Some(ir_index::ReuseTable {
            fingerprint: "runtime initializer test".into(), schedule: products.schedule, evicted: products.evicted,
            evaluations_refused: products.evaluations_refused, components: products.components,
            leaf: None,
        });
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        Ok(bytes)
    };
    for (next, first, align, expected) in [(SECOND, CALLEE, 4, &[CALLEE, OTHER][..]),
        (FIRST, CALLEE, 4, &[CALLEE][..]), (SECOND, FIRST, 4, &[OTHER][..]), (SECOND, CALLEE, 512, &[][..])]
    {
        let body = reader(align);
        let programs = [(MAIN, body.as_str()), (WRITER, writer.as_str()), (CALLEE, leaf), (OTHER, leaf)];
        let mut bytes = [0; 0x110];
        for (addr, value) in [(FIRST + 8, next), (FIRST + 112, first), (SECOND + 112, OTHER)] {
            let offset = (addr - HEAD) as usize;
            bytes[offset..offset + 4].copy_from_slice(&(value as u32).to_le_bytes());
        }
        let spans = [(HEAD, bytes.as_slice())];
        let loader = |entry| discover(&[entry], &AAPCS, &[], Limits { max_functions: 1, ..Limits::default() },
            |entry| sourced(entry, &programs), None);
        let build = |jobs, reuse| whole::build_exporting(&entries, &AAPCS, &[], Limits::default(),
            whole::BuildOptions { initial_data: &spans, jobs, reusable: Some("runtime initializer test"), reuse,
                discover: Some(whole::Discoverer(&loader)), ..Default::default() }, loader);
        let (rows, _, products) = build(1, None)?;
        let row = summary(&rows, MAIN);
        let [site] = row.joined().indirect_sites.as_deref().ok_or("missing computed call")? else {
            return Err("expected exactly one computed call".into());
        };
        let targets: Vec<_> = expected.iter().map(|&pc| Pc::from(at(pc))).collect();
        assert_eq!(site.targets, targets, "{site:?}");
        assert_eq!(site.evidence.conditions.initial_data_section, !targets.is_empty());
        assert_eq!(site.completeness, if targets.is_empty() { Completeness::Open } else { Completeness::Corroborated });
        let edges: Vec<_> = row.joined().calls.iter().filter(|edge| edge.kind == ir_index::EdgeKind::IndirectInitialData)
            .map(|edge| edge.target).collect();
        assert_eq!(edges, targets);
        if expected.len() == 2 {
            let cold = encode(rows, products)?;
            let (rows, _, products) = build(12, None)?;
            assert_eq!(encode(rows, products)?, cold);
            let prior = Index::read(cold.as_slice())?.reuse.ok_or("no reuse records")?;
            let (rows, profile, products) = build(12, Some(&prior))?;
            assert_eq!(encode(rows, products)?, cold);
            assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs, profile.reuse_fallback), (4, 0, false));
        }
    }
    Ok(())
}

#[test]
fn native_reads_and_writes_are_delegated_without_changing_local_counts() -> Result<(), String> {
    let caller = "fn @caller() -> () {
        entry:
            %p: bv32 = read_mem[bv32, le, align=4] 0x03005d8c:bv32
            %own: bv8 = read_mem[bv8, le, align=1] %p
            %extended: bv32 = zext[bv32] %own
            write_reg[2, bv32] %extended
            %base: bv32 = add %p, 0x7ffffffc:bv32
            write_reg[0, bv32] %base
            call 0:bv32, 8192:bv32, again
        again:
            write_reg[0, bv32] %base
            call 0:bv32, 8192:bv32, done
        done: ret
    }";
    let callee = "fn @callee() -> () {
        entry:
            %p: bv32 = read_reg[0, bv32]
            %field: bv32 = add %p, 4:bv32
            %payload: bv32 = read_mem[bv32, le, align=4] %field
            write_mem[bv16, le, align=2] %field, 7:bv16
            write_reg[0, bv32] %payload
            ret
    }";
    let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, caller), (CALLEE, callee)]))?;
    let caller = summary(&functions, MAIN);
    assert_eq!(caller.local().accesses.iter().filter(|a| a.cell).count(), 1);
    assert_eq!(caller.local().accesses.iter().filter(|a| a.base == CELL).count(), 2);
    assert!(summary(&functions, CALLEE).local().accesses.is_empty());
    assert_eq!(caller.local().delegated_accesses.len(), 4, "{caller:?}");
    let witnesses = caller.local().delegated_accesses.iter().map(|w| {
        assert_eq!((w.callee, w.leaf), (at(CALLEE).into(), at(CALLEE).into()));
        assert_eq!((w.access.base, w.access.offset, w.access.address_bits), (CELL, i64::from(i32::MIN), 32));
        assert!(w.access.cell && w.access.cell_width == Some(32)
            && w.access.arithmetic == ir_analysis::stride::AddressArithmetic::Native);
        (w.block, w.leaf_site, w.access.write, w.access.width)
    }).collect::<BTreeSet<_>>();
    let blocks = witnesses.iter().map(|w| w.0).collect::<BTreeSet<_>>();
    assert_eq!(blocks.len(), 2);
    for block in blocks {
        let fields = witnesses.iter().filter(|w| w.0 == block).collect::<Vec<_>>();
        assert_eq!(fields.len(), 2);
        assert_ne!(fields[0].1, fields[1].1);
        assert!(fields.iter().any(|w| !w.2 && w.3 == 32));
        assert!(fields.iter().any(|w| w.2 && w.3 == 16));
    }
    Ok(())
}

#[test]
fn canonical_thumb_money_wrapper_forwards_saved_pointer_to_read_and_write_leaves() -> Result<(), String> {
    const CALLER: u64 = 0x080e_50c0;
    const GET: u64 = 0x080e_5114;
    const SET: u64 = 0x080e_5128;
    const ADD: u64 = 0x080e_5154;
    // Load the cell, add 146 << 3, then BL AddMoney, with a normal Thumb return.
    let caller = [
        0xb500u16, 0x4805, 0x6800, 0x2192, 0x00c9, 0x1840, 0x2101, 0xf000, 0xf841,
        0xbc01, 0x4700, 0x0000, 0x5d8c, 0x0300,
    ].into_iter().flat_map(u16::to_le_bytes).collect::<Vec<_>>();
    // GetMoney, SetMoney, IsEnoughMoney, AddMoney and their Thumb literal pools.
    let money = [
        0x4903u16, 0x6809, 0x31ac, 0x6800, 0x6809, 0x4048, 0x4770, 0x0000, 0x5d90, 0x0300,
        0x4a03, 0x6812, 0x32ac, 0x6812, 0x404a, 0x6002, 0x4770, 0x0000, 0x5d90, 0x0300,
        0xb510, 0x1c0c, 0xf7ff, 0xffe8, 0x42a0, 0xd201, 0x2000, 0xe000, 0x2001, 0xbc10, 0xbc02, 0x4708,
        0xb570, 0x1c06, 0x1c0c, 0xf7ff, 0xffdb, 0x1c05, 0x1928, 0x4d09, 0x1c2c, 0x42a8, 0xd806,
        0x1c05, 0x1c30, 0xf7ff, 0xffd1, 0x4285, 0xd200, 0x1c25, 0x1c30, 0x1c29, 0xf7ff, 0xffd4,
        0xbc70, 0xbc01, 0x4700, 0x0000, 0x423f, 0x000f,
    ].into_iter().flat_map(u16::to_le_bytes).collect::<Vec<_>>();
    let readonly = [(CALLER, caller.as_slice()), (GET, money.as_slice())];
    let thumb = |pc| Address { context: THUMB, pc };
    let (functions, _) = whole::build(&BTreeMap::from([(thumb(CALLER), "money_caller".into())]),
        &AAPCS, &readonly, Limits::default(), |entry| {
            discover(&[entry], &AAPCS, &readonly, Limits { max_functions: 1, ..Limits::default() }, |address| {
                if address.context != THUMB { return Ok(None) }
                for (base, code) in readonly {
                    if let Some(offset) = address.pc.checked_sub(base)
                        && let Some(bytes) = code.get(offset as usize..).filter(|b| b.len() >= 2)
                    {
                        return Gba.lift(Window { address, bytes }).map(Some);
                    }
                }
                Ok(None)
            }, None)
        })?;
    assert_eq!(functions.len(), 4);
    assert!(functions.iter().all(|f| f.failure().is_none() && !f.machine().local_unresolved), "{functions:?}");
    let f = functions.iter().find(|f| f.entry == thumb(CALLER).into()).expect("caller summary");
    assert_eq!(f.local().accesses.iter().filter(|a| a.base == CELL).count(), 1);
    assert_eq!(f.local().delegated_accesses.len(), 2, "{f:?}");
    for w in &f.local().delegated_accesses {
        assert_eq!(w.callee, thumb(ADD).into());
        // ARMv4T BL: prefix sets LR; the second halfword performs the transfer.
        // Cite the same issuing PC as the discovery edge, not its prefix.
        assert_eq!(w.access.source, Some(thumb(CALLER + 16).into()));
        assert_eq!((w.access.base, w.access.offset, w.access.width), (CELL, 0x490, 32));
        // Two sites inside AddMoney call GetMoney at the same field displacement:
        // they do not duplicate the actual GetMoney instruction in this caller.
        let (leaf, pc) = if w.access.write { (SET, SET + 10) } else { (GET, GET + 6) };
        assert_eq!(w.leaf, thumb(leaf).into());
        assert_eq!(w.leaf_source, Some(thumb(pc).into()));
        let [(target, _, Some(source))] = w.tail.as_slice() else { panic!("missing second BL: {w:?}") };
        assert_eq!(*target, w.leaf);
        assert_eq!(*source, thumb(ADD + if w.access.write { 42 } else { 8 }).into());
    }
    assert!(f.local().delegated_accesses.iter().any(|w| w.access.write));
    assert!(f.local().delegated_accesses.iter().any(|w| !w.access.write));
    Ok(())
}

#[test]
fn forwarding_retains_both_terminal_selectors_for_the_same_placement() -> Result<(), String> {
    let wrapper = "fn @wrapper() -> () {
        entry:
            %p: bv32 = read_reg[0, bv32]
            %runtime: bv32 = read_input[1, bv32]
            write_reg[1, bv32] %runtime
            call 0:bv32, 12288:bv32, again
        again:
            write_reg[0, bv32] %p
            write_reg[1, bv32] 7:bv32
            call 0:bv32, 12288:bv32, done
        done: ret
    }";
    let leaf = "fn @leaf() -> () {
        entry:
            %k: bv32 = read_reg[1, bv32]
            %match: bv1 = eq %k, 7:bv32
            br_if %match, read, done
        read:
            %p: bv32 = read_reg[0, bv32]
            %field: bv32 = add %p, 4:bv32
            %v: bv8 = read_mem[bv8, le, align=1] %field
            jump done
        done: ret
    }";
    let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, CELL_CALLER), (CALLEE, wrapper), (OTHER, leaf)]))?;
    let caller = summary(&functions, MAIN);
    let paths = caller.local().delegated_accesses.iter().map(|d| d.tail[0].1).collect::<Vec<_>>();
    assert_eq!(paths, [0, 1]);
    assert_eq!(summary(&functions, OTHER).local().param_fields[0].guards[0].value, 7);
    Ok(())
}

#[test]
fn resident_recursive_wrappers_forward_once_per_simple_leaf_path() -> Result<(), String> {
    let wrapper = "fn @wrapper() -> () {
        entry:
            %p: bv32 = read_reg[0, bv32]
            %out: bv32 = add %p, 4:bv32
            write_reg[0, bv32] %out
            call 0:bv32, 12288:bv32, done
        done: ret
    }";
    let leaf = "fn @leaf() -> () {
        entry:
            %p: bv32 = read_reg[0, bv32]
            %field: bv32 = add %p, 12:bv32
            %v: bv8 = read_mem[bv8, le, align=1] %field
            %extended: bv32 = zext[bv32] %v
            write_reg[2, bv32] %extended
            %again: bv1 = read_input[1, bv1]
            br_if %again, recurse, done
        recurse:
            call 0:bv32, 4096:bv32, done
        done: ret
    }";
    let (functions, profile) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[],
        Limits::default(), |entry| root(entry, &[(MAIN, CELL_CALLER), (CALLEE, wrapper), (OTHER, leaf)]))?;
    assert_eq!((profile.largest_scc, profile.failed_functions), (3, 0));
    let caller = summary(&functions, MAIN);
    let [access] = caller.local().delegated_accesses.as_slice() else { panic!("{caller:?}") };
    assert_eq!((access.callee, access.leaf), (at(CALLEE).into(), at(OTHER).into()));
    assert_eq!((access.access.base, access.access.offset, access.access.width), (CELL, 16, 8));
    assert!(summary(&functions, CALLEE).local().delegated_accesses.is_empty());
    assert!(summary(&functions, OTHER).local().delegated_accesses.is_empty());
    Ok(())
}

#[test]
fn opaque_callees_and_mixed_caller_origins_cannot_be_attributed() -> Result<(), String> {
    let unknown = "fn @unknown() -> () {
        entry:
            %p: bv32 = read_reg[0, bv32]
            %v: bv32 = read_mem[bv32, le, align=4] %p
            write_reg[0, bv32] %v
            %target: bv32 = read_reg[4, bv32]
            call 0:bv32, %target, done
        done: ret
    }";
    let mixed = "fn @mixed() -> () {
        entry:
            %take_cell: bv1 = read_input[1, bv1]
            br_if %take_cell, cell, forward
        cell:
            %p: bv32 = read_mem[bv32, le, align=4] 0x03005d8c:bv32
            write_reg[0, bv32] %p
            jump forward
        forward:
            call 0:bv32, 8192:bv32, done
        done: ret
    }";
    for (caller, callee) in [(CELL_CALLER, unknown), (mixed, BODY)] {
        let (functions, profile) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[],
            Limits::default(), |entry| root(entry, &[(MAIN, caller), (CALLEE, callee)]))?;
        assert_eq!((profile.analyzed_functions, profile.failed_functions), (2, 0));
        let caller = summary(&functions, MAIN);
        assert!(caller.local().delegated_accesses.is_empty(), "{caller:?}");
        assert_eq!(caller.local().accesses.iter().filter(|a| a.base == CELL).count(), 1);
        if callee == unknown {
            let [field] = summary(&functions, CALLEE).local().param_fields.as_slice() else { panic!("missing local read") };
            assert_eq!((field.register, field.offset, field.width, field.write), (0, 0, 32, false));
        }
    }
    Ok(())
}

#[test]
fn cached_sweep_reuses_all_canonical_roots_and_preserves_index_bytes() -> Result<(), String> {
    const FAILED: u64 = 20_480;
    const GLOBAL_LOAD: &str = r#"fn @"callee \"global\""() -> () {
        entry:
            %42: bv32 = read_mem[bv32, le, align=4] 32768:bv32
            write_reg[0, bv32] %42
            ret
    }"#;
    let mut entries = BTreeMap::from([named(MAIN, "caller"), named(FAILED, "unavailable")]);
    let mut programs = vec![(MAIN, CALLER), (CALLEE, GLOBAL_LOAD)];
    for pc in (OTHER..OTHER + 24).step_by(4) {
        entries.insert(at(pc), format!("independent_{pc:x}"));
        programs.push((pc, "fn @independent() -> () { entry: ret }"));
    }
    let successful = programs.len();
    let run = |cache| -> Result<_, String> {
        let options = whole::BuildOptions { cache, ..Default::default() };
        let mut callbacks = BTreeMap::<Address, usize>::new();
        let (functions, profile) = whole::build_with_options(
            &entries, &AAPCS, &[], Limits::default(), options,
            |entry| {
                *callbacks.entry(entry).or_default() += 1;
                if entry == at(FAILED) {
                    return Err("unavailable immutable root".into());
                }
                discover(&[entry], &AAPCS, &[], Limits { max_functions: 1, ..Limits::default() }, |a| {
                    let mut lifted = decode(a, &programs)?;
                    if let Some(unit) = &mut lifted {
                        let site = if a == at(CALLEE) {
                            Some(Site::Inst(BlockId(0), 0))
                        } else {
                            (a == at(MAIN)).then_some(Site::Term(BlockId(0)))
                        };
                        if let Some(site) = site {
                            unit.len = 8;
                            unit.provenance.insert(site, vec![SourceInst {
                                address: at(a.pc + 4), bytes: [0x34, 0x12, 0, 0].into(),
                            }].into());
                        }
                    }
                    Ok(lifted)
                }, None)
            },
        )?;
        assert_eq!((profile.analyzed_functions, profile.failed_functions), (successful, 1));
        assert_eq!(profile.specialization_plan_exact_functions, profile.specialization_plan_uncached_functions);
        assert_eq!(profile.canonical_cache.planner_memory_hits, 0);
        assert_eq!(profile.canonical_cache.planner_spool_hits, 0);
        assert_eq!(callbacks.len(), successful + 1);
        assert_eq!(callbacks[&at(FAILED)], 1);
        assert_eq!(summary(&functions, FAILED).failure(), Some("discovery: unavailable immutable root"));
        assert_eq!(summary(&functions, CALLEE).local().accesses[0].source, Some(at(CALLEE + 4).into()));
        assert!(summary(&functions, MAIN).joined().calls.iter().any(|e| e.kind == ir_index::EdgeKind::Direct && e.source == at(MAIN + 4).into()));
        let index = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&"ab".repeat(20), "gba", "aapcs", Default::default()),
            contracts: vec![] }, functions, ..Index::default() };
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        Ok((bytes, callbacks, profile.canonical_cache))
    };

    let (cold, cold_callbacks, profile) = run(whole::CacheLimits::DISABLED)?;
    assert_eq!((profile.memory_hits, profile.spool_hits, profile.reloads), (0, 0, successful));
    assert!(programs.iter().all(|&(pc, _)| cold_callbacks[&at(pc)] == 2));
    for (limits, expected_hits) in [
        (whole::CacheLimits::default(), (successful, 0)),
        (whole::CacheLimits { memory_bytes: 0, spool_bytes: 32_768 }, (0, successful)),
        (whole::CacheLimits { memory_bytes: 1, spool_bytes: 1 }, (0, 0)),
    ] {
        let (warm, callbacks, profile) = run(limits)?;
        assert_eq!(warm, cold);
        assert_eq!((profile.memory_hits, profile.spool_hits), expected_hits);
        let reloads = successful - expected_hits.0 - expected_hits.1;
        assert_eq!(profile.reloads, reloads);
        assert_eq!(profile.capacity_rejections, reloads);
        assert!(programs.iter().all(|&(pc, _)| callbacks[&at(pc)] == if reloads == 0 { 1 } else { 2 }));
        assert_eq!(profile.memory_bytes > 0, expected_hits.0 > 0);
        assert_eq!(profile.spool_bytes > 0, expected_hits.1 > 0);
        assert!(profile.memory_bytes <= limits.memory_bytes && profile.spool_bytes <= limits.spool_bytes);
        assert_eq!((profile.codec_rejections, profile.io_errors), (0, 0));
    }
    Ok(())
}

fn snapshot(functions: Vec<PublishedSummary>) -> Result<(Index, Vec<u8>), String> {
    snapshot_for(functions, "gba", AAPCS.name)
}

fn snapshot_for(mut functions: Vec<PublishedSummary>, isa: &str, abi: &str) -> Result<(Index, Vec<u8>), String> {
    functions.sort_unstable_by_key(|f| f.entry);
    let index = Index { header: Header { semantic_contract: ir_index::SemanticContract::new(&"ab".repeat(20), isa, abi, Default::default()),
        contracts: vec![] }, functions, ..Index::default() };
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let read = Index::read(bytes.as_slice())?;
    assert_eq!(read.functions, index.functions);
    Ok((index, bytes))
}

fn borrowed(programs: &[(u64, String)]) -> Vec<(u64, &str)> {
    programs.iter().map(|(pc, text)| (*pc, text.as_str())).collect()
}

fn without_caller_observations(row: &PublishedSummary) -> serde_json::Value {
    let mut value = serde_json::to_value(row).expect("row");
    for key in ["caller_ranges", "caller_arguments", "caller_arguments_incomplete", "caller_dead"] {
        value["joined"].as_object_mut().expect("joined").remove(key);
    }
    value
}

fn truncated(f: &PublishedSummary) -> bool {
    f.delegation_truncated()
}

#[test]
fn exhausted_via_call_budget_keeps_primary_summaries_and_reports_truncation() -> Result<(), String> {
    // A complete recursive SCC: each member reads its own field of the forwarded
    // pointer and calls every other member; MAIN passes a loaded pointer cell.
    const MEMBERS: u64 = 5;
    let member = |i: u64| CALLEE + 0x100 * i;
    let mut programs = vec![(MAIN, CELL_CALLER.to_owned())];
    for i in 0..MEMBERS {
        let mut body = format!("fn @m{i}() -> () {{
            entry:
                %p: bv32 = read_reg[0, bv32]
                %f: bv32 = add %p, {}:bv32
                %v: bv8 = read_mem[bv8, le, align=1] %f
                %x: bv32 = zext[bv32] %v
                write_reg[2, bv32] %x
                jump c0
        ", 4 * i);
        let others: Vec<_> = (0..MEMBERS).filter(|&j| j != i).collect();
        for (n, &j) in others.iter().enumerate() {
            body += &format!("c{n}:
                write_reg[0, bv32] %p
                call 0:bv32, {}:bv32, c{}
            ", member(j), n + 1);
        }
        body += &format!("c{}: ret\n}}", others.len());
        programs.push((member(i), body));
    }
    let programs = borrowed(&programs);
    let build = |delegation| whole::build_with_options(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[],
        Limits::default(), whole::BuildOptions { delegation, ..Default::default() }, |entry| root(entry, &programs));
    let (complete, _) = build(DelegationLimits::default())?;
    let (complete, _) = snapshot(complete)?;
    assert!(!complete.functions.iter().any(truncated));
    assert_eq!(summary(&complete.functions, MAIN).local().delegated_accesses.len(), MEMBERS as usize);
    for limits in [
        DelegationLimits { root_work: 4, ..DelegationLimits::default() },
        DelegationLimits { region_work: 4, root_work: 4 },
    ] {
        let (degraded, profile) = build(limits)?;
        assert_eq!((profile.analyzed_functions, profile.failed_functions, profile.largest_scc), (6, 0, MEMBERS as usize));
        // The degraded snapshot still publishes and reads back.
        let (degraded, _) = snapshot(degraded)?;
        for (full, cut) in complete.functions.iter().zip(&degraded.functions) {
            assert!(cut.failure().is_none() && truncated(cut), "{limits:?}: {cut:?}");
            assert!(cut.local().delegated_accesses.iter().all(|w| full.local().delegated_accesses.contains(w)));
            let primary = |f: &PublishedSummary| {
                let mut row = serde_json::to_value(f).expect("row");
                row.as_object_mut().expect("row object").remove("publication_diagnostics");
                let component = &mut row["component"];
                component["result"]["body"]["local"].as_object_mut().expect("local object").remove("delegated_accesses");
                for field in ["delegation_truncated", "diagnostics"] { component.as_object_mut().expect("component object").remove(field); }
                row
            };
            assert!(cut.delegation_truncated() && !full.delegation_truncated(), "{limits:?}");
            assert_eq!(primary(cut), primary(full), "{limits:?}");
        }
    }
    Ok(())
}

#[test]
fn high_fanout_delegated_witnesses_are_capped_deterministically() -> Result<(), String> {
    // 64 calls to a callee reading 65 fields: 4160 witnesses, 64 over the cap.
    const CALLS: usize = 64;
    const FIELDS: i64 = 65;
    const CAP: usize = 4096;
    let mut caller = format!("fn @fanout() -> () {{\nentry:\n    %p: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32\n    jump c0\n");
    for n in 0..CALLS {
        caller += &format!("c{n}:\n    write_reg[0, bv32] %p\n    call 0:bv32, {CALLEE}:bv32, c{}\n", n + 1);
    }
    caller += &format!("c{CALLS}: ret\n}}");
    let mut callee = String::from("fn @fields() -> () {\nentry:\n    %p: bv32 = read_reg[0, bv32]\n");
    for j in 0..FIELDS {
        callee += &format!("    %f{j}: bv32 = add %p, {}:bv32\n    %v{j}: bv8 = read_mem[bv8, le, align=1] %f{j}\n    \
            %x{j}: bv32 = zext[bv32] %v{j}\n    write_reg[2, bv32] %x{j}\n", 4 * j);
    }
    callee += "    ret\n}";
    let programs = [(MAIN, caller), (CALLEE, callee)];
    let programs = borrowed(&programs);
    let build = || whole::build(&BTreeMap::from([named(MAIN, "fanout")]), &AAPCS, &[], Limits::default(),
        |entry| root(entry, &programs));
    let (first, profile) = build()?;
    assert_eq!(profile.failed_functions, 0);
    let (index, _) = snapshot(first)?;
    let fanout = summary(&index.functions, MAIN);
    assert_eq!(fanout.local().delegated_accesses.len(), CAP);
    let note = fanout.diagnostics().iter().find(|d| d.starts_with(VIA_CALL_TRUNCATED)).ok_or("missing cap diagnostic")?;
    assert!(note.contains(&format!("omitted 64 of {} delegated witnesses", CALLS * FIELDS as usize)), "{note}");
    // Every field keeps witnesses: retention is round-robin across fields.
    let mut per_field = BTreeMap::<i64, usize>::new();
    for w in &fanout.local().delegated_accesses {
        *per_field.entry(w.access.offset).or_default() += 1;
    }
    assert_eq!(per_field.keys().copied().collect::<Vec<_>>(), (0..FIELDS).map(|j| 4 * j).collect::<Vec<_>>());
    assert!(per_field.values().all(|&n| n == CALLS - 1 || n == CALLS), "{per_field:?}");
    // Retention is reproducible, and the capped record stays far below the record limit.
    let (again, _) = build()?;
    assert_eq!(summary(&again, MAIN).local().delegated_accesses, fanout.local().delegated_accesses);
    let record = serde_json::to_vec(fanout).map_err(|e| e.to_string())?;
    assert!(record.len() < 4 << 20, "{} bytes", record.len());
    Ok(())
}

/// `Task_MainMenuCheckSaveFile`: `40 * taskId` and the `gTasks` base live in
/// callee-saved r7/r8 across a call. The element stride survives only if the
/// callee's imported effects prove it returns with both registers unchanged.
#[test]
fn a_scaled_index_survives_only_calls_proved_to_preserve_its_register() -> Result<(), String> {
    const TASK: &str = "fn @task() -> () {
    entry:
        %raw: bv32 = read_reg[0, bv32]
        %x: bv32 = and %raw, 255:bv32
        %a: bv32 = shl %x, 2:bv32
        %sum: bv32 = add %a, %x
        %scaled: bv32 = shl %sum, 3:bv32
        write_reg[7, bv32] %scaled
        write_reg[8, bv32] 0x03005e08:bv32
        call 0:bv32, 8192:bv32, after
    after:
        %kept: bv32 = read_reg[7, bv32]
        %table: bv32 = read_reg[8, bv32]
        %base: bv32 = sub %table, 8:bv32
        %addr: bv32 = add %kept, %base
        write_mem[bv32, le, align=4] %addr, 0:bv32
        ret
    }";
    const PRESERVES: &str = "fn @leaf() -> () {
    entry:
        %x: bv32 = read_reg[0, bv32]
        write_reg[0, bv32] %x
        ret
    }";
    const CLOBBERS: &str = "fn @leaf() -> () {
    entry:
        write_reg[7, bv32] 0:bv32
        ret
    }";
    // `push {r7}; ...; pop {r7}`: the body write is restored at every exit.
    const RESTORES: &str = "fn @leaf() -> () {
    entry:
        %sp: bv32 = read_reg[13, bv32]
        %r7: bv32 = read_reg[7, bv32]
        %slot: bv32 = sub %sp, 4:bv32
        write_mem[bv32, le, align=4] %slot, %r7
        write_reg[7, bv32] 99:bv32
        %back: bv32 = read_mem[bv32, le, align=4] %slot
        write_reg[7, bv32] %back
        ret
    }";
    // Restores r7, but a nested callee clobbers it without a restore proof;
    // the frame's own proof assumes ABI-conforming nested calls, so fail closed.
    const NESTED: &str = "fn @mid() -> () {
    entry:
        %sp: bv32 = read_reg[13, bv32]
        %r7: bv32 = read_reg[7, bv32]
        %slot: bv32 = sub %sp, 4:bv32
        write_mem[bv32, le, align=4] %slot, %r7
        call 0:bv32, 12288:bv32, back
    back:
        %saved: bv32 = read_mem[bv32, le, align=4] %slot
        write_reg[7, bv32] %saved
        ret
    }";
    let entries = BTreeMap::from([named(MAIN, "task")]);
    for (callee, proved) in [(PRESERVES, true), (RESTORES, true), (CLOBBERS, false), (NESTED, false)] {
        let (index, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| {
            root(entry, &[(MAIN, TASK), (CALLEE, callee), (OTHER, CLOBBERS)])
        })?;
        assert_eq!(profile.failed_functions, 0);
        let task = summary(&index, MAIN);
        let table = task.local().accesses.iter().find(|a| a.write && a.width == 32);
        if proved {
            let table = table.expect("gTasks element store");
            assert_eq!((table.base, table.offset, table.stride, table.bounds), (0x0300_5e00, 0, 40, Some((0, 255))));
        } else {
            assert!(table.is_none_or(|t| t.stride != 40), "{task:?}");
        }
    }
    Ok(())
}

/// A callee whose type summary is too large to keep (16,001 fields of its r0
/// argument) is withheld, but its callers still see its known register interface:
/// the call reads only r0, not every ABI argument.
#[test]
fn a_withheld_summary_keeps_the_callee_interface() -> Result<(), String> {
    let mut wide = String::from("fn @wide() -> () {\nentry:\n    %base: bv32 = read_reg[0, bv32]\n");
    for k in 0..16_001u32 {
        wide.push_str(&format!(
            "    %a{k}: bv32 = add %base, {}:bv32\n    %v{k}: bv32 = read_mem[bv32, le, align=4] %a{k}\n",
            4 * k
        ));
    }
    wide.push_str("    write_reg[0, bv32] 0:bv32\n    ret\n}");
    let entries = BTreeMap::from([named(MAIN, "caller")]);
    let (index, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| {
        root(entry, &[(MAIN, CALLER), (CALLEE, &wide)])
    })?;
    assert_eq!((profile.failed_functions, profile.withheld_summaries), (0, 1));
    let caller = summary(&index, MAIN);
    assert_eq!(caller.local().inputs, [1], "{:?}", caller.local().inputs);
    assert!(caller.diagnostics().iter().any(|d| d.contains("type analysis is partial")), "{caller:?}");
    let edge = caller.joined().calls.iter().find(|e| e.kind == ir_index::EdgeKind::Direct).expect("direct call");
    assert_eq!(edge.reads.as_deref(), Some([0].as_slice()));
    Ok(())
}

/// Indirect calls get `indirect:*` edges from code-pointer evidence: a constant
/// passed to a register trampoline, a read-only table, and a writable field another
/// function stores a code pointer to. None counts as a proved direct call.
#[test]
fn code_pointer_evidence_becomes_indirect_edges_and_queries() -> Result<(), String> {
    const TRAMP: u64 = 0x5000;
    const A: u64 = 0x6000;
    const B: u64 = 0x7000;
    const DISPATCH: u64 = 0x4000;
    const INSTALL: u64 = 0x4100;
    const RUN: u64 = 0x4200;
    const TABLE: u64 = 0x0800_0100;
    let main = "fn @main() -> () { entry:
        write_reg[1, bv32] 24576:bv32
        call 0:bv32, 20480:bv32, done
    done: ret }";
    let tramp = "fn @via_r1() -> () { entry:
        %t: bv32 = read_reg[1, bv32]
        indirect_jump 0:bv32, %t }";
    let dispatch = "fn @dispatch() -> () { entry:
        %raw: bv32 = read_reg[0, bv32]
        %idx: bv32 = and %raw, 1:bv32
        %off: bv32 = shl %idx, 2:bv32
        %addr: bv32 = add 0x08000100:bv32, %off
        %t: bv32 = read_mem[bv32, le, align=4] %addr
        call 0:bv32, %t, done
    done: ret }";
    let install = "fn @install() -> () { entry:
        write_mem[bv32, le, align=4] 0x03000010:bv32, 28672:bv32
        ret }";
    let run = "fn @run() -> () { entry:
        %f: bv32 = read_mem[bv32, le, align=4] 0x03000010:bv32
        call 0:bv32, %f, done
    done: ret }";
    let leaf = "fn @leaf() -> () { entry: ret }";
    // `a` returns a value its only direct caller overwrites; its trampoline caller is
    // not analyzed for continuation reads.
    let returns = "fn @a() -> () { entry:
        write_reg[0, bv32] 1:bv32
        ret }";
    let direct = "fn @direct() -> () { entry:
        call 0:bv32, 24576:bv32, done
    done:
        write_reg[0, bv32] 0:bv32
        ret }";
    const DIRECT: u64 = 0x4300;
    let programs = [(MAIN, main), (TRAMP, tramp), (DISPATCH, dispatch), (INSTALL, install), (RUN, run), (A, returns), (B, leaf),
        (DIRECT, direct)];
    let entries: BTreeMap<_, _> = [(MAIN, "main"), (TRAMP, "via_r1"), (DISPATCH, "dispatch"), (INSTALL, "install"),
        (RUN, "run"), (A, "a"), (B, "b"), (DIRECT, "direct")].into_iter().map(|(pc, name)| named(pc, name)).collect();
    let table: Vec<u8> = [A as u32, B as u32].iter().flat_map(|w| w.to_le_bytes()).collect();
    let readonly = [(TABLE, table.as_slice())];
    let (functions, profile) = whole::build(&entries, &AAPCS, &readonly, Limits::default(), |entry| {
        discover(&[entry], &AAPCS, &readonly, Limits { max_functions: 1, ..Limits::default() }, |a| {
            let mut lifted = decode(a, &programs)?;
            if let Some(unit) = &mut lifted {
                // Every call terminator here is the function's first block's.
                unit.provenance.insert(Site::Term(BlockId(0)), vec![SourceInst {
                    address: at(a.pc + 4), bytes: [0, 0, 0, 0].into(),
                }].into());
            }
            Ok(lifted)
        }, None)
    })?;
    let edges = |pc: u64| -> Vec<(ir_index::EdgeKind, Pc, Option<u64>)> {
        let mut edges: Vec<_> = summary(&functions, pc).joined().calls.iter().filter(|e| e.kind.indirect_confidence().is_some())
            .map(|e| (e.kind, e.target, e.location)).collect();
        edges.sort();
        edges
    };
    assert_eq!(edges(MAIN), [(ir_index::EdgeKind::IndirectConstant, at(A).into(), None)]);
    assert_eq!(edges(RUN), [(ir_index::EdgeKind::IndirectField, at(B).into(), Some(0x0300_0010))]);
    // The mask bounds the index to the table's two words: the complete target set.
    assert_eq!(edges(DISPATCH), [(ir_index::EdgeKind::IndirectTable, at(A).into(), Some(TABLE)), (ir_index::EdgeKind::IndirectTable, at(B).into(), Some(TABLE))]);
    assert_eq!((profile.indirect.sites, profile.indirect.edges, profile.indirect.unsourced), (3, 4, 0));
    assert!(summary(&functions, MAIN).joined().calls.iter().all(|e| e.kind != ir_index::EdgeKind::Direct || e.target == at(TRAMP).into()));
    let rows = summary(&functions, MAIN).joined().indirect_sites.as_deref().expect("inventory");
    let [row] = rows else { panic!("unexpected trampoline inventory: {rows:?}") };
    assert_eq!(row.kind, SiteKind::TrampolineCall);
    assert_eq!(row.targets, [Pc::from(at(A))], "BL's immediate destination is not the trampoline's resolved target");
    // Review regression: no caller-dead claim covers the unanalyzed indirect caller.
    assert!(summary(&functions, A).joined().caller_dead.is_empty(), "{:?}", summary(&functions, A).joined().caller_dead);

    let (index, _) = snapshot(functions)?;
    let query = |option: &str, arg: Option<&str>| -> Result<String, String> {
        let mut out = Vec::new();
        index.query(option, arg, &mut out)?;
        String::from_utf8(out).map_err(|e| e.to_string())
    };
    let callers = query("--callers", Some("b"))?;
    assert!(callers.contains("dispatch") && callers.contains("run"), "{callers}");
    assert!(!callers.contains("main") && !callers.contains("no recorded callers"), "{callers}");
    let tables = query("--indirect-tables", None)?;
    assert!(tables.contains("0x8000100") && tables.contains("0x3000010"), "{tables}");
    Ok(())
}

#[test]
fn streamed_trampoline_prefix_keeps_target_specific_pc_inputs() -> Result<(), String> {
    let trampoline = "fn @trampoline() -> () {
        entry: %target: bv32 = read_reg[3, bv32]
            %low: bv1 = ult %target, 65536:bv32
            br_if %low, overwrite, untouched
        overwrite: write_reg[15, bv32] %target
            indirect_jump 0:bv32, %target
        untouched: indirect_jump 0:bv32, %target
    }";
    let target = "fn @target() -> bv32 {
        entry: %pc: bv32 = read_reg[15, bv32]
            ret %pc
    }";
    let caller = |selected, result| format!("fn @caller() -> bv32 {{
        entry: write_reg[3, bv32] {selected}:bv32
            call 0:bv32, 8192:bv32, done
        done: ret {result}:bv32
    }}");
    let entries = BTreeMap::from([
        named(MAIN, "first_caller"), named(CALLEE, "trampoline"), named(32768, "first_target"),
        named(65536, "second_target"), named(20480, "second_caller"),
    ]);
    let build = |result, reuse| {
        let first = caller(32768, result);
        let second = caller(65536, 0);
        let programs = [(MAIN, first.as_str()), (CALLEE, trampoline), (32768, target),
            (65536, target), (20480, second.as_str())];
        whole::build_exporting(&entries, &AAPCS, &[], Limits::default(),
            whole::BuildOptions { reusable: Some("test"), reuse, ..Default::default() }, |entry| {
                discover(&[entry], &AAPCS, &[], Limits { max_functions: 1, ..Limits::default() }, |a| {
                    let mut lifted = decode(a, &programs)?;
                    if let Some(unit) = &mut lifted {
                        unit.provenance.insert(Site::Term(BlockId(0)),
                            vec![SourceInst { address: a, bytes: [0; 4].into() }].into());
                    }
                    Ok(lifted)
                }, None)
            })
    };
    let (rows, profile, products) = build(0, None)?;
    assert_eq!(profile.reanalyzed_sccs, entries.len());
    let check = |rows: &[PublishedSummary]| {
        let pc = AAPCS.program_counter.expect("ABI program counter").0;
        for (addr, destination, keeps_pc) in [(MAIN, 32768, false), (20480, 65536, true)] {
            let row = summary(rows, addr);
            assert!(row.joined().indirect_sites.iter().flatten().any(|site| site.kind == SiteKind::TrampolineCall
                && site.completeness == Completeness::Exhaustive && site.targets == [Pc::from(at(destination))]), "{row:?}");
            assert!(!row.local().direct_inputs_incomplete, "{row:?}");
            assert_eq!(row.local().direct_inputs.contains(&pc), keeps_pc, "{row:?}");
        }
    };
    let (index, _) = snapshot(rows)?;
    check(&index.functions);

    // Reanalyse one caller and its live dependencies while replaying the other caller.
    let reuse = ir_index::ReuseTable {
        fingerprint: "test".into(), schedule: products.schedule, components: products.components,
        ..Default::default()
    };
    let (warm, profile, _) = build(1, Some(&reuse))?;
    assert_eq!((profile.reanalyzed_sccs, profile.reused_sccs, profile.reuse_fallback), (3, 2, false));
    check(&warm);
    let (cold, _, _) = build(1, None)?;
    assert_eq!(warm, cold);
    Ok(())
}

#[test]
fn streamed_trampoline_prefix_keeps_selector_specific_pc_inputs_for_aliased_targets() -> Result<(), String> {
    let trampoline = "fn @trampoline() -> () {
        entry: %selector: bv32 = read_reg[3, bv32]
            %target: bv32 = and %selector, 0xfffffffe:bv32
            %low: bv1 = ult %selector, 32769:bv32
            br_if %low, overwrite, untouched
        overwrite: write_reg[15, bv32] %target
            indirect_jump 0:bv32, %target
        untouched: indirect_jump 0:bv32, %target
    }";
    let target = "fn @target() -> bv32 {
        entry: %pc: bv32 = read_reg[15, bv32]
            ret %pc
    }";
    let caller = |selector| format!("fn @caller() -> () {{
        entry: write_reg[3, bv32] {selector}:bv32
            call 0:bv32, 8192:bv32, done
        done: ret
    }}");
    let first = caller(32768);
    let second = caller(32769);
    let programs = [(MAIN, first.as_str()), (OTHER, second.as_str()), (CALLEE, trampoline), (32768, target)];
    let entries = BTreeMap::from([
        named(MAIN, "first_caller"), named(OTHER, "second_caller"), named(CALLEE, "trampoline"), named(32768, "target"),
    ]);
    let (rows, _) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| root(entry, &programs))?;
    let (index, _) = snapshot(rows)?;
    let pc = AAPCS.program_counter.expect("ABI program counter").0;
    for (addr, keeps_pc) in [(MAIN, false), (OTHER, true)] {
        let row = summary(&index.functions, addr);
        assert!(row.joined().indirect_sites.iter().flatten().any(|site| site.kind == SiteKind::TrampolineCall
            && site.completeness == Completeness::Exhaustive && site.targets == [Pc::from(at(32768))]), "{row:?}");
        assert!(!row.local().direct_inputs_incomplete, "{row:?}");
        assert_eq!(row.local().direct_inputs.contains(&pc), keeps_pc, "{row:?}");
        assert_eq!(row.local().inputs.contains(&pc), keeps_pc, "{row:?}");
    }
    Ok(())
}

/// Review regressions: only alignment masks carry a call target's code-pointer type back;
/// a selected target's condition, or a packed word a field is masked out of, is no
/// code pointer. A mode-selected alignment mask keeps the register typed as code.
#[test]
fn a_selected_call_target_does_not_type_its_condition_as_code() -> Result<(), String> {
    const CHOOSE: u64 = 0x4000;
    const PACKED: u64 = 0x4100;
    const ALIGNED: u64 = 0x4200;
    const A: u64 = 0x6000;
    const B: u64 = 0x7000;
    let choose = "fn @choose() -> () { entry:
        %r: bv32 = read_reg[0, bv32]
        %flag: bv1 = trunc[bv1] %r
        %t: bv32 = select %flag, 24576:bv32, 28672:bv32
        call 0:bv32, %t, done
    done: ret }";
    let packed = "fn @packed() -> () { entry:
        %r: bv32 = read_reg[0, bv32]
        %t: bv32 = and %r, 0xffff:bv32
        call 0:bv32, %t, done
    done: ret }";
    let aligned = "fn @aligned() -> () { entry:
        %r: bv32 = read_reg[0, bv32]
        %bit: bv1 = extract[0, bv1] %r
        %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
        %t: bv32 = and %r, %mask
        %mode: bv32 = zext[bv32] %bit
        call %mode, %t, done
    done: ret }";
    let leaf = "fn @leaf() -> () { entry: ret }";
    let programs = [(CHOOSE, choose), (PACKED, packed), (ALIGNED, aligned), (A, leaf), (B, leaf)];
    let entries: BTreeMap<_, _> = [(CHOOSE, "choose"), (PACKED, "packed"), (ALIGNED, "aligned"), (A, "a"), (B, "b")]
        .into_iter().map(|(pc, name)| named(pc, name)).collect();
    let (functions, _) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| root(entry, &programs))?;
    for pc in [CHOOSE, PACKED] {
        let types = &summary(&functions, pc).local().input_types;
        assert!(types.values().all(|t| !t.is_code()), "{types:?}");
    }
    let types = &summary(&functions, ALIGNED).local().input_types;
    assert!(types.get(&0).is_some_and(|t| t.is_code()), "{types:?}");
    Ok(())
}

/// Review regression: a transfer proved to have no feasible target requires nothing of
/// its target, so a value used only there is typed by its other uses.
#[test]
fn a_dead_transfer_does_not_type_its_target_as_code() -> Result<(), String> {
    const DEAD: u64 = 0x4000;
    let dead = "fn @dead() -> () {
    entry:
        %raw: bv32 = read_reg[0, bv32]
        %q: bv32 = udiv %raw, 3:bv32
        write_reg[1, bv32] %q
        %c: bv1 = eq %raw, 5:bv32
        br_if %c, jump, done
    jump:
        indirect_jump 0:bv32, %raw
    done:
        ret
    }";
    let programs = [(DEAD, dead)];
    let entries = BTreeMap::from([named(DEAD, "dead")]);
    let input = |marked: bool| -> Result<String, String> {
        let (functions, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| {
            let mut found = root(entry, &programs)?;
            if marked {
                let f = found.bodies[&entry].function();
                let jump = f.blocks.iter().position(|b| matches!(b.term, ir_core::ast::Term::IndirectJump { .. })).ok_or("no jump")?;
                found.graph.dead_transfers.insert((entry, BlockId(jump as u32)));
            }
            Ok(found)
        })?;
        assert_eq!(profile.sat_dead_transfers, usize::from(marked));
        Ok(summary(&functions, DEAD).local().input_types.get(&0).map(ToString::to_string).unwrap_or_default())
    };
    let unmarked = input(false)?;
    let marked = input(true)?;
    // Without the proof the unsigned division and the jump conflict.
    assert!(unmarked.to_lowercase().contains("code"), "{unmarked}");
    assert!(!marked.to_lowercase().contains("code") && !marked.contains("conflict"), "{marked}");
    Ok(())
}

/// Review regression: the whole-image catalog admits a computed call's statically
/// recovered callees, and a computed caller keeps its callee from caller-dead claims
/// (a direct caller ignoring r0 alone would make r0 look dead).
#[test]
fn static_computed_callees_are_indexed_without_caller_dead_claims() -> Result<(), String> {
    const LEAF: u64 = 12288;
    const DIRECT: u64 = 16384;
    let dispatch = "fn @dispatch() -> () {
    entry:
        %x: bv32 = read_reg[4, bv32]
        %c: bv1 = extract[0, bv1] %x
        %t: bv32 = select %c, 8192:bv32, 12288:bv32
        call 0:bv32, %t, after
    after:
        %r: bv32 = read_reg[0, bv32]
        write_reg[2, bv32] %r
        write_reg[1, bv32] 0:bv32
        ret
    }";
    let direct = "fn @direct() -> () {
    entry:
        call 0:bv32, 8192:bv32, after
    after:
        write_reg[0, bv32] 0:bv32
        write_reg[1, bv32] 0:bv32
        ret
    }";
    let leaf = "fn @leaf() -> () {\n    entry:\n        ret\n    }";
    let programs = [(MAIN, dispatch), (CALLEE, BODY), (LEAF, leaf), (DIRECT, direct)];
    let entries = BTreeMap::from([named(MAIN, "dispatch"), named(DIRECT, "direct")]);
    let (index, _) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| root(entry, &programs))?;
    assert_eq!(index.len(), 4, "{:?}", index.iter().map(|f| f.entry).collect::<Vec<_>>());
    let caller = summary(&index, MAIN);
    let rows = caller.joined().indirect_sites.as_deref().expect("computed site inventory");
    let [site] = rows else { panic!("expected one call site: {rows:?}") };
    assert_eq!((site.kind, site.origin, site.completeness), (SiteKind::ComputedCall, SiteOrigin::Unclassified, Completeness::Exhaustive));
    assert_eq!(site.targets, [Pc::from(at(CALLEE)), Pc::from(at(LEAF))]);
    assert_eq!(site.source, None, "discovery fallback window PC is not instruction provenance");
    for pc in [CALLEE, LEAF] {
        assert!(caller.joined().calls.iter().any(|e| e.kind == ir_index::EdgeKind::StaticCall && e.target == at(pc).into()), "{:?}", caller.joined().calls);
    }
    assert!(summary(&index, CALLEE).joined().caller_dead.is_empty());

    // Neither a target-capped projection nor an observation outside the static
    // projection can certify that all recorded candidates describe one closed set.
    let mut observed = ObservedTargets::default();
    observed.insert(at(MAIN), at(DIRECT), ObservedTargetKind::ExternalEntry);
    for (limit, observation, expected) in [(1, None, 1), (3, Some(&observed), 3)] {
        let limits = Limits { max_functions: 1, max_indirect_targets: limit, ..Limits::default() };
        let (index, _) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| {
            if let Some(observation) = observation {
                discover_with_observed(&[entry], &AAPCS, &[], limits, |a| decode(a, &programs), None, observation)
            } else {
                discover(&[entry], &AAPCS, &[], limits, |a| decode(a, &programs), None)
            }
        })?;
        let rows = summary(&index, MAIN).joined().indirect_sites.as_deref().expect("inventory");
        let [site] = rows else { panic!("expected one call site: {rows:?}") };
        assert_eq!((site.completeness, site.targets.len()), (Completeness::Corroborated, expected));
    }
    Ok(())
}

/// M5 review regression: a callee witnessed only as an entry behind an indirect
/// transfer has a caller whose continuation reads are not aggregated, so a direct
/// caller ignoring r0 alone does not make r0 caller-dead.
#[test]
fn witnessed_entry_targets_withhold_caller_dead_claims() -> Result<(), String> {
    const DIRECT: u64 = 16384;
    let dispatch = "fn @dispatch() -> () {
    entry:
        %address: bv32 = read_reg[4, bv32]
        indirect_jump 0:bv32, %address
    }";
    let direct = "fn @direct() -> () {
    entry:
        call 0:bv32, 8192:bv32, after
    after:
        write_reg[0, bv32] 0:bv32
        write_reg[1, bv32] 0:bv32
        ret
    }";
    let mut observed = ObservedTargets::default();
    observed.insert(at(MAIN), at(CALLEE), ObservedTargetKind::ExternalEntry);
    let programs = [(MAIN, dispatch), (CALLEE, BODY), (DIRECT, direct)];
    let entries = BTreeMap::from([named(MAIN, "dispatch"), named(DIRECT, "direct")]);
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let (index, _) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| {
        discover_with_observed(&[entry], &AAPCS, &[], limits, |a| decode(a, &programs), None, &observed)
    })?;
    assert!(summary(&index, MAIN).joined().calls.iter().any(|e| e.kind == ir_index::EdgeKind::TraceEntry && e.target == at(CALLEE).into()));
    assert!(summary(&index, CALLEE).joined().caller_dead.is_empty(), "{:?}", summary(&index, CALLEE).joined().caller_dead);
    Ok(())
}

#[test]
fn site_inventory_keeps_closed_and_residual_versions_of_the_same_jump() -> Result<(), String> {
    let jump = "fn @dispatch() -> () {
        entry:
            %x: bv32 = read_reg[4, bv32]
            %c: bv1 = extract[0, bv1] %x
            %t: bv32 = select %c, 8192:bv32, 12288:bv32
            indirect_jump 0:bv32, %t
    }";
    let done = "fn @done() -> () { entry: ret }";
    let programs = [(MAIN, jump), (CALLEE, done), (OTHER, done)];
    for (limit, expectation) in [(2, Completeness::Exhaustive), (1, Completeness::Corroborated)] {
        let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "dispatch")]), &AAPCS, &[], Limits::default(), |entry| {
            discover(&[entry], &AAPCS, &[], Limits { max_indirect_targets: limit, ..Limits::default() }, |a| {
                let mut lifted = decode(a, &programs)?;
                if let Some(unit) = &mut lifted && a.pc == MAIN {
                    unit.provenance.insert(Site::Term(BlockId(0)), vec![SourceInst { address: a, bytes: [0; 4].into() }].into());
                }
                Ok(lifted)
            }, None)
        })?;
        let rows = summary(&functions, MAIN).joined().indirect_sites.as_deref().expect("inventory");
        let [row] = rows else { panic!("guard chain must not duplicate a machine site: {rows:?}") };
        assert_eq!((row.source, row.kind, row.completeness), (Some(at(MAIN).into()), SiteKind::IndirectJump, expectation));
        assert_eq!(row.targets.len(), limit);
        assert!(row.targets.iter().all(|t| [Pc::from(at(CALLEE)), at(OTHER).into()].contains(t)));
        assert_eq!(row.reason, (limit == 1).then_some(ir_index::IndirectReason::ResidualIndirectJump));
    }
    Ok(())
}

#[test]
fn site_inventory_o32_cell_has_word_storage_and_full_width_address_geometry() -> Result<(), String> {
    let mips = |pc| Address { context: arch_common::registers::mips::MIPS, pc };
    let main = mips(0xffff_ffff_8000_1000);
    let callee = mips(0xffff_ffff_8000_2000);
    let cell = 0xffff_ffff_8030_0010;
    let caller = format!("fn @caller() -> () {{
        entry:
            %word: bv32 = read_mem[bv32, be, align=4] {cell:#x}:bv64
            %ptr: bv64 = sext[bv64] %word
            %field: bv64 = add %ptr, 4:bv64
            %value: bv8 = read_mem[bv8, be, align=1] %field
            %raw: bv64 = read_reg[5, bv64]
            %n: bv64 = and %raw, 7:bv64
            %step: bv64 = shl %n, 2:bv64
            %bias: bv64 = add %ptr, 0x100000008:bv64
            %indexed: bv64 = add %bias, %step
            %indexed_value: bv8 = read_mem[bv8, be, align=1] %indexed
            write_reg[4, bv64] %ptr
            call {context}:bv32, {target:#x}:bv64, done
        done: ret
    }}", context = callee.context.0, target = callee.pc);
    let body = "fn @callee() -> () {
        entry:
            %ptr: bv64 = read_reg[4, bv64]
            %field: bv64 = add %ptr, 12:bv64
            %value: bv8 = read_mem[bv8, be, align=1] %field
            ret
    }";
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let (functions, _) = whole::build(&BTreeMap::from([(main, "caller".into())]), &arch_common::abi::O32, &[], Limits::default(), |entry| {
        discover(&[entry], &arch_common::abi::O32, &[], limits, |a| {
            let text = if a == main { &caller } else if a == callee { body } else { return Ok(None); };
            Ok(Some(Lifted::new(parse(text)?, Default::default(), 4)))
        }, None)
    })?;
    let (index, _) = snapshot_for(functions, "mips", arch_common::abi::O32.name)?;
    let owner = index.functions.iter().find(|f| f.entry == main.into()).expect("caller");
    let fields = owner.local().accesses.iter().filter(|a| a.cell).collect::<Vec<_>>();
    assert_eq!(fields.len(), 2, "{owner:?}");
    assert!(fields.iter().all(|a| (a.base, a.cell_width, a.address_bits) == (cell, Some(32), 64)));
    assert!(fields.iter().any(|a| (a.offset, a.stride) == (0x1_0000_0008, 4)));
    let [via] = owner.local().delegated_accesses.as_slice() else { panic!("one callee field: {:?}", owner.local().delegated_accesses) };
    assert_eq!((via.access.base, via.access.cell_width, via.access.address_bits, via.access.offset), (cell, Some(32), 64, 12));
    let mut out = Vec::new();
    index.query("--global-struct", Some("0xffffffff80300010"), &mut out)?;
    let out = String::from_utf8(out).map_err(|e| e.to_string())?;
    assert!(out.contains("bv32; storage [0xffffffff80300010, 0xffffffff80300014) (pointee address unknown; address arithmetic bv64)"), "{out}");
    Ok(())
}

#[test]
fn site_inventory_does_not_drop_a_computed_call_folded_to_an_immediate() -> Result<(), String> {
    let caller = "fn @caller() -> () {
        entry:
            %target: bv32 = add 0:bv32, 8192:bv32
            call 0:bv32, %target, done
        done: ret
    }";
    let entries = BTreeMap::from([named(MAIN, "caller")]);
    let programs = [(MAIN, caller), (CALLEE, BODY)];
    let (index, _) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| root(entry, &programs))?;
    let caller = summary(&index, MAIN);
    let rows = caller.joined().indirect_sites.as_deref().expect("inventory");
    let [site] = rows else { panic!("expected folded site: {rows:?}") };
    assert_eq!((site.kind, site.source, site.origin, site.completeness),
        (SiteKind::ComputedCall, None, SiteOrigin::Constant, Completeness::Exhaustive));
    assert_eq!(site.targets, [Pc::from(at(CALLEE))]);
    assert!(caller.joined().calls.iter().any(|e| e.kind == ir_index::EdgeKind::Direct));
    Ok(())
}

/// One provenance row per block terminator, so every indirect site is sourced.
fn sourced(a: Address, programs: &[(u64, &str)]) -> Result<Option<Lifted>, String> {
    let mut lifted = decode(a, programs)?;
    if let Some(unit) = &mut lifted {
        for block in 0..unit.function.blocks.len() {
            let address = at(a.pc + 4 * (block as u64 + 1));
            unit.provenance.insert(Site::Term(BlockId(block as u32)), vec![SourceInst { address, bytes: [0, 0, 0, 0].into() }].into());
        }
    }
    Ok(lifted)
}

/// A dispatcher that indexes a two-word code table with whatever its helper
/// returned in r0.
fn dispatch_through(helper: &str) -> Result<Vec<PublishedSummary>, String> {
    const A: u64 = 0x6000;
    const B: u64 = 0x7000;
    let dispatch = "fn @dispatch() -> () { entry:
        call 0:bv32, 8192:bv32, selected
    selected:
        %idx: bv32 = read_reg[0, bv32]
        %off: bv32 = shl %idx, 2:bv32
        %addr: bv32 = add 0x08000100:bv32, %off
        %t: bv32 = read_mem[bv32, le, align=4] %addr
        call 0:bv32, %t, done
    done: ret }";
    let leaf = "fn @leaf() -> () { entry: ret }";
    let programs = [(MAIN, dispatch), (CALLEE, helper), (A, leaf), (B, leaf)];
    let entries: BTreeMap<_, _> = [(MAIN, "dispatch"), (CALLEE, "helper"), (A, "a"), (B, "b")]
        .into_iter().map(|(pc, name)| named(pc, name)).collect();
    let table: Vec<u8> = [A as u32, B as u32].iter().flat_map(|w| w.to_le_bytes()).collect();
    let readonly = [(0x0800_0100, table.as_slice())];
    let (functions, profile) = whole::build(&entries, &AAPCS, &readonly, Limits::default(), |entry| {
        discover(&[entry], &AAPCS, &readonly, Limits { max_functions: 1, ..Limits::default() }, |a| sourced(a, &programs), None)
    })?;
    assert_eq!(profile.failed_functions, 0);
    Ok(functions)
}

#[test]
fn a_callee_bounded_return_closes_the_callers_table_dispatch() -> Result<(), String> {
    let exhaustive = |functions: &[PublishedSummary]| {
        let rows = summary(functions, MAIN).joined().indirect_sites.as_deref().expect("inventory");
        let [row] = rows else { panic!("unexpected dispatch inventory: {rows:?}") };
        let mut targets = row.targets.clone();
        targets.sort_unstable();
        (row.completeness, targets)
    };
    let both = vec![Pc::from(at(0x6000)), Pc::from(at(0x7000))];

    // The helper's mask is proved at its only exit: the index stays in the table.
    let functions = dispatch_through("fn @helper() -> () { entry:
        %raw: bv32 = read_reg[1, bv32]
        %idx: bv32 = and %raw, 1:bv32
        write_reg[0, bv32] %idx
        ret }")?;
    let returns = &summary(&functions, CALLEE).transfers().returns;
    assert_eq!(returns.iter().map(|fact| (fact.register, fact.bits, fact.unsigned)).collect::<Vec<_>>(), [(0, 32, (0, 1))]);
    assert_eq!(exhaustive(&functions), (Completeness::Exhaustive, both.clone()));
    assert!(summary(&functions, MAIN).joined().calls.iter().filter(|e| e.kind == ir_index::EdgeKind::IndirectTable).count() == 2);
    let (index, _) = snapshot(functions)?;
    let mut out = Vec::new();
    index.query("--function", Some("helper"), &mut out)?;
    let report = String::from_utf8(out).map_err(|e| e.to_string())?;
    assert!(report.contains("return values (proved at every modeled return, for any caller):\n    r0:bv32 unsigned [0x0, 0x1]\n"), "{report}");

    // An unmasked return bounds nothing.
    let functions = dispatch_through("fn @helper() -> () { entry:
        %raw: bv32 = read_reg[1, bv32]
        write_reg[0, bv32] %raw
        ret }")?;
    assert!(summary(&functions, CALLEE).transfers().returns.iter().all(|fact| fact.register != 0), "{:?}", summary(&functions, CALLEE).transfers().returns);
    assert_ne!(exhaustive(&functions).0, Completeness::Exhaustive);

    // The same mask with one unmodeled exit: control may come back with any r0.
    let functions = dispatch_through("fn @helper() -> () { entry:
        %raw: bv32 = read_reg[1, bv32]
        %idx: bv32 = and %raw, 1:bv32
        write_reg[0, bv32] %idx
        %odd: bv1 = eq %idx, 1:bv32
        br_if %odd, leave, back
    back: ret
    leave:
        %target: bv32 = read_reg[2, bv32]
        indirect_jump 0:bv32, %target }")?;
    assert!(summary(&functions, CALLEE).transfers().returns.is_empty(), "{:?}", summary(&functions, CALLEE).transfers().returns);
    assert_ne!(exhaustive(&functions).0, Completeness::Exhaustive);
    Ok(())
}

#[test]
fn known_caller_arguments_are_evidence_that_never_changes_the_callee() -> Result<(), String> {
    const PARAM: u64 = 0x4000;
    const TABLE: u64 = 0x5000;
    let callee = "fn @callee() -> () { entry:
        %p: bv32 = read_reg[0, bv32]
        %field: bv32 = add %p, 4:bv32
        %v: bv32 = read_mem[bv32, le, align=4] %field
        %k: bv32 = read_reg[1, bv32]
        %sum: bv32 = add %v, %k
        write_reg[0, bv32] %sum
        ret }";
    let constant = "fn @constant() -> () { entry:
        write_reg[0, bv32] 0x03000100:bv32
        write_reg[1, bv32] 5:bv32
        call 0:bv32, 8192:bv32, done
    done: ret }";
    let cell = "fn @cell() -> () { entry:
        %p: bv32 = read_mem[bv32, le, align=4] 0x03005d8c:bv32
        %q: bv32 = add %p, 8:bv32
        write_reg[0, bv32] %q
        write_reg[1, bv32] 7:bv32
        call 0:bv32, 8192:bv32, done
    done: ret }";
    let param = "fn @param() -> () { entry:
        %p: bv32 = read_reg[0, bv32]
        %q: bv32 = add %p, 12:bv32
        write_reg[0, bv32] %q
        %raw: bv32 = read_reg[2, bv32]
        %small: bv32 = and %raw, 3:bv32
        write_reg[1, bv32] %small
        call 0:bv32, 8192:bv32, done
    done: ret }";
    let table = "fn @table() -> () { entry:
        %raw: bv32 = read_reg[3, bv32]
        %idx: bv32 = and %raw, 7:bv32
        %off: bv32 = shl %idx, 4:bv32
        %element: bv32 = add 0x03001000:bv32, %off
        write_reg[0, bv32] %element
        write_reg[1, bv32] 5:bv32
        call 0:bv32, 8192:bv32, done
    done: ret }";
    let programs = [(MAIN, constant), (CALLEE, callee), (OTHER, cell), (PARAM, param), (TABLE, table)];
    let build = |names: &[(u64, &str)]| {
        let entries: BTreeMap<_, _> = names.iter().map(|&(pc, name)| named(pc, name)).collect();
        whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| root(entry, &programs))
    };
    let (functions, profile) = build(&[(MAIN, "constant"), (CALLEE, "callee"), (OTHER, "cell"), (PARAM, "param"), (TABLE, "table")])?;
    assert_eq!(profile.failed_functions, 0);
    let seen = summary(&functions, CALLEE);
    let [pointer, scalar] = seen.joined().caller_arguments.as_slice() else { panic!("unexpected arguments: {:?}", seen.joined().caller_arguments) };
    assert_eq!((pointer.register, pointer.sites, pointer.nonconstant_sites), (0, 4, 3));
    assert_eq!((pointer.constants.as_slice(), pointer.constants_truncated, &pointer.value), ([0x0300_0100].as_slice(), false, &None));
    let origin = |kind, base, register, offset, stride, bounds| ir_index::ArgumentOrigin { kind, base, register, offset, stride, word: 0, bounds, sites: 1 };
    assert_eq!(pointer.origins, [
        origin(ir_index::OriginKind::LoadedWord, CELL, 0, 8, 0, None),
        origin(ir_index::OriginKind::CallerParameter, 0, 0, 12, 0, None),
        origin(ir_index::OriginKind::GlobalElement, 0x0300_1000, 0, 0, 16, Some((0, 7))),
    ]);
    assert_eq!((scalar.register, scalar.sites, scalar.nonconstant_sites), (1, 4, 1));
    assert_eq!(scalar.constants, [5, 7]);
    assert_eq!(scalar.value.map(|fact| fact.unsigned), Some((0, 7)));
    assert!(scalar.origins.is_empty(), "a scalar's index arithmetic is no pointer origin: {:?}", scalar.origins);
    assert!(seen.joined().unknown_callers && !seen.joined().caller_arguments_incomplete);

    // The same callee indexed without any caller: everything proved about it is unchanged.
    let (alone, _) = build(&[(CALLEE, "callee")])?;
    let alone = summary(&alone, CALLEE);
    assert!(alone.joined().caller_arguments.is_empty());
    let proved = |f: &PublishedSummary| without_caller_observations(f);
    assert_eq!(proved(seen), proved(alone));
    // No argument evidence became a return value: r0 depends on memory and r1.
    assert!(seen.transfers().returns.iter().all(|fact| fact.register != 0), "{:?}", seen.transfers().returns);

    // A caller that reaches the callee through a stored code pointer is known,
    // but its registers are not analyzed: the summary says it is partial.
    let install = "fn @install() -> () { entry:
        write_mem[bv32, le, align=4] 0x03000010:bv32, 8192:bv32
        ret }";
    let run = "fn @run() -> () { entry:
        %f: bv32 = read_mem[bv32, le, align=4] 0x03000010:bv32
        call 0:bv32, %f, done
    done: ret }";
    let indirect = [(MAIN, constant), (CALLEE, callee), (OTHER, install), (PARAM, run)];
    let entries: BTreeMap<_, _> = [named(MAIN, "constant"), named(CALLEE, "callee"), named(OTHER, "install"), named(PARAM, "run")].into();
    let (functions, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| {
        discover(&[entry], &AAPCS, &[], Limits { max_functions: 1, ..Limits::default() }, |a| sourced(a, &indirect), None)
    })?;
    assert_eq!(profile.failed_functions, 0);
    assert!(summary(&functions, PARAM).joined().calls.iter().any(|e| e.kind == ir_index::EdgeKind::IndirectField && e.target == at(CALLEE).into()));
    let seen = summary(&functions, CALLEE);
    assert_eq!(seen.joined().caller_arguments.iter().map(|a| (a.register, a.sites)).collect::<Vec<_>>(), [(0, 1), (1, 1)]);
    assert!(seen.joined().caller_arguments_incomplete);
    assert!(!seen.joined().caller_ranges.as_ref().expect("direct evidence").callers_closed);
    let (index, _) = snapshot(functions)?;
    let mut out = Vec::new();
    index.query("--function", Some("callee"), &mut out)?;
    let report = String::from_utf8(out).map_err(|e| e.to_string())?;
    assert!(report.contains("known-caller arguments (among known direct callers only; unknown callers possible; \
        some known callers were not analyzed or transfer through computed targets;"), "{report}");
    assert!(report.contains("    r0 at 1 site: constants {0x3000100}\n"), "{report}");
    Ok(())
}

/// Every known caller passes the same code pointer, and the snapshot says so;
/// the callee's own computed call stays open to callers nobody listed.
#[test]
fn a_constant_at_every_known_call_site_does_not_close_the_callees_site() -> Result<(), String> {
    const TARGET: u64 = 0x6000;
    const SECOND: u64 = 0x4000;
    let via = "fn @via_r1() -> () { entry:
        %t: bv32 = read_reg[1, bv32]
        call 0:bv32, %t, done
    done: ret }";
    let caller = "fn @caller() -> () { entry:
        write_reg[1, bv32] 24576:bv32
        call 0:bv32, 8192:bv32, done
    done: ret }";
    let leaf = "fn @leaf() -> () { entry: ret }";
    let programs = [(MAIN, caller), (SECOND, caller), (CALLEE, via), (TARGET, leaf)];
    let entries: BTreeMap<_, _> = [named(MAIN, "first"), named(SECOND, "second"), named(CALLEE, "via_r1"), named(TARGET, "leaf")].into();
    let (functions, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| {
        discover(&[entry], &AAPCS, &[], Limits { max_functions: 1, ..Limits::default() }, |a| sourced(a, &programs), None)
    })?;
    assert_eq!(profile.failed_functions, 0);
    let callee = summary(&functions, CALLEE);
    // The open call may read every argument register; r1 is the one both callers set.
    let argument = callee.joined().caller_arguments.iter().find(|a| a.register == 1).expect("r1 evidence");
    assert_eq!((argument.register, argument.sites, argument.nonconstant_sites, argument.constants.as_slice()), (1, 2, 0, [TARGET].as_slice()));
    assert!(callee.joined().unknown_callers);
    let rows = callee.joined().indirect_sites.as_deref().expect("inventory");
    let [row] = rows else { panic!("unexpected inventory: {rows:?}") };
    assert_eq!(row.kind, SiteKind::ComputedCall);
    assert_ne!(row.completeness, Completeness::Exhaustive, "{row:?}");
    assert!(callee.machine().effects.unresolved_indirect || callee.machine().effects.unknown_call, "{:?}", callee.machine().effects);
    assert!(callee.joined().calls.iter().all(|e| !matches!(e.kind, ir_index::EdgeKind::IndirectConstant | ir_index::EdgeKind::IndirectTable)), "{:?}", callee.joined().calls);
    Ok(())
}

/// An O32 chain: the caller loads a pointer word from a cell, the wrapper adds
/// `inner` to it inside the 32-bit word, and the leaf reads `[a0 + 0x18]`.
fn o32_word_chain(inner: u32) -> Result<Vec<PublishedSummary>, String> {
    let mips = |pc| Address { context: arch_common::registers::mips::MIPS, pc };
    let (leaf, wrapper, caller) = (mips(0xffff_ffff_8000_1000), mips(0xffff_ffff_8000_2000), mips(0xffff_ffff_8000_3000));
    let texts = [
        (leaf, "fn @leaf() -> () {
            entry:
                %p: bv64 = read_reg[4, bv64]
                %a: bv64 = add %p, 0x18:bv64
                %v: bv32 = read_mem[bv32, be, align=4] %a
                ret
        }".to_owned()),
        (wrapper, format!("fn @wrapper() -> () {{
            entry:
                %p: bv64 = read_reg[4, bv64]
                %low: bv32 = trunc[bv32] %p
                %sum: bv32 = add %low, {inner}:bv32
                %next: bv64 = sext[bv64] %sum
                write_reg[4, bv64] %next
                call 0:bv32, {:#x}:bv64, done
            done: ret
        }}", leaf.pc)),
        (caller, format!("fn @caller() -> () {{
            entry:
                %word: bv32 = read_mem[bv32, be, align=4] 0xffffffff80361160:bv64
                %p: bv64 = sext[bv64] %word
                write_reg[4, bv64] %p
                call 0:bv32, {:#x}:bv64, done
            done: ret
        }}", wrapper.pc)),
    ];
    let entries = BTreeMap::from([(leaf, "leaf".to_owned()), (wrapper, "wrapper".to_owned()), (caller, "caller".to_owned())]);
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let (functions, profile) = whole::build(&entries, &arch_common::abi::O32, &[], Limits::default(), |entry| {
        discover(&[entry], &arch_common::abi::O32, &[], limits, |a| {
            let Some((_, text)) = texts.iter().find(|(at, _)| *at == a) else { return Ok(None) };
            Ok(Some(Lifted::new(parse(text)?, Default::default(), 4)))
        }, None)
    })?;
    assert_eq!(profile.failed_functions, 0);
    Ok(functions)
}

#[test]
fn o32_word_sums_keep_their_arithmetic_and_unplaceable_witnesses_are_counted() -> Result<(), String> {
    let row = |functions: &[PublishedSummary], pc: u64| functions.iter().find(|f| f.entry.1 == pc).expect("row").clone();
    let (leaf, wrapper, caller) = (0xffff_ffff_8000_1000, 0xffff_ffff_8000_2000, 0xffff_ffff_8000_3000);
    let origins = |f: &PublishedSummary| f.joined().caller_arguments.iter().find(|a| a.register == 4).expect("a0 evidence").origins.clone();
    let origin = |kind, base, register, offset, word| ir_index::ArgumentOrigin { kind, base, register, offset, stride: 0, word, bounds: None, sites: 1 };

    let functions = o32_word_chain(8)?;
    let relay = row(&functions, wrapper);
    let arg = relay.joined().calls[0].args.iter().find(|a| a.register == 4).expect("forwarded a0");
    assert_eq!(arg.value, ir_index::CallArgValue::Param { reg: 4, off: 8,
        arithmetic: ir_analysis::stride::AddressArithmetic::SignExtended { word: ir_core::ast::Width::B32, outer_offset: 0 } });
    let encoded = serde_json::to_vec(&relay).map_err(|e| e.to_string())?;
    let decoded: PublishedSummary = serde_json::from_slice(&encoded).map_err(|e| e.to_string())?;
    assert_eq!(decoded.joined().calls, relay.joined().calls);
    // The loaded word is the register; the wrapper's sum is made in the word.
    assert_eq!(origins(&row(&functions, wrapper)), [origin(ir_index::OriginKind::LoadedWord, 0xffff_ffff_8036_1160, 0, 0, 0)]);
    assert_eq!(origins(&row(&functions, leaf)), [origin(ir_index::OriginKind::CallerParameter, 0, 4, 8, 32)]);
    let top = row(&functions, caller);
    let [via] = top.local().delegated_accesses.as_slice() else { panic!("one leaf field: {:?}", top.local().delegated_accesses) };
    assert_eq!((via.access.base, via.access.offset, via.access.field_offset), (0xffff_ffff_8036_1160, 8, Some(0x20)));
    assert!(!top.delegation_truncated() && !top.machine().effects.unknown_read, "{top:?}");
    let (index, _) = snapshot_for(functions, "mips", arch_common::abi::O32.name)?;
    let mut out = Vec::new();
    index.query("--function", Some("leaf"), &mut out)?;
    let report = String::from_utf8(out).map_err(|e| e.to_string())?;
    assert!(report.contains("the caller's entry $a0 +0x8 added in the low 32 bits and sign-extended (1 site)"), "{report}");
    let mut fields = Vec::new();
    index.query("--field-accesses", Some("0x80361160"), &mut fields)?;
    let fields = String::from_utf8(fields).map_err(|e| e.to_string())?;
    assert!(fields.contains("pointee +0x20 32b read direct leaf@"), "{fields}");

    // An inner sum that, with the leaf's displacement, has no single field
    // coordinate: the region is still exact, the witness row is not written,
    // and the row says so.
    let functions = o32_word_chain(0x7fff_fffc)?;
    let top = row(&functions, caller);
    assert!(top.local().delegated_accesses.is_empty() && !top.machine().effects.unknown_read, "{top:?}");
    assert!(top.delegation_truncated(), "{top:?}");
    assert!(top.diagnostics().iter().any(|d| d.starts_with(VIA_CALL_TRUNCATED) && d.contains("omitted 1 delegated witnesses whose coordinate has no index form")),
        "{:?}", top.diagnostics());
    assert_eq!(origins(&row(&functions, leaf)), [origin(ir_index::OriginKind::CallerParameter, 0, 4, 0x7fff_fffc, 32)]);
    snapshot_for(functions, "mips", arch_common::abi::O32.name)?;
    Ok(())
}

/// A wrapper that spills r4 around a host call the lifter has no model for,
/// and a caller that takes a producer's r0 into that host call.
#[test]
fn rows_over_an_unmodeled_instruction_list_nothing_kept_and_no_dead_output() -> Result<(), String> {
    const WRAPPER: u64 = 0x4000;
    const PRODUCER: u64 = 0x5000;
    const USER: u64 = 0x6000;
    let host = "fn @host_call() -> () { entry: trap_exit[unimplemented] }";
    let wrapper = "fn @wrapper() -> () { entry:
        %old: bv32 = read_reg[4, bv32]
        %sp: bv32 = read_reg[13, bv32]
        %frame: bv32 = sub %sp, 32:bv32
        write_reg[13, bv32] %frame
        write_mem[bv32, le, align=4] %frame, %old
        call 0:bv32, 8192:bv32, back
    back:
        %now: bv32 = read_reg[13, bv32]
        %saved: bv32 = read_mem[bv32, le, align=4] %now
        write_reg[4, bv32] %saved
        %up: bv32 = add %now, 32:bv32
        write_reg[13, bv32] %up
        ret }";
    let producer = "fn @producer() -> () { entry:
        write_reg[0, bv32] 7:bv32
        ret }";
    // Without the host call the same shape proves r0 dead after the producer.
    let user = |tail: &str| format!("fn @user() -> () {{ entry:
        call 0:bv32, 20480:bv32, after
    after:
        {tail} }}");
    let build = |user: &str, host: &str| -> Result<Vec<PublishedSummary>, String> {
        let programs = [(MAIN, "fn @plain() -> () { entry: ret }"), (CALLEE, host), (WRAPPER, wrapper), (PRODUCER, producer), (USER, user)];
        let entries: BTreeMap<_, _> = [named(MAIN, "plain"), named(CALLEE, "host_call"), named(WRAPPER, "wrapper"),
            named(PRODUCER, "producer"), named(USER, "user")].into();
        let (functions, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| root(entry, &programs))?;
        assert_eq!(profile.failed_functions, 0);
        Ok(functions)
    };
    let modeled = build(&user("write_reg[0, bv32] 0:bv32\n        ret"), "fn @host_call() -> () { entry: ret }")?;
    assert!(modeled.iter().all(|f| !f.local().unmodeled));
    assert!(summary(&modeled, WRAPPER).transfers().preserved.contains(&4), "{:?}", summary(&modeled, WRAPPER).transfers().preserved);
    assert!(summary(&modeled, PRODUCER).joined().caller_dead.contains(&0), "{:?}", summary(&modeled, PRODUCER).joined().caller_dead);

    let functions = build(&user("trap_exit[unimplemented]"), host)?;
    let marks = |pc: u64| (summary(&functions, pc).local().unmodeled, summary(&functions, pc).local().unmodeled_here);
    assert_eq!([marks(MAIN), marks(CALLEE), marks(WRAPPER), marks(PRODUCER), marks(USER)],
        [(false, false), (true, true), (true, false), (false, false), (true, true)]);
    // The reload and the frame release use a stack pointer nothing proves kept.
    let row = summary(&functions, WRAPPER);
    assert!(row.transfers().preserved.is_empty() && row.transfers().returns.is_empty(), "{row:?}");
    assert_eq!(summary(&functions, PRODUCER).transfers().returns.iter().map(|fact| (fact.register, fact.unsigned)).collect::<Vec<_>>(), [(0, (7, 7))]);
    // What the host instruction reads is unknown: r0 is not dead for this caller.
    assert!(summary(&functions, PRODUCER).joined().caller_dead.is_empty(), "{:?}", summary(&functions, PRODUCER).joined().caller_dead);
    // Nor when the caller reaches that instruction through a call instead.
    let functions = build(&user("call 0:bv32, 8192:bv32, done\n    done:\n        write_reg[0, bv32] 0:bv32\n        ret"), host)?;
    assert_eq!((summary(&functions, USER).local().unmodeled, summary(&functions, USER).local().unmodeled_here), (true, false));
    assert!(!summary(&functions, PRODUCER).joined().caller_dead.contains(&0), "{:?}", summary(&functions, PRODUCER).joined().caller_dead);
    snapshot(functions)?;
    Ok(())
}

/// A callee that selects one of three arms by `r1`. The first reads a field
/// (at one of two offsets, by a register no caller fixes), the second writes
/// a field and reads through `r2`, the third writes through a loaded pointer.
const SELECTOR: &str = "fn @select() -> () {
    entry:
        %p: bv32 = read_reg[0, bv32]
        %which: bv32 = read_reg[1, bv32]
        %first: bv1 = eq %which, 0:bv32
        br_if %first, read, other
    read:
        %mode: bv32 = read_reg[3, bv32]
        %plain: bv1 = eq %mode, 0:bv32
        br_if %plain, near, far
    near:
        %fa: bv32 = add %p, 4:bv32
        %va: bv32 = read_mem[bv32, le, align=4] %fa
        write_reg[0, bv32] %va
        ret
    far:
        %fc: bv32 = add %p, 12:bv32
        %vc: bv32 = read_mem[bv32, le, align=4] %fc
        write_reg[0, bv32] %vc
        ret
    other:
        %second: bv1 = eq %which, 1:bv32
        br_if %second, write, loose
    write:
        %fb: bv32 = add %p, 8:bv32
        write_mem[bv16, le, align=2] %fb, 7:bv16
        %q: bv32 = read_reg[2, bv32]
        %fq: bv32 = add %q, 16:bv32
        %vq: bv8 = read_mem[bv8, le, align=1] %fq
        ret
    loose:
        %inner: bv32 = read_mem[bv32, le, align=4] %p
        %deep: bv32 = read_mem[bv32, le, align=4] %inner
        %a4: bv32 = add %deep, 4:bv32
        %deeper: bv32 = read_mem[bv32, le, align=4] %a4
        %a8: bv32 = add %deeper, 8:bv32
        %deepest: bv32 = read_mem[bv32, le, align=4] %a8
        %a12: bv32 = add %deepest, 12:bv32
        %outside_cap: bv32 = read_mem[bv32, le, align=4] %a12
        write_mem[bv8, le, align=1] %outside_cap, 0:bv8
        ret
}";

/// A caller that passes one object and one stale global in `r2`, with `r1` as given.
fn selecting(name: &str, selector: &str) -> String {
    format!("fn @{name}() -> () {{
        entry:
            write_reg[0, bv32] 0x02000100:bv32
            {selector}
            write_reg[2, bv32] 0x03000400:bv32
            call 0:bv32, 8192:bv32, done
        done: ret
    }}")
}

#[test]
fn proved_selectors_keep_only_reachable_arms() -> Result<(), String> {
    const OBJECT: u64 = 0x0200_0100;
    const STALE: u64 = 0x0300_0400;
    let callers = [
        (0x1000, selecting("reads", "write_reg[1, bv32] 0:bv32")),
        (0x1100, selecting("writes", "write_reg[1, bv32] 1:bv32")),
        (0x1200, selecting("loose", "write_reg[1, bv32] 2:bv32")),
        (0x1300, selecting("unknown", "%any: bv32 = read_reg[5, bv32]\n            write_reg[1, bv32] %any")),
        (0x1400, selecting("masked", "%any: bv32 = read_reg[5, bv32]\n            %low: bv32 = and %any, 1:bv32\n            write_reg[1, bv32] %low")),
    ];
    let mut programs: Vec<(u64, &str)> = callers.iter().map(|(pc, text)| (*pc, text.as_str())).collect();
    programs.push((CALLEE, SELECTOR));
    let entries: BTreeMap<_, _> = callers.iter().map(|(pc, _)| named(*pc, "caller")).collect();
    let (functions, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |entry| root(entry, &programs))?;
    // Three exact summaries and the masked caller's range.
    assert_eq!(profile.specialization_footprints, 4);
    assert_eq!(profile.specialization_range_footprints, 1);
    let [witness] = profile.range_effect_uses.as_slice() else { return Err("expected one range effect witness".into()) };
    assert_eq!((witness.caller, witness.callee, witness.arg, witness.width, witness.unsigned),
        (Pc::from(at(0x1400)), Pc::from(at(CALLEE)), 1, 32, (0, 1)));
    assert!(!witness.bounded_read && witness.bounded_write);
    let touches = |pc: u64| -> BTreeSet<(u64, i64, bool, u16)> {
        summary(&functions, pc).local().delegated_accesses.iter()
            .map(|w| (w.access.base, w.access.offset, w.access.write, w.access.width)).collect()
    };
    let flags = |pc: u64| {
        let effects = &summary(&functions, pc).machine().effects;
        (effects.unknown_read, effects.unknown_write)
    };
    // The generic callee may do anything any arm does.
    assert_eq!(flags(CALLEE), (false, true));

    // Selector 0 reaches only the reads. The branch on `r3` is not decided by
    // the constant, so both of its arms stay; `r2` is not read there, so the
    // stale global gets no witness and the loose write is not this caller's.
    assert_eq!(touches(0x1000), BTreeSet::from([(OBJECT, 4, false, 32), (OBJECT, 12, false, 32)]));
    assert_eq!(flags(0x1000), (false, false));
    // Selector 1 reaches the write and the read through `r2`, which is real there.
    assert_eq!(touches(0x1100), BTreeSet::from([(OBJECT, 8, true, 16), (STALE, 16, false, 8)]));
    assert_eq!(flags(0x1100), (false, false));
    // Selector 2 reaches the store through a pointer four loads from the
    // argument, past the load depth: it stays unknown.
    assert_eq!(touches(0x1200), BTreeSet::from([(OBJECT, 0, false, 32)]));
    assert_eq!(flags(0x1200), (false, true));
    // Unknown selector: the whole callee.
    let all = BTreeSet::from([
        (OBJECT, 0, false, 32), (OBJECT, 4, false, 32), (OBJECT, 12, false, 32), (OBJECT, 8, true, 16), (STALE, 16, false, 8),
    ]);
    assert_eq!(touches(0x1300), all);
    assert_eq!(flags(0x1300), (false, true));
    // A selector in [0,1] excludes the loose arm, but takes both others.
    let mut masked = all;
    masked.remove(&(OBJECT, 0, false, 32));
    assert_eq!(touches(0x1400), masked);
    assert_eq!(flags(0x1400), (false, false));
    assert!(summary(&functions, 0x1400).machine().effects.range_specialized);
    assert!(!summary(&functions, CALLEE).machine().effects.range_specialized);
    // The witnesses name the callee's own blocks, not those of a sliced body.
    let sites = |pc: u64| -> BTreeSet<_> {
        summary(&functions, pc).local().delegated_accesses.iter().filter(|w| !w.access.write && w.access.width == 32 && w.access.offset != 0)
            .map(|w| (w.access.offset, w.leaf_site, w.leaf)).collect()
    };
    assert_eq!(sites(0x1000).len(), 2);
    assert_eq!(sites(0x1000), sites(0x1300));

    // Exact selectors do not change the generic row or evidence at the
    // non-constant sites. Only the range is requested in this build.
    let open: BTreeMap<_, _> = [named(0x1300, "caller"), named(0x1400, "caller")].into();
    let (generic, profile) = whole::build(&open, &AAPCS, &[], Limits::default(), |entry| root(entry, &programs))?;
    assert_eq!(profile.specialization_footprints, 1);
    assert_eq!(profile.specialization_range_footprints, 1);
    for pc in [0x1300, 0x1400, CALLEE] {
        // What the known call sites hold is evidence about those sites, not about the callee.
        let proved = |functions: &[PublishedSummary]| without_caller_observations(summary(functions, pc));
        assert_eq!(proved(&generic), proved(&functions), "{pc:#x}");
    }
    Ok(())
}

/// A callee that checks its selector, spills it and its object around a call
/// that overwrites both registers, then selects an arm by the reloaded selector.
#[test]
fn a_selector_reloaded_from_a_private_spill_prunes_only_under_that_contract() -> Result<(), String> {
    const OBJECT: u64 = 0x0200_0100;
    const HELPER: u64 = 0x3000;
    let spilled = "fn @spilled() -> () {
    entry:
        %p: bv32 = read_reg[0, bv32]
        %which: bv32 = read_reg[1, bv32]
        %valid: bv1 = ule %which, 1:bv32
        br_if %valid, body, bail
    bail:
        ret
    body:
        %sp: bv32 = read_reg[13, bv32]
        %frame: bv32 = sub %sp, 16:bv32
        write_reg[13, bv32] %frame
        write_mem[bv32, le, align=4] %frame, %which
        %slot: bv32 = add %frame, 4:bv32
        write_mem[bv32, le, align=4] %slot, %p
        call 0:bv32, 12288:bv32, back
    back:
        %now: bv32 = read_reg[13, bv32]
        %sel: bv32 = read_mem[bv32, le, align=4] %now
        %at: bv32 = add %now, 4:bv32
        %obj: bv32 = read_mem[bv32, le, align=4] %at
        %up: bv32 = add %now, 16:bv32
        write_reg[13, bv32] %up
        %first: bv1 = eq %sel, 0:bv32
        br_if %first, read, write
    read:
        %fa: bv32 = add %obj, 4:bv32
        %va: bv32 = read_mem[bv32, le, align=4] %fa
        write_reg[3, bv32] %va
        ret
    write:
        %inner: bv32 = read_mem[bv32, le, align=4] %obj
        %deep: bv32 = read_mem[bv32, le, align=4] %inner
        %a4: bv32 = add %deep, 4:bv32
        %deeper: bv32 = read_mem[bv32, le, align=4] %a4
        %a8: bv32 = add %deeper, 8:bv32
        %deepest: bv32 = read_mem[bv32, le, align=4] %a8
        %a12: bv32 = add %deepest, 12:bv32
        %outside_cap: bv32 = read_mem[bv32, le, align=4] %a12
        write_mem[bv8, le, align=1] %outside_cap, 0:bv8
        ret
    }";
    let helper = "fn @clobber() -> () { entry:
        write_reg[0, bv32] 0:bv32
        write_reg[1, bv32] 0:bv32
        ret }";
    let callers = [
        (0x1000, selecting("reads", "write_reg[1, bv32] 0:bv32")),
        (0x1100, selecting("writes", "write_reg[1, bv32] 1:bv32")),
        (0x1300, selecting("unknown", "%any: bv32 = read_reg[5, bv32]\n            write_reg[1, bv32] %any")),
    ];
    let mut programs: Vec<(u64, &str)> = callers.iter().map(|(pc, text)| (*pc, text.as_str())).collect();
    programs.extend([(CALLEE, spilled), (HELPER, helper)]);
    let entries: BTreeMap<_, _> = callers.iter().map(|(pc, _)| named(*pc, "caller")).collect();
    let build = |private_stack_values| whole::build_with_options(&entries, &AAPCS, &[], Limits::default(),
        whole::BuildOptions { private_stack_values, ..Default::default() }, |entry| root(entry, &programs));
    let touches = |functions: &[PublishedSummary], pc: u64| -> BTreeSet<(u64, i64, bool, u16)> {
        summary(functions, pc).local().delegated_accesses.iter()
            .map(|w| (w.access.base, w.access.offset, w.access.write, w.access.width)).collect()
    };
    let memory = |functions: &[PublishedSummary], pc: u64| {
        let effects = &summary(functions, pc).machine().effects;
        (effects.unknown_read, effects.unknown_write, effects.guarded)
    };
    let both = BTreeSet::from([(OBJECT, 0, false, 32), (OBJECT, 4, false, 32)]);

    // The canonical analysis does not follow the selector through memory: a
    // constant rules out the early return alone, and every caller keeps both arms.
    let (plain, profile) = build(false)?;
    assert_eq!(profile.specialization_footprints, 2);
    for pc in [0x1000, 0x1100, 0x1300] {
        assert_eq!((touches(&plain, pc), memory(&plain, pc)), (both.clone(), (false, true, false)), "{pc:#x}");
    }

    // Under the opt-in contract the reloaded selector is the stored one.
    let (guarded, profile) = build(true)?;
    assert_eq!(profile.specialization_footprints, 2);
    assert_eq!((touches(&guarded, 0x1000), memory(&guarded, 0x1000)), (BTreeSet::from([(OBJECT, 4, false, 32)]), (false, false, true)));
    assert_eq!((touches(&guarded, 0x1100), memory(&guarded, 0x1100)), (BTreeSet::from([(OBJECT, 0, false, 32)]), (false, true, true)));
    // A site that proves no constant, the callee and its helper rest on nothing new.
    for pc in [0x1300, CALLEE, HELPER] {
        assert_eq!(summary(&guarded, pc), summary(&plain, pc), "{pc:#x}");
    }
    // Only the memory effects of a pruned caller differ: the read arm alone
    // writes r3, and the row still lists it, as proved for every activation.
    for pc in [0x1000, 0x1100] {
        let registers = |functions: &[PublishedSummary]| {
            let row = summary(functions, pc);
            (row.local().inputs.clone(), row.local().outputs.clone(), row.transfers().preserved.clone(), row.transfers().must_write_regs.clone(), row.transfers().returns.clone(), row.joined().calls.clone())
        };
        assert_eq!(registers(&guarded), registers(&plain), "{pc:#x}");
        assert!(summary(&guarded, pc).local().outputs.contains(&3), "{pc:#x}");
    }
    Ok(())
}

/// A callee that returns one of three element addresses inside the object
/// its first argument points to, and a caller that reads through the result.
#[test]
fn a_returned_pointer_keeps_its_origin_in_the_caller() -> Result<(), String> {
    const OBJECT: u64 = 0x0200_0100;
    let element = |tail: &str| format!("fn @element() -> () {{
    entry:
        %p: bv32 = read_reg[0, bv32]
        %which: bv32 = read_reg[1, bv32]
        %first: bv1 = eq %which, 0:bv32
        br_if %first, zero, other
    zero:
        %a: bv32 = add %p, 32:bv32
        write_reg[0, bv32] %a
        ret
    other:
        %second: bv1 = eq %which, 1:bv32
        br_if %second, one, two
    one:
        %b: bv32 = add %p, 44:bv32
        write_reg[0, bv32] %b
        ret
    two:
        {tail}
    }}");
    let third = "%c: bv32 = add %p, 56:bv32\n        write_reg[0, bv32] %c\n        ret";
    let reader = "fn @reader() -> () {
    entry:
        write_reg[0, bv32] 0x02000100:bv32
        call 0:bv32, 8192:bv32, back
    back:
        %s: bv32 = read_reg[0, bv32]
        %f: bv32 = add %s, 2:bv32
        %v: bv16 = read_mem[bv16, le, align=2] %f
        write_mem[bv8, le, align=1] %s, 0:bv8
        ret
    }";
    // The row's flags, and the regions of the effect summary it was recorded
    // from: at a constant address, or from the pointer read at one.
    type Touched = (Vec<(&'static str, u64, i64, u16)>, bool);
    let build = |tail: &str| -> Result<(Touched, Touched), String> {
        let callee = element(tail);
        let programs = [(MAIN, reader), (CALLEE, callee.as_str())];
        let mut recorded = None;
        let (functions, profile) = whole::build_audited(&BTreeMap::from([named(MAIN, "reader")]), &AAPCS, &[], Limits::default(),
            whole::BuildOptions::default(), &mut |function, effects: &ir_analysis::effects::Effects| {
                if function.pc == MAIN {
                    recorded = Some((effects.memory_reads.clone(), effects.memory_writes.clone()));
                }
            }, |entry| root(entry, &programs))?;
        assert_eq!(profile.failed_functions, 0);
        let (reads, writes) = recorded.ok_or("no audited summary of the reader")?;
        use ir_analysis::effects::RegionBase;
        let regions = |regions: &BTreeSet<ir_analysis::effects::MemoryRegion>| regions.iter().map(|region| {
            assert_eq!(region.stride, None, "{region:?}");
            match region.base {
                RegionBase::Global(base) => ("at", base, region.offset, region.width.bits()),
                RegionBase::Loaded(cell) => ("through", cell.address, region.offset, region.width.bits()),
                other @ (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_)) => {
                    panic!("unexpected base {other:?}")
                }
            }
        }).collect();
        let flags = &summary(&functions, MAIN).machine().effects;
        Ok(((regions(&reads), flags.unknown_read), (regions(&writes), flags.unknown_write)))
    };

    // Offsets 32, 44 and 56: one of three places, each exact.
    assert_eq!(build(third)?, (
        (vec![("at", OBJECT + 34, 0, 16), ("at", OBJECT + 46, 0, 16), ("at", OBJECT + 58, 0, 16)], false),
        (vec![("at", OBJECT + 32, 0, 8), ("at", OBJECT + 44, 0, 8), ("at", OBJECT + 56, 0, 8)], false),
    ));
    // A null result on one path is one more place: the reader, which does
    // not test for it, may touch what is at address zero.
    assert_eq!(build("write_reg[0, bv32] 0:bv32\n        ret")?, (
        (vec![("at", 2, 0, 16), ("at", OBJECT + 34, 0, 16), ("at", OBJECT + 46, 0, 16)], false),
        (vec![("at", 0, 0, 8), ("at", OBJECT + 32, 0, 8), ("at", OBJECT + 44, 0, 8)], false),
    ));
    // Nothing is placed for a callee that may leave some other way.
    assert_eq!(build("%t: bv32 = read_reg[3, bv32]\n        indirect_jump 0:bv32, %t")?, ((vec![], true), (vec![], true)));
    // A third path that returns a pointer it read from the object: the
    // reader's accesses are also through the pointer in that cell.
    assert_eq!(build("%q: bv32 = read_mem[bv32, le, align=4] %p\n        write_reg[0, bv32] %q\n        ret")?, (
        (vec![("at", OBJECT, 0, 32), ("at", OBJECT + 34, 0, 16), ("at", OBJECT + 46, 0, 16), ("through", OBJECT, 2, 16)], false),
        (vec![("at", OBJECT + 32, 0, 8), ("at", OBJECT + 44, 0, 8), ("through", OBJECT, 0, 8)], false),
    ));
    Ok(())
}

/// A callee returns its `r1` unless that is zero, where it traps; the caller
/// passes zero and hands the result on. The result is placed at the constant
/// the caller passed and bounded away from it: no run reaches the second call.
#[test]
fn a_returned_place_its_own_bound_excludes_names_no_constant() -> Result<(), String> {
    const SECOND: u64 = 0x3000;
    let first = "fn @first() -> () {
    entry:
        %k: bv32 = read_reg[1, bv32]
        write_reg[0, bv32] %k
        %none: bv1 = ult %k, 1:bv32
        br_if %none, bad, good
    bad:
        trap_exit[1]
    good:
        ret
    }";
    let second = "fn @second() -> () { entry:
        %p: bv32 = read_reg[0, bv32]
        %v: bv8 = read_mem[bv8, le, align=1] %p
        ret }";
    let caller = "fn @caller() -> () {
    entry:
        write_reg[1, bv32] 0:bv32
        call 0:bv32, 8192:bv32, after
    after:
        call 0:bv32, 12288:bv32, last
    last:
        ret
    }";
    let programs = [(MAIN, caller), (CALLEE, first), (SECOND, second)];
    let (functions, profile) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[], Limits::default(), |entry| root(entry, &programs))?;
    assert_eq!(profile.failed_functions, 0);
    let passed = summary(&functions, SECOND).joined().caller_arguments.iter().find(|argument| argument.register == 0).expect("argument evidence");
    assert_eq!((passed.sites, passed.nonconstant_sites, passed.constants.as_slice()), (1, 1, [].as_slice()));
    assert_eq!(passed.value.as_ref().map(|fact| fact.unsigned), Some((1, u64::from(u32::MAX))));
    snapshot(functions)?;
    Ok(())
}

/// One path returns one address by `ret`; the other parks the link value in
/// a scratch register across a call that keeps it, and returns another
/// address through that register. The frame alone does not recognize the
/// second return; the proof that closes the function, which knows what the
/// callee keeps, does. No single address is what the function returns.
#[test]
fn a_return_only_the_closure_proof_recognizes_withholds_the_returned_place() -> Result<(), String> {
    const LEAF: u64 = 0x3000;
    let two_ways = "fn @two_ways() -> () {
    entry:
        %which: bv32 = read_reg[2, bv32]
        write_reg[4, bv32] 0:bv32
        %plain: bv1 = eq %which, 0:bv32
        br_if %plain, direct, parked
    direct:
        write_reg[0, bv32] 0x03000000:bv32
        ret
    parked:
        %lr: bv32 = read_reg[14, bv32]
        write_reg[1, bv32] %lr
        call 0:bv32, 12288:bv32, back
    back:
        write_reg[0, bv32] 0x03000040:bv32
        %link: bv32 = read_reg[1, bv32]
        %thumb: bv1 = extract[0, bv1] %link
        %mask: bv32 = select %thumb, 0xfffffffe:bv32, 0xfffffffc:bv32
        %target: bv32 = and %link, %mask
        %mode: bv32 = zext[bv32] %thumb
        indirect_jump %mode, %target
    }";
    let leaf = "fn @leaf() -> () { entry: ret }";
    let reader = "fn @reader() -> () {
    entry:
        call 0:bv32, 8192:bv32, back
    back:
        %s: bv32 = read_reg[0, bv32]
        %v: bv32 = read_mem[bv32, le, align=4] %s
        ret
    }";
    let programs = [(MAIN, reader), (CALLEE, two_ways), (LEAF, leaf)];
    let mut recorded = BTreeMap::new();
    let (functions, profile) = whole::build_audited(&BTreeMap::from([named(MAIN, "reader")]), &AAPCS, &[], Limits::default(),
        whole::BuildOptions::default(), &mut |function, effects: &ir_analysis::effects::Effects| {
            recorded.insert(function.pc, (effects.memory_reads.clone(), effects.unknown_memory_read, effects.return_origins.clone()));
        }, |entry| root(entry, &programs))?;
    assert_eq!(profile.failed_functions, 0);
    let (reads, unknown, _) = &recorded[&MAIN];
    let global = |address: u64| reads.iter().any(|region| region.base == ir_analysis::effects::RegionBase::Global(address));
    // Whatever the proofs recognize, the reader's load is at one of two
    // addresses: a summary that lists one of them alone is wrong.
    assert!(*unknown || (global(0x0300_0000) && global(0x0300_0040)), "{reads:?}");
    assert!(recorded[&CALLEE].2.is_empty(), "{:?}", recorded[&CALLEE].2);
    assert_eq!(summary(&functions, MAIN).machine().effects.unknown_read, *unknown);
    Ok(())
}

#[test]
fn a_declared_body_replaces_a_trapping_callee_and_marks_what_rests_on_it() -> Result<(), String> {
    use ir_analysis::project::contracts::{CalleeContract, DeclaredMemory, DeclaredRange, DeclaredReturn, DeclaredWalk};
    // The lifted callee is what an unmodeled instruction leaves: no return.
    let trapping = "fn @firmware() -> () {
    entry:
        trap[unimplemented]
        trap_exit[unimplemented]
    }";
    // The caller keeps r4 in its frame across the call: restoring it needs a
    // stack pointer the callee is proved to keep.
    let caller = "fn @caller() -> () {
    entry:
        %old: bv32 = read_reg[4, bv32]
        %sp: bv32 = read_reg[13, bv32]
        %frame: bv32 = sub %sp, 32:bv32
        write_reg[13, bv32] %frame
        write_mem[bv32, le, align=4] %frame, %old
        write_reg[1, bv32] 10:bv32
        call 0:bv32, 8192:bv32, back
    back:
        %r: bv32 = read_reg[0, bv32]
        write_reg[2, bv32] %r
        %now: bv32 = read_reg[13, bv32]
        %saved: bv32 = read_mem[bv32, le, align=4] %now
        write_reg[4, bv32] %saved
        %up: bv32 = add %now, 32:bv32
        write_reg[13, bv32] %up
        ret
    }";
    let contract = CalleeContract {
        allocator: None,
        address: Pc::from(at(CALLEE)), evidence: "test firmware call".into(), reads: vec![0, 1], writes: vec![0, 1, 3],
        must_write: vec![0], memory_reads: DeclaredMemory::Ranges(vec![DeclaredRange::Walk(DeclaredWalk { walk: 0 })]),
        memory_writes: DeclaredMemory::None, returns: vec![DeclaredReturn { register: 0, max: None, remainder_by: Some(1) }], noreturn: false,
    };
    let declared = BTreeMap::from([(at(CALLEE), contract.model(ir_core::ast::Width::B32, &|id| Gba.register(id).map(|r| r.width))?)]);
    let programs = [(MAIN, caller), (CALLEE, trapping)];
    let entries = BTreeMap::from([named(MAIN, "caller")]);
    let build = |declared| whole::build_with_options(&entries, &AAPCS, &[], Limits::default(),
        whole::BuildOptions { declared, ..Default::default() }, |entry| root(entry, &programs));

    let (plain, _) = build(None)?;
    let row = summary(&plain, MAIN);
    assert!(row.transfers().preserved.is_empty() && row.transfers().returns.is_empty());
    assert!(plain.iter().all(|f| !f.machine().declared && !f.joined().declared_here && !f.joined().declared_callers));

    let (functions, profile) = build(Some(&declared))?;
    assert_eq!(profile.failed_functions, 0);
    let callee = summary(&functions, CALLEE);
    assert!(callee.machine().declared && callee.joined().declared_here && callee.joined().declared_callers);
    let [claim] = callee.transfers().return_remainders.as_slice() else { panic!("one declared claim") };
    let basis = &claim.scoped.as_ref().expect("scoped claim").basis;
    assert_eq!((claim.register, claim.divisor), (0, 1));
    assert_eq!(basis.trust, ir_analysis::value::RemainderTrust::DeclaredContract);
    assert_eq!(basis.transport, ir_analysis::value::RemainderTransport::Local);
    let row = summary(&functions, MAIN);
    assert!(row.machine().declared && !row.joined().declared_here && !row.joined().declared_callers);
    let [site] = row.transfers().remainder_uses.as_slice() else { panic!("one discharged claim") };
    assert_eq!((site.callee, site.divisor_value, &site.claim.scoped.basis), (Pc::from(at(CALLEE)), None, basis));
    // The callee keeps the stack pointer, so the caller restores r4, and
    // the remainder by the constant divisor bounds the result.
    assert!(row.transfers().preserved.contains(&4), "{:?}", row.transfers().preserved);
    let result = row.transfers().returns.iter().find(|fact| fact.register == 2).expect("result bound");
    assert_eq!(result.unsigned, (0, 9));
    assert!(!row.machine().effects.unknown_read && !row.machine().effects.unknown_write);

    // The marks need the contract that says what they rest on.
    assert!(snapshot(functions.clone()).expect_err("unmarked header").contains("declared-body contract"));
    let mut index = Index { functions, ..Index::default() };
    index.functions.sort_unstable_by_key(|f| f.entry);
    index.header = Header {
        semantic_contract: ir_index::SemanticContract {
            declared: ir_index::driver::declaration_identities(&declared, &BTreeMap::new()),
            ..ir_index::SemanticContract::new(&"ab".repeat(20), "gba", "aapcs", Default::default())
        },
        contracts: Vec::new(),
    };
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    assert_eq!(Index::read(bytes.as_slice())?.functions, index.functions);
    Ok(())
}

/// A replacement with an unadjusted bare `ret` is still refused where a
/// machine return pops the address the call pushed.
#[test]
fn unadjusted_declared_bodies_are_refused_where_the_return_pops_the_stack() -> Result<(), String> {
    use ir_analysis::project::contracts::{CalleeContract, DeclaredMemory};
    let contract = CalleeContract {
        allocator: None,
        address: Pc::from(at(CALLEE)), evidence: "test host call".into(), reads: vec![], writes: vec![0], must_write: vec![0],
        memory_reads: DeclaredMemory::None, memory_writes: DeclaredMemory::None, returns: vec![], noreturn: false,
    };
    let declared = BTreeMap::from([(at(CALLEE), contract.model(ir_core::ast::Width::B64, &|_| Some(ir_core::ast::Width::B64))?)]);
    let programs = [(MAIN, "fn @main() -> () {\n  entry:\n    call 0:bv64, 8192:bv64, back\n  back:\n    ret\n}")];
    let entries = BTreeMap::from([named(MAIN, "main")]);
    let error = whole::build_with_options(&entries, &arch_common::abi::SYSV, &[], Limits::default(),
        whole::BuildOptions { declared: Some(&declared), ..Default::default() }, |entry| root(entry, &programs))
        .err().ok_or("a declared body on an ABI whose return pops was analyzed")?;
    assert!(error.contains("moves the stack pointer by 8 bytes"), "{error}");
    Ok(())
}

/// A getter returns a byte of a field array: the pointer read from a cell,
/// displaced, plus a flag number divided by eight. Its row names that as a
/// bounded step-one place, and a caller reading through what it returns
/// reads somewhere described.
#[test]
fn a_returned_byte_of_a_bounded_index_is_a_bounded_place() -> Result<(), String> {
    let getter = format!("fn @flag_pointer() -> () {{
    entry:
        %id: bv32 = read_reg[0, bv32]
        %low: bv32 = and %id, 0x3fff:bv32
        %byte: bv32 = lshr %low, 3:bv32
        %base: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
        %field: bv32 = add %base, 0x1270:bv32
        %at: bv32 = add %field, %byte
        write_reg[0, bv32] %at
        ret
    }}");
    let reader = "fn @flag() -> () {
    entry:
        call 0:bv32, 8192:bv32, back
    back:
        %p: bv32 = read_reg[0, bv32]
        %v: bv8 = read_mem[bv8, le, align=1] %p
        ret
    }";
    let programs = [(MAIN, reader), (CALLEE, getter.as_str())];
    let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "flag")]), &AAPCS, &[], Limits::default(),
        |entry| root(entry, &programs))?;
    let origin = summary(&functions, CALLEE).transfers().return_origins.iter().find(|origin| origin.register == 0).ok_or("no return place")?;
    assert_eq!(origin.places.len(), 1, "{origin:?}");
    let place = &origin.places[0];
    assert_eq!((place.root, place.base, place.offset, place.stride, place.bounds),
        (ir_index::PlaceRoot::LoadedWord, CELL, 0x1270, 1, Some((0, 2047))), "{place:?}");
    assert!(!summary(&functions, MAIN).machine().effects.unknown_read);
    Ok(())
}

/// A declared body that never returns: the caller's code after the call
/// never runs, so its unknown write is no effect of the caller. Lifted, the
/// callee's unmodeled instruction may be what returns, and the write counts.
#[test]
fn a_declared_body_that_never_returns_ends_its_callers_path() -> Result<(), String> {
    use ir_analysis::project::contracts::{CalleeContract, DeclaredMemory};
    let contract = CalleeContract {
        allocator: None,
        address: Pc::from(at(CALLEE)), evidence: "test reset".into(), reads: vec![], writes: vec![], must_write: vec![],
        memory_reads: DeclaredMemory::None, memory_writes: DeclaredMemory::None, returns: vec![], noreturn: true,
    };
    let declared = BTreeMap::from([(at(CALLEE), contract.model(ir_core::ast::Width::B32, &|id| Gba.register(id).map(|r| r.width))?)]);
    let caller = "fn @caller() -> () {
    entry:
        call 0:bv32, 8192:bv32, back
    back:
        %x: bv32 = read_reg[2, bv32]
        %anywhere: bv32 = mul %x, %x
        write_mem[bv32, le, align=4] %anywhere, %x
        ret
    }";
    let programs = [(MAIN, caller), (CALLEE, "fn @firmware() -> () { entry: trap_exit[unimplemented] }")];
    let entries = BTreeMap::from([named(MAIN, "caller")]);
    let build = |declared| whole::build_with_options(&entries, &AAPCS, &[], Limits::default(),
        whole::BuildOptions { declared, ..Default::default() }, |entry| root(entry, &programs));
    assert!(summary(&build(None)?.0, MAIN).machine().effects.unknown_write);
    let (functions, _) = build(Some(&declared))?;
    let row = summary(&functions, MAIN);
    assert!(row.machine().declared && !row.machine().effects.unknown_write, "{:?}", row.machine().effects);
    assert!(summary(&functions, CALLEE).joined().declared_here);
    Ok(())
}

/// A wrapper with no return of its own never comes back only when each call
/// it makes is to code that never does: after a call to a declared reset,
/// its caller's write is unreachable; after a call to code that may leave
/// by a jump of its own (to the caller's continuation, say), it is not.
#[test]
fn a_wrapper_never_returns_only_through_callees_that_never_do() -> Result<(), String> {
    use ir_analysis::project::contracts::{CalleeContract, DeclaredMemory};
    let contract = CalleeContract {
        allocator: None,
        address: Pc::from(at(CALLEE)), evidence: "test reset".into(), reads: vec![], writes: vec![], must_write: vec![],
        memory_reads: DeclaredMemory::None, memory_writes: DeclaredMemory::None, returns: vec![], noreturn: true,
    };
    let declared = BTreeMap::from([(at(CALLEE), contract.model(ir_core::ast::Width::B32, &|id| Gba.register(id).map(|r| r.width))?)]);
    let caller = "fn @caller() -> () {
    entry:
        call 0:bv32, 12288:bv32, back
    back:
        %x: bv32 = read_reg[2, bv32]
        write_mem[bv32, le, align=4] 0x03000000:bv32, %x
        ret
    }";
    let wrapper = "fn @wrapper() -> () {
    entry:
        call 0:bv32, 8192:bv32, spin
    spin:
        jump spin
    }";
    let leaving = "fn @leaving() -> () {
    entry:
        %to: bv32 = read_reg[4, bv32]
        indirect_jump 0:bv32, %to
    }";
    let entries = BTreeMap::from([named(MAIN, "caller")]);
    let build = |programs: &[(u64, &str)], declared| whole::build_with_options(&entries, &AAPCS, &[], Limits::default(),
        whole::BuildOptions { declared, ..Default::default() }, |entry| root(entry, programs));
    let stores = |functions: &[PublishedSummary]| summary(functions, MAIN).local().accesses.iter().any(|access| access.base == 0x0300_0000);
    let (functions, _) = build(&[(MAIN, caller), (OTHER, wrapper), (CALLEE, "fn @firmware() -> () { entry: trap_exit[unimplemented] }")], Some(&declared))?;
    assert!(!stores(&functions), "past a wrapper of a reset");
    let (functions, _) = build(&[(MAIN, caller), (OTHER, wrapper), (CALLEE, leaving)], None)?;
    assert!(stores(&functions), "past a wrapper of code that may jump anywhere");
    Ok(())
}

/// A call to a declared reset is one of three ways into a join whose sum is
/// a pointer and a number on one way and a number and a table on another.
/// What the call's way would pass never arrives: the pointer the join takes,
/// and the sum taken on each way in, are those of the other ways alone.
/// Lifted, the callee may return, and the join writes wherever that way says.
#[test]
fn a_join_past_a_call_that_never_returns_is_entered_the_other_way_only() -> Result<(), String> {
    use ir_analysis::project::contracts::{CalleeContract, DeclaredMemory};
    let contract = CalleeContract {
        allocator: None,
        address: Pc::from(at(CALLEE)), evidence: "test reset".into(), reads: vec![], writes: vec![], must_write: vec![],
        memory_reads: DeclaredMemory::None, memory_writes: DeclaredMemory::None, returns: vec![], noreturn: true,
    };
    let declared = BTreeMap::from([(at(CALLEE), contract.model(ir_core::ast::Width::B32, &|id| Gba.register(id).map(|r| r.width))?)]);
    const TABLE: u64 = 0x0200_0000;
    let caller = format!("fn @caller() -> () {{
    entry:
        %id: bv32 = read_reg[0, bv32]
        %low: bv32 = and %id, 0x3fff:bv32
        %c: bv1 = extract[14, bv1] %id
        br_if %c, reset, flags
    flags:
        %base: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
        %big: bv1 = ult 0x1fff:bv32, %low
        br_if %big, special, saved
    saved:
        %byte: bv32 = lshr %low, 3:bv32
        %field: bv32 = add %byte, 0x1270:bv32
        jump at(%base, %field, %base)
    special:
        %rest: bv32 = add %low, 0xffffe000:bv32
        %index: bv32 = lshr %rest, 3:bv32
        jump at(%index, {TABLE}:bv32, %base)
    reset:
        %x: bv32 = read_reg[2, bv32]
        %wild: bv32 = mul %x, %x
        call 0:bv32, 8192:bv32, at(%wild, 0:bv32, %wild)
    at(%a: bv32, %b: bv32, %q: bv32):
        %p: bv32 = add %a, %b
        write_mem[bv8, le, align=1] %p, 0:bv8
        write_mem[bv32, le, align=4] %q, 0:bv32
        ret
    }}");
    let programs = [(MAIN, caller.as_str()), (CALLEE, "fn @firmware() -> () { entry: trap_exit[unimplemented] }")];
    let entries = BTreeMap::from([named(MAIN, "caller")]);
    let build = |declared| whole::build_with_options(&entries, &AAPCS, &[], Limits::default(),
        whole::BuildOptions { declared, ..Default::default() }, |entry| root(entry, &programs));
    assert!(summary(&build(None)?.0, MAIN).machine().effects.unknown_write);
    let (functions, _) = build(Some(&declared))?;
    assert!(!summary(&functions, MAIN).machine().effects.unknown_write);
    Ok(())
}

/// The callee returns a remainder by its r1, then reuses r1; the wrapper
/// branches on that remainder, and only the far arm writes somewhere
/// unknown. Planning asks for r1 constants (the wrapper also branches on the
/// r1 the call leaves, which planning cannot tell from its entry value). The
/// caller's r1 = 4 bounds the remainder below 4, so the summary for that
/// constant has no unknown write: the constant decides a branch only through
/// what the callee returns.
#[test]
fn a_constant_divisor_decides_a_branch_through_a_callee_remainder() -> Result<(), String> {
    let modulo = "fn @modulo() -> () {
    entry:
        %a: bv32 = read_reg[0, bv32]
        %b: bv32 = read_reg[1, bv32]
        %r: bv32 = urem %a, %b
        write_reg[0, bv32] %r
        write_reg[1, bv32] %a
        ret
    }";
    let wrapper = "fn @wrapper() -> () {
    entry:
        call 0:bv32, 8192:bv32, after
    after:
        %r: bv32 = read_reg[0, bv32]
        %small: bv1 = ult %r, 4:bv32
        br_if %small, near, far
    near:
        %q: bv32 = read_reg[1, bv32]
        %zero: bv1 = eq %q, 0:bv32
        br_if %zero, store, done
    store:
        write_mem[bv32, le, align=4] 50331648:bv32, %r
        ret
    done:
        ret
    far:
        %x: bv32 = read_reg[2, bv32]
        %anywhere: bv32 = mul %x, %x
        write_mem[bv32, le, align=4] %anywhere, %r
        ret
    }";
    let main = "fn @main() -> () {
    entry:
        write_reg[1, bv32] 4:bv32
        call 0:bv32, 12288:bv32, back
    back:
        ret
    }";
    let programs = [(MAIN, main), (CALLEE, modulo), (OTHER, wrapper)];
    let (functions, _) = whole::build_with_options(&BTreeMap::from([named(MAIN, "main")]), &AAPCS, &[], Limits::default(),
        whole::BuildOptions::default(), |entry| root(entry, &programs))?;
    assert!(summary(&functions, OTHER).machine().effects.unknown_write);
    assert!(!summary(&functions, MAIN).machine().effects.unknown_write, "the constant rules out the far arm");
    Ok(())
}

#[test]
fn a_caller_selecting_a_summary_for_its_constant_still_rests_on_the_declared_body() -> Result<(), String> {
    use ir_analysis::project::contracts::{CalleeContract, DeclaredMemory, DeclaredReturn};
    // The wrapper calls the declared body only for selector zero; its return
    // value, 7 either way, rests on the declared bound on one arm.
    let wrapper = "fn @wrapper() -> () {
    entry:
        %k: bv32 = read_reg[1, bv32]
        %zero: bv1 = eq %k, 0:bv32
        br_if %zero, declared, direct
    declared:
        call 0:bv32, 8192:bv32, after
    after:
        %d: bv32 = read_reg[0, bv32]
        %s: bv32 = add %d, 7:bv32
        write_reg[0, bv32] %s
        ret
    direct:
        write_reg[0, bv32] 7:bv32
        ret
    }";
    let main = "fn @main() -> () {
    entry:
        write_reg[1, bv32] 1:bv32
        call 0:bv32, 12288:bv32, back
    back:
        %r: bv32 = read_reg[0, bv32]
        write_reg[2, bv32] %r
        ret
    }";
    let trapping = "fn @firmware() -> () { entry: trap_exit[unimplemented] }";
    let contract = CalleeContract {
        allocator: None,
        address: Pc::from(at(CALLEE)), evidence: "test firmware call".into(), reads: vec![], writes: vec![0], must_write: vec![0],
        memory_reads: DeclaredMemory::None, memory_writes: DeclaredMemory::None,
        returns: vec![DeclaredReturn { register: 0, max: Some(0), remainder_by: None }], noreturn: false,
    };
    let declared = BTreeMap::from([(at(CALLEE), contract.model(ir_core::ast::Width::B32, &|id| Gba.register(id).map(|r| r.width))?)]);
    let programs = [(MAIN, main), (CALLEE, trapping), (OTHER, wrapper)];
    let (functions, profile) = whole::build_with_options(&BTreeMap::from([named(MAIN, "main")]), &AAPCS, &[], Limits::default(),
        whole::BuildOptions { declared: Some(&declared), ..Default::default() }, |entry| root(entry, &programs))?;
    assert_ne!(profile.specialization_footprints, 0, "the caller's constant selects a summary");
    assert_eq!(summary(&functions, OTHER).transfers().returns.iter().find(|fact| fact.register == 0).map(|fact| fact.unsigned), Some((7, 7)));
    let row = summary(&functions, MAIN);
    assert_eq!(row.transfers().returns.iter().find(|fact| fact.register == 2).map(|fact| fact.unsigned), Some((7, 7)));
    assert!(summary(&functions, OTHER).machine().declared && row.machine().declared);
    Ok(())
}

/// x86-64 machine code by address, one instruction per window.
fn x86_build(code: &[(u64, &[u8])], roots: &[(u64, &str)]) -> Result<Vec<PublishedSummary>, String> {
    use ir_analysis::discover::discover_scoped;
    let x86 = |pc| Address { context: arch_common::registers::x86::LONG, pc };
    let lifter = arch_x86::assume_canonical_memory_and_control_targets();
    let entries: BTreeMap<_, _> = roots.iter().map(|&(pc, name)| (x86(pc), name.to_owned())).collect();
    let starts = |at: Address| entries.contains_key(&at);
    let (functions, _) = whole::build(&entries, &arch_common::abi::SYSV, &[], Limits::default(), |entry| {
        let limits = Limits { max_functions: 1, ..Limits::default() };
        discover_scoped(&[entry], &arch_common::abi::SYSV, &[], limits, |_, at| {
            let Some(&(_, bytes)) = code.iter().find(|(pc, _)| x86(*pc) == at) else { return Ok(None) };
            lifter.lift(Window { address: at, bytes }).map(Some)
        }, None, ir_analysis::discover::Tails { starts: &starts, ..ir_analysis::discover::Tails::REFUSED })
    })?;
    Ok(functions)
}

fn x86_summary(functions: &[PublishedSummary], pc: u64) -> &PublishedSummary {
    functions.iter().find(|f| f.entry == Pc::from(Address { context: arch_common::registers::x86::LONG, pc })).expect("function summary")
}

const X86_LEAF: [(u64, &[u8]); 3] = [
    (0x3000, &[0xc7, 0x07, 0x07, 0x00, 0x00, 0x00]), // mov dword ptr [rdi], 7
    (0x3006, &[0x48, 0x8d, 0x47, 0x08]),             // lea rax, [rdi + 8]
    (0x300a, &[0xc3]),                               // ret
];
const X86_CALLER: [(u64, &[u8]); 4] = [
    (0x1000, &[0xbf, 0x00, 0x50, 0x00, 0x00]),       // mov edi, 0x5000
    (0x1005, &[0xe8, 0xf6, 0x0f, 0x00, 0x00]),       // call 0x2000
    (0x100a, &[0xc7, 0x00, 0x01, 0x00, 0x00, 0x00]), // mov dword ptr [rax], 1
    (0x1010, &[0xc3]),                               // ret
];

/// `caller -> wrapper -> leaf` where the wrapper is `jmp leaf`: a tail call.
/// The wrapper's row is closed and passes the leaf's return origin and write
/// through, so the caller places both the leaf's write (`via_call`) and its
/// own store through the returned pointer.
#[test]
fn an_x86_tail_wrapper_passes_its_callee_through() -> Result<(), String> {
    let wrapper: [(u64, &[u8]); 1] = [(0x2000, &[0xe9, 0xfb, 0x0f, 0x00, 0x00])]; // jmp 0x3000
    let code: Vec<_> = X86_CALLER.iter().chain(&wrapper).chain(&X86_LEAF).copied().collect();
    let functions = x86_build(&code, &[(0x1000, "caller"), (0x2000, "wrapper"), (0x3000, "leaf")])?;
    let wrapper = x86_summary(&functions, 0x2000);
    assert!(wrapper.joined().calls.iter().any(|c| c.target == Pc::from(Address { context: arch_common::registers::x86::LONG, pc: 0x3000 })
        && c.kind == ir_index::EdgeKind::Direct), "{:?}", wrapper.joined().calls);
    let e = &wrapper.machine().effects;
    assert!(!wrapper.machine().local_unresolved && !e.unresolved_indirect && !e.unknown_call && !e.unknown_read && !e.unknown_write,
        "{:?} {:?}", wrapper.machine().effects, wrapper.diagnostics());
    let origin = |f: &PublishedSummary| f.transfers().return_origins.iter().find(|o| o.register == 0).map(|o| o.places.clone());
    let rdi_plus_8 = vec![ir_index::ReturnPlace { root: ir_index::PlaceRoot::EntryRegister, register: 7, offset: 8,
        ..x86_place() }];
    assert_eq!(origin(x86_summary(&functions, 0x3000)), Some(rdi_plus_8.clone()));
    assert_eq!(origin(wrapper), Some(rdi_plus_8));
    let caller = x86_summary(&functions, 0x1000);
    assert!(!caller.machine().effects.unknown_write && !caller.machine().effects.unknown_read, "{:?}", caller.local().unknown_causes);
    assert!(caller.local().delegated_accesses.iter().any(|d| d.access.write && d.access.base == 0x5000 && d.access.width == 32),
        "{:?}", caller.local().delegated_accesses);
    assert!(caller.local().accesses.iter().any(|a| a.write && a.base == 0x5008 && a.width == 32), "{:?}", caller.local().accesses);
    assert!(caller.local().machine_returns == 1 && wrapper.local().machine_returns == 0);
    // The caller's own `ret` follows the call: its row exports a return value
    // only where the wrapper and leaf proved the stack pointer comes back
    // advanced by exactly the popped return address.
    assert!(caller.transfers().returns.iter().any(|r| r.register == 7 && r.unsigned == (0x5000, 0x5000)), "{:?}", caller.transfers().returns);
    Ok(())
}

fn x86_place() -> ir_index::ReturnPlace {
    ir_index::ReturnPlace { root: ir_index::PlaceRoot::Constant, base: 0, register: 0, offset: 0, stride: 0, word: 0,
        loaded_bits: 0, through: None, inner: Vec::new(), bounds: None }
}

/// A jump that leaves the stack pointer below its entry value, or overwrites
/// the return address, is not a tail call: no call edge, and the transfer
/// stays unresolved.
#[test]
fn x86_jumps_off_the_entry_contract_are_not_tail_calls() -> Result<(), String> {
    let pushed: [(u64, &[u8]); 2] = [(0x2000, &[0x53]), (0x2001, &[0xe9, 0xfa, 0x0f, 0x00, 0x00])]; // push rbx; jmp 0x3000
    let overwritten: [(u64, &[u8]); 2] = [(0x2000, &[0x48, 0x89, 0x04, 0x24]), (0x2004, &[0xe9, 0xf7, 0x0f, 0x00, 0x00])]; // mov [rsp], rax; jmp 0x3000
    for wrapper in [&pushed[..], &overwritten[..]] {
        let code: Vec<_> = wrapper.iter().chain(&X86_LEAF).copied().collect();
        let functions = x86_build(&code, &[(0x2000, "wrapper"), (0x3000, "leaf")])?;
        let wrapper = x86_summary(&functions, 0x2000);
        assert!(wrapper.joined().calls.iter().all(|c| !matches!(c.kind, ir_index::EdgeKind::Direct | ir_index::EdgeKind::DirectExternal)),
            "{:?}", wrapper.joined().calls);
        assert!(wrapper.machine().effects.unknown_read && wrapper.machine().effects.unknown_write, "{:?}", wrapper.diagnostics());
    }
    Ok(())
}

/// Review regression: a jump judged a tail call before another root's code
/// joined the body is judged again. The second root moves the stack pointer
/// and branches back to the jump, which is then no tail call.
#[test]
fn x86_a_grown_body_rejudges_its_tail_calls() -> Result<(), String> {
    let wrapper: [(u64, &[u8]); 6] = [
        (0x2000, &[0x85, 0xff]),                   // test edi, edi
        (0x2002, &[0x74, 0x0c]),                   // jz 0x2010
        (0x2004, &[0x48, 0x83, 0xec, 0x08]),       // sub rsp, 8
        (0x2008, &[0xe9, 0xf3, 0x1f, 0x00, 0x00]), // jmp 0x4000 (another root)
        (0x2010, &[0xe9, 0xeb, 0x0f, 0x00, 0x00]), // jmp 0x3000 (the leaf)
        (0x4000, &[0xe9, 0x0b, 0xe0, 0xff, 0xff]), // jmp 0x2010
    ];
    let code: Vec<_> = wrapper.iter().chain(&X86_LEAF).copied().collect();
    let functions = x86_build(&code, &[(0x2000, "wrapper"), (0x3000, "leaf"), (0x4000, "back")])?;
    let leaf = Pc::from(Address { context: arch_common::registers::x86::LONG, pc: 0x3000 });
    let tail = |f: &PublishedSummary| f.joined().calls.iter().any(|c| c.kind == ir_index::EdgeKind::Direct && c.target == leaf);
    let wrapper = x86_summary(&functions, 0x2000);
    assert!(!tail(wrapper), "{:?}", wrapper.joined().calls);
    // The second root reaches the same jump with its entry stack: a tail call there.
    let back = x86_summary(&functions, 0x4000);
    assert!(tail(back), "{:?}", back.joined().calls);
    Ok(())
}

/// Review regression: a call made with SP above the entry stack pointer lets
/// the callee's frame cover the entry return slot though this function never
/// touches it; a jump after it is no tail call.
#[test]
fn x86_a_call_above_the_entry_stack_spoils_a_later_tail_call() -> Result<(), String> {
    let wrapper: [(u64, &[u8]); 4] = [
        (0x2000, &[0x48, 0x83, 0xc4, 0x18]),       // add rsp, 24
        (0x2004, &[0xe8, 0xf7, 0x2f, 0x00, 0x00]), // call 0x5000
        (0x2009, &[0x48, 0x83, 0xec, 0x18]),       // sub rsp, 24
        (0x200d, &[0xe9, 0xee, 0x0f, 0x00, 0x00]), // jmp 0x3000
    ];
    let helper: [(u64, &[u8]); 5] = [(0x5000, &[0x53]), (0x5001, &[0x55]), (0x5002, &[0x5d]), (0x5003, &[0x5b]), (0x5004, &[0xc3])];
    let code: Vec<_> = wrapper.iter().chain(&helper).chain(&X86_LEAF).copied().collect();
    let functions = x86_build(&code, &[(0x2000, "wrapper"), (0x3000, "leaf"), (0x5000, "helper")])?;
    let leaf = Pc::from(Address { context: arch_common::registers::x86::LONG, pc: 0x3000 });
    let wrapper = x86_summary(&functions, 0x2000);
    assert!(wrapper.joined().calls.iter().all(|c| !(c.kind == ir_index::EdgeKind::Direct && c.target == leaf)), "{:?}", wrapper.joined().calls);
    Ok(())
}

/// Writes through its argument and to a global of its own image, reads a
/// device register, and returns an address of its image and a constant.
const LIBRARY: &str = "fn @library() -> () {
entry:
    %p: bv32 = read_reg[0, bv32]
    write_mem[bv32, le, align=4] %p, 1:bv32
    write_mem[bv8, le, align=1] 0x03001000:bv32, 2:bv8
    %d: bv16 = read_mem[bv16, le, align=2] 0x04000000:bv32
    write_reg[0, bv32] 0x03001010:bv32
    write_reg[1, bv32] 7:bv32
    ret
}";

const LINKED_HOST: &str = "fn @host() -> () {
entry:
    write_reg[0, bv32] 0x02000100:bv32
    call 0:bv32, 8192:bv32, back
back:
    ret
}";

#[test]
fn linked_scoped_remainder_eliminates_a_symbolic_bounds_failure() -> Result<(), String> {
    use ir_analysis::{effects::{ExportSummary, Placement}, value::{RemainderTransport, RemainderTrust}};
    let body = "fn @remainder() -> () {
    entry:
        %n: bv32 = read_reg[0, bv32]
        %d: bv32 = read_reg[1, bv32]
        %r: bv32 = urem %n, %d
        write_reg[0, bv32] %r
        ret
    }";
    let caller = "fn @caller() -> () {
    entry:
        %raw: bv32 = read_reg[1, bv32]
        %d: bv32 = or %raw, 1:bv32
        write_reg[1, bv32] %d
        call 0:bv32, 8192:bv32, next
    next:
        %r: bv32 = read_reg[0, bv32]
        %inside: bv1 = ult %r, %d
        br_if %inside, ok, fail
    ok:
        write_reg[0, bv32] 1:bv32
        ret
    fail:
        write_reg[0, bv32] 2:bv32
        ret
    }";
    let exports = BTreeSet::from([at(CALLEE)]);
    let options = whole::BuildOptions { exports: Some(&exports), ..Default::default() };
    let (_, _, mut summaries) = whole::build_exporting(&BTreeMap::from([named(CALLEE, "remainder")]), &AAPCS, &[],
        Limits::default(), options, |entry| root(entry, &[(CALLEE, body)]))?;
    let exported = summaries.exports.remove(&at(CALLEE)).ok_or("no export summary")?;
    let mut old = serde_json::to_value(&exported).map_err(|error| error.to_string())?;
    let returns = old["returns"].as_object_mut().ok_or("no wire returns")?;
    returns.remove("remainder_claims");
    returns.insert("remainders".into(), serde_json::json!([[0, 1]]));
    let legacy: ExportSummary = serde_json::from_value(old).map_err(|error| error.to_string())?;
    let hash = "ab".repeat(20);
    let sources = BTreeMap::from([(at(CALLEE), hash.clone())]);
    let mut invalid = serde_json::to_value(&exported).map_err(|error| error.to_string())?;
    invalid["returns"]["remainder_claims"][0]["scoped"]["obligations"] =
        serde_json::json!({"entry_divisor_at_least": {"min": 4}});
    let invalid: ExportSummary = serde_json::from_value(invalid).map_err(|error| error.to_string())?;
    assert!(matches!(invalid.validate(), Err(error) if error.contains("invalid scoped return claims")));
    assert!(matches!(invalid.import_with_source(&[], Some(&hash)), Err(error) if error.contains("invalid scoped return claims")));
    let placement = Placement { start: CALLEE, end: CALLEE + 4, window: 0x0200_0000 };
    for (export, source, sharp) in [(exported.clone(), Some(&sources), true), (exported, None, false), (legacy, Some(&sources), false)] {
        let linked = BTreeMap::from([(at(CALLEE), (export, vec![placement]))]);
        let options = whole::BuildOptions { linked: Some(&linked), linked_sources: source, ..Default::default() };
        let (rows, _) = whole::build_with_options(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[], Limits::default(),
            options, |entry| root(entry, &[(MAIN, caller)]))?;
        let row = summary(&rows, MAIN);
        assert_eq!(row.transfers().returns.iter().find(|f| f.register == 0).map(|f| f.unsigned), Some(if sharp { (1, 1) } else { (1, 2) }));
        assert_eq!(row.transfers().remainder_uses.len(), usize::from(sharp));
        if let Some(site) = row.transfers().remainder_uses.first() {
            assert!(site.divisor_value.is_some());
            assert_eq!(site.claim.scoped.basis.trust, RemainderTrust::DerivedFromBody);
            assert_eq!(site.claim.scoped.basis.transport, RemainderTransport::Linked { image_sha1: hash.as_str().into() });
        }
    }
    Ok(())
}

#[test]
fn an_exported_summary_moves_its_image_into_the_importers_window() -> Result<(), String> {
    use ir_analysis::effects::{Effects, MemoryRegion, Placement, RegionBase};
    let globals = |regions: &BTreeSet<MemoryRegion>| regions.iter().filter_map(|region| if let RegionBase::Global(address) = region.base {
        Some(address.wrapping_add_signed(region.offset))
    } else { None }).collect::<Vec<_>>();
    let exports = BTreeSet::from([at(CALLEE)]);
    let options = whole::BuildOptions { exports: Some(&exports), ..Default::default() };
    let (_, _, mut summaries) = whole::build_exporting(&BTreeMap::from([named(CALLEE, "library")]), &AAPCS, &[],
        Limits::default(), options, |entry| root(entry, &[(CALLEE, LIBRARY)]))?;
    let exported = summaries.exports.remove(&at(CALLEE)).ok_or("no export summary")?;
    // The summary travels in the library's index unchanged.
    let index = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&"ab".repeat(20), "gba", "aapcs", Default::default()), contracts: Vec::new() },
        exports: Some(ir_index::ExportTable { image: (0x0300_0000, 0x0300_2000), summaries_included: true, symbols: vec![ir_index::Export {
            name: Some("library".into()), ordinal: None, entry: Some(Pc::from(at(CALLEE))), forward: None, summary: Some(exported.clone()),
        }], tables: Vec::new() }),
        ..Index::default()
    };
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    assert_eq!(Index::read(bytes.as_slice())?.exports, index.exports);
    // A window inside the library's 32-bit address space.
    let window = 0x0f00_0000;
    let placement = Placement { start: 0x0300_0000, end: 0x0300_2000, window };
    let (effects, _) = exported.import(&[placement])?;
    assert!(effects.linked && !effects.unknown_memory_write && !effects.unknown_memory_read, "{effects:?}");
    assert_eq!(globals(&effects.memory_writes), [window + 0x1000]);
    assert_eq!(globals(&effects.memory_reads), [0x0400_0000]);
    // One past it would wrap the 32-bit address sums: the write is unknown.
    let (beyond, _) = exported.import(&[Placement { window: 0x1_0000_0000, ..placement }])?;
    assert!(beyond.unknown_memory_write && globals(&beyond.memory_writes).is_empty(), "{beyond:?}");

    let linked = BTreeMap::from([(at(CALLEE), (exported, vec![placement]))]);
    let options = whole::BuildOptions { linked: Some(&linked), ..Default::default() };
    let mut audited = BTreeMap::new();
    let (functions, _) = whole::build_audited(&BTreeMap::from([named(MAIN, "host")]), &AAPCS, &[], Limits::default(), options,
        &mut |function, effects: &Effects| { audited.insert(function, effects.clone()); },
        |entry| root(entry, &[(MAIN, LINKED_HOST)]))?;
    let host = summary(&functions, MAIN);
    assert!(host.local().linked_library && !host.machine().effects.unknown_call && !host.machine().effects.unknown_read && !host.machine().effects.unknown_write, "{host:?}");
    // The constant crosses; the library's own address does not.
    assert!(host.transfers().returns.iter().any(|fact| fact.register == 1 && fact.unsigned == (7, 7)), "{host:?}");
    assert!(!host.transfers().returns.iter().any(|fact| fact.register == 0), "{host:?}");
    let writes = globals(&audited[&at(MAIN)].memory_writes);
    assert!(writes.contains(&(window + 0x1000)) && writes.contains(&0x0200_0100), "{writes:?}");

    // A linked address is another image's: one of this image's functions there is refused.
    let error = whole::build_with_options(&BTreeMap::from([named(MAIN, "host"), named(CALLEE, "library")]), &AAPCS, &[],
        Limits::default(), options, |entry| root(entry, &[(MAIN, LINKED_HOST), (CALLEE, LIBRARY)]))
        .err().ok_or("a resident function at a linked address was accepted")?;
    assert!(error.contains("linked"), "{error}");

    // A word at the image's last two bytes and the next two neither moves
    // nor stays whole: the importer cannot place it.
    let straddle = "fn @straddle() -> () {\nentry:\n    write_mem[bv32, le, align=1] 0x03001ffe:bv32, 1:bv32\n    ret\n}";
    let exports = BTreeSet::from([at(CALLEE)]);
    let options = whole::BuildOptions { exports: Some(&exports), ..Default::default() };
    let (_, _, mut products) = whole::build_exporting(&BTreeMap::from([named(CALLEE, "straddle")]), &AAPCS, &[],
        Limits::default(), options, |entry| root(entry, &[(CALLEE, straddle)]))?;
    let (effects, _) = products.exports.remove(&at(CALLEE)).ok_or("no export summary")?.import(&[placement])?;
    assert!(effects.unknown_memory_write && effects.memory_writes.is_empty(), "{effects:?}");

    // What a caller resting on a linked summary passes is not evidence its
    // callee's row can state the premise of: it is withheld.
    let passing = "fn @host() -> () {\nentry:\n    call 0:bv32, 8192:bv32, back\nback:\n    write_reg[1, bv32] 5:bv32\n    \
        call 0:bv32, 12288:bv32, done\ndone:\n    ret\n}";
    let leaf = "fn @leaf() -> () {\nentry:\n    %k: bv32 = read_reg[1, bv32]\n    write_reg[0, bv32] %k\n    ret\n}";
    let options = whole::BuildOptions { linked: Some(&linked), ..Default::default() };
    let (functions, _) = whole::build_with_options(&BTreeMap::from([named(MAIN, "host"), named(OTHER, "leaf")]), &AAPCS, &[],
        Limits::default(), options, |entry| root(entry, &[(MAIN, passing), (OTHER, leaf)]))?;
    let callee = summary(&functions, OTHER);
    assert!(summary(&functions, MAIN).local().linked_library && !callee.local().linked_library, "{functions:?}");
    assert!(callee.joined().caller_arguments.is_empty() && callee.joined().caller_dead.is_empty(), "{callee:?}");
    Ok(())
}

/// Two independent call chains into a library (A1 -> A2 -> X, B1 -> B2 -> Y)
/// and a leaf C. X and Y are bound to the library's export summaries.
fn reuse_host(c_returns: u32) -> Vec<(u64, String)> {
    let call = |name: &str, target: u64| format!("fn @{name}() -> () {{\nentry:\n    call 0:bv32, {target}:bv32, back\nback:\n    ret\n}}");
    vec![
        (0x1000, call("a1", 0x1100)), (0x1100, call("a2", 0x9000)),
        (0x2000, call("b1", 0x2100)), (0x2100, call("b2", 0x9100)),
        (0x3000, format!("fn @c() -> () {{\nentry:\n    write_reg[0, bv32] {c_returns}:bv32\n    ret\n}}")),
    ]
}

/// Library functions X and Y: each writes through its argument and returns a constant.
fn reuse_library(x_returns: u32) -> Result<whole::ExportSummaries, String> {
    let leaf = |name: &str, value: u32| format!("fn @{name}() -> () {{\nentry:\n    %p: bv32 = read_reg[0, bv32]\n    \
        write_mem[bv32, le, align=4] %p, 1:bv32\n    write_reg[0, bv32] {value}:bv32\n    ret\n}}");
    let programs = [(0x5000, leaf("x", x_returns)), (0x5100, leaf("y", 7))];
    let programs: Vec<(u64, &str)> = programs.iter().map(|(pc, text)| (*pc, text.as_str())).collect();
    let exports = BTreeSet::from([at(0x5000), at(0x5100)]);
    let options = whole::BuildOptions { exports: Some(&exports), ..Default::default() };
    let entries = BTreeMap::from([named(0x5000, "x"), named(0x5100, "y")]);
    Ok(whole::build_exporting(&entries, &AAPCS, &[], Limits::default(), options, |entry| root(entry, &programs))?.2.exports)
}

type Reused = (Vec<PublishedSummary>, whole::RunProfile, Vec<whole::SccRecord>);

fn reuse_build(host: &[(u64, String)], library: &whole::ExportSummaries, declared: Option<&BTreeMap<Address, ir_core::ast::Function>>,
    reuse: Option<&ir_index::ReuseTable>) -> Result<Reused, String> {
    use ir_analysis::effects::Placement;
    let placement = Placement { start: 0x0300_0000, end: 0x0300_1000, window: 0x0300_0000 };
    let linked = BTreeMap::from([(at(0x9000), (library[&at(0x5000)].clone(), vec![placement])),
        (at(0x9100), (library[&at(0x5100)].clone(), vec![placement]))]);
    let programs: Vec<(u64, &str)> = host.iter().map(|(pc, text)| (*pc, text.as_str())).collect();
    let entries: BTreeMap<_, _> = host.iter().map(|(pc, _)| named(*pc, &format!("f{pc:x}"))).collect();
    let options = whole::BuildOptions { linked: Some(&linked), declared, reusable: Some("test"), reuse, ..Default::default() };
    let (rows, profile, products) = whole::build_products(&entries, &AAPCS, &[], Limits::default(), options, None, |entry| root(entry, &programs))?;
    Ok((rows, profile, products.components))
}

/// A build replaying an earlier one's records gives the rows and records a
/// build without them gives, analyzing only what changed and its callees.
#[test]
fn reuse_matches_a_cold_build_and_analyzes_only_what_changed() -> Result<(), String> {
    use whole::ReuseMisses;
    let table = |records: &[whole::SccRecord]| ir_index::ReuseTable {
        fingerprint: "test".into(), components: records.to_vec(), ..Default::default()
    };
    let (v1, v2) = (reuse_library(1)?, reuse_library(2)?);
    let host = reuse_host(5);
    let (rows, profile, records) = reuse_build(&host, &v1, None, None)?;
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs, records.len()), (0, 5, 5));
    assert_eq!(profile.reuse_misses, ReuseMisses { unavailable: 5, ..Default::default() });
    let old = table(&records);

    // Unchanged: every component replays.
    let (again, profile, replayed) = reuse_build(&host, &v1, None, Some(&old))?;
    assert_eq!((again, replayed), (rows.clone(), records.clone()));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs, profile.reuse_fallback), (5, 0, false));
    assert_eq!(profile.reuse_misses, ReuseMisses::default());

    // Even matching component keys cannot replay under another fingerprint.
    let mismatched = ir_index::ReuseTable { fingerprint: "another contract".into(), ..old.clone() };
    let (fresh, profile, rebuilt) = reuse_build(&host, &v1, None, Some(&mismatched))?;
    assert_eq!((fresh, rebuilt), (rows.clone(), records.clone()));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs), (0, 5));
    assert_eq!(profile.reuse_misses, ReuseMisses { contract_changed: 5, ..Default::default() });

    // An older analysis can have the same reuse fingerprint but different
    // component digests. Never replay its collected facts under the new key.
    let mut stale = table(&records);
    for component in &mut stale.components { component.digest = "0".repeat(40); }
    let (fresh, profile, rebuilt) = reuse_build(&host, &v1, None, Some(&stale))?;
    assert_eq!((fresh, rebuilt), (rows.clone(), records.clone()));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs, profile.reuse_fallback), (0, 5, false));
    assert_eq!(profile.reuse_misses, ReuseMisses { unavailable: 5, ..Default::default() });

    // A library export changes: the chain calling it is analyzed again.
    let swapped = reuse_build(&host, &v2, None, None)?;
    assert_ne!(swapped.0, rows, "the swapped export must show in the rows");
    let (again, profile, replayed) = reuse_build(&host, &v2, None, Some(&old))?;
    assert_eq!((&again, &replayed), (&swapped.0, &swapped.2));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs), (3, 2));
    assert_eq!(profile.reuse_misses, ReuseMisses { callee_summary_changed: 2, ..Default::default() });

    // One body changes: it alone, as nothing calls it.
    let edited = reuse_host(6);
    let cold = reuse_build(&edited, &v1, None, None)?;
    let (again, profile, replayed) = reuse_build(&edited, &v1, None, Some(&old))?;
    assert_eq!((&again, &replayed), (&cold.0, &cold.2));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs), (4, 1));
    assert_eq!(profile.reuse_misses, ReuseMisses { body_changed: 1, ..Default::default() });

    // An edited caller also requires its unchanged callee to publish live
    // inputs unavailable in the recorded row.
    let mut caller_edit = host.clone();
    caller_edit[0].1 = caller_edit[0].1.replace("back:\n    ret", "back:\n    write_reg[0, bv32] 77:bv32\n    ret");
    let caller_cold = reuse_build(&caller_edit, &v1, None, None)?;
    let (again, profile, replayed) = reuse_build(&caller_edit, &v1, None, Some(&old))?;
    assert_eq!((&again, &replayed), (&caller_cold.0, &caller_cold.2));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs), (3, 2));
    assert_eq!(profile.reuse_misses, ReuseMisses { body_changed: 1, unavailable: 1, ..Default::default() });

    // An earlier refusal declines replay, retaining the classified body change.
    let preflight = ir_index::ReuseTable { evaluations_refused: true, ..old.clone() };
    let (again, profile, replayed) = reuse_build(&edited, &v1, None, Some(&preflight))?;
    assert_eq!((&again, &replayed), (&cold.0, &cold.2));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs, profile.reuse_fallback), (0, 5, true));
    assert_eq!(profile.reuse_misses, ReuseMisses { body_changed: 1, unavailable: 4, ..Default::default() });

    // An unauthenticated budget edit cannot force a late fallback.
    let mut budget = serde_json::to_value(&old.components).map_err(|error| error.to_string())?;
    for record in budget.as_array_mut().ok_or("missing records")? {
        record["trampoline_lookups"] = serde_json::json!(usize::MAX);
    }
    let late = ir_index::ReuseTable {
        components: serde_json::from_value(budget).map_err(|error| error.to_string())?, ..old.clone()
    };
    let (again, profile, replayed) = reuse_build(&edited, &v1, None, Some(&late))?;
    assert_eq!((&again, &replayed), (&cold.0, &cold.2));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs, profile.reuse_fallback), (0, 5, false));
    assert_eq!(profile.reuse_misses, ReuseMisses { body_changed: 1, unavailable: 4, ..Default::default() });

    // A declared body replaces one, then another declaration replaces it.
    let body = |value: u32| parse(&format!("fn @c() -> () {{\nentry:\n    write_reg[0, bv32] {value}:bv32\n    ret\n}}"));
    let first = BTreeMap::from([(at(0x3000), body(8)?)]);
    let second = BTreeMap::from([(at(0x3000), body(9)?)]);
    let declared = reuse_build(&host, &v1, Some(&first), None)?;
    let redeclared = reuse_build(&host, &v1, Some(&second), None)?;
    let (again, profile, replayed) = reuse_build(&host, &v1, Some(&second), Some(&table(&declared.2)))?;
    assert_eq!((&again, &replayed), (&redeclared.0, &redeclared.2));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs), (4, 1));
    assert_eq!(profile.reuse_misses, ReuseMisses { declaration_changed: 1, ..Default::default() });

    // Transplanting fresh input keys must not authenticate old library results.
    let stale: Vec<whole::SccRecord> = records.iter().zip(&swapped.2).map(|(old, new)| {
        let mut record = serde_json::to_value(old)?;
        record["digest"] = serde_json::json!(&new.digest);
        record["inputs"] = serde_json::to_value(new)?["inputs"].clone();
        serde_json::from_value(record)
    }).collect::<Result<_, _>>().map_err(|error| error.to_string())?;
    let (again, profile, replayed) = reuse_build(&host, &v2, None, Some(&table(&stale)))?;
    assert_eq!(profile.reanalyzed_sccs, 2);
    assert_eq!((again, replayed), (swapped.0, swapped.2));
    Ok(())
}

#[test]
fn reuse_normalizes_readonly_inputs_and_counts_failed_catalog_components() -> Result<(), String> {
    use whole::ReuseMisses;
    let entries = BTreeMap::from([named(MAIN, "body"), named(CALLEE, "missing")]);
    let programs = [(MAIN, "fn @body() -> () {\nentry:\n    ret\n}")];
    let build = |readonly, reuse| whole::build_exporting(&entries, &AAPCS, readonly, Limits::default(),
        whole::BuildOptions { reusable: Some("test"), reuse, ..Default::default() },
        |entry| if entry == at(CALLEE) { Err("body unavailable".into()) } else { root(entry, &programs) });
    let readonly: [(u64, &[u8]); 2] = [(0x10000, &[1]), (0x20000, &[2])];
    let normalized: [(u64, &[u8]); 3] = [(0x20000, &[2]), (0xf000, &[]), (0x10000, &[1])];
    let changed: [(u64, &[u8]); 2] = [(0x10000, &[1]), (0x20000, &[3])];
    let (rows, profile, cold) = build(&readonly, None)?;
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs, cold.components.len()), (0, 2, 1));
    assert_eq!(profile.reuse_misses, ReuseMisses { unavailable: 2, ..Default::default() });
    let table = ir_index::ReuseTable {
        fingerprint: "test".into(), schedule: cold.schedule, components: cold.components, ..Default::default()
    };
    let (warm, profile, products) = build(&normalized, Some(&table))?;
    assert_eq!((&warm, &products.components, &products.schedule), (&rows, &table.components, &table.schedule));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs), (1, 1));
    assert_eq!(profile.reuse_misses, ReuseMisses { unavailable: 1, ..Default::default() });
    let (warm, profile, products) = build(&changed, Some(&table))?;
    let (cold, _, expected) = build(&changed, None)?;
    assert_eq!((warm, products.components), (cold, expected.components));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs), (0, 2));
    assert_eq!(profile.reuse_misses, ReuseMisses { global_evidence_changed: 1, unavailable: 1, ..Default::default() });
    Ok(())
}

#[test]
fn reuse_does_not_need_live_callees_below_a_catalog_failure() -> Result<(), String> {
    let entries = BTreeMap::from([named(MAIN, "caller"), named(CALLEE, "oversized"), named(OTHER, "leaf")]);
    let limits = Limits { max_blocks_per_function: 2, ..Limits::default() };
    let build = |value, reuse| {
        let caller = format!("fn @caller() -> () {{
            entry: call 0:bv32, 8192:bv32, done
            done: write_reg[0, bv32] {value}:bv32
            ret
        }}");
        let oversized = "fn @oversized() -> () {
            entry: call 0:bv32, 12288:bv32, check
            check:
                %r: bv32 = read_reg[0, bv32]
                %zero: bv1 = eq %r, 0:bv32
                br_if %zero, yes, no
            yes: write_reg[1, bv32] 1:bv32
            ret
            no: write_reg[1, bv32] 2:bv32
            ret
        }";
        let programs = [(MAIN, caller.as_str()), (CALLEE, oversized), (OTHER, "fn @leaf() -> () {\nentry:\nret\n}")];
        whole::build_exporting(&entries, &AAPCS, &[], limits,
            whole::BuildOptions { reusable: Some("test"), reuse, ..Default::default() }, |entry| root(entry, &programs))
    };
    let (rows, _, old) = build(1, None)?;
    let failed = summary(&rows, CALLEE);
    assert!(failed.failure().is_some());
    assert!(failed.joined().calls.iter().any(|edge| edge.target == at(OTHER).into()));
    assert_eq!(old.components.len(), 2);
    let table = ir_index::ReuseTable {
        fingerprint: "test".into(), schedule: old.schedule, components: old.components, ..Default::default()
    };
    let (warm, profile, products) = build(2, Some(&table))?;
    let (cold, _, expected) = build(2, None)?;
    assert_eq!((warm, products.components), (cold, expected.components));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs), (1, 2));
    assert_eq!(profile.reuse_misses, whole::ReuseMisses { body_changed: 1, unavailable: 1, ..Default::default() });
    Ok(())
}

#[test]
fn synthetic_diamond_recursive_scc_and_failure_match_across_jobs_and_reuse() -> Result<(), String> {
    // Real multi-component graph: diamond (MAIN -> A, B -> SHARED), recursive
    // 2-node SCC (REC1 <-> REC2), and an oversized failed member calling SHARED.
    let a_pc = 0x4000u64;
    let b_pc = 0x5000u64;
    let shared_pc = 0x6000u64;
    let rec1_pc = 0x7000u64;
    let rec2_pc = 0x8000u64;
    let fail_pc = 0x9000u64;
    let entries = BTreeMap::from([
        named(MAIN, "main"),
        named(a_pc, "left"),
        named(b_pc, "right"),
        named(shared_pc, "shared"),
        named(rec1_pc, "rec1"),
        named(rec2_pc, "rec2"),
        named(fail_pc, "oversized"),
    ]);
    let main_ir = format!("fn @main() -> () {{\nentry:\ncall 0:bv32, {a_pc}:bv32, s1\ns1: call 0:bv32, {b_pc}:bv32, s2\ns2: call 0:bv32, {rec1_pc}:bv32, s3\ns3: call 0:bv32, {fail_pc}:bv32, done\ndone: ret\n}}");
    let left_ir = format!("fn @left() -> () {{\nentry:\nwrite_reg[0, bv32] 11:bv32\ncall 0:bv32, {shared_pc}:bv32, done\ndone: ret\n}}");
    let right_ir = format!("fn @right() -> () {{\nentry:\nwrite_reg[0, bv32] 22:bv32\ncall 0:bv32, {shared_pc}:bv32, done\ndone: ret\n}}");
    let shared_ir = "fn @shared() -> () {\nentry:\n%x: bv32 = read_reg[0, bv32]\n%y: bv32 = add %x, 3:bv32\nwrite_reg[0, bv32] %y\nret\n}";
    let rec1_ir = format!("fn @rec1() -> () {{\nentry:\n%x: bv32 = read_reg[0, bv32]\n%z: bv1 = eq %x, 0:bv32\nbr_if %z, done, more\nmore: %n: bv32 = sub %x, 1:bv32\nwrite_reg[0, bv32] %n\ncall 0:bv32, {rec2_pc}:bv32, done\ndone: ret\n}}");
    let rec2_ir = format!("fn @rec2() -> () {{\nentry:\ncall 0:bv32, {rec1_pc}:bv32, done\ndone: ret\n}}");
    let fail_ir = format!("fn @oversized() -> () {{\nentry:\ncall 0:bv32, {shared_pc}:bv32, s1\ns1:\n%a: bv32 = read_input[1, bv32]\n%b: bv1 = eq %a, 0:bv32\nbr_if %b, s2, no\ns2:\n%c: bv32 = read_input[2, bv32]\n%d: bv1 = eq %c, 0:bv32\nbr_if %d, s3, no\ns3:\n%e: bv32 = read_input[3, bv32]\n%f: bv1 = eq %e, 0:bv32\nbr_if %f, yes, no\nyes: write_reg[1, bv32] 1:bv32\nret\nno: write_reg[1, bv32] 2:bv32\nret\n}}");
    let programs = [
        (MAIN, main_ir.as_str()),
        (a_pc, left_ir.as_str()),
        (b_pc, right_ir.as_str()),
        (shared_pc, shared_ir),
        (rec1_pc, rec1_ir.as_str()),
        (rec2_pc, rec2_ir.as_str()),
        (fail_pc, fail_ir.as_str()),
    ];
    let limits = Limits { max_blocks_per_function: 5, ..Limits::default() };
    let run = |jobs, reuse: Option<&ir_index::ReuseTable>| -> Result<(Vec<u8>, _, _), String> {
        let (rows, profile, products) = whole::build_exporting(
            &entries,
            &AAPCS,
            &[],
            limits,
            whole::BuildOptions { reusable: Some("r49-det"), jobs, reuse, ..Default::default() },
            |entry| root(entry, &programs),
        )?;
        let mut index = cause_index(rows);
        index.reuse = Some(ir_index::ReuseTable {
            fingerprint: "r49-det".into(),
            schedule: products.schedule.clone(),
            components: products.components.clone(),
            evicted: products.evicted,
            evaluations_refused: products.evaluations_refused,
            ..Default::default()
        });
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        Ok((bytes, profile, products))
    };
    let (j1_bytes, _, j1_products) = run(1, None)?;
    let j1_index = Index::read(j1_bytes.as_slice())?;
    assert!(summary(&j1_index.functions, MAIN).failure().is_none(), "diamond parent must stay admitted");
    assert!(summary(&j1_index.functions, fail_pc).failure().is_some(), "oversized member must fail");
    let (j4_bytes, _, _) = run(4, None)?;
    let (j12_bytes, _, _) = run(12, None)?;
    assert!(j1_bytes == j4_bytes, "j1 != j4");
    assert!(j1_bytes == j12_bytes, "j1 != j12");
    let cold_index = Index::read(j1_bytes.as_slice())?;
    let (warm_bytes, warm_profile, warm_products) = run(12, cold_index.reuse.as_ref())?;
    assert!(warm_bytes == j1_bytes, "warm != cold");
    assert_eq!(warm_profile.reused_sccs, j1_products.components.len());
    // Only the oversized failed member is intentionally uncached and re-runs on warm replay.
    assert_eq!(warm_profile.reanalyzed_sccs, 1);
    assert_eq!(warm_profile.reuse_misses, whole::ReuseMisses { unavailable: 1, ..Default::default() });
    assert_eq!(warm_products.components, j1_products.components);
    Ok(())
}
