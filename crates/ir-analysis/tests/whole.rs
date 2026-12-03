use arch_common::Lifted;
use arch_gba::{AAPCS, ARM};
use ir_analysis::{
    discover::{Discovery, Limits, ObservedTargetKind, ObservedTargets, discover, discover_with_observed},
    index::{FunctionSummary, Header, Index, Pc},
    whole,
};
use ir_core::{ast::BlockId, provenance::{Address, Site, SourceInst}, text::parse};
use std::collections::BTreeMap;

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

fn decode(a: Address, programs: &[(u64, &str)]) -> Result<Option<Lifted>, String> {
    let Some((_, text)) = programs.iter().find(|(pc, _)| a == at(*pc)) else {
        return Ok(None);
    };
    Ok(Some(Lifted {
        function: parse(text)?,
        provenance: BTreeMap::new(),
        direct_call: None,
        len: 4,
    }))
}

fn root(entry: Address, programs: &[(u64, &str)]) -> Result<Discovery, String> {
    let limits = Limits { max_functions: 1, ..Limits::default() };
    discover(&[entry], &AAPCS, &[], limits, |a| decode(a, programs), None)
}

fn named(pc: u64, name: &str) -> (Address, String) {
    (at(pc), name.into())
}

fn summary(index: &[FunctionSummary], pc: u64) -> &FunctionSummary {
    index.iter().find(|f| f.entry == Pc::from(at(pc))).expect("function summary")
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
    assert!(!caller.local_unresolved, "{caller:?}");
    assert_eq!(caller.inputs, [1]); // the callee really takes r0, not every ABI argument
    assert!(caller.input_types[&1].starts_with("ptr"), "{caller:?}");
    assert!(caller.shapes.iter().any(|s| s.contains("+4")), "{caller:?}");
    assert!(caller.effects.read_input);
    assert!(!caller.effects.unknown_read, "{caller:?}");
    assert!(caller.accesses.is_empty()); // inherited type evidence is not a caller observation
    let edge = caller.calls.iter().find(|e| e.kind == "direct").expect("direct call");
    assert_eq!(edge.target, callee.entry);
    assert_eq!(edge.reads.as_deref(), Some([0].as_slice()));
    assert_eq!(callee.outputs, [0, 1]);
    assert_eq!(callee.must_write_regs, [1]);
    assert_eq!(callee.caller_dead, [1]);
    assert!(callee.unknown_callers); // an open image isn't proof about all callers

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
    assert!(caller.effects.unknown_call && caller.local_unresolved);
    assert_eq!(caller.calls.iter().find(|e| e.kind == "direct").expect("direct call").reads.as_deref(), Some([0, 1].as_slice()));
    assert!(callee.caller_dead.is_empty());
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
    let index = Index { header: Header { sha1: "ab".repeat(20), isa: "gba".into(), abi: "aapcs".into(),
        view: "canonical".into(), contracts: vec![] }, functions, ..Index::default() };
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let restored = Index::read(bytes.as_slice())?;
    let caller = summary(&restored.functions, MAIN);
    assert_eq!(summary(&restored.functions, OTHER).must_write_regs, [1]);
    assert_eq!(caller.calls.iter().find(|e| e.target == at(CALLEE).into()).and_then(|e| e.reads.as_deref()), Some([].as_slice()));
    assert_eq!(summary(&restored.functions, CALLEE).caller_dead, [0, 1]);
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
        root(entry, &[(MAIN, CALLER), (CALLEE, BODY), (OTHER, "fn @independent() -> () { entry: ret }")])
    })?;
    assert_eq!(callee_loads, 2);
    assert_eq!(profile.canonical_cache.reloads, 3);
    assert_eq!((profile.analyzed_functions, profile.failed_functions), (2, 1));
    assert!(summary(&index, CALLEE).failure.as_deref().is_some_and(|s| s.contains("lift unavailable")));
    assert!(summary(&index, OTHER).failure.is_none());
    let caller = summary(&index, MAIN);
    assert!(caller.failure.is_none() && !caller.local_unresolved && caller.effects.unknown_call);
    assert!(caller.calls.iter().any(|e| e.kind == "direct_external" && e.target == at(CALLEE).into()));
    assert!(caller.diagnostics.iter().any(|d| d.contains("not analyzed")));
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
    assert!(!caller.local_unresolved && caller.effects.unknown_call);
    assert!(caller.calls.iter().any(|e| e.kind == "direct_external" && e.target == at(CALLEE).into()));
    assert!(caller.diagnostics.iter().any(|d| d.starts_with("FunctionLimit")));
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
    assert!(dispatch.local_unresolved && !dispatch.effects.unknown_call);
    assert!(dispatch.calls.iter().any(|e| e.kind == "trace:entry" && e.target == at(CALLEE).into()));
    assert!(!dispatch.calls.iter().any(|e| e.kind.starts_with("direct")));
    assert!(summary(&index, CALLEE).caller_dead.is_empty());
    Ok(())
}

#[test]
fn cold_index_separates_failed_empty_and_transitively_unknown_continuations() -> Result<(), String> {
    let run = |programs: &[(u64, &str)], block_limit| -> Result<Index, String> {
        let limits = Limits { max_blocks_per_function: block_limit, ..Limits::default() };
        let (functions, _) = whole::build(&BTreeMap::from([named(MAIN, "caller")]), &AAPCS, &[], limits,
            |entry| root(entry, programs))?;
        let index = Index { header: Header { sha1: "ab".repeat(20), isa: "gba".into(), abi: "aapcs".into(),
            view: "canonical".into(), contracts: vec![] }, functions, ..Index::default() };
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
    assert!(caller.failure.as_deref().is_some_and(|s| s.contains("block limit")));
    assert_eq!(caller.calls.iter().find(|e| e.kind == "direct").expect("retained call").reads, None);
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
    assert!(!caller.local_unresolved && caller.effects.unknown_call);
    assert_eq!(caller.calls[0].reads.as_deref(), Some([].as_slice()));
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
    assert!(index.iter().all(|f| f.effects.read_input && !f.effects.unknown_call));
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
        assert_eq!(summary(&functions, FAILED).failure.as_deref(), Some("discovery: unavailable immutable root"));
        assert_eq!(summary(&functions, CALLEE).accesses[0].source, Some(at(CALLEE + 4).into()));
        assert!(summary(&functions, MAIN).calls.iter().any(|e| e.kind == "direct" && e.source == at(MAIN + 4).into()));
        let index = Index { header: Header { sha1: "ab".repeat(20), isa: "gba".into(), abi: "aapcs".into(),
            view: "canonical".into(), contracts: vec![] }, functions, ..Index::default() };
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
