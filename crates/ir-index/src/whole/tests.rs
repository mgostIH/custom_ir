//! Degraded modes of whole-image indexing that need a faulty run-local cache.
use super::*;
use arch_common::Lifted;
use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_analysis::discover::discover;
use ir_core::{provenance::SourceInst, text::parse};
use std::sync::Arc;

mod abstention;
mod integrity;
mod reuse_cone;

#[test]
fn leaf_pass_scalar_evidence_is_counted_once_in_the_profile() -> Result<(), serde_json::Error> {
    let mut profile = RunProfile {
        scalar_evidence_us: 11,
        reanalyzed_sccs: 2,
        reuse_misses: ReuseMisses { body_changed: 2, ..Default::default() },
        ..Default::default()
    };
    profile.absorb_leaf_pass(RunProfile {
        scalar_evidence_us: 7,
        reused_sccs: 3,
        reanalyzed_sccs: 1,
        reuse_misses: ReuseMisses { unavailable: 1, ..Default::default() },
        reuse_fallback: true,
        ..Default::default()
    });
    let json = serde_json::to_value(profile)?;
    assert_eq!(json["scalar_evidence_us"], 18);
    assert_eq!(json["reused_sccs"], 3);
    assert_eq!(json["reanalyzed_sccs"], 3);
    assert_eq!(json["reuse_fallback"], true);
    assert_eq!(json["reuse_misses"], serde_json::json!({
        "body_changed": 2, "contract_changed": 0, "declaration_changed": 0, "callee_summary_changed": 0,
        "specialization_demand_changed": 0, "global_evidence_changed": 0, "unavailable": 1,
    }));
    Ok(())
}

const GETTER: Address = Address { context: ARM, pc: 0x1000 };
const CALLER: Address = Address { context: ARM, pc: 0x2000 };
const BIG: Address = Address { context: ARM, pc: 0x3000 };
const RECOVERED: &str = "specialization planning: canonical cache read failed; planned from a rediscovered body";

/// Passes the same selector as `CALLER`, then calls it after more blocks than
/// the planner scans: it is analyzed after `CALLER` without requesting a key.
fn big_body() -> String {
    let mut body = String::from("fn @big() -> () {\nentry:\n %r: bv32 = read_reg[2, bv32]\n write_reg[1, bv32] 0:bv32\n call 0:bv32, 4096:bv32, b0\n");
    // Distinct exits keep the blocks apart in the canonical body.
    for i in 0..800 {
        body += &format!("b{i}:\n %c{i}: bv1 = eq %r, {i}:bv32\n br_if %c{i}, done, b{}\n", i + 1);
    }
    body + "b800:\n call 0:bv32, 8192:bv32, done\ndone:\n ret\n}"
}

fn lift(address: Address) -> Result<Option<Lifted>, String> {
    let body: String = match address {
        // A selector-dependent field write makes the caller's constant worth planning.
        GETTER => "fn @getter() -> () {
            entry:
                %selector: bv32 = read_reg[1, bv32]
                %base: bv32 = read_reg[0, bv32]
                %zero: bv1 = eq %selector, 0:bv32
                br_if %zero, near, far
            near:
                %low: bv32 = add %base, 4:bv32
                write_mem[bv32, le, align=4] %low, 1:bv32
                ret
            far:
                %high: bv32 = add %base, 8:bv32
                write_mem[bv32, le, align=4] %high, 2:bv32
                ret
        }".into(),
        CALLER => "fn @caller() -> () {
            entry:
                write_reg[1, bv32] 0:bv32
                call 0:bv32, 4096:bv32, done
            done:
                ret
        }".into(),
        BIG => big_body(),
        _ => return Ok(None),
    };
    let function = parse(&body)?;
    let mut provenance = Provenance::new();
    for (b, block) in function.blocks.iter().enumerate() {
        let id = BlockId(b as u32);
        let source = |i: usize| Arc::from([SourceInst { address: Address { pc: address.pc + (32 * b + i) as u64, ..address }, bytes: Box::new([0]) }]);
        provenance.insert(Site::Term(id), source(block.insts.len()));
        for i in 0..block.insts.len() {
            provenance.insert(Site::Inst(id, i), source(i));
        }
    }
    Ok(Some(Lifted::new(function, provenance, 4)))
}

fn root(entry: Address) -> Result<Discovery, String> {
    discover(&[entry], &AAPCS, &[], Limits { max_functions: 1, ..Limits::default() }, lift, None)
}

#[test]
fn unregistered_loader_declarations_never_publish_facts() -> Result<(), String> {
    let entries = BTreeMap::from([(CALLER, "declared".into())]);
    let body = parse("fn @declared() -> () { entry: write_reg[0, bv32] 7:bv32
 ret }")?;
    let load = |at| Discovery::declared(at, body.clone());
    let replacements = BTreeMap::from([(CALLER, body.clone())]);
    for jobs in [1, 2] {
        let options = BuildOptions { jobs, discover: Some(Discoverer(&load)), ..Default::default() };
        let (rows, _) = build_with_options(&entries, &AAPCS, &[], Limits::default(), options, load)?;
        assert!(rows[0].failure().is_some_and(|e| e.contains("unregistered declaration")));
        assert!(rows[0].transfers().returns.is_empty());
        let registered = BuildOptions { declared: Some(&replacements), ..options };
        let (rows, _) = build_with_options(&entries, &AAPCS, &[], Limits::default(), registered, load)?;
        assert!(rows[0].failure().is_none() && rows[0].machine().declared);
    }
    Ok(())
}

#[test]
fn only_machine_borrowers_supply_link_returns_before_interface_extraction() -> Result<(),String> {
    let abi = &arch_common::abi::O32;
    let owner = Address { context:ARM,pc:0x100 };
    let callee = Address { context:ARM,pc:0x200 };
    let caller = parse("fn @owner() -> () {
      entry:
        %sp: bv64 = read_reg[29, bv64]
        %base: bv64 = sub %sp, 32:bv64
        %slot: bv64 = add %base, 20:bv64
        %ra: bv64 = read_reg[31, bv64]
        %word: bv32 = trunc[bv32] %ra
        write_mem[bv32, be, align=4] %slot, %word
        %arg: bv64 = add %base, 24:bv64
        write_reg[4, bv64] %arg
        write_reg[29, bv64] %base
        call 0:bv32, 0x200:bv64, out
      out:
        write_reg[4, bv64] 0:bv64
        write_reg[2, bv64] 41:bv64
        %reload: bv32 = read_mem[bv32, be, align=4] %slot
        %dest: bv64 = sext[bv64] %reload
        write_reg[29, bv64] %sp
        indirect_jump 0:bv32, %dest }")?;
    let replacements = BTreeMap::from([(callee,parse("fn @borrow() -> () {
      entry: %arg: bv64 = read_reg[4, bv64]
        write_mem[bv32, be, align=4] %arg, 0:bv32
        ret }")?)]);
    let limits = Limits { max_functions:1,..Default::default() };
    let load = |entry| discover(&[entry],abi,&[],limits,|a| {
        if a != entry { return Ok(None); }
        let f = if entry == owner { &caller } else { &replacements[&entry] };
        let mut sources = Provenance::new();
        for (i,b) in f.blocks.iter().enumerate() {
            let block = BlockId(i as u32);
            let source = |j| Arc::from([SourceInst { address:Address { pc:a.pc+4*(i as u64*16+j as u64),..a }, bytes:Box::new([0;4]) }]);
            sources.insert(Site::Term(block),source(b.insts.len()));
            for j in 0..b.insts.len() { sources.insert(Site::Inst(block,j),source(j)); }
        }
        Ok(Some(Lifted::new(f.clone(),sources,4)))
    },None);
    let entries = BTreeMap::from([(owner,"owner".into()),(callee,"borrow".into())]);
    for jobs in [1,2] {
        let mut reads = 0;
        let options = BuildOptions { jobs, cache: CacheLimits::DISABLED, ..Default::default() };
        let result = build_with_options(&entries, abi, &[], Limits::default(), options, |at| {
            if at == owner {
                reads += 1;
                if reads == 2 { return Discovery::declared(at, caller.clone()); }
            }
            load(at)
        });
        assert!(result.is_err_and(|e| e.contains("body integrity error")));
        assert_eq!(reads, 2, "loan classification must not retry a different input");
        for declared in [None, Some(&replacements)] {
            let options = BuildOptions { declared,jobs,discover:Some(Discoverer(&load)),..Default::default() };
            let (rows,_) = build_with_options(&entries,abi,&[],Limits::default(),options,load)?;
            let row = &rows[0];
            assert!(row.failure().is_none(),"{:?}",row.failure());
            if declared.is_none() {
                assert_eq!(row.local().machine_returns,1,"{:?}",row.diagnostics());
                assert!(row.transfers().returns.iter().any(|r| r.register == 2 && r.unsigned == (41,41)),"{:?}",row.transfers().returns);
            } else {
                assert_eq!(row.local().machine_returns,0);
                assert!(row.machine().local_unresolved);
            }
        }
    }
    Ok(())
}

#[test]
fn only_typed_budget_decisions_retry_a_build() -> Result<(), String> {
    for diagnostic in ["reuse: a build without the records might exhaust the trampoline evaluation budget",
        "parallel build exhausted the trampoline evaluation budget"] {
        let mut attempts = 0;
        let result = with_budget_retries(2, |_, _| {
            attempts += 1;
            Err(diagnostic.into())
        });
        assert!(result.is_err_and(|e| e == diagnostic));
        assert_eq!(attempts, 1);
    }
    let mut attempts = Vec::new();
    let (_, profile) = with_budget_retries(2, |jobs, replay| {
        attempts.push((jobs, replay));
        Ok(if replay { Err(Retry::WithoutReplay) }
            else if jobs > 1 { Err(Retry::Serial) }
            else { Ok((Vec::new(), RunProfile::default())) })
    })?;
    assert_eq!(attempts, [(2, true), (2, false), (1, false)]);
    assert!(profile.reuse_fallback && profile.parallel_fallback);
    Ok(())
}

#[test]
fn certified_lookups_still_enforce_the_combined_replay_budget() -> Result<(), String> {
    let entries = BTreeMap::from([(CALLER,"caller".into()),(BIG,"other".into())]);
    let build = |value,reuse| build_exporting(&entries,&AAPCS,&[],Limits::default(),
        BuildOptions { reusable:Some("budget"),reuse,..Default::default() }, |entry| {
            if entry != BIG { return root(entry); }
            let body = parse(&format!("fn @other() -> () {{\nentry:\n write_reg[0, bv32] {value}:bv32\n ret\n}}"))?;
            discover(&[entry], &AAPCS, &[], Limits::default(),
                |_| Ok(Some(Lifted::new(body.clone(),Provenance::new(),4))),None)
        });
    let (_,_,mut old) = build(1,None)?;
    for record in &mut old.components {
        record.trampoline_lookups = codeptr::MAX_TRAMPOLINE_EVALUATIONS;
        record.summary_digest = record.summary_digest();
    }
    let table = crate::ReuseTable { fingerprint:"budget".into(),components:old.components,schedule:old.schedule,..Default::default() };
    let (cold,_,fresh) = build(2,None)?;
    let (rows,profile,products) = build(2,Some(&table))?;
    assert_eq!((rows,products.components),(cold,fresh.components));
    assert_eq!((profile.reused_sccs,profile.reanalyzed_sccs,profile.reuse_fallback),(0,3,true));
    assert_eq!(profile.reuse_misses,ReuseMisses { body_changed:1,unavailable:2,..Default::default() });
    Ok(())
}

#[test]
fn trampoline_evaluation_budget_boundaries_duplicate_and_distinct() -> Result<(), String> {
    let body = parse("fn @tramp() -> () {\nentry:\n%x: bv32 = read_reg[0, bv32]\nwrite_reg[15, bv32] %x\nindirect_jump 0:bv32, %x\n}")?;
    let tramp = ir_analysis::codeptr::Trampoline::recognize(&body, &AAPCS)
        .ok_or_else(|| "expected recognizable register trampoline".to_owned())?;
    let a = Address { context: ARM, pc: 0x1000 };
    let b = Address { context: ARM, pc: 0x1004 };
    let trampolines = BTreeMap::from([(a, tramp.clone()), (b, tramp)]);
    // N = 2 distinct keys: budget 1 accepts (a, 10) + its cached duplicate and refuses (b, 20) + its retry;
    // budget 2 accepts both + duplicates with 0 refused; budget 3 still spends only 2.
    for (budget, expected_spent, expected_refused) in [(1usize, 1usize, 2usize), (2, 2, 0), (3, 2, 0)] {
        let evals = ir_analysis::codeptr::Evaluations::new(&trampolines, budget);
        evals.watch();
        let view = evals.view();
        assert_eq!(evals.target(a, 0x2000), Some(Address { context: ARM, pc: 0x2000 }));
        // Duplicate of `(a, 0x2000)` hits the memo and must never consume budget.
        assert_eq!(view.target(a, 0x2000), Some(Address { context: ARM, pc: 0x2000 }));
        let second = evals.target(b, 0x3000);
        assert_eq!(second, (budget >= 2).then_some(Address { context: ARM, pc: 0x3000 }));
        let second_dup = view.target(b, 0x3000);
        assert_eq!(second_dup, second);
        assert_eq!(evals.spent(), expected_spent, "budget={budget}");
        assert_eq!(evals.counts(), (expected_spent, expected_refused), "budget={budget}");
        assert_eq!(evals.watched(), 2, "budget={budget}");
    }
    // Absent trampoline lookup must not consume budget.
    let evals = ir_analysis::codeptr::Evaluations::new(&trampolines, 0);
    assert_eq!(evals.target(Address { context: ARM, pc: 0x9999 }, 1), None);
    assert_eq!(evals.counts(), (0, 0));
    Ok(())
}

/// Build with a default cache whose next `faults` planner reads fail.
fn build(faults: usize, load: impl FnMut(Address) -> Result<Discovery, String>) -> Result<(Vec<PublishedSummary>, RunProfile), String> {
    build_jobs(faults, 1, load)
}

fn build_jobs(faults: usize, jobs: usize, load: impl FnMut(Address) -> Result<Discovery, String>) -> Result<(Vec<PublishedSummary>, RunProfile), String> {
    let mut cache = cache::Cache::new(CacheLimits::default());
    cache.planner_faults = faults;
    let entries = BTreeMap::from([(CALLER, "caller".to_owned())]);
    build_cached(&entries, &AAPCS, &[], Limits::default(), BuildOptions { jobs, ..BuildOptions::default() }, cache, None, None, None, load)
}

#[test]
fn only_partial_or_widened_analyses_mark_local_types_incomplete() {
    let types = AnalysisTimes {
        reduced_summaries: vec![GETTER],
        withheld_summaries: vec![GETTER],
        partial_regions: vec![CALLER, CALLER],
        widened_regions: vec![BIG],
        ..Default::default()
    };
    let mut profile = RunProfile::default();
    let mut partial = BTreeSet::new();
    publish_type_diagnostics(&types, &mut profile, |entry, incomplete, _| {
        if incomplete { partial.insert(entry); }
    });
    assert_eq!(partial, BTreeSet::from([CALLER, BIG]));
    assert_eq!((profile.partial_regions, profile.widened_regions), (1, 1));
}

/// Planning scans bodies ahead on workers when it has them, but a planner
/// read that fails still fails for the function that asked, as one worker sees it.
#[test]
fn planner_faults_land_on_the_same_reads_with_workers() -> Result<(), String> {
    for faults in [0, 1] {
        let serial = build_jobs(faults, 1, root)?;
        let parallel = build_jobs(faults, 4, root)?;
        assert_eq!(serial.0, parallel.0, "faults {faults}");
        assert_eq!(serial.1.canonical_cache.planner_read_errors, parallel.1.canonical_cache.planner_read_errors);
    }
    Ok(())
}

fn without(diagnostic: &str, mut functions: Vec<PublishedSummary>) -> Vec<PublishedSummary> {
    for f in &mut functions {
        f.edit_diagnostics().retain(|d| !d.starts_with(diagnostic));
        f.edit_component_diagnostics().retain(|d| !d.starts_with(diagnostic));
    }
    functions
}

fn caller(functions: &[PublishedSummary]) -> &PublishedSummary {
    functions.iter().find(|f| f.entry == CALLER.into()).expect("caller summary")
}

#[test]
fn planner_cache_read_failure_recovers_the_body_by_rediscovery() -> Result<(), String> {
    let (clean, expected) = build(0, root)?;
    assert_eq!(expected.canonical_cache.planner_memory_hits, 1, "the fixture must plan from a cached body");
    assert!(expected.specialization_used > 0, "the fixture must select a specialization");
    let mut loads = BTreeMap::<Address, usize>::new();
    let (recovered, profile) = build(1, |entry| {
        let count = loads.entry(entry).or_default();
        *count += 1;
        // Only the catalog and the planning recovery may rediscover the caller:
        // the region pass must read the cached record that planning left in place.
        if entry == CALLER && *count > 2 {
            return Err("no third discovery".into());
        }
        root(entry)
    })?;
    assert_eq!(profile.canonical_cache.planner_read_errors, 1);
    assert_eq!(loads[&CALLER], 2);
    assert_eq!(loads[&GETTER], 1);
    assert!(caller(&recovered).diagnostics().iter().any(|d| d == RECOVERED), "{recovered:?}");
    assert_eq!(without(RECOVERED, recovered), clean);
    assert_eq!(profile.failed_functions, 0);
    assert_eq!((profile.specialization_built, profile.specialization_used, profile.specialization_fallback),
        (expected.specialization_built, expected.specialization_used, expected.specialization_fallback));
    Ok(())
}

#[test]
fn planner_failure_without_rediscovery_keeps_generic_demand_and_the_scc() -> Result<(), String> {
    let (clean, _) = build(0, root)?;
    let mut caller_loads = 0;
    let (degraded, profile) = build(1, |entry| {
        if entry == CALLER {
            caller_loads += 1;
            if caller_loads == 2 {
                return Err("transient discovery failure".into());
            }
        }
        root(entry)
    })?;
    assert_eq!(caller_loads, 2, "the region pass reads the cached body");
    assert_eq!(profile.failed_functions, 0);
    assert!(degraded.iter().all(|f| f.failure().is_none()), "{degraded:?}");
    const GENERIC: &str = "specialization planning: canonical cache read failed and rediscovery failed";
    let note = caller(&degraded).diagnostics().iter().find(|d| d.starts_with(GENERIC)).ok_or("missing diagnostic")?;
    assert!(note.contains("transient discovery failure") && note.ends_with("call sites keep generic callee summaries"), "{note}");
    // No exact demand reaches the callee: it is not specialized for this caller.
    assert_eq!(profile.specialization_used, 0);
    // The generic summaries are exactly those of a run that never specializes this site.
    let generic = without(GENERIC, degraded);
    assert_eq!(generic.len(), clean.len());
    for (generic, clean) in generic.iter().zip(&clean) {
        assert_eq!((generic.entry, &generic.machine().effects, &generic.joined().calls), (clean.entry, &clean.machine().effects, &clean.joined().calls));
    }
    Ok(())
}

#[test]
fn variants_stay_resident_for_direct_callers_the_planner_did_not_scan() -> Result<(), String> {
    let entries = BTreeMap::from([(CALLER, "caller".to_owned()), (BIG, "big".to_owned())]);
    let (functions, profile) = build_cached(&entries, &AAPCS, &[], Limits::default(), BuildOptions::default(),
        cache::Cache::new(CacheLimits::default()), None, None, None, root)?;
    assert!(functions.iter().all(|f| f.failure().is_none()), "{functions:?}");
    // `CALLER` requested the key and finishes first; `BIG` still selects the variant.
    assert_eq!(profile.specialization_built, 1);
    assert_eq!(profile.specialization_used, 2);
    assert_eq!(profile.specialization_released, 1);
    Ok(())
}

#[test]
fn replay_cannot_reintroduce_static_out_writes() -> Result<(), String> {
    let owner = Address::from(Pc(0,0x2000));
    let entries = BTreeMap::from([(owner,"store".into())]);
    let image = [(0x4000, &[1u8; 8][..])];
    let exports = BTreeSet::from([owner]);
    let options = BuildOptions { exports:Some(&exports), reusable:Some("test"), numeric_readonly:Some(&[]),
        pe_loader:Some(crate::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots), ..Default::default() };
    let build = |restricted| build_exporting(&entries, &arch_common::abi::WIN64, &image, Limits::default(), options, |entry| {
        let mut found = Discovery::default();
        found.graph.static_only_reads = restricted;
        found.insert_standalone(entry, parse("fn @store() -> () { entry:
            %p: bv64 = read_reg[1, bv64]
            write_mem[bv64, le, align=1] %p, 0x5000:bv64
            ret }")?, Provenance::new())?;
        Ok(found)
    });
    let (concrete, _, mut ordinary) = build(false)?;
    let (restricted, _, mut products) = build(true)?;
    assert!(!concrete[0].out_writes().is_empty() && restricted[0].out_writes().is_empty());
    let record = &mut products.components[0];
    record.validate(&arch_common::abi::WIN64)?;
    let mut encoded = serde_json::to_value(&*record).map_err(|e| e.to_string())?;
    encoded["members"][0]["row"]["component"]["result"]["out_writes"] = serde_json::json!(concrete[0].out_writes());
    assert!(serde_json::from_value::<SccRecord>(encoded).expect_err("replayed write").to_string().contains("unknown field"));
    let semantic = ordinary.components[0].members[0].export.take().expect("ordinary store export");
    assert!(record.members[0].export.is_none());
    record.members[0].export = Some(semantic);
    record.summary_digest = record.summary_digest();
    assert!(record.validate(&arch_common::abi::WIN64).expect_err("semantic results").contains("semantic results"));
    Ok(())
}

#[test]
fn replay_requires_exact_fresh_authority_even_with_valid_keys_and_digest() -> Result<(), String> {
    let owner = Address::from(Pc(0, 0x2000));
    let entries = BTreeMap::from([(owner, "reader".into())]);
    let build = |reuse| {
        let options = BuildOptions { reusable: Some("test"), reuse, numeric_readonly: Some(&[]),
            pe_loader: Some(crate::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots), ..Default::default() };
        build_exporting(&entries, &arch_common::abi::WIN64, &[(0x4000, &[1; 8])], Limits::default(), options, |entry| {
            let mut found = Discovery::default();
            found.graph.static_only_reads = true;
            found.insert_standalone(entry, parse("fn @reader() -> () { entry: ret }")?, Provenance::new())?;
            Ok(found)
        })
    };
    let (cold, _, products) = build(None)?;
    assert_eq!(cold[0].authority(), ReadAuthority::BoundDispatchOnly);
    let mut table = crate::ReuseTable { fingerprint: "test".into(), schedule: products.schedule,
        components: products.components, ..Default::default() };
    let record = &mut table.components[0];
    let mut encoded = serde_json::to_value(&*record).expect("encode record");
    let component = &mut encoded["members"][0]["row"]["component"];
    component["read_authority"] = "unbound_static_only".into();
    component["result"]["kind"] = "unbound_static".into();
    *record = serde_json::from_value(encoded).expect("decode record");
    assert_ne!(record.summary_digest, record.summary_digest());
    record.summary_digest = record.summary_digest();
    record.validate(&arch_common::abi::WIN64)?;
    let (warm, profile, _) = build(Some(&table))?;
    assert_eq!(warm, cold);
    assert_eq!((profile.reused_sccs, profile.reuse_misses.global_evidence_changed), (0, 1));
    Ok(())
}

#[test]
fn one_restricted_member_taints_the_cycle_and_withholds_caller_evidence() -> Result<(), String> {
    let (a, b) = (Address::from(Pc(0,0x2000)), Address::from(Pc(0,0x3000)));
    let entries = BTreeMap::from([(a,"a".into()), (b,"b".into())]);
    for (loader, expected) in [
        (None, ReadAuthority::UnboundStaticOnly),
        (Some(crate::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots), ReadAuthority::BoundDispatchOnly),
    ] {
        let options = BuildOptions { reusable:Some("test"), numeric_readonly:Some(&[]), pe_loader:loader, ..Default::default() };
        let (rows, _, products) = build_exporting(&entries, &arch_common::abi::WIN64, &[(0x4000, &[1;8])],
            Limits::default(), options, |entry| {
                let mut found = Discovery::default();
                found.graph.static_only_reads = entry == b;
                found.insert_standalone(entry, parse(if entry == a {
                    "fn @a() -> () { entry: call 0:bv32, 0x3000:bv64, exit
 exit: ret }"
                } else {
                    "fn @b() -> () { entry: call 0:bv32, 0x2000:bv64, exit
 exit: ret }"
                })?, Provenance::new())?;
                Ok(found)
            })?;
        let [record] = products.components.as_slice() else { panic!("expected one SCC") };
        assert_eq!(record.members.len(), 2);
        assert!(rows.iter().all(|row| row.failure().is_none() && row.authority() == expected));
        for entry in [a, b] {
            let uses = &record.uses[&entry];
            assert!(uses.incomplete && uses.observed.is_empty());
        }
        record.validate(&arch_common::abi::WIN64)?;
    }
    Ok(())
}

#[test]
fn structural_pe_boundary_survives_pruning_and_failure() -> Result<(), String> {
    let (owner, target) = (Address::from(Pc(0,0x2000)), Address::from(Pc(0,0x3000)));
    let entries = BTreeMap::from([(owner,"owner".into()), (target,"target".into())]);
    let image = [(0x4000, &[1u8; 8][..])];
    let options = BuildOptions { numeric_readonly:Some(&[]),
        pe_loader:Some(crate::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots), ..Default::default() };
    for failed in [false, true] {
        let limits = if failed { Limits { max_blocks_per_function:1, ..Default::default() } } else { Limits::default() };
        let (rows, _) = build_with_options(&entries, &arch_common::abi::WIN64, &image, limits, options, |entry| {
            let body = if entry == owner {
                "fn @owner() -> () { entry: br_if 0:bv1, unreachable, exit
                 unreachable: call 0:bv32, 0x3000:bv64, exit
                 exit: ret }"
            } else { "fn @target() -> () { entry: ret }" };
            let mut found = Discovery::default();
            found.graph.static_only_reads = entry == target;
            found.insert_standalone(entry, parse(body)?, Provenance::new())?;
            Ok(found)
        })?;
        let row = rows.iter().find(|r| r.entry == owner.into()).expect("caller");
        assert_eq!(row.failure().is_some(), failed, "{:?}", row.failure());
        // This fixture has no machine witness: on failure the canonical
        // edge disappears together with the rest of the call facts.
        assert_eq!(row.authority().is_opaque(), !failed);
        assert!(!row.authority().is_restricted());
        row.component().validate_static_only(row.joined(), row.joined().calls.iter())?;
        row.validate_static_closure(|pc| pc == target.into())?;
        if !failed { assert!(row.machine().effects.unknown_call && row.machine().effects.unknown_read && row.machine().effects.unknown_write); }
    }
    Ok(())
}

#[test]
fn failed_reload_drops_unsourced_boundaries_before_replay() -> Result<(), String> {
    let (owner, target) = (Address::from(Pc(0,0x2000)), Address::from(Pc(0,0x3000)));
    let entries = BTreeMap::from([(owner,"owner".into()), (target,"target".into())]);
    let build = |reuse| {
        let options = BuildOptions { reusable:Some("test"), reuse, cache:CacheLimits::DISABLED,
            numeric_readonly:Some(&[]), pe_loader:Some(crate::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots),
            ..Default::default() };
        let mut loaded = false;
        build_exporting(&entries, &arch_common::abi::WIN64, &[(0x4000, &[1;8])], Limits::default(), options, |entry| {
            let body = if entry == owner {
                if std::mem::replace(&mut loaded, true) { return Err("body unavailable on reload".into()); }
                "fn @owner() -> () { entry: call 0:bv32, 0x3000:bv64, exit
 exit: ret }"
            } else { "fn @target() -> () { entry: ret }" };
            let mut found = Discovery::default();
            found.graph.static_only_reads = entry == target;
            found.insert_standalone(entry, parse(body)?, Provenance::new())?;
            Ok(found)
        })
    };
    let (rows, _, products) = build(None)?;
    let row = rows.iter().find(|r| r.entry == owner.into()).expect("caller");
    assert!(row.failure().is_some_and(|e| e.contains("body unavailable on reload")));
    assert!(!row.authority().is_opaque());
    let saved = products.components.iter().flat_map(|c| &c.members).find(|m| m.row.entry == row.entry).expect("caller record");
    assert_eq!(saved.row.authority().is_opaque(), row.authority().is_opaque());
    let table = crate::ReuseTable { fingerprint:"test".into(), schedule:products.schedule,
        components:products.components, ..Default::default() };
    let (warm, profile, _) = build(Some(&table))?;
    assert_eq!(rows, warm);
    assert_eq!(profile.reused_sccs, 2);
    Ok(())
}

#[test]
fn failed_split_elf_caller_keeps_folded_targets_as_candidates_only() -> Result<(), String> {
    use ir_analysis::discover::{Tails, discover_scoped};
    let abi = &arch_common::abi::WIN64;
    let owner = Address::from(Pc(0,0x2000));
    let target = Address::from(Pc(0,0x3000));
    let direct = Address::from(Pc(0,0x5000));
    let entries = BTreeMap::from([(owner,"caller".into()), (target,"callee".into()), (direct,"direct".into())]);
    let slot = target.pc.to_le_bytes();
    let image = [(0x4000,slot.as_slice())];
    let limits = Limits { max_blocks_per_function:1, ..Default::default() };
    let options = BuildOptions { numeric_readonly:Some(&[]), ..Default::default() };
    let (rows, _) = build_with_options(&entries, abi, &image, limits, options, |entry| {
        let text = if entry == owner {
            "fn @caller() -> () { entry:
                %p: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64
                call 0:bv32, %p, next
              next: call 0:bv32, 0x5000:bv64, done
              done: ret }"
        } else { "fn @callee() -> () { entry: ret }" };
        // Discovery succeeds; the whole-image block budget rejects the
        // canonical caller before any indirect sites can be joined.
        discover_scoped(&[entry], abi, &image, Limits { max_functions:1, ..Default::default() },
            |_, a| if a == entry { Ok(Some(Lifted::new(parse(text)?, Provenance::new(), 1))) } else { Ok(None) },
            None, Tails { starts:&|_| false, enabled:false, contract:FrameContract::AbiPrivateLocals,
                local_tables:None, numeric_readonly:options.numeric_readonly, same_function:None })
    })?;
    let row = rows.iter().find(|r| r.entry == owner.into()).expect("caller");
    assert!(row.failure().is_some() && row.authority().is_restricted());
    assert!(rows.iter().any(|r| r.entry == target.into() && r.failure().is_none()));
    assert!(row.joined().calls.iter().map(|e| (e.target, e.kind))
        .eq([(target.into(), EdgeKind::StaticCall), (direct.into(), EdgeKind::Direct)]));
    Ok(())
}

#[test]
fn oversized_components_preserve_delegations_and_failed_callers() -> Result<(), String> {
    let mut index = crate::tests::delegation_fixture();
    let mut components: Vec<_> = index.functions.iter().enumerate().map(|(i,row)| {
        let inputs = reuse::InputDigests {
            body: [i as u8; 32], contract: [2; 32], declaration: [3; 32],
            callee: [4; 32], specialization: [5; 32], evidence: [6; 32],
        };
        let edges: Vec<_> = row.joined().calls.iter().cloned().map(|edge| {
            let block = row.call_facts().direct.iter().find(|s| s.2 == Some(edge.source) && s.1 == edge.target).map(|s| BlockId(s.0));
            (block,edge)
        }).collect();
        SccRecord { digest: inputs.digest(), inputs,
            members: vec![reuse::MemberRecord { row: row.component().clone(), returning_saved: 0, edges, code: None, export: None }],
            uses: BTreeMap::new(), passed: Vec::new(), summary_digest: [0;32], variant_nodes: 0, trampoline_lookups: 0 }
    }).collect();
    // The oversized dependency is reached through a forwarding relay.
    components[2].members[0].row.edit_identity().name = "x".repeat(crate::MAX_RECORD_BYTES);
    for c in &mut components { c.summary_digest = c.summary_digest(); }
    index.reuse = Some(crate::ReuseTable { schedule: [10; 32], components, ..Default::default() });
    let roundtrip = |index: &crate::Index| -> Result<Vec<Pc>,String> {
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        Ok(crate::Index::read(bytes.as_slice())?.reuse.expect("table").components.iter().flat_map(SccRecord::entries).collect())
    };
    assert_eq!(roundtrip(&index)?, [index.functions[0].entry,index.functions[1].entry,index.functions[2].entry]);
    let table = index.reuse.as_mut().expect("table");
    table.components[2].members[0].row.edit_identity().name.clear();
    let failed = &mut table.components[0].members[0];
    for (_,edge) in &mut failed.edges { edge.args.clear(); }
    failed.row = summary::fail_component((*failed.row).clone(), ReadAuthority::Numeric,
        failed.row.machine().clone(), summary::ComponentNotes::default(), "failed analysis".into());
    index.functions[0].fixture_failure("failed analysis".into());
    for c in &mut table.components { c.summary_digest = c.summary_digest(); }
    assert_eq!(roundtrip(&index)?, [index.functions[0].entry, index.functions[1].entry, index.functions[2].entry]);
    let target = index.functions[1].entry;
    let table = index.reuse.as_mut().expect("table");
    let mut forged = serde_json::to_value(&table.components[0]).map_err(|e| e.to_string())?;
    forged["members"][0]["row"]["component"]["result"]["sites"]["calls"] = serde_json::json!(crate::trace::CallFacts {
        direct: vec![(0, target, None)], ..Default::default()
    });
    assert!(serde_json::from_value::<SccRecord>(forged).expect_err("unknown field `sites`").to_string().contains("unknown field `sites`"));
    Ok(())
}

fn reject_joined(record: &SccRecord, field: &str, value: serde_json::Value) {
    let mut forged = serde_json::to_value(record).expect("encode component");
    forged["members"][0]["row"][field] = value;
    let error = serde_json::from_value::<SccRecord>(forged).expect_err("joined evidence in replay");
    assert!(error.to_string().contains(&format!("unknown field `{field}`")), "{field}: {error}");
}

#[test]
fn component_records_reject_post_join_dispatch_slots_and_round_trip_partitions() -> Result<(), String> {
    let snapshot = |slot: Option<crate::DispatchSlot>| -> Result<String, String> {
        let site = crate::IndirectRecord {
            block: Some(0), source: None, kind: crate::SiteKind::ComputedCall, origin: crate::SiteOrigin::TableRun,
            completeness: crate::Completeness::Open, location: None, reason: None, targets: Vec::new(),
            evidence: crate::IndirectEvidence { slot, ..Default::default() },
        };
        let row = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = CALLER.into();
            fixture.edit_joined().unknown_callers = true;
            fixture
        };
        let inputs = reuse::InputDigests {
            body: [1; 32], contract: [2; 32], declaration: [3; 32],
            callee: [4; 32], specialization: [5; 32], evidence: [6; 32],
        };
        let mut record = SccRecord {
            digest: inputs.digest(), inputs,
            members: vec![reuse::MemberRecord { row: row.component().clone(), returning_saved: 0, edges: Vec::new(), code: None, export: None }],
            uses: BTreeMap::new(), passed: Vec::new(), summary_digest: [0;32], variant_nodes: 0, trampoline_lookups: 0,
        };
        reject_joined(&record, "indirect_sites", serde_json::json!([site]));
        record.summary_digest = record.summary_digest();
        let index = crate::Index {
            header: crate::Header {
                semantic_contract: crate::SemanticContract::new("0123456789abcdef0123456789abcdef01234567", "gba", "aapcs", Default::default()),
                contracts: vec!["abi-v1".into()],
            },
            reuse: Some(crate::ReuseTable {
                fingerprint: "f".into(), schedule: [1; 32], evicted: false, evaluations_refused: false,
                leaf: Some(Box::new(crate::ReuseTable {
                    fingerprint: "f".into(), schedule: [2; 32], evaluations_refused: true,
                    components: vec![record.clone()], ..Default::default()
                })),
                components: vec![record],
            }),
            ..Default::default()
        };
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        String::from_utf8(bytes).map_err(|error| error.to_string())
    };
    for slot in [Some(crate::DispatchSlot { offset: 8, vptr: Some(0) }), None] {
        let text = snapshot(slot)?;
        let read = crate::Index::read(text.as_bytes())?;
        let mut rewritten = Vec::new();
        read.write(&mut rewritten)?;
        assert_eq!(rewritten, text.as_bytes());
        for case in 0..4 {
            let mut invalid = read.clone();
            let table = invalid.reuse.as_mut().expect("reuse table");
            match case {
                0 => table.components[0].digest[0] ^= 1,
                1 => table.components[0].summary_digest[0] ^= 1,
                2 => table.components.push(table.components[0].clone()),
                _ => table.leaf.as_mut().expect("leaf").fingerprint.clear(),
            }
            let mut bytes = Vec::new();
            assert!(invalid.write(&mut bytes).is_err());
            assert!(bytes.is_empty());
        }
        let table = read.reuse.expect("reuse table");
        let row = &table.components[0].members[0].row;
        assert!(serde_json::to_value(crate::summary::WireComponentRef(row)).expect("encode component").get("indirect_sites").is_none());
        let leaf = table.leaf.expect("leaf reuse table");
        assert_eq!(leaf.components, table.components);
        assert!(leaf.evaluations_refused);
        assert!(!table.evaluations_refused);
        assert_ne!(leaf.schedule, table.schedule);
        let shortened = text.replacen("\"components\":1", "\"components\":2", 1);
        assert_eq!(crate::Index::read(shortened.as_bytes()).expect_err("missing primary component"), "invalid leaf reuse table");
        let bad_digest = text.replacen("\"body\":[1,1,1,", "\"body\":[0,1,1,", 1);
        assert_eq!(crate::Index::read(bad_digest.as_bytes()).expect_err("inconsistent component key"),
            "a component record's input digests do not match its digest");
        let current = crate::CURRENT_SCHEMA_VERSION;
        let old = text.replacen(&format!("\"version\":{current}"), &format!("\"version\":{}", current - 1), 1);
        assert_eq!(crate::Index::read(old.as_bytes()).expect_err("previous component index"),
            format!("unsupported index version {} (expected {current})", current - 1));
    }
    Ok(())
}

#[test]
fn numeric_dag_closed_open_and_replay() -> Result<(),String> {
    let limits = Limits { max_functions: 8, ..Default::default() };
    let load = |entry| discover(&[entry], &AAPCS, &[], limits, |a| {
        let f = parse(match a {
            GETTER => "fn @getter() -> () { entry:
                %x: bv32 = read_reg[0, bv32]
                %v: bv32 = and %x, 7:bv32
                write_reg[0, bv32] %v
                ret }",
            CALLER => "fn @caller() -> () { entry:
                write_reg[0, bv32] 3:bv32
                call 0:bv32, 4096:bv32, after
                after:
                %x: bv32 = read_reg[0, bv32]
                %y: bv32 = add %x, 1:bv32
                write_reg[0, bv32] %y
                ret }",
            BIG => "fn @second() -> () { entry:
                %x: bv32 = read_reg[1, bv32]
                %y: bv32 = and %x, 15:bv32
                write_reg[0, bv32] %y
                call 0:bv32, 4096:bv32, after
                after: ret }",
            _ => return Ok(None),
        })?;
        Ok(Some(Lifted::new(f, Provenance::new(), 4)))
    }, None);
    let mut entries = BTreeMap::from([(CALLER,"caller".into()),(BIG,"second".into())]);
    let opts = BuildOptions { all_image_roots:Some(true), reusable:Some("numeric"), ..Default::default() };
    let (rows,_,products) = build_exporting(&entries,&AAPCS,&[],limits,opts,load)?;
    let getter = &rows[0];
    let observed = getter.joined().caller_ranges.as_ref().expect("two known calls");
    assert!(observed.callers_closed, "{getter:?}");
    assert_eq!((observed.sites,observed.registers[0].unsigned),(2,(0,15)));
    assert_eq!(observed.matches(|_| Some(16)),Some(false));
    assert_eq!(observed.matches(|_| Some(7)),Some(true));
    assert_eq!(observed.matches(|_| None),None);
    assert_eq!(getter.transfers().return_range.as_ref().expect("masked result").registers[0].unsigned,(0,7));
    assert_eq!(rows[1].transfers().return_range.as_ref().expect("imported result").registers[0].unsigned,(1,8));
    let mut forged = crate::Index { functions:rows.clone(),..Default::default() };
    crate::numeric::validate(&forged,&AAPCS)?;
    forged.functions[1].edit_joined().calls.push(crate::CallEdge { target:getter.entry,source:CALLER.into(),
        kind:crate::EdgeKind::IndirectConstant,reads:None,location:None,args:vec![] });
    assert!(crate::numeric::validate(&forged,&AAPCS).is_err());
    let table = crate::ReuseTable { fingerprint:"numeric".into(),schedule:products.schedule,components:products.components,..Default::default() };
    for jobs in [1,4,12] {
        for reuse in [None,Some(&table)] {
            let (got,run,out) = build_exporting(&entries,&AAPCS,&[],limits,BuildOptions { jobs,reuse,..opts },load)?;
            assert_eq!(got,rows);
            assert_eq!(out.components,table.components);
            if reuse.is_some() { assert_eq!(run.reanalyzed_sccs,0); assert_eq!(run.reused_sccs,3); }
        }
    }
    let record = table.components.iter().find(|r| r.entries().any(|pc| pc == getter.entry)).expect("getter component");
    reject_joined(record, "caller_ranges", serde_json::json!(observed));
    let mut bad = record.clone();
    bad.members[0].row.edit_transfers().return_range.as_mut().expect("return").registers[0].unsigned = (7,2);
    assert!(bad.validate(&AAPCS).is_err());
    let mut bad = table.components.iter().find(|r| !r.passed.is_empty()).expect("caller").clone();
    bad.passed.clear();
    assert!(bad.validate(&AAPCS).is_err());
    let caller = table.components.iter().find(|r| !r.passed.is_empty()).expect("caller");
    let mut injected = serde_json::to_value(&rows[1]).map_err(|e| e.to_string())?;
    reject_joined(caller, "calls", injected["joined"]["calls"].take());
    let mut stale = table.clone();
    let component = stale.components.iter_mut().find(|c| !c.passed.is_empty()).expect("caller");
    let mut edge = component.members[0].edges[0].clone();
    edge.1.kind = crate::EdgeKind::StaticLocal;
    component.members[0].edges.push(edge);
    component.summary_digest = component.summary_digest();
    let (fresh,run,_) = build_exporting(&entries,&AAPCS,&[],limits,BuildOptions { reuse:Some(&stale),..opts },load)?;
    assert_eq!(fresh,rows);
    assert!(run.reanalyzed_sccs > 0);
    let mut modified = caller.clone();
    modified.uses.entry(GETTER).or_default().incomplete = true;
    assert!(modified.validate(&AAPCS).is_err());
    let mut modified = caller.clone();
    modified.members[0].row.edit_machine().local_unresolved = !modified.members[0].row.machine().local_unresolved;
    assert!(modified.validate(&AAPCS).is_err());
    let mut modified = record.clone();
    modified.members[0].row.edit_local().data_refs.push(crate::DataRef { addr:42,source:None });
    assert!(modified.validate(&AAPCS).is_err());
    let export = BTreeSet::from([GETTER]);
    let pointer = GETTER.pc.to_le_bytes();
    for (options,image) in [(BuildOptions { exports:Some(&export),..opts },vec![]),
        (opts,vec![(0x5000,&pointer[..])]),(BuildOptions { all_image_roots:Some(false),..opts },vec![])] {
        let (open,_,_) = build_exporting(&entries,&AAPCS,&image,limits,options,load)?;
        assert!(!open[0].joined().caller_ranges.as_ref().expect("observed").callers_closed);
        if open[0].joined().entry_coverage == Some(crate::EntryCoverage::AddressTaken) {
            let mut index = crate::Index { functions:open,header:crate::Header { semantic_contract:crate::SemanticContract::new(
                &"a".repeat(40),"gba",AAPCS.name,Default::default()),..Default::default() },..Default::default() };
            let mut bytes = Vec::new();
            index.write(&mut bytes)?;
            let original = String::from_utf8(bytes).map_err(|e|e.to_string())?;
            let proof = index.query_digest(1)?;
            let target = &mut index.functions[0];
            let encoded = serde_json::to_string(target).expect("row");
            target.edit_joined().entry_coverage = Some(crate::EntryCoverage::Internal);
            target.edit_joined().caller_ranges.as_mut().expect("caller").callers_closed = true;
            target.edit_joined().unknown_callers = false;
            let forged = original.replacen(&encoded,&serde_json::to_string(target).expect("row"),1)
                .replacen(&proof,&index.query_digest(1)?,1);
            assert!(crate::Index::read(forged.as_bytes()).expect_err("forged closure").contains("entry coverage"));
        }
    }
    entries.insert(GETTER,"getter".into());
    let (open,_,_) = build_exporting(&entries,&AAPCS,&[],limits,opts,load)?;
    assert!(!open[0].joined().caller_ranges.as_ref().expect("root").callers_closed);
    Ok(())
}

#[test]
fn return_only_and_field_evidence_agree_with_replay_even_after_recertifying_queries() -> Result<(),String> {
    let limits = Limits { max_functions:1,..Default::default() };
    let roots = BTreeMap::from([(GETTER,"getter".into())]);
    let (rows,_,products) = build_exporting(&roots,&AAPCS,&[],limits,BuildOptions { reusable:Some("numeric"),..Default::default() },
        |entry| discover(&[entry], &AAPCS, &[], limits, |_| {
            let body = parse("fn @getter() -> () { entry:
                write_mem[bv32, le, align=4] 8192:bv32, 1:bv32
                write_reg[0, bv32] 7:bv32
                ret }")?;
            Ok(Some(Lifted::new(body,Provenance::new(),4)))
        },None))?;
    let mut index = crate::Index { functions:rows,header:crate::Header { semantic_contract:crate::SemanticContract::new(
        &"a".repeat(40),"gba",AAPCS.name,Default::default()),..Default::default() },
        reuse:Some(crate::ReuseTable { fingerprint:"numeric".into(),schedule:products.schedule,
            components:products.components,..Default::default() }),..Default::default() };
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let original = String::from_utf8(bytes).map_err(|e| e.to_string())?;
    let before = index.query_digest(1)?;
    let row = index.functions[0].clone();
    assert!(row.transfers().return_range.is_some() && row.joined().caller_ranges.is_none() && row.call_observations().is_empty());
    let encoded = |row:&PublishedSummary| serde_json::to_string(row).expect("row");
    for numeric in [true,false] {
        let mut forged = row.clone();
        if numeric { forged.edit_transfers().return_range = None; }
        else { forged.edit_local().field_deps[0].amount = 2; }
        index.functions[0] = forged.clone();
        let altered = original.replacen(&encoded(&row),&encoded(&forged),1).replacen(&before,&index.query_digest(1)?,1);
        assert!(crate::Index::read(altered.as_bytes()).expect_err("replay disagreement").contains("replay observations"));
    }
    Ok(())
}

#[test]
fn closed_wrapper_forwards_numeric_lane_and_pointer_to_leaf() -> Result<(),String> {
    let limits = Limits { max_functions:8,..Default::default() };
    let load = |entry| discover(&[entry], &AAPCS, &[], limits, |a| {
        let f = parse(match a {
            BIG => "fn @outer() -> () { entry:
                write_reg[0, bv32] 4294967288:bv32
                write_reg[1, bv32] 7:bv32
                call 0:bv32, 8192:bv32, done
                done: ret }",
            CALLER => "fn @wrapper() -> () { entry:
                call 0:bv32, 4096:bv32, done
                done: ret }",
            GETTER => "fn @leaf() -> () { entry:
                %p: bv32 = read_reg[0, bv32]
                %x: bv32 = read_reg[1, bv32]
                %field: bv32 = add %p, 16:bv32
                write_mem[bv32, le, align=4] %field, %x
                ret }",
            _ => return Ok(None),
        })?;
        Ok(Some(Lifted::new(f,Provenance::new(),4)))
    },None);
    let opts = BuildOptions { all_image_roots:Some(true),reusable:Some("chain"),..Default::default() };
    let entries = BTreeMap::from([(BIG,"outer".into())]);
    let (rows,_,products) = build_exporting(&entries,&AAPCS,&[],limits,opts,load)?;
    let index = crate::Index { functions:rows,header:crate::Header { semantic_contract:crate::SemanticContract::new(
        &"a".repeat(40),"gba",AAPCS.name,Default::default()),..Default::default() },..Default::default() };
    let leaf = &index.functions[0];
    assert!(leaf.joined().caller_ranges.as_ref().is_some_and(|c| c.callers_closed && c.registers.iter()
        .any(|v| v.register == 1 && v.unsigned == (7,7))),"{:?}",index.functions);
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let read = crate::Index::read(bytes.as_slice())?;
    let mut output = Vec::new();
    read.query_with_options("--field-deps",Some("0x8"),&mut output,None,None,crate::query::QueryOptions { json:true,..Default::default() })?;
    let report:serde_json::Value = serde_json::from_slice(&output).map_err(|e|e.to_string())?;
    assert_eq!(report["hops"][0]["call_path"].as_array().map(Vec::len),Some(2),"{report}");
    let mut bad = products.components.iter().find(|r| r.entries().any(|e| e == GETTER.into())).expect("leaf").clone();
    bad.members[0].row.edit_local().param_fields[0].offset += 4;
    assert!(bad.validate(&AAPCS).is_err());
    let mut bad = products.components.iter().find(|r| !r.passed.is_empty()).expect("caller").clone();
    bad.passed[0].block = BlockId(99);
    bad.summary_digest = bad.summary_digest();
    assert!(bad.validate(&AAPCS).is_err());
    let (open,_,_) = build_exporting(&entries,&AAPCS,&[],limits,BuildOptions { all_image_roots:Some(false),..opts },load)?;
    assert!(open[0].joined().caller_ranges.is_none());
    Ok(())
}

#[test]
fn recursive_scalar_proof_reaches_only_finite_normal_exits() -> Result<(),String> {
    let limits = Limits::default();
    let load = |entry| discover(&[entry], &AAPCS, &[], limits, |a| {
        if a != GETTER { return Ok(None); }
        let f = parse("fn @recursive() -> () { entry:
            %x: bv32 = read_reg[0, bv32]
            %test: bv1 = eq %x, 0:bv32
            br_if %test, base, recurse
            base:
            write_reg[0, bv32] 7:bv32
            ret
            recurse:
            %next: bv32 = sub %x, 1:bv32
            write_reg[0, bv32] %next
            call 0:bv32, 4096:bv32, done
            done: ret }")?;
        Ok(Some(Lifted::new(f,Provenance::new(),4)))
    },None);
    let (rows,_,products) = build_exporting(&BTreeMap::from([(GETTER,"recursive".into())]),&AAPCS,&[],limits,
        BuildOptions { reusable:Some("rec"),..Default::default() },load)?;
    assert_eq!(rows[0].transfers().return_range.as_ref().and_then(|r| r.registers.first()).map(|r| r.unsigned),Some((7,7)),"{rows:?}");
    products.components[0].validate(&AAPCS)
}

#[test]
fn recursive_and_external_calls_do_not_export_scalar_bounds() -> Result<(),String> {
    for dest in [GETTER.pc,0x9900] {
        let limits = Limits { max_functions: 2, ..Default::default() };
        let load = |entry| discover(&[entry], &AAPCS, &[], limits, |a| {
            if a != GETTER { return Ok(None); }
            let f = parse(&format!("fn @f() -> () {{ entry:
                call 0:bv32, {dest}:bv32, after
                after: ret }}"))?;
            Ok(Some(Lifted::new(f, Provenance::new(), 4)))
        },None);
        let entries = BTreeMap::from([(GETTER,"f".into())]);
        let (rows,_,_) = build_exporting(&entries,&AAPCS,&[],limits,Default::default(),load)?;
        assert!(rows[0].transfers().return_range.is_none());
    }
    Ok(())
}

#[test]
fn global_summaries_and_components_are_worker_and_replay_stable() -> Result<(), String> {
    let at = |i: u64| Address { pc: 0x1000 + i * 0x100, context: ARM };
    let entries = (0..12).map(|i| (at(i), format!("function{i}"))).collect::<BTreeMap<_, _>>();
    let limits = Limits { max_functions: entries.len(), ..Limits::default() };
    // Four independent DAGs. In each, a caller reaches a mutually recursive pair.
    let load = |entry| discover(&[entry], &AAPCS, &[], limits, |a| {
        let i = (a.pc - 0x1000) / 0x100;
        let next = if i % 3 == 2 { i - 1 } else { i + 1 };
        let f = parse(&format!("fn @body() -> () {{ entry:
            write_mem[bv8, le, align=1] {}:bv32, 1:bv8
            call 0:bv32, {}:bv32, done
            done: ret }}", 0x0200_0000 + i, at(next).pc))?;
        Ok(Some(Lifted::new(f, Provenance::new(), 4)))
    }, None);
    let options = BuildOptions { reusable: Some("fixture"), ..Default::default() };
    let (rows, run, products) = build_exporting(&entries, &AAPCS, &[], limits, options, load)?;
    assert_eq!((run.largest_scc, products.components.len()), (2, 8));
    assert!(rows[0].joined().transitive_globals.may_write(0x0200_0002..0x0200_0003));
    assert!(!rows[0].joined().direct_globals.may_write(0x0200_0002..0x0200_0003));
    assert!(!rows[0].joined().transitive_globals.may_write(0x0200_0003..0x0200_0004));
    let table = crate::ReuseTable { fingerprint: "fixture".into(), schedule: products.schedule,
        components: products.components, ..Default::default() };
    let bytes = |rows: &[PublishedSummary]| serde_json::to_vec(rows).map_err(|e| e.to_string());
    let expected = bytes(&rows)?;
    for jobs in [1, 4, 12] {
        let options = BuildOptions { jobs, ..options };
        for reuse in [None, Some(&table)] {
            let (got, profile, products) = build_exporting(&entries, &AAPCS, &[], limits, BuildOptions { reuse, ..options }, load)?;
            assert_eq!(bytes(&got)?, expected);
            assert_eq!(products.components, table.components);
            if reuse.is_some() { assert_eq!(profile.reused_sccs, table.components.len()); }
        }
    }
    // Discovery is already freshly available. Mutating a cached proof must
    // not be able to change publication while retaining the input digest.
    for (field, forged) in [("call_proofs", serde_json::json!([[0, {"immutable_read":true, "load":null}]])),
        ("inactive", serde_json::json!([0]))] {
        let mut stale = table.clone();
        let mut record = serde_json::to_value(&stale.components[0]).map_err(|e| e.to_string())?;
        record["members"][0]["code"]["discovery"][field] = forged;
        stale.components[0] = serde_json::from_value(record).map_err(|e| e.to_string())?;
        // Exercise the fresh-discovery check independently of the result digest.
        stale.components[0].summary_digest = stale.components[0].summary_digest();
        let (fresh, profile, products) = build_exporting(&entries, &AAPCS, &[], limits, BuildOptions { reuse: Some(&stale), ..options }, load)?;
        assert_eq!(profile.reuse_misses.global_evidence_changed, 1, "{field}");
        assert_eq!(bytes(&fresh)?, expected);
        assert_eq!(products.components, table.components);
    }
    reject_joined(&table.components[0], "transitive_globals", serde_json::json!([[], [3]]));
    Ok(())
}

#[test]
fn size_tracking_invalidates_replay_even_when_the_allocator_is_beyond_the_cap() -> Result<(), String> {
    let entries = BTreeMap::from([(CALLER, "caller".into())]);
    let limits = Limits { max_functions: 1, ..Limits::default() };
    let declared = BTreeMap::from([(GETTER, parse("fn @allocate() -> () { entry: ret }")?)]);
    let ops = |exclusive| BTreeMap::from([(GETTER, ir_analysis::project::Allocation::Allocate {
        bytes: 0, count: None, result: 0, nullable: true, zeroed: false, exclusive,
    })]);
    let (ordinary, exclusive) = (ops(false), ops(true));
    let options = BuildOptions { reusable: Some("fixture"), declared: Some(&declared),
        declared_allocators: Some(&ordinary), ..Default::default() };
    let (_, _, previous) = build_exporting(&entries, &AAPCS, &[], limits, options, root)?;
    let table = crate::ReuseTable { fingerprint: "fixture".into(), schedule: previous.schedule,
        components: previous.components, ..Default::default() };
    let options = BuildOptions { declared_allocators: Some(&exclusive), ..options };
    let (_, _, cold) = build_exporting(&entries, &AAPCS, &[], limits, options, root)?;
    let (_, run, rebuilt) = build_exporting(&entries, &AAPCS, &[], limits, BuildOptions { reuse: Some(&table), ..options }, root)?;
    assert_eq!(run.reuse_misses.contract_changed, 1);
    assert_eq!(run.reused_sccs, 0);
    assert_eq!(rebuilt.components, cold.components);
    Ok(())
}

#[test]
fn component_exports_cannot_cache_post_join_witnesses() -> Result<(), String> {
    let entries = BTreeMap::from([(GETTER, "getter".to_owned())]);
    let exports = BTreeSet::from([GETTER]);
    let options = BuildOptions { reusable: Some("test"), exports: Some(&exports), ..Default::default() };
    let (cold, _, products) = build_exporting(&entries, &AAPCS, &[], Limits::default(), options, root)?;
    let mut table = crate::ReuseTable {
        fingerprint: "test".into(), schedule: products.schedule, components: products.components, ..Default::default()
    };
    let check = |table: &crate::ReuseTable, reused| -> Result<(), String> {
        let (rows, profile, rebuilt) = build_exporting(&entries, &AAPCS, &[], Limits::default(),
            BuildOptions { reuse: Some(table), ..options }, root)?;
        assert_eq!(rows, cold);
        assert_eq!(profile.reused_sccs, reused);
        rebuilt.components[0].validate(&AAPCS)
    };
    check(&table, 1)?;
    for note in ["stack-reject bb0 exposed", "factory-reject bb0 fresh escape", "value-flow-open {}",
        "value-flow forged", "bounded-stack-access bb0 forged", "pe-vtable-receiver-forward: block=0"] {
        let record = &mut table.components[0];
        record.members[0].row.edit_diagnostics().push(note.into());
        record.summary_digest = record.summary_digest();
        record.validate(&AAPCS)?;
        assert_eq!(record.members[0].row.authority(), ReadAuthority::Numeric);
        table.components[0].members[0].row.edit_diagnostics().pop();
    }
    let record = &mut table.components[0];
    record.members[0].row.edit_diagnostics().push("return-site-encoding 0x1000/ctx0".into());
    record.summary_digest = record.summary_digest();
    record.validate(&AAPCS)?;
    record.members[0].row.edit_diagnostics().pop();
    record.summary_digest = record.summary_digest();
    reject_joined(record, "receiver_stamps", serde_json::json!([ir_analysis::codeptr::flow::Stamp {
        returned: false, register: 0, offset: 0, table: 0x4000, writer: GETTER.into(),
        store: GETTER.into(), stack_frame: false, open_call_preservation: false,
    }]));
    let summary = record.members[0].export.as_mut().expect("exported getter");
    summary.flow = Some(Box::new(ir_analysis::codeptr::flow::ExportFlow {
        entry: GETTER.into(), stamps: Vec::new(), extents: Vec::new(), fresh: None, installed: None,
    }));
    assert!(record.validate(&AAPCS)
        .expect_err("post-join cache entry").contains("post-join export flow"));
    check(&table, 0)?;
    Ok(())
}

#[test]
fn writable_only_image_recovers_a_singleton_copy() -> Result<(), String> {
    let abi = &arch_common::abi::WIN64;
    let at = |pc| Address { context: arch_common::registers::x86::LONG, pc };
    let entries = [0x100, 0x200, 0x300].map(|pc| (at(pc), format!("f{pc}"))).into();
    let source = 0x200u64.to_le_bytes();
    let initial_data = [(0x4000, &[0; 8][..]), (0x5000, source.as_slice())];
    let options = BuildOptions { initial_data: &initial_data, all_image_roots: Some(true), ..Default::default() };
    let (rows, _) = build_once(&entries, abi, &[], Limits::default(), options, cache::Cache::new(options.cache),
        None, false, None, None, None, |entry| {
            let instructions = match entry.pc {
                0x100 => "%t: bv64 = read_mem[bv64, le, align=1] 0x4000:bv64
                          call 0:bv32, %t, done
                        done: ret",
                0x200 => "ret",
                0x300 => "%t: bv64 = read_mem[bv64, le, align=1] 0x5000:bv64
                          write_mem[bv64, le, align=1] 0x4000:bv64, %t
                          ret",
                _ => return Err("unexpected entry".into()),
            };
            let f = parse(&format!("fn @body() -> () {{ entry: {instructions} }}"))?;
            let mut source = Provenance::new();
            for (i, block) in f.blocks.iter().enumerate() {
                let id = BlockId(i as u32);
                let bundle: Arc<[SourceInst]> = Arc::from([SourceInst { address: entry, bytes: Box::new([0]) }]);
                source.insert(Site::Term(id), bundle.clone());
                for j in 0..block.insts.len() { source.insert(Site::Inst(id, j), bundle.clone()); }
            }
            let mut found = Discovery::default();
            found.insert_standalone(entry, f, source)?;
            Ok(found)
        })??;
    let site = &rows[0].joined().indirect_sites.as_ref().expect("indirect inventory")[0];
    assert_eq!(site.completeness, crate::Completeness::Corroborated);
    assert_eq!(site.targets, [crate::Pc(0, 0x200)]);
    assert_eq!(site.evidence.writers[0].function, crate::Pc(0, 0x300));
    let mut index = crate::Index { functions: rows, ..Default::default() };
    index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default());
    let mut bytes = Vec::new();
    index.write(&mut bytes)?;
    let archived = crate::Index::read(bytes.as_slice())?;
    assert!(archived.functions[0].joined().registry_catalog.is_some());
    assert!(!archived.functions[2].joined().callback_stores.is_empty());
    Ok(())
}

#[test]
fn replay_validates_direct_arguments_with_the_active_register_model() -> Result<(), String> {
    use crate::{CallArgValue, CallSiteArg};
    let entries = BTreeMap::from([(CALLER, "caller".to_owned())]);
    let options = BuildOptions { reusable: Some("test"), ..Default::default() };
    let (cold, _, products) = build_exporting(&entries, &AAPCS, &[], Limits::default(), options, root)?;
    let mut table = crate::ReuseTable {
        fingerprint: "test".into(), schedule: products.schedule, components: products.components, ..Default::default()
    };
    let (_, warm, _) = build_exporting(&entries, &AAPCS, &[], Limits::default(),
        BuildOptions { reuse: Some(&table), ..options }, root)?;
    assert_eq!(warm.reused_sccs, 2);
    for arg in [
        CallSiteArg { register: u16::MAX, value: CallArgValue::Const { v: 0 } },
        CallSiteArg { register: 1, value: CallArgValue::Param { reg: u16::MAX, off: 0, arithmetic: Default::default() } },
        CallSiteArg { register: 1, value: CallArgValue::Const { v: 1 << 32 } },
    ] {
        let caller = table.components.iter_mut().flat_map(|record| &mut record.members)
            .find(|member| member.row.entry == CALLER.into()).expect("caller");
        caller.edges[0].1.args = vec![arg];
        let (rows, profile, _) = build_exporting(&entries, &AAPCS, &[], Limits::default(),
            BuildOptions { reuse: Some(&table), ..options }, root)?;
        assert_eq!(rows, cold);
        assert_eq!(profile.reused_sccs, 0);
        assert_eq!(profile.reuse_misses.unavailable, 2);
    }
    Ok(())
}

#[test]
fn reuse_attributes_a_changed_specialization_request_to_its_callee() -> Result<(), String> {
    let entries = BTreeMap::from([(CALLER, "caller".to_owned())]);
    let build = |selector, reuse| {
        build_exporting(&entries, &AAPCS, &[], Limits::default(),
            BuildOptions { reusable: Some("test"), reuse, ..Default::default() }, |entry| {
                if entry == CALLER {
                    let body = format!("fn @caller() -> () {{
                        entry:
                            write_reg[1, bv32] {selector}:bv32
                            call 0:bv32, 4096:bv32, done
                        done:
                            ret
                    }}");
                    let mut found = Discovery::default();
                    found.insert_standalone(entry, parse(&body)?, Default::default())?;
                    return Ok(found);
                }
                root(entry)
            })
    };
    let (_, _, old) = build(0, None)?;
    let table = crate::ReuseTable {
        fingerprint: "test".into(), schedule: old.schedule, components: old.components, ..Default::default()
    };
    let (cold, _, expected) = build(1, None)?;
    let (rows, profile, products) = build(1, Some(&table))?;
    assert_eq!((rows, products.components), (cold, expected.components));
    assert_eq!((profile.reused_sccs, profile.reanalyzed_sccs), (0, 2));
    assert_eq!(profile.reuse_misses, ReuseMisses { body_changed: 1, specialization_demand_changed: 1, ..Default::default() });
    Ok(())
}

#[test]
fn declared_sink_excludes_only_its_cold_normal_return_paths() -> Result<(), String> {
    use ir_analysis::project::contracts::{CalleeContract, DeclaredMemory};
    use ir_core::ast::Width;
    let addresses: BTreeMap<_, _> = [(0x1000, "sink"), (0x2000, "mixed"), (0x3000, "only_sink"),
        (0x4000, "wrapper"), (0x5000, "normal_unknown"), (0x6000, "open_exit"), (0x7000, "stops_after_mixed")].into_iter()
        .map(|(pc, name)| (Address { context: ARM, pc }, name.to_owned())).collect();
    let bodies = BTreeMap::from([
        (0x1000, parse("fn @sink() -> () {\nentry:\nret\n}")?),
        (0x2000, parse("fn @mixed() -> () {
            entry:
                %choose: bv1 = havoc[bv1]
                br_if %choose, cold, good
            cold:
                call 0:bv32, 4096:bv32, unreachable
            unreachable:
                call 0:bv32, 32768:bv32, good
            good:
                write_reg[0, bv32] 7:bv32
                ret
        }")?),
        (0x3000, parse("fn @only_sink() -> () {
            entry:
                call 0:bv32, 4096:bv32, unreachable
            unreachable:
                write_reg[0, bv32] 8:bv32
                ret
        }")?),
        (0x4000, parse("fn @wrapper() -> () {
            entry:
                call 0:bv32, 8192:bv32, done
            done:
                ret
        }")?),
        (0x5000, parse("fn @normal_unknown() -> () {
            entry:
                %choose: bv1 = havoc[bv1]
                br_if %choose, cold, normal
            cold:
                call 0:bv32, 4096:bv32, done
            normal:
                call 0:bv32, 32768:bv32, done
            done:
                ret
        }")?),
        (0x6000, parse("fn @open_exit() -> () {
            entry:
                call 0:bv32, 8192:bv32, done
            done:
                %target: bv32 = read_reg[1, bv32]
                indirect_jump 0:bv32, %target
        }")?),
        (0x7000, parse("fn @stops_after_mixed() -> () {
            entry:
                call 0:bv32, 8192:bv32, stops
            stops:
                call 0:bv32, 4096:bv32, impossible
            impossible:
                ret
        }")?),
    ]);
    let sink = Address { context: ARM, pc: 0x1000 };
    let declared = BTreeMap::from([(sink, CalleeContract {
        address: sink.into(), evidence: "synthetic termination".into(),
        reads: vec![], writes: vec![], must_write: vec![], returns: vec![],
        memory_reads: DeclaredMemory::Unknown, memory_writes: DeclaredMemory::Unknown, allocator: None, noreturn: true,
    }.model(Width::B32, &|_| Some(Width::B32))?)]);
    let build = |declared| build_with_options(&addresses, &AAPCS, &[], Limits::default(), BuildOptions {
        declared, ..Default::default()
    }, |entry| {
        let mut d = Discovery::default();
        if let Some(body) = bodies.get(&entry.pc) {
            d.insert_standalone(entry, body.clone(), Default::default())?;
        }
        Ok(d)
    }).map(|(rows, _)| rows.into_iter().map(|f| (f.entry.1, f)).collect::<BTreeMap<_, _>>());
    let plain = build(None)?;
    let declared = build(Some(&declared))?;
    assert!(plain[&0x2000].machine().effects.unknown_call && !plain[&0x2000].machine().declared);
    for pc in [0x2000, 0x4000] {
        let f = &declared[&pc];
        assert!(f.machine().declared && !f.machine().effects.unknown_call && !f.machine().effects.unknown_read && !f.machine().effects.unknown_write, "{f:?}");
        assert!(f.transfers().returns.iter().any(|ret| ret.register == 0 && ret.unsigned == (7, 7)), "{f:?}");
    }
    let only = &declared[&0x3000];
    assert!(only.machine().declared && only.transfers().returns.is_empty() && only.machine().effects.unknown_read && only.machine().effects.unknown_write, "{only:?}");
    let unknown = &declared[&0x5000];
    assert!(unknown.machine().declared && unknown.machine().effects.unknown_call && unknown.machine().effects.unknown_read && unknown.machine().effects.unknown_write, "{unknown:?}");
    let open = &declared[&0x6000];
    assert!(open.machine().declared && open.machine().effects.unresolved_indirect && open.machine().effects.unknown_call
        && open.machine().effects.unknown_read && open.machine().effects.unknown_write, "{open:?}");
    let stopping = &declared[&0x7000];
    assert!(stopping.machine().declared && stopping.machine().effects.unknown_read && stopping.machine().effects.unknown_write, "{stopping:?}");
    Ok(())
}

#[test]
fn guarded_field_calls_are_site_paired_and_replay_byte_identically() -> Result<(), String> {
    use crate::{Header, Index as Snapshot, SemanticContract};
    use serde_json::{Value, json};
    let entries = BTreeMap::from([(CALLER, "caller".to_owned()), (GETTER, "SetField".to_owned())]);
    let fingerprint = "b".repeat(40);
    let build = |jobs, reuse| {
        let options = BuildOptions { jobs, reusable: Some(&fingerprint), reuse, ..Default::default() };
        let (functions, profile, products) = build_exporting(&entries, &AAPCS, &[], Limits::default(), options, root)?;
        let index = Snapshot {
            header: Header { semantic_contract: SemanticContract::new(&"a".repeat(40), "gba", AAPCS.name, Default::default()),
                contracts: vec![] },
            functions, reuse: Some(crate::ReuseTable { fingerprint: fingerprint.clone(), schedule: products.schedule,
                components: products.components, ..Default::default() }), ..Default::default()
        };
        let mut bytes = Vec::new();
        index.write(&mut bytes)?;
        Ok::<_, String>((bytes, profile))
    };
    let (serial, _) = build(1, None)?;
    let (parallel, _) = build(12, None)?;
    assert_eq!(serial, parallel);
    let mut index = Snapshot::read(serial.as_slice())?;
    let (warm, profile) = build(12, index.reuse.as_ref())?;
    assert_eq!(profile.reused_sccs, 2);
    assert_eq!(profile.reuse_misses, ReuseMisses::default());
    assert_eq!(warm, serial);
    let mut forged = index.reuse.clone().expect("reusable");
    let component = forged.components.iter_mut().find(|c| c.entries().any(|e| e == GETTER.into())).expect("getter");
    let getter = &mut component.members.iter_mut().find(|m| m.row.entry == GETTER.into()).expect("getter").row;
    let block = getter.blocks - 1;
    getter.edit_call_facts().computed.push((block,vec![(0,42)]));
    assert!(component.validate(&AAPCS).is_err());
    let (_,rejected) = build(12,Some(&forged))?;
    assert!(rejected.reanalyzed_sccs > 0);
    let query = |index: &Snapshot| -> Result<Value, String> {
        let mut out = Vec::new();
        index.query_with_options("--field-accesses", Some("SetField"), &mut out, None, None,
            crate::query::QueryOptions { json: true, ..Default::default() })?;
        serde_json::from_slice(&out).map_err(|e| e.to_string())
    };
    let report = query(&index)?;
    let rows = report["accesses"].as_array().expect("accesses");
    assert_eq!(rows.len(), 3, "{report}");
    assert_eq!(rows[0]["function"], json!(ir_analysis::Pc::from(GETTER)));
    assert_eq!(rows[0]["provenance"], "direct");
    assert_eq!(rows[1]["provenance"], "via-dispatcher");
    assert_eq!(rows[1]["offset"], 4);
    assert_eq!(rows[1]["selector_constants"], json!([[1, 0]]));
    assert_eq!(rows[2]["offset"], 8);
    assert_eq!(rows[2]["provenance"], "direct");
    let caller = index.functions.iter_mut().find(|f| f.entry == CALLER.into()).expect("caller");
    caller.edit_joined().calls[0].args.clear();
    let unknown = query(&index)?;
    assert_eq!(unknown["accesses"].as_array().expect("accesses").len(), 2);
    assert!(unknown["accesses"].as_array().expect("accesses").iter().all(|r| r["provenance"] == "direct"));
    Ok(())
}

#[test]
fn empty_initializer_admission_changes_component_evidence() -> Result<(), String> {
    let entries = BTreeMap::from([(GETTER, "getter".into())]);
    let opts = BuildOptions { reusable: Some("test"), ..Default::default() };
    let (_, _, old) = build_exporting(&entries, &AAPCS, &[], Limits::default(), opts, root)?;
    let reuse = crate::ReuseTable { fingerprint: "test".into(), schedule: old.schedule, components: old.components, ..Default::default() };
    let restricted = BuildOptions { all_image_roots: Some(false), ..opts };
    let (_, _, cold) = build_exporting(&entries, &AAPCS, &[], Limits::default(), restricted, root)?;
    let (_, profile, rebuilt) = build_exporting(&entries, &AAPCS, &[], Limits::default(),
        BuildOptions { reuse: Some(&reuse), ..restricted }, root)?;
    assert_eq!(profile.reused_sccs, 0);
    assert_eq!(profile.reuse_misses.contract_changed, 1);
    assert_ne!(rebuilt.components[0].digest, reuse.components[0].digest);
    assert_eq!(rebuilt.components, cold.components);
    Ok(())
}

#[test]
fn field_inventory_distinguishes_full_from_truncated() -> Result<(), String> {
    let entries = BTreeMap::from([(GETTER, "many".to_owned())]);
    for extra in [0, 1] {
        let stores = "write_mem[bv8, le, align=1] %p, 1:bv8\n".repeat(crate::MAX_PARAM_FIELDS + extra);
        let text = format!("fn @many() -> () {{ entry: %p: bv32 = read_reg[0, bv32]\n{stores}ret }}");
        let (rows, _, _) = build_exporting(&entries, &AAPCS, &[], Limits::default(), Default::default(), |entry| {
            discover(&[entry], &AAPCS, &[], Limits::default(), |_| {
                Ok(Some(Lifted::new(parse(&text)?, Provenance::new(), 4)))
            }, None)
        })?;
        assert_eq!(rows[0].local().param_fields.len(), crate::MAX_PARAM_FIELDS);
        assert_eq!(rows[0].local().param_fields_truncated, extra != 0);
    }
    Ok(())
}
