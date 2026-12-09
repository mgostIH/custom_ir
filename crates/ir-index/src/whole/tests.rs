//! Degraded modes of whole-image indexing that need a faulty run-local cache.
use super::*;
use arch_common::Lifted;
use arch_gba::{AAPCS, ARM};
use ir_analysis::discover::discover;
use ir_core::{provenance::SourceInst, text::parse};
use std::sync::Arc;

#[test]
fn leaf_pass_scalar_evidence_is_counted_once_in_the_profile() -> Result<(), serde_json::Error> {
    let mut profile = RunProfile { scalar_evidence_us: 11, ..Default::default() };
    profile.absorb_leaf_pass(RunProfile { scalar_evidence_us: 7, ..Default::default() });
    assert_eq!(serde_json::to_value(profile)?["scalar_evidence_us"], 18);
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

/// Build with a default cache whose next `faults` planner reads fail.
fn build(faults: usize, load: impl FnMut(Address) -> Result<Discovery, String>) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    build_jobs(faults, 1, load)
}

fn build_jobs(faults: usize, jobs: usize, load: impl FnMut(Address) -> Result<Discovery, String>) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    let mut cache = cache::Cache::new(CacheLimits::default());
    cache.planner_faults = faults;
    let entries = BTreeMap::from([(CALLER, "caller".to_owned())]);
    build_cached(&entries, &AAPCS, &[], Limits::default(), BuildOptions { jobs, ..BuildOptions::default() }, cache, None, None, None, load)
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

fn without(diagnostic: &str, mut functions: Vec<FunctionSummary>) -> Vec<FunctionSummary> {
    for f in &mut functions {
        f.diagnostics.retain(|d| !d.starts_with(diagnostic));
    }
    functions
}

fn caller(functions: &[FunctionSummary]) -> &FunctionSummary {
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
    assert!(caller(&recovered).diagnostics.iter().any(|d| d == RECOVERED), "{recovered:?}");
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
    assert!(degraded.iter().all(|f| f.failure.is_none()), "{degraded:?}");
    const GENERIC: &str = "specialization planning: canonical cache read failed and rediscovery failed";
    let note = caller(&degraded).diagnostics.iter().find(|d| d.starts_with(GENERIC)).ok_or("missing diagnostic")?;
    assert!(note.contains("transient discovery failure") && note.ends_with("call sites keep generic callee summaries"), "{note}");
    // No exact demand reaches the callee: it is not specialized for this caller.
    assert_eq!(profile.specialization_used, 0);
    // The generic summaries are exactly those of a run that never specializes this site.
    let generic = without(GENERIC, degraded);
    assert_eq!(generic.len(), clean.len());
    for (generic, clean) in generic.iter().zip(&clean) {
        assert_eq!((generic.entry, &generic.effects, &generic.calls), (clean.entry, &clean.effects, &clean.calls));
    }
    Ok(())
}

#[test]
fn variants_stay_resident_for_direct_callers_the_planner_did_not_scan() -> Result<(), String> {
    let entries = BTreeMap::from([(CALLER, "caller".to_owned()), (BIG, "big".to_owned())]);
    let (functions, profile) = build_cached(&entries, &AAPCS, &[], Limits::default(), BuildOptions::default(),
        cache::Cache::new(CacheLimits::default()), None, None, None, root)?;
    assert!(functions.iter().all(|f| f.failure.is_none()), "{functions:?}");
    // `CALLER` requested the key and finishes first; `BIG` still selects the variant.
    assert_eq!(profile.specialization_built, 1);
    assert_eq!(profile.specialization_used, 2);
    assert_eq!(profile.specialization_released, 1);
    Ok(())
}

#[test]
fn component_records_round_trip_dispatch_slots() -> Result<(), String> {
    let snapshot = |slot: Option<crate::DispatchSlot>| -> Result<String, String> {
        let site = crate::IndirectRecord {
            block: Some(0), source: None, kind: crate::SiteKind::ComputedCall, origin: crate::SiteOrigin::TableRun,
            completeness: crate::Completeness::Open, location: None, reason: None, targets: Vec::new(),
            evidence: crate::IndirectEvidence { slot, ..Default::default() },
        };
        let row = FunctionSummary { entry: CALLER.into(), indirect_sites: Some(vec![site]), ..Default::default() };
        let record = SccRecord {
            digest: "0".repeat(40),
            members: vec![reuse::MemberRecord { row, edges: Vec::new(), code: None, export: None }],
            uses: BTreeMap::new(), passed: Vec::new(), variant_nodes: 0, trampoline_lookups: 0,
        };
        let index = crate::Index {
            header: crate::Header {
                sha1: "0123456789abcdef0123456789abcdef01234567".into(), isa: "gba".into(), abi: "aapcs".into(),
                view: "canonical".into(), contracts: vec!["abi-v1".into()],
            },
            reuse: Some(crate::ReuseTable {
                fingerprint: "f".into(), schedule: "1".repeat(40), evicted: false, evaluations_refused: false,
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
        let table = read.reuse.expect("reuse table");
        let row = &table.components[0].members[0].row;
        assert_eq!(row.indirect_sites.as_ref().expect("inventory")[0].evidence.slot, slot);
        let old = text.replacen("\"version\":17", "\"version\":16", 1);
        assert_eq!(crate::Index::read(old.as_bytes()).expect_err("V16 component index"),
            "unsupported index version 16 (expected 17)");
    }
    Ok(())
}
