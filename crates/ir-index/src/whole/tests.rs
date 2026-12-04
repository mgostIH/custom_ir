//! Degraded modes of whole-image indexing that need a faulty run-local cache.
use super::*;
use arch_common::Lifted;
use arch_gba::{AAPCS, ARM};
use ir_analysis::discover::discover;
use ir_core::{provenance::SourceInst, text::parse};
use std::sync::Arc;

const GETTER: Address = Address { context: ARM, pc: 0x1000 };
const CALLER: Address = Address { context: ARM, pc: 0x2000 };
const RECOVERED: &str = "specialization planning: canonical cache read failed; planned from a rediscovered body";

fn lift(address: Address) -> Result<Option<Lifted>, String> {
    let body = match address {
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
        }",
        CALLER => "fn @caller() -> () {
            entry:
                write_reg[1, bv32] 0:bv32
                call 0:bv32, 4096:bv32, done
            done:
                ret
        }",
        _ => return Ok(None),
    };
    let function = parse(body)?;
    let mut provenance = Provenance::new();
    for (b, block) in function.blocks.iter().enumerate() {
        let id = BlockId(b as u32);
        let source = |i: usize| Arc::from([SourceInst { address: Address { pc: address.pc + (32 * b + i) as u64, ..address }, bytes: Box::new([0]) }]);
        provenance.insert(Site::Term(id), source(block.insts.len()));
        for i in 0..block.insts.len() {
            provenance.insert(Site::Inst(id, i), source(i));
        }
    }
    Ok(Some(Lifted { function, provenance, direct_call: None, len: 4 }))
}

fn root(entry: Address) -> Result<Discovery, String> {
    discover(&[entry], &AAPCS, &[], Limits { max_functions: 1, ..Limits::default() }, lift, None)
}

/// Build with a default cache whose next `faults` planner reads fail.
fn build(faults: usize, load: impl FnMut(Address) -> Result<Discovery, String>) -> Result<(Vec<FunctionSummary>, RunProfile), String> {
    let mut cache = cache::Cache::new(CacheLimits::default());
    cache.planner_faults = faults;
    let entries = BTreeMap::from([(CALLER, "caller".to_owned())]);
    build_cached(&entries, &AAPCS, &[], Limits::default(), BuildOptions::default(), cache, load)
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
fn delegated_witnesses_shrink_to_fit_a_record_near_the_limit() {
    // Two fields with three witnesses each, in witness order.
    let witness = |offset: i64, leaf: u32| crate::DelegatedAccess {
        access: crate::Access {
            base: 0x0300_5d8c, offset, width: 8, address_bits: 32, arithmetic: "native".into(),
            cell: true, cell_width: Some(32), ..crate::Access::default()
        },
        block: 0,
        callee: GETTER.into(),
        leaf: GETTER.into(),
        leaf_site: (0, leaf),
        leaf_source: None,
    };
    let witnesses: Vec<_> = (0..3).flat_map(|n| [witness(4, n), witness(8, n)]).collect();
    let base = FunctionSummary { entry: CALLER.into(), ..FunctionSummary::default() };
    let note = format!("{}: omitted 2 more delegated witnesses so the record fits the index record limit", crate::VIA_CALL_TRUNCATED);
    let bytes = |delegated_accesses: &[crate::DelegatedAccess], diagnostics: Vec<String>| crate::record_bytes(&FunctionSummary {
        delegated_accesses: delegated_accesses.to_vec(), diagnostics, ..base.clone()
    }).expect("serializable");
    // Pad the name so that every witness overflows the record but two per field fit with the note.
    let two_per_field = bytes(&witnesses[..4], vec![note.clone()]);
    assert!(bytes(&witnesses, Vec::new()) > two_per_field);
    let name = "n".repeat(crate::MAX_RECORD_BYTES - 1 - two_per_field);
    let mut summary = FunctionSummary { name, delegated_accesses: witnesses.clone(), ..base.clone() };
    assert!(!crate::fits_record(&summary));
    record::fit_record(&mut summary);
    assert!(crate::fits_record(&summary));
    assert_eq!(summary.delegated_accesses, witnesses[..4]);
    assert_eq!(summary.diagnostics, [note]);
    // A record that already fits keeps every witness and gains no note.
    let mut small = FunctionSummary { delegated_accesses: witnesses.clone(), ..base };
    record::fit_record(&mut small);
    assert_eq!((small.delegated_accesses, small.diagnostics), (witnesses, Vec::new()));
}
