//! Guarded call-site specialization observed through whole-program indexing.
use arch_common::Lifted;
use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_analysis::{discover::{DiagnosticKind, Discovery, Limits, discover}, specialization::MAX_HELD_NODES};
use ir_core::{ast::{BlockId, RegId}, provenance::{Address, Provenance, Site, SourceInst}, text::parse};
use ir_index::{PublishedSummary, whole};
use std::{collections::BTreeMap, sync::Arc};

const GETTER: Address = at(0x1000);
const WRAPPER: Address = at(0x2000);
const SELECTED: Address = at(0x2100);
const REFINED: Address = at(0x2200);
const REJECTED: Address = at(0x2300);
const UNKNOWN: Address = at(0x2400);
const ARMS: [u32; 3] = [0x3000, 0x4000, 0x5000];
const TABLE: u64 = 0x100;
const SELECTOR: RegId = RegId(1);

const fn at(pc: u64) -> Address { Address { context: ARM, pc } }

const DISPATCH: &str = "fn @getter() -> () {
entry:
    %selector: bv32 = read_reg[1, bv32]
    %valid: bv1 = ule %selector, 2:bv32
    br_if %valid, table, otherwise
otherwise:
    %base: bv32 = read_reg[0, bv32]
    %field: bv32 = add %base, 16:bv32
    write_mem[bv32, le, align=4] %field, 7:bv32
    write_reg[0, bv32] 99:bv32
    ret
table:
    %index: bv32 = shl %selector, 2:bv32
    %slot: bv32 = add 256:bv32, %index
    %target: bv32 = read_mem[bv32, le, align=4] %slot
    indirect_jump 0:bv32, %target
}";

fn caller(target: u64, prefix: &str) -> String {
    format!("fn @caller() -> () {{
entry:
    {prefix}
    call 0:bv32, {target}:bv32, done
 done:
    ret
}}")
}

fn lift(address: Address) -> Result<Option<Lifted>, String> {
    let body = match address {
        GETTER => DISPATCH.to_owned(),
        WRAPPER => caller(GETTER.pc, ""),
        SELECTED => caller(WRAPPER.pc, "write_reg[1, bv32] 2:bv32\nwrite_reg[1, bv32] 0:bv32"),
        REFINED => caller(GETTER.pc, "%sel: bv32 = read_reg[1, bv32]\n%matches: bv1 = eq %sel, 1:bv32\nbr_if %matches, invoke, done\ninvoke:"),
        REJECTED => caller(GETTER.pc, "write_reg[1, bv32] 2:bv32"),
        UNKNOWN => caller(GETTER.pc, ""),
        _ => {
            let Some(i) = ARMS.into_iter().position(|pc| address == at(u64::from(pc))) else { return Ok(None) };
            let offset = 4 * (i + 1);
            format!("fn @arm() -> () {{
entry:
    %base: bv32 = read_reg[0, bv32]
    %field: bv32 = add %base, {offset}:bv32
    %item: bv32 = read_mem[bv32, le, align=4] %field
    write_reg[0, bv32] %item
    ret
}}")
        }
    };
    let function = parse(&body)?;
    let mut provenance = Provenance::new();
    for (b, block) in function.blocks.iter().enumerate() {
        let block_id = BlockId(b as u32);
        let source = |i| Arc::from([SourceInst { address: at(address.pc + (32 * b + i) as u64), bytes: Box::new([0]) }]);
        provenance.insert(Site::Term(block_id), source(block.insts.len()));
        for (i, _) in block.insts.iter().enumerate() {
            provenance.insert(Site::Inst(block_id, i), source(i));
        }
    }
    Ok(Some(Lifted::new(function, provenance, 4)))
}

fn root(entry: Address, readonly: &[(u64, &[u8])]) -> Result<Discovery, String> {
    let limits = Limits { max_functions: 1, max_indirect_targets: 2, ..Limits::default() };
    discover(&[entry], &AAPCS, readonly, limits, lift, None)
}

fn table() -> Vec<u8> { ARMS.into_iter().flat_map(u32::to_le_bytes).collect() }


fn field(summary: &PublishedSummary, offset: usize) -> bool {
    summary.local().shapes.iter().enumerate().any(|(i, shape)| shape.display(ir_index::ShapeRef(i as u32)).to_string().contains(&format!("+{offset} ")))
}

#[test]
fn guarded_table_residual_and_forwarding_keep_unproved_effects_generic() -> Result<(), String> {
    let table = table();
    let readonly = [(TABLE, table.as_slice())];
    let getter = root(GETTER, &readonly)?;
    assert!(getter.graph.diagnostics.iter().any(|d| d.kind == DiagnosticKind::IndirectLimit));
    let entries = [SELECTED, REFINED, REJECTED, UNKNOWN].into_iter()
        .map(|addr| (addr, format!("entry_{:x}", addr.pc))).collect();
    let run = |cache| {
        let options = whole::BuildOptions { cache, ..Default::default() };
        let mut callbacks = BTreeMap::<Address, usize>::new();
        let (index, profile) = whole::build_with_options(&entries, &AAPCS, &readonly, Limits::default(), options, |addr| {
            *callbacks.entry(addr).or_default() += 1;
            root(addr, &readonly)
        })?;
        assert_eq!(callbacks.len(), index.len());
        let cached = &profile.canonical_cache;
        let reloads = index.len() - cached.memory_hits - cached.spool_hits;
        assert_eq!(cached.reloads, reloads);
        assert!(callbacks.values().all(|&loads| loads == if reloads == 0 { 1 } else { 2 }));
        assert_eq!(cached.planner_read_errors, 0);
        assert!(profile.specialization_plan_exact_us <= profile.abstract_analysis_us);
        Ok::<_, String>((index, profile))
    };
    let (index, profile) = run(whole::CacheLimits::default())?;
    assert_eq!(profile.canonical_cache.reloads, 0);
    assert_eq!(profile.canonical_cache.planner_memory_hits, 3);
    assert_eq!(profile.canonical_cache.planner_spool_hits, 0);
    assert_eq!(profile.specialization_plan_exact_functions, 3);
    assert_eq!(profile.specialization_plan_exact_lanes, 3);
    assert_eq!(profile.specialization_plan_uncached_functions, 0);
    for (limits, spool, uncached) in [
        (whole::CacheLimits { memory_bytes: 0, spool_bytes: 32_768 }, 3, 0),
        (whole::CacheLimits::DISABLED, 0, 3),
        (whole::CacheLimits { memory_bytes: 1, spool_bytes: 1 }, 0, 3),
    ] {
        let (compared, other) = run(limits)?;
        assert_eq!(compared, index);
        assert_eq!(other.canonical_cache.planner_memory_hits, 0);
        assert_eq!(other.canonical_cache.planner_spool_hits, spool);
        assert_eq!(other.specialization_plan_uncached_functions, uncached);
        assert_eq!(other.specialization_built, profile.specialization_built);
        assert_eq!(other.specialization_used, profile.specialization_used);
        assert_eq!(other.specialization_fallback, profile.specialization_fallback);
    }
    let get = |addr| index.iter().find(|f| f.entry == ir_analysis::Pc::from(addr)).expect("summary");
    assert_eq!(profile.failed_functions, 0);
    assert_eq!(profile.specialization_built, 3); // two admitted getter arms and one wrapper
    assert_eq!(profile.specialization_used, 3); // two roots and the guarded wrapper's call
    assert_eq!(profile.specialization_fallback, 3); // generic wrapper, residual selector, unknown
    assert!(profile.specialization_solver_nodes > 0);
    assert!((1..=MAX_HELD_NODES).contains(&profile.specialization_peak_held_nodes));
    assert_eq!(profile.specialization_witnesses.len(), 2);
    for (addr, selector, wanted, absent) in [(SELECTED, 0, 4, 8), (REFINED, 1, 8, 4)] {
        let summary = get(addr);
        assert!(field(summary, wanted) && !field(summary, absent), "{summary:#?}");
        let edge = summary.joined().calls.iter().find(|e| e.kind == ir_index::EdgeKind::Direct).expect("direct edge");
        assert_eq!(summary.joined().calls.iter().filter(|e| e.kind == ir_index::EdgeKind::Direct).count(), 1);
        assert!(profile.specialization_witnesses.iter().any(|w| {
            w.caller == addr.into() && w.callee == edge.target && w.source == edge.source
                && w.arg == SELECTOR.0 && w.width == 32 && w.value == Some(selector) && w.unsigned.is_none()
        }));
        assert!(summary.local().accesses.is_empty(), "child sites must not become caller-local access sites");
        // The memory effects are those of the arm the proved selector reaches,
        // under the contracts of the generic ones: neither the residual jump
        // nor the default arm's write is this caller's.
        let effects = &summary.machine().effects;
        assert!(!effects.unresolved_indirect && !effects.unknown_write && !effects.guarded, "{effects:?}");
    }
    for addr in [GETTER, WRAPPER, REJECTED, UNKNOWN] {
        let summary = get(addr);
        assert!(field(summary, 4) && field(summary, 8), "{summary:#?}");
        // No proved selector, or one whose arm the table does not resolve: the whole callee.
        assert!(summary.machine().effects.unresolved_indirect && summary.machine().effects.unknown_write, "{summary:#?}");
    }
    assert!(get(GETTER).machine().local_unresolved);
    Ok(())
}

#[test]
fn nondiscriminating_calls_are_not_specialized() -> Result<(), String> {
    let body = "fn @not_a_dispatch() -> () {
entry:
    %selector: bv32 = read_reg[1, bv32]
    %other: bv32 = read_reg[2, bv32]
    %choose: bv1 = eq %selector, %other
    br_if %choose, one, two
one:
    write_reg[0, bv32] 1:bv32
    ret
two:
    write_reg[0, bv32] 2:bv32
    ret
}";
    let entries = BTreeMap::from([(REJECTED, "reg_constant".into())]);
    let (_, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |addr| {
        let limits = Limits { max_functions: 1, ..Limits::default() };
        discover(&[addr], &AAPCS, &[], limits, |target| {
            if target == GETTER {
                Ok(Some(Lifted::new(parse(body)?, Provenance::new(), 4)))
            } else {
                lift(target)
            }
        }, None)
    })?;
    assert_eq!(profile.failed_functions, 0);
    assert_eq!(profile.specialization_built, 0);
    assert_eq!(profile.specialization_used, 0);
    assert_eq!(profile.specialization_solver_nodes, 0);
    assert_eq!(profile.specialization_fallback, 1);
    Ok(())
}

#[test]
fn private_stack_values_require_abi_private_locals() -> Result<(), String> {
    let incompatible = whole::BuildOptions {
        frame_contract: ir_analysis::frame::FrameContract::StrictFlatMemory, private_stack_values: true, ..Default::default()
    };
    assert!(whole::build_with_options(&BTreeMap::new(), &AAPCS, &[], Limits::default(), incompatible,
        |_| Err("no roots".into())).is_err());
    Ok(())
}

#[test]
fn specializing_an_scc_member_requires_cutting_its_recursive_call() -> Result<(), String> {
    let body = "fn @recursive_getter() -> () {
entry:
    %selector: bv32 = read_reg[1, bv32]
    %matches: bv1 = eq %selector, 1:bv32
    br_if %matches, selected, recurse
selected:
    %base: bv32 = read_reg[0, bv32]
    %field: bv32 = add %base, 4:bv32
    %result: bv32 = read_mem[bv32, le, align=4] %field
    write_reg[0, bv32] %result
    ret
recurse:
    call 0:bv32, 8192:bv32, done
done:
    ret
}";
    let entries = BTreeMap::from([(REFINED, "selected_root".into()), (REJECTED, "recursive_root".into())]);
    let (_, profile) = whole::build(&entries, &AAPCS, &[], Limits::default(), |addr| {
        let limits = Limits { max_functions: 1, ..Limits::default() };
        discover(&[addr], &AAPCS, &[], limits, |target| {
            if target == GETTER {
                Ok(Some(Lifted::new(parse(body)?, Provenance::new(), 4)))
            } else {
                lift(target)
            }
        }, None)
    })?;
    assert_eq!(profile.failed_functions, 0);
    assert_eq!(profile.largest_scc, 2);
    assert_eq!(profile.specialization_built, 1);
    assert_eq!(profile.specialization_used, 1);
    assert_eq!(profile.specialization_fallback, 1);
    assert_eq!(profile.specialization_witnesses[0].caller, REFINED.into());
    Ok(())
}
