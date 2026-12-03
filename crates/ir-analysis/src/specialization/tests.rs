use super::*;
use crate::{
    discover::{DiagnosticKind, Discovery, Limits, discover},
    index::FunctionSummary,
    whole,
};
use arch_common::Lifted;
use arch_gba::{AAPCS, ARM};
use ir_core::{provenance::SourceInst, text::parse};
use ir_eval::{Executable, Exit, memory::Ram};
use std::sync::Arc;

const GETTER: Address = at(0x1000);
const WRAPPER: Address = at(0x2000);
const SELECTED: Address = at(0x2100);
const REFINED: Address = at(0x2200);
const REJECTED: Address = at(0x2300);
const UNKNOWN: Address = at(0x2400);
const ARMS: [u32; 3] = [0x3000, 0x4000, 0x5000];
const TABLE: u64 = 0x100;
const OBJECT: u64 = 0x200;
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
    Ok(Some(Lifted { function, provenance, direct_call: None, len: 4 }))
}

fn root(entry: Address, readonly: &[(u64, &[u8])]) -> Result<Discovery, String> {
    let limits = Limits { max_functions: 1, max_indirect_targets: 2, ..Limits::default() };
    discover(&[entry], &AAPCS, readonly, limits, lift, None)
}

fn table() -> Vec<u8> { ARMS.into_iter().flat_map(u32::to_le_bytes).collect() }

fn ram(table: &[u8], selector: u64) -> Ram {
    let mut bytes = vec![0; 0x400];
    bytes[TABLE as usize..TABLE as usize + table.len()].copy_from_slice(table);
    for (i, value) in [17u32, 29, 43].into_iter().enumerate() {
        let offset = OBJECT as usize + 4 * (i + 1);
        bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    Ram { base: 0, bytes, regs: BTreeMap::from([
        (RegId(0), Bits::from_u64(Width::B32, OBJECT)),
        (SELECTOR, Bits::from_u64(Width::B32, selector)),
    ]) }
}

fn field(summary: &FunctionSummary, offset: usize) -> bool {
    summary.shapes.iter().any(|shape| shape.contains(&format!("+{offset} ")))
}

#[test]
fn guarded_table_residual_and_forwarding_preserve_generic_effects() -> Result<(), String> {
    let table = table();
    let readonly = [(TABLE, table.as_slice())];
    let getter = root(GETTER, &readonly)?;
    assert!(getter.diagnostics.iter().any(|d| d.kind == DiagnosticKind::IndirectLimit));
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
    let get = |addr| index.iter().find(|f| f.entry == crate::index::Pc::from(addr)).expect("summary");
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
        let edge = summary.calls.iter().find(|e| e.kind == "direct").expect("direct edge");
        assert_eq!(summary.calls.iter().filter(|e| e.kind == "direct").count(), 1);
        assert!(profile.specialization_witnesses.iter().any(|w| {
            w.caller == addr.into() && w.callee == edge.target && w.source == edge.source
                && w.arg == SELECTOR.0 && w.width == 32 && w.value == selector
        }));
        assert!(summary.accesses.is_empty(), "child sites must not become caller-local access sites");
        // Types may be conditional, but effects and continuation reads must
        // still describe the generic function, including the default write.
        assert!(summary.effects.unresolved_indirect && summary.effects.unknown_write);
    }
    for addr in [GETTER, WRAPPER, REJECTED, UNKNOWN] {
        let summary = get(addr);
        assert!(field(summary, 4) && field(summary, 8), "{summary:#?}");
    }
    assert!(get(GETTER).local_unresolved);
    Ok(())
}

#[test]
fn selected_and_missing_arms_agree_with_concrete_ir() -> Result<(), String> {
    let table = table();
    let readonly = [(TABLE, table.as_slice())];
    let getter = root(GETTER, &readonly)?;
    let f = &getter.functions[&GETTER];
    let image = ReadOnlyImage::new(&readonly)?;
    let context = RegisterContext { abi: &AAPCS, image: Some(&image) };
    let base = value::analyze_registers(f, context.image, context.abi, None)?;
    let unsliced = Executable::new(f)?;
    for (selector, expected) in [(0, 17), (1, 29), (2, OBJECT), (3, 99)] {
        let key = Key(SELECTOR, Width::B32, selector);
        let guarded = context.analyze(f, Some(key), None)?;
        assert!(discriminates(f, &base, &guarded));
        let sliced = slice(f, &guarded, &getter.provenance[&GETTER]).ok_or("guarded CFG not reachable")?;
        let mut generic_ram = ram(&table, selector);
        let mut guarded_ram = generic_ram.clone();
        let original = unsliced.start(&[])?.run(&mut generic_ram, 300)?;
        let narrowed = Executable::new(&sliced.function)?.start(&[])?.run(&mut guarded_ram, 300)?;
        assert_eq!(narrowed, original);
        assert_eq!(guarded_ram.regs, generic_ram.regs);
        assert_eq!(guarded_ram.bytes, generic_ram.bytes);
        assert_eq!(guarded_ram.regs[&RegId(0)].low_u64(), expected);
        if selector == 2 {
            assert_eq!(narrowed, Exit::IndirectJump(at(u64::from(ARMS[2]))));
        } else {
            assert_eq!(narrowed, Exit::Return(vec![]));
        }
        if selector < 2 {
            let arm = at(u64::from(ARMS[selector as usize]));
            let (new_site, _) = sliced.provenance.iter().find(|(site, bundle)| matches!(site, Site::Inst(..))
                && bundle.iter().any(|inst| inst.address == at(arm.pc + 2))).expect("field load source");
            let Site::Inst(block, i) = *new_site else { unreachable!() };
            let canonical_site = Site::Inst(sliced.canonical_blocks[block.0 as usize], i);
            assert_eq!(getter.provenance[&GETTER][&canonical_site], sliced.provenance[new_site]);
        }
    }
    // Unknown selector deliberately retains both recovered branches and the
    // residual. Varying the runtime value proves why no site may assume one.
    let generic = slice(f, &base, &getter.provenance[&GETTER]).ok_or("generic CFG not reachable")?;
    assert!(generic.function.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. })));
    assert!(generic.function.blocks.iter().filter(|b| matches!(b.term, Term::BranchIf { .. })).count() >= 2);
    for selector in 0..4 {
        let mut before = ram(&table, selector);
        let mut after = before.clone();
        let expected = unsliced.start(&[])?.run(&mut before, 300)?;
        assert_eq!(Executable::new(&generic.function)?.start(&[])?.run(&mut after, 300)?, expected);
        assert_eq!(after.regs, before.regs);
        assert_eq!(after.bytes, before.bytes);
    }
    Ok(())
}

#[test]
fn bounded_demands_do_not_solve_nondiscriminating_calls() -> Result<(), String> {
    let mut demand = Demand { interested: lane(&AAPCS, SELECTOR), ..Demand::default() };
    for selector in 0..(2 * MAX_CANDIDATES) as u64 {
        demand.record(&AAPCS, Key(SELECTOR, Width::B32, selector), 1);
    }
    assert_eq!(demand.counts.len(), MAX_CANDIDATES);
    assert_eq!(demand.keys().count(), MAX_KEYS);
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
                Ok(Some(Lifted { function: parse(body)?, provenance: Provenance::new(), direct_call: None, len: 4 }))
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
fn selector_proofs_do_not_cross_a_call_clobber() -> Result<(), String> {
    let f = parse("fn @versions() -> () {
entry:
    write_reg[1, bv32] 1:bv32
    write_reg[4, bv32] 3:bv32
    call 0:bv32, 4096:bv32, next
next:
    call 0:bv32, 4096:bv32, last
last:
    write_reg[1, bv32] 2:bv32
    call 0:bv32, 4096:bv32, done
done:
    ret
}")?;
    let ranges = value::analyze_registers(&f, None, &AAPCS, None)?;
    assert_eq!(Key::at(&ranges, BlockId(0), SELECTOR), Some(Key(SELECTOR, Width::B32, 1)));
    assert_eq!(Key::at(&ranges, BlockId(1), SELECTOR), None);
    assert_eq!(Key::at(&ranges, BlockId(1), RegId(4)), Some(Key(RegId(4), Width::B32, 3)));
    assert_eq!(Key::at(&ranges, BlockId(2), SELECTOR), Some(Key(SELECTOR, Width::B32, 2)));
    Ok(())
}

#[test]
fn exact_planning_queries_only_live_interested_lanes() -> Result<(), String> {
    let getter = parse(DISPATCH)?;
    let leaf = parse("fn @leaf() -> () { entry: ret }")?;
    let caller = parse("fn @mixed() -> () {
entry:
    write_reg[1, bv32] 6:bv32
    call 0:bv32, 8192:bv32, irrelevant
irrelevant:
    write_reg[0, bv32] 8:bv32
    call 0:bv32, 4096:bv32, host_clobber
host_clobber:
    write_reg[1, bv32] 9:bv32
    barrier[fence]
    %fresh: bv32 = read_reg[1, bv32]
    call 0:bv32, 4096:bv32, matched
matched:
    write_reg[0, bv32] 8:bv32
    write_reg[1, bv32] 1:bv32
    %known: bv32 = read_reg[1, bv32]
    write_reg[1, bv32] %known
    call 0:bv32, 4096:bv32, done
done:
    ret
}")?;
    let mut catalog = [&getter, &leaf, &caller].map(|f| Catalog::inspect(f, &AAPCS));
    let addresses = BTreeMap::from([(GETTER, 0), (WRAPPER, 1), (SELECTED, 2)]);
    let selector = lane(&AAPCS, SELECTOR);
    assert_eq!(catalog[2].calls[3].forwarded[1], selector);
    let mut analyzed = Vec::new();
    let demands = plan(&mut catalog, &addresses, &[vec![0], vec![1], vec![2]], &[0, 1, 2], &AAPCS,
        |i, item, masks, lanes| {
            analyzed.push(i);
            assert_eq!(masks, [0, 0, 0, selector]);
            assert_eq!(lanes, 1);
            item.resolve(&caller, RegisterContext { abi: &AAPCS, image: None }, masks);
        });
    assert_eq!(analyzed, [2]);
    assert_eq!(demands[0].keys().collect::<Vec<_>>(), [Key(SELECTOR, Width::B32, 1)]);
    assert!(!demands[1].candidate());
    assert_eq!(catalog[2].calls[3].forwarded[1], 0);

    let mut uncached = [&getter, &leaf, &caller].map(|f| Catalog::inspect(f, &AAPCS));
    assert_eq!(uncached[2].capture_uncached(&caller, RegisterContext { abi: &AAPCS, image: None }), 4);
    let fallback = plan(&mut uncached, &addresses, &[vec![0], vec![1], vec![2]], &[0, 1, 2], &AAPCS,
        |_, _, _, _| panic!("uncached caller should already have its exact seeds"));
    for (lazy, eager) in demands.iter().zip(fallback) {
        assert_eq!(lazy.interested, eager.interested);
        assert_eq!(lazy.counts, eager.counts);
    }
    Ok(())
}

#[test]
fn private_selector_spills_require_the_explicit_ram_contract() -> Result<(), String> {
    use crate::frame::{self, FrameContract};
    let context = RegisterContext { abi: &AAPCS, image: None };
    for (offset, endian, admit) in [(0xfffffffcu32, "le", true), (0xfffffffcu32, "be", false), (0xfffffffau32, "le", false)] {
        let f = parse(&format!("fn @spill() -> () {{
entry:
    %sp: bv32 = read_reg[13, bv32]
    %slot: bv32 = add %sp, {offset}:bv32
    %selector: bv32 = read_reg[1, bv32]
    write_reg[13, bv32] %slot
    write_mem[bv32, le, align=1] %slot, %selector
    %loaded: bv32 = read_mem[bv32, {endian}, align=1] %slot
    %matches: bv1 = eq %loaded, 1:bv32
    br_if %matches, yes, no
yes:
    write_reg[0, bv32] 7:bv32
    write_reg[13, bv32] %sp
    ret
no:
    write_reg[0, bv32] 9:bv32
    write_reg[13, bv32] %sp
    ret
}}"))?;
        let frame = frame::recover_verified(&f, &AAPCS, FrameContract::AbiPrivateLocals, Some(ARM))?;
        let key = Key(SELECTOR, Width::B32, 1);
        let unguarded_spill = context.analyze(&f, Some(key), None)?;
        assert!(unguarded_spill.reachable_edge(&f, BlockId(0), 0));
        assert!(unguarded_spill.reachable_edge(&f, BlockId(0), 1));
        let guarded_spill = context.analyze(&f, Some(key), Some(&frame))?;
        assert_eq!(!guarded_spill.reachable_edge(&f, BlockId(0), 1), admit);
        if admit {
            let mut original = ram(&[], 1);
            original.regs.insert(RegId(13), Bits::from_u64(Width::B32, 0x300));
            let mut narrowed = original.clone();
            let body = slice(&f, &guarded_spill, &Provenance::new()).ok_or("guarded frame slice")?;
            assert_eq!(Executable::new(&f)?.start(&[])?.run(&mut original, 100)?,
                Executable::new(&body.function)?.start(&[])?.run(&mut narrowed, 100)?);
            assert_eq!(original.regs, narrowed.regs);
            assert_eq!(original.bytes, narrowed.bytes);
        }
    }
    let incompatible = whole::BuildOptions {
        frame_contract: FrameContract::StrictFlatMemory, private_stack_values: true, ..Default::default()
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
                Ok(Some(Lifted { function: parse(body)?, provenance: Provenance::new(), direct_call: None, len: 4 }))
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
