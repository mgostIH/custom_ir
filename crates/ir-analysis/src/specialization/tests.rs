use super::*;
use crate::discover::{Discovery, Limits, discover};
use arch_common::Lifted;
use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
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
    Ok(Some(Lifted::new(function, provenance, 4)))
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

#[test]
fn selected_and_missing_arms_agree_with_concrete_ir() -> Result<(), String> {
    let table = table();
    let readonly = [(TABLE, table.as_slice())];
    let getter = root(GETTER, &readonly)?;
    let f = getter.bodies[&GETTER].function();
    let image = ReadOnlyImage::new(&readonly)?;
    let context = RegisterContext { abi: &AAPCS, image: Some(&image) };
    let base = context.analyze(f, None, None)?;
    let unsliced = Executable::new(f)?;
    for (selector, expected) in [(0, 17), (1, 29), (2, OBJECT), (3, 99)] {
        let key = Key::constant(SELECTOR, Width::B32, selector);
        let guarded = context.analyze(f, Some(key), None)?;
        assert!(discriminates(f, &base, &guarded));
        let sliced = slice(f, &guarded, getter.bodies[&GETTER].provenance()).ok_or("guarded CFG not reachable")?;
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
            assert_eq!(getter.bodies[&GETTER].provenance()[&canonical_site], sliced.provenance[new_site]);
        }
    }
    // Unknown selector deliberately retains both recovered branches and the
    // residual. Varying the runtime value proves why no site may assume one.
    let generic = slice(f, &base, getter.bodies[&GETTER].provenance()).ok_or("generic CFG not reachable")?;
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
fn bounded_demands_cap_candidates_and_keys() -> Result<(), String> {
    let mut demand = Demand { interested: lane(&AAPCS, SELECTOR), ..Demand::default() };
    let mut budget = MAX_REQUESTERS;
    for selector in 0..(2 * MAX_CANDIDATES) as u64 {
        demand.record(&AAPCS, Key::constant(SELECTOR, Width::B32, selector), 1, 0, &mut budget);
    }
    assert_eq!(demand.counts.len(), MAX_CANDIDATES);
    assert_eq!(demand.keys().count(), MAX_KEYS);
    Ok(())
}

/// Past the planner-wide requester budget a callee keeps its key counts (so the
/// same variants are planned) but tracks no requesters, so none releases early.
#[test]
fn the_requester_budget_stops_tracking_without_dropping_keys() {
    let mut demand = Demand { interested: lane(&AAPCS, SELECTOR), ..Demand::default() };
    let mut budget = 2;
    for (selector, caller) in [(0, 10), (0, 10), (0, 11), (1, 12), (2, 13)] {
        demand.record(&AAPCS, Key::constant(SELECTOR, Width::B32, selector), 1, caller, &mut budget);
    }
    assert!(demand.untracked());
    assert_eq!(budget, 0);
    assert_eq!(demand.counts.len(), 3);
    assert_eq!(demand.requesters(Key::constant(SELECTOR, Width::B32, 0)).count(), 0);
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
    let keeps_4 = |_: &Term, reg| reg == RegId(4);
    let ranges = value::analyze_registers(&f, None, None, value::CallFacts { preserves: Some(&keeps_4), returns: None })?;
    assert_eq!(Key::at(&ranges, BlockId(0), SELECTOR), Some(Key::constant(SELECTOR, Width::B32, 1)));
    assert_eq!(Key::at(&ranges, BlockId(1), SELECTOR), None);
    assert_eq!(Key::at(&ranges, BlockId(1), RegId(4)), Some(Key::constant(RegId(4), Width::B32, 3)));
    assert_eq!(Key::at(&ranges, BlockId(2), SELECTOR), Some(Key::constant(SELECTOR, Width::B32, 2)));
    Ok(())
}

/// An ABI-saved selector is not a guard fact after an opaque call.
#[test]
fn guarded_register_facts_cross_calls_only_with_a_preservation_proof() -> Result<(), String> {
    let f = parse("fn @caller() -> () {
entry:
    call 0:bv32, 4096:bv32, next
next:
    %x: bv32 = read_reg[4, bv32]
    %zero: bv1 = eq %x, 0:bv32
    br_if %zero, taken, not_taken
taken:
    ret
not_taken:
    ret
}")?;
    let r4 = RegId(4);
    let context = RegisterContext { abi: &AAPCS, image: None };
    let key = Some(Key::constant(r4, Width::B32, 0));
    let unproved = context.analyze(&f, key, None)?;
    assert!(unproved.reachable(BlockId(3)));
    let keeps_4 = |_: &Term, reg| reg == r4;
    let kept = context.analyze_proven(&f, key, None, Some(&keeps_4), None)?;
    assert!(kept.reachable(BlockId(2)));
    assert!(!kept.reachable(BlockId(3)));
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
            assert_eq!(masks.masks, [0, 0, 0, selector]);
            assert_eq!(lanes, 1);
            item.resolve(&caller, RegisterContext { abi: &AAPCS, image: None }, masks).expect("same-catalog masks");
        }).expect("matching layouts");
    assert_eq!(analyzed, [2]);
    assert!(!catalog[2].planned(), "proved callees may add post-call keys in the region pass");
    assert_eq!(demands[0].keys().collect::<Vec<_>>(), [Key::constant(SELECTOR, Width::B32, 1)]);
    assert!(!demands[1].candidate());
    assert_eq!(catalog[2].calls[3].forwarded[1], 0);

    let mut uncached = [&getter, &leaf, &caller].map(|f| Catalog::inspect(f, &AAPCS));
    assert_eq!(uncached[2].capture_uncached(&caller, RegisterContext { abi: &AAPCS, image: None }), 4);
    let fallback = plan(&mut uncached, &addresses, &[vec![0], vec![1], vec![2]], &[0, 1, 2], &AAPCS,
        |_, _, _, _| panic!("uncached caller should already have its exact seeds")).expect("matching layouts");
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
        let key = Key::constant(SELECTOR, Width::B32, 1);
        let unguarded_spill = context.analyze(&f, Some(key), None)?;
        assert!(unguarded_spill.reachable_edge(BlockId(0), 0));
        assert!(unguarded_spill.reachable_edge(BlockId(0), 1));
        let guarded_spill = context.analyze(&f, Some(key), Some(&frame))?;
        assert_eq!(!guarded_spill.reachable_edge(BlockId(0), 1), admit);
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
    Ok(())
}

#[test]
fn ranged_keys_require_both_inclusive_endpoints_and_the_register_width() -> Result<(), String> {
    let f = parse("fn @facts() -> () {
entry:
    %x: bv32 = read_reg[1, bv32]
    %small: bv32 = and %x, 7:bv32
    %offset: bv32 = add %small, 4:bv32
    write_reg[1, bv32] %offset
    ret
}")?;
    let values = value::analyze_registers(&f, None, None, value::CallFacts::default())?;
    let block = BlockId(0);
    let key = |low, high| Key { reg: SELECTOR, width: Width::B32, low, high };
    for (condition, expected) in [(key(4, 11), true), (key(3, 12), true), (key(5, 11), false),
        (key(4, 10), false), (key(12, 14), false), (Key { width: Width::B64, ..key(4, 11) }, false)]
    {
        assert_eq!(Key::select(&BTreeMap::from([(condition, ())]), &values, block), expected.then_some(condition));
    }
    let best = key(3, 12);
    assert_eq!(Key::select(&BTreeMap::from([(key(0, 15), ()), (best, ())]), &values, block), Some(best));
    Ok(())
}

#[test]
fn range_candidates_preserve_the_constant_budget() {
    let mut demand = Demand { interested: lane(&AAPCS, SELECTOR), ..Demand::default() };
    let mut budget = 0;
    for i in 0..MAX_CANDIDATES {
        let low = i as u64;
        demand.record(&AAPCS, Key { reg: SELECTOR, width: Width::B32, low, high: low + 1 }, 9, 0, &mut budget);
    }
    assert_eq!(demand.counts.len(), MAX_RANGE_CANDIDATES);
    assert_eq!(demand.keys().count(), MAX_RANGE_KEYS);
    for i in 0..MAX_CANDIDATES {
        demand.record(&AAPCS, Key::constant(SELECTOR, Width::B32, i as u64), 1, 0, &mut budget);
    }
    assert_eq!(demand.counts.len(), MAX_CANDIDATES + MAX_RANGE_CANDIDATES);
    assert_eq!(demand.keys().filter(|key| !key.is_range()).count(), MAX_KEYS);
}

#[test]
fn selected_addresses_refine_branchless_loads_and_stores() -> Result<(), String> {
    let f = parse("fn @fields() -> () {
entry:
    %base: bv32 = read_reg[0, bv32]
    %tag: bv32 = read_reg[1, bv32]
    %zero: bv1 = eq %tag, 0:bv32
    %first: bv32 = add %base, 4:bv32
    %second: bv32 = add %base, 8:bv32
    %address: bv32 = select %zero, %first, %second
    %value: bv32 = read_mem[bv32, le, align=4] %address
    %updated: bv32 = add %value, 1:bv32
    write_mem[bv32, le, align=4] %address, %updated
    ret
}")?;
    let context = RegisterContext { abi: &AAPCS, image: None };
    let range = Key { reg: SELECTOR, width: Width::B32, low: 1, high: 3 };
    let exact = Key::constant(SELECTOR, Width::B32, 0);
    let bodies = [
        f,
        parse(&caller(GETTER.pc, "write_reg[1, bv32] 0:bv32"))?,
        parse(&caller(GETTER.pc, "%x: bv32 = read_reg[2, bv32]\n%y: bv32 = and %x, 1:bv32\n%z: bv32 = add %y, 1:bv32\nwrite_reg[1, bv32] %z"))?,
        parse(&caller(GETTER.pc, ""))?,
    ];
    let addresses = BTreeMap::from([(GETTER, 0), (SELECTED, 1), (REFINED, 2), (UNKNOWN, 3)]);
    let mut catalogs = bodies.iter().map(|f| Catalog::inspect(f, &AAPCS)).collect::<Vec<_>>();
    let planned = plan(&mut catalogs, &addresses, &[vec![0], vec![1], vec![2], vec![3]], &[0, 1, 2, 3], &AAPCS,
        |i, catalog, masks, _| catalog.resolve(&bodies[i], context, masks).expect("same-catalog masks")).expect("matching layouts");
    let discovered = Key { high: 2, ..range };
    assert_eq!(planned[0].keys().collect::<Vec<_>>(), [exact, discovered]);
    let generic = context.analyze(&bodies[0], None, None)?;
    let unknown = context.analyze(&bodies[3], None, None)?;
    let keys = BTreeMap::from([(exact, ()), (range, ())]);
    assert_eq!(Key::select(&keys, &unknown, BlockId(0)), None);

    let f = &bodies[0];
    let mut provenance = Provenance::new();
    for (i, _) in f.blocks[0].insts.iter().enumerate() {
        provenance.insert(Site::Inst(BlockId(0), i), Arc::from([SourceInst {
            address: at(GETTER.pc + i as u64), bytes: Box::new([0]),
        }]));
    }
    let aliases = SelectUses::new(f);
    assert!(aliases.resolved(f, &generic, &generic).is_empty());
    for (key, selectors, old_arm, offset) in [(exact, 0..=0, 3, 4), (range, 1..=3, 4, 8)] {
        let guarded = context.analyze(f, Some(key), None)?;
        assert!(!discriminates(f, &generic, &guarded));
        let choices = aliases.resolved(f, &generic, &guarded);
        assert_eq!(choices.len(), 1);
        let slice = slice_impl(f, &guarded, &provenance, &choices, &BTreeMap::new()).ok_or("missing Select slice")?;
        verify(&slice.function).map_err(|error| error.to_string())?;
        let insts = slice.canonical_insts.as_ref().ok_or("missing instruction mapping")?;
        assert_eq!(insts[0], [0, 1, old_arm, 6, 7, 8]);
        assert_eq!(slice.provenance[&Site::Inst(BlockId(0), 3)], provenance[&Site::Inst(BlockId(0), 6)]);
        for selector in selectors {
            let mut reference = ram(&table(), selector);
            let mut actual = reference.clone();
            let changed = OBJECT as usize + offset as usize;
            let before = actual.bytes[changed];
            let expected = Executable::new(f)?.start(&[])?.run(&mut reference, 100)?;
            assert_eq!(Executable::new(&slice.function)?.start(&[])?.run(&mut actual, 100)?, expected);
            assert_eq!(actual.bytes, reference.bytes);
            assert_ne!(actual.bytes[changed], before);
        }
        let fields = aliases.argument_fields(f, &AAPCS, &generic, &choices);
        assert_eq!(fields.iter().map(|((_, field), _)| field.offset).collect::<Vec<_>>(), [offset, offset]);
    }
    Ok(())
}

#[test]
fn cosmetic_address_select_does_not_change_projected_fields_or_footprint() -> Result<(), String> {
    let f = parse("fn @cosmetic() -> () {
entry:
    %base: bv32 = read_reg[0, bv32]
    %tag: bv32 = read_reg[1, bv32]
    %zero: bv1 = eq %tag, 0:bv32
    %first: bv32 = add %base, 4:bv32
    %second: bv32 = sub %base, 0xfffffffc:bv32
    %address: bv32 = select %zero, %first, %second
    %value: bv32 = read_mem[bv32, le, align=4] %address
    write_reg[0, bv32] %value
    ret
}")?;
    let context = RegisterContext { abi: &AAPCS, image: None };
    let mut demand = Demand { interested: Catalog::inspect(&f, &AAPCS).interested(|_| 0), ..Demand::default() };
    let key = Key::constant(SELECTOR, Width::B32, 0);
    let mut budget = MAX_REQUESTERS;
    demand.record(&AAPCS, key, 1, 0, &mut budget);
    assert!(demand.requested());
    let fns = BTreeMap::from([(GETTER, f)]);
    let sources = BTreeMap::from([(GETTER, Provenance::new())]);
    let imports = BTreeMap::new();
    let mut times = AnalysisTimes::default();
    let mut counts = Counts::default();
    let mut exports = BTreeMap::new();
    let analysis = module::analyze_region(&fns, &AAPCS, MAX_SOLVE_NODES, &sources, None, module::Region {
        imports: &imports, wanted: &BTreeSet::from([GETTER]), exports: &mut exports, times: &mut times,
        frame_contract: Default::default(), guard: None, counts: &mut counts, code: None, footprint_only: false,
    }).map_err(|error| error.to_string())?;
    let f = &fns[&GETTER];
    let effects = crate::effects::summarize_variant(&fns, &analysis, &AAPCS, &BTreeMap::new(), None, &sources, Default::default())?;
    let work = Build {
        addr: GETTER, function: f, source: &sources[&GETTER], context, frame: &analysis.frames[&GETTER],
        private_stack_values: false, demand: &demand, imports: &imports, code: None,
    };
    let export = exports.get_mut(&GETTER).ok_or("missing generic type scheme")?;
    assert!(build(work, export, &mut times, &mut counts).is_empty());
    assert!(footprints(work, export, Footprints {
        imports: &BTreeMap::from([(GETTER, Arc::new(effects))]),
        variants: &BTreeMap::new(),
        limits: Default::default(),
    }, &mut times).is_empty());
    Ok(())
}

fn specialization_fixture(
    fns: &BTreeMap<Address, Function>, key: Key,
) -> Result<(crate::Analysis, Scheme, Demand), String> {
    let f = &fns[&GETTER];
    let mut demand = Demand { interested: Catalog::inspect(f, &AAPCS).interested(|_| 0), ..Demand::default() };
    demand.record(&AAPCS, key, 1, 0, &mut { MAX_REQUESTERS });
    assert!(demand.requested());
    let mut exports = BTreeMap::new();
    let analysis = module::analyze_region(fns, &AAPCS, MAX_SOLVE_NODES, &BTreeMap::new(), None, module::Region {
        imports: &BTreeMap::new(), wanted: &BTreeSet::from([GETTER]), exports: &mut exports, times: &mut AnalysisTimes::default(),
        frame_contract: Default::default(), guard: None, counts: &mut Counts::default(), code: None, footprint_only: false,
    }).map_err(|error| error.to_string())?;
    let export = exports.remove(&GETTER).ok_or("missing generic type scheme")?;
    Ok((analysis, export, demand))
}

#[test]
fn selected_field_already_present_without_the_excluded_field_is_not_a_type_refinement() -> Result<(), String> {
    let fns = BTreeMap::from([(GETTER, parse("fn @fields() -> () {
entry:
    %base: bv32 = read_reg[0, bv32]
    %tag: bv32 = read_reg[1, bv32]
    %zero: bv1 = eq %tag, 0:bv32
    %eight: bv32 = xor 9:bv32, 1:bv32
    %twelve: bv32 = xor 13:bv32, 1:bv32
    %first: bv32 = add %base, %eight
    %second: bv32 = add %base, %twelve
    %selected: bv32 = select %zero, %first, %second
    %from_selected: bv32 = read_mem[bv32, le, align=4] %selected
    %fixed: bv32 = add %base, 8:bv32
    %from_fixed: bv32 = read_mem[bv32, le, align=4] %fixed
    ret
}")?)]);
    let key = Key::constant(SELECTOR, Width::B32, 0);
    let (generic, mut export, demand) = specialization_fixture(&fns, key)?;
    let reg = RegId(0);
    let field = |offset| Field { offset, ..Field::observed(Width::B32, Endian::Little, AccessKind::Load) };
    let ty = &generic.types[generic.signatures[&GETTER].inputs[&reg].0];
    assert!(ty.field(&field(8)).is_some());
    assert!(ty.field(&field(12)).is_none());
    let context = RegisterContext { abi: &AAPCS, image: None };
    let f = &fns[&GETTER];
    let base = context.analyze(f, None, None)?;
    let guarded = context.analyze(f, Some(key), None)?;
    let uses = SelectUses::new(f);
    let choices = uses.resolved(f, &base, &guarded);
    assert_eq!(uses.argument_fields(f, &AAPCS, &base, &choices), BTreeSet::from([((reg, field(8)), (reg, field(12)))]));
    let work = Build {
        addr: GETTER, function: f, source: &Provenance::new(), context, frame: &generic.frames[&GETTER],
        private_stack_values: false, demand: &demand, imports: &BTreeMap::new(), code: None,
    };
    assert!(build(work, &mut export, &mut AnalysisTimes::default(), &mut Counts::default()).is_empty());
    Ok(())
}

#[test]
fn a_cosmetic_select_does_not_hide_an_independent_range_refinement() -> Result<(), String> {
    let fns = BTreeMap::from([(GETTER, parse("fn @lookup() -> () {
entry:
    %tag: bv32 = read_reg[1, bv32]
    %small: bv1 = ule %tag, 3:bv32
    %left: bv32 = xor 4096:bv32, 0:bv32
    %right: bv32 = or 4096:bv32, 0:bv32
    %fixed: bv32 = select %small, %left, %right
    %byte: bv8 = read_mem[bv8, le, align=1] %fixed
    %index: bv32 = and %tag, 7:bv32
    %scaled: bv32 = shl %index, 2:bv32
    %element: bv32 = add %scaled, 8192:bv32
    write_mem[bv8, le, align=1] %element, %byte
    ret
}")?)]);
    let key = Key { reg: SELECTOR, width: Width::B32, low: 0, high: 3 };
    let (generic, export, demand) = specialization_fixture(&fns, key)?;
    let summary = crate::effects::summarize_variant(
        &fns, &generic, &AAPCS, &BTreeMap::new(), None, &BTreeMap::new(), Default::default(),
    )?;
    let bounds = |summary: &crate::effects::Effects| {
        assert!(!summary.unknown_memory_write);
        summary.memory_writes.iter().map(|region| region.stride.and_then(|stride| stride.index_bounds)).collect::<Vec<_>>()
    };
    assert_eq!(bounds(&summary), [Some((0, 7))]);
    let context = RegisterContext { abi: &AAPCS, image: None };
    let work = Build {
        addr: GETTER, function: &fns[&GETTER], source: &Provenance::new(), context, frame: &generic.frames[&GETTER],
        private_stack_values: false, demand: &demand, imports: &BTreeMap::new(), code: None,
    };
    let variants = footprints(work, &export, Footprints {
        imports: &BTreeMap::from([(GETTER, Arc::new(summary))]),
        variants: &BTreeMap::new(), limits: Default::default(),
    }, &mut AnalysisTimes::default());
    assert_eq!(bounds(variants.get(&key).ok_or("missing range footprint")?), [Some((0, 3))]);
    Ok(())
}

#[test]
fn resolving_a_selected_call_does_not_remove_an_eager_load() -> Result<(), String> {
    let f = parse("fn @call() -> () {
entry:
    %tag: bv32 = read_reg[1, bv32]
    %zero: bv1 = eq %tag, 0:bv32
    %load: bv32 = read_mem[bv32, le, align=4] 4096:bv32
    %dead: bv32 = add %load, 4:bv32
    %context: bv32 = select %zero, 0:bv32, 1:bv32
    %target: bv32 = select %zero, 4096:bv32, %dead
    call %context, %target, done
done:
    ret
}")?;
    let context = RegisterContext { abi: &AAPCS, image: None };
    let base = context.analyze(&f, None, None)?;
    let guarded = context.analyze(&f, Some(Key::constant(SELECTOR, Width::B32, 0)), None)?;
    let uses = SelectUses::new(&f);
    let choices = uses.resolved(&f, &base, &guarded);
    assert_eq!(choices.len(), 2);
    assert!(uses.direct_calls(&f, &base, &guarded, &choices, |_| false).is_empty());
    let direct = uses.direct_calls(&f, &base, &guarded, &choices, |address| address == GETTER);
    assert_eq!(direct.len(), 1);
    let slice = slice_impl(&f, &guarded, &Provenance::new(), &choices, &direct).ok_or("missing Select slice")?;
    verify(&slice.function).map_err(|error| error.to_string())?;
    let block = &slice.function.blocks[0];
    assert_eq!(destination(&block.term), Some(GETTER));
    assert!(block.insts.iter().any(|inst| matches!(inst.op, Op::ReadMem(_))));
    assert!(!block.insts.iter().any(|inst| inst.op.is_total_pure()));
    Ok(())
}

#[test]
fn resolving_a_selected_call_through_an_extract_cast_and_alignment_mask() -> Result<(), String> {
    let f = parse("fn @call() -> () {
entry:
    %tag: bv32 = read_reg[1, bv32]
    %zero: bv1 = eq %tag, 0:bv32
    %pointer: bv32 = select %zero, 4096:bv32, 8193:bv32
    %mode: bv1 = extract[0, bv1] %pointer
    %context: bv32 = zext[bv32] %mode
    %target: bv32 = and %pointer, 0xfffffffe:bv32
    call %context, %target, done
done:
    ret
}")?;
    let context = RegisterContext { abi: &AAPCS, image: None };
    let base = context.analyze(&f, None, None)?;
    let guarded = context.analyze(&f, Some(Key::constant(SELECTOR, Width::B32, 0)), None)?;
    let uses = SelectUses::new(&f);
    let choices = uses.resolved(&f, &base, &guarded);
    assert!(uses.direct_calls(&f, &base, &guarded, &choices, |_| false).is_empty());
    let direct = uses.direct_calls(&f, &base, &guarded, &choices, |address| address == GETTER);
    let slice = slice_impl(&f, &guarded, &Provenance::new(), &choices, &direct).ok_or("missing Select slice")?;
    assert_eq!(destination(&slice.function.blocks[0].term), Some(GETTER));
    Ok(())
}

#[test]
fn resolving_a_selected_call_through_a_block_parameter() -> Result<(), String> {
    let f = parse("fn @call(%route: bv1) -> () {
entry:
    %tag: bv32 = read_reg[1, bv32]
    %zero: bv1 = eq %tag, 0:bv32
    %selected: bv32 = select %zero, 4096:bv32, 8193:bv32
    br_if %route, join(%selected), join(4096:bv32)
join(%pointer: bv32):
    %mode: bv1 = extract[0, bv1] %pointer
    %context: bv32 = zext[bv32] %mode
    %target: bv32 = and %pointer, 0xfffffffe:bv32
    call %context, %target, done
done:
    ret
}")?;
    let context = RegisterContext { abi: &AAPCS, image: None };
    let base = context.analyze(&f, None, None)?;
    let guarded = context.analyze(&f, Some(Key::constant(SELECTOR, Width::B32, 0)), None)?;
    let uses = SelectUses::new(&f);
    let choices = uses.resolved(&f, &base, &guarded);
    assert!(uses.direct_calls(&f, &base, &guarded, &choices, |_| false).is_empty());
    let direct = uses.direct_calls(&f, &base, &guarded, &choices, |address| address == GETTER);
    let slice = slice_impl(&f, &guarded, &Provenance::new(), &choices, &direct).ok_or("missing Select slice")?;
    verify(&slice.function).map_err(|error| error.to_string())?;
    let call = slice.function.blocks.iter().find(|block| matches!(block.term, Term::Call { .. }))
        .ok_or("missing sliced call")?;
    assert_eq!(destination(&call.term), Some(GETTER));
    Ok(())
}
