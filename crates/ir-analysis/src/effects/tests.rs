use super::address::{Link, MAX_LOAD_DEPTH, MemoryRegion, RegionBase, Slot, SlotBase, Stride};
use super::coalesce::{absorb, coalesce, extent, insert_bounded, insert_region};
use super::origin::{Location, MAX_BOUNDED_SPAN, Origins, mask};
use super::summary::{
    CauseSet, Effects, FixedReturnCoverage, LeafAccess, ParameterAccess,
    PROPAGATED_PARAMETER_ACCESSES, PROPAGATED_REGIONS, UnknownCause,
};
use crate::globals::CellKey;
use crate::stride::AddressArithmetic;
use crate::value::AbsVal;
use ir_core::ast::{ContextId, RegId, Width};
use ir_core::provenance::Address;
use std::collections::{BTreeMap, BTreeSet};

#[test]
fn effects_exhaustion_is_distinct_from_invalid_analysis() -> Result<(), String> {
    use super::{Budget, SummaryError};
    let mut budget = Budget(2);
    budget.spend(2)?;
    assert_eq!(budget.spend(1), Err(SummaryError::BudgetExceeded));
    assert_eq!(SummaryError::BudgetExceeded.to_string(), "effect summary work budget exceeded");

    let entry = Address { context: ContextId(0), pc: 0 };
    let bodies = BTreeMap::from([(entry, ir_core::text::parse("fn @f() -> () { entry: ret }")?)]);
    let abi = &arch_common::abi::SYSV;
    let mut analysis = crate::analyze(&bodies, abi)?;
    analysis.ranges.remove(&entry);
    assert!(matches!(super::summarize(&bodies, &analysis, abi), Err(SummaryError::Invalid(_))));
    Ok(())
}

#[test]
fn a_branch_refined_machine_call_cannot_resolve_to_a_detached_body() -> Result<(), String> {
    use ir_core::text::parse;
    let entry = Address { context: ContextId(0), pc: 0x4000 };
    let detached = Address { pc: u64::MAX, ..entry };
    let caller = parse("fn @caller(%target:bv64) -> () {
        bb0:
          %eq:bv1 = eq %target, 0xffffffffffffffff:bv64
          br_if %eq, bb1, bb2
        bb1:
          call 0:bv32, %target, bb2
        bb2:
          ret
    }")?;
    let leaf = parse("fn @residual() -> () {
        bb0:
          ret
    }")?;
    let functions = BTreeMap::from([(entry, caller), (detached, leaf)]);
    let analysis = crate::analyze(&functions, &arch_common::abi::SYSV)?;
    let results = super::summarize_detached(&functions, &analysis, &arch_common::abi::SYSV, ir_core::MemoryContract::Normal, detached)?;
    assert!(results[&entry].direct_callees.contains(&detached), "the branch must refine the machine target");
    assert!(results[&entry].unknown_call);
    assert!(!results[&detached].unknown_call);
    Ok(())
}

#[test]
fn bounded_sum_keeps_the_native_congruence_and_hull() {
    let anchor = Location::new(RegionBase::Register(RegId(0)), Width::B32).shift(-32);
    let rows = Location { step: 12, bounds: Some((1, 3)), ..anchor };
    let cols = Location { step: 8, bounds: Some((2, 4)), ..Location::new(RegionBase::Global(4), Width::B32) };
    let expected = Location { step: 4, bounds: Some((0, 10)), ..anchor.shift(32) };
    assert_eq!(rows.sum(cols), Some(expected));
    assert_eq!(cols.sum(rows), Some(expected));
    assert_eq!(anchor.sum(cols), Some(Location { base: anchor.base, offset: -28, ..cols }));
    assert_eq!(rows.sum(Location { bounds: None, ..cols }).map(|loc| loc.bounds), Some(None));
    // Scaling by -1 flips the step's direction; its discarded bounds
    // must not be reconstructed by summing it with a bounded term.
    let reversed = cols.scale(u64::MAX).expect("native scaling");
    assert_eq!(rows.sum(reversed).map(|loc| loc.bounds), Some(None));

    let before_wrap = Location { step: 8, bounds: Some((0, 2)), ..Location::new(RegionBase::Global(0xf0), Width::B8) };
    let delta = Location { step: 4, bounds: Some((0, 1)), ..Location::new(RegionBase::Global(0), Width::B8) };
    assert_eq!(before_wrap.sum(delta).map(|loc| loc.bounds), Some(None));
    assert_eq!(before_wrap.shift(-8).sum(delta).map(|loc| loc.bounds), Some(Some((0, 5))));
    let carry = Location { step: 4, bounds: Some((0, MAX_BOUNDED_SPAN)), ..Location::new(RegionBase::Global(0), Width::B32) };
    assert_eq!(rows.sum(carry).map(|loc| loc.bounds), Some(None));
    let extended = before_wrap.sign_extend(Width::B32).expect("wider word");
    assert!(extended.sum(cols).is_none());
    assert!(extended.sum(Location::new(RegionBase::Global(1), Width::B32)).is_some());
}

#[test]
fn bounded_range_handles_subtraction_without_crossing_the_word() {
    let base = Location::new(RegionBase::Global(128), Width::B8);
    let rows = Location { step: 12, bounds: Some((1, 3)), ..base };
    let constant = |n| AbsVal::constant(Width::B8, n);
    let cols = constant(8).join(constant(24));
    assert_eq!(rows.plus_range(cols, false), Some(Location { step: 4, bounds: Some((0, 10)), ..base.shift(20) }));
    assert_eq!(rows.plus_range(cols, true), Some(Location { step: 4, bounds: Some((0, 10)), ..base.shift(-12) }));
    let signed = constant(248).join(constant(8));
    assert_eq!(base.plus_range(signed, false), Some(Location { step: 8, bounds: Some((0, 2)), ..base.shift(-8) }));
    assert!(base.shift(120).plus_range(constant(0).join(constant(8)), false).is_none());
    assert!(base.shift(-120).plus_range(constant(4).join(constant(12)), true).is_none());
    assert!(Location { bounds: None, ..rows }.plus_range(cols, false).is_none());
    assert!(base.plus_range(AbsVal::top(Width::B8), false).is_none());
    let extended = rows.sign_extend(Width::B32).expect("wider word");
    assert!(extended.plus_range(AbsVal::constant(Width::B32, 4), false).is_none());
}

#[test]
fn origin_overflow_keeps_nearby_relative_offsets_bounded() {
    let base = Location::new(RegionBase::Register(RegId(0)), Width::B32);
    let null = Location::new(RegionBase::Global(0), Width::B32);
    let fields = [base.shift(16), base.shift(28), base.shift(40), base.shift(52)];
    for choices in [[null, fields[0], fields[1], fields[2], fields[3]],
        [fields[3], fields[2], fields[1], fields[0], null]]
    {
        let joined = Origins::collect(choices.into_iter().map(Ok)).expect("same base fits one hull");
        let hull = Location { step: 12, bounds: Some((0, 3)), ..fields[0] };
        assert_eq!(joined, Origins::collect([Ok(null), Ok(hull)].into_iter()).expect("two distinct origins"));
    }
    let unbounded = Location { step: 12, ..base };
    assert!(base.finite_relative_hull(unbounded).is_none());
    assert!(base.finite_relative_hull(base.shift(MAX_BOUNDED_SPAN as i64 + 1)).is_none());
    assert!(null.finite_relative_hull(null.shift(4)).is_none());
    let narrow = Location::new(base.base, Width::B8);
    assert!(narrow.shift(-128).finite_relative_hull(narrow.shift(127)).is_none());
}

#[test]
fn identical_loads_stay_exact_until_a_loop_join_or_the_depth_limit() {
    let root = RegionBase::Register(RegId(0));
    let location = |base| Location::new(base, Width::B32);
    let load = |base, offset| RegionBase::loaded_at(location(base).shift(offset).access(Width::B32));
    // A table of tables read straight through: two loads, not one or more.
    let once = load(root, 4).expect("one load");
    let twice = load(once, 4).expect("two loads");
    let RegionBase::LoadedFrom(chain) = twice else { panic!("{twice:?}") };
    assert_eq!(chain.loads(), 2);
    assert!(chain.links().iter().all(|link| !link.repeated), "{chain:?}");

    // Past the depth limit the same displacement again becomes a + link
    // rather than no place at all; another one ends the chain.
    let thrice = load(twice, 4).expect("three loads");
    let step = location(thrice).shift(4).access(Width::B32);
    assert!(!RegionBase::past_depth(step));
    let repeated = RegionBase::loaded_at(step).expect("same link at cap");
    let RegionBase::LoadedFrom(slot) = repeated else { panic!("{repeated:?}") };
    assert!(slot.last().repeated);
    assert_eq!(slot.loads(), MAX_LOAD_DEPTH);
    assert_eq!(RegionBase::loaded_at(MemoryRegion { base: repeated, ..step }), Some(repeated));
    // Another displacement makes room by giving up the run's count.
    let Some(RegionBase::LoadedFrom(compressed)) = RegionBase::loaded_at(MemoryRegion { offset: 8, ..step }) else {
        panic!("room after compressing the run")
    };
    assert_eq!(compressed.links().iter().map(|link| (link.offset, link.repeated)).collect::<Vec<_>>(), [(4, true), (8, false)]);
    // A chain of distinct links has no run to give up.
    let mut distinct = root;
    for n in 1..=MAX_LOAD_DEPTH {
        distinct = load(distinct, 4 * n as i64).expect("within cap");
    }
    let step = location(distinct).shift(4 * MAX_LOAD_DEPTH as i64).access(Width::B32);
    assert!(!RegionBase::past_depth(step));
    for different in [
        MemoryRegion { offset: 0, ..step },
        MemoryRegion { width: Width::B16, ..step },
        MemoryRegion { address_width: Width::B64, ..step },
        MemoryRegion { arithmetic: AddressArithmetic::SignExtended { word: Width::B16, outer_offset: 0 }, ..step },
        MemoryRegion { stride: Some(Stride { step: 4, index_bounds: None }), ..step },
    ] {
        assert!(RegionBase::past_depth(different));
        assert_eq!(RegionBase::loaded_at(different), None);
    }

    // Where a loop comes back, the run it took once more becomes a +,
    // which then holds every fixed count; without a loop they stay apart.
    let RegionBase::LoadedFrom(one) = once else { panic!("{once:?}") };
    let plus = RegionBase::LoadedFrom(Slot::new(one.base, &[Link { repeated: true, ..one.last() }]).expect("one + link"));
    let head = Origins::from(location(root)).with(location(once), true).expect("two distinct origins");
    let widened = head.with(location(twice), true).expect("the + holds both");
    assert_eq!(widened.as_slice(), &[location(root), location(plus)]);
    for held in [once, twice, thrice, repeated] {
        assert_eq!(widened.with(location(held), false), Ok(widened), "{held:?}");
    }
    assert_eq!(head.with(location(twice), false).map(|set| set.len), Ok(3));
}

#[test]
fn chains_hold_and_widen_by_runs_of_one_operation() {
    let x = Link { offset: 4, arithmetic: AddressArithmetic::Native, address: Width::B32, width: Width::B32, step: 0, repeated: false };
    let y = Link { offset: 8, ..x };
    let plus = Link { repeated: true, ..x };
    let chain = |links: &[Link]| Slot::new(SlotBase::Register(RegId(0)), links).expect("bounded chain");
    assert!(chain(&[plus]).contains(chain(&[x, x])));
    assert!(chain(&[x, plus]).contains(chain(&[x, x, x])));
    assert!(chain(&[x, plus]).contains(chain(&[plus, x])), "both spell two or more");
    assert!(!chain(&[x, plus]).contains(chain(&[x])));
    assert!(!chain(&[x, x]).contains(chain(&[plus])));
    assert!(!chain(&[plus]).contains(chain(&[x, y])));
    assert!(!chain(&[plus, y]).contains(chain(&[y, x])));

    assert_eq!(chain(&[y, x]).widen(chain(&[y, x, x])), Some(chain(&[y, plus])));
    assert_eq!(chain(&[x, y]).widen(chain(&[x, x, y])), Some(chain(&[plus, y])));
    assert_eq!(chain(&[x, x]).widen(chain(&[x, x, plus])), Some(chain(&[x, plus])));
    assert_eq!(chain(&[x, x]).widen(chain(&[x, x])), Some(chain(&[x, x])));
    assert_eq!(chain(&[x]).widen(chain(&[y])), None);
    assert_eq!(chain(&[x]).widen(chain(&[x, y])), None);
    let other_root = Slot::new(SlotBase::Register(RegId(1)), &[x, x]).expect("bounded chain");
    assert_eq!(chain(&[x]).widen(other_root), None);

    // Out of room, runs give up their counts before the chain ends.
    let z = Link { offset: 12, ..x };
    assert_eq!(chain(&[x, x, y]).append(z), Some(chain(&[plus, y, z])));
    assert_eq!(chain(&[x, x, y]).append(y), Some(chain(&[x, x, Link { repeated: true, ..y }])));
    assert_eq!(chain(&[x, y, z]).append(x), None);
    assert_eq!(chain(&[x, x]).append(y), Some(chain(&[x, x, y])), "room left: exact");
}

#[test]
fn rebasing_only_the_first_load_keeps_the_plus_or_fails_closed() {
    let reg = SlotBase::Register(RegId(0));
    let location = |base| Location::new(base, Width::B32);
    let link = Link { offset: 4, arithmetic: AddressArithmetic::Native, address: Width::B32, width: Width::B32, step: 0, repeated: true };
    let chain = |base, links: &[Link]| RegionBase::LoadedFrom(Slot::new(base, links).expect("bounded slot"));
    let region = location(chain(reg, &[link])).shift(12).access(Width::B16);
    let global = location(RegionBase::Global(0x1000));
    assert_eq!(region.at(global), Some(MemoryRegion { base: chain(SlotBase::Global(0x1000), &[link]), ..region }));
    let forwarded = location(RegionBase::Register(RegId(1)));
    assert_eq!(region.at(forwarded), Some(MemoryRegion { base: chain(SlotBase::Register(RegId(1)), &[link]), ..region }));
    assert_eq!(region.at(forwarded.shift(8)), None);
    assert_eq!(region.at(global.shift(1)), None, "do not collapse an unaligned first load into a raw cell");
    let root_cell = CellKey { address: 0x2000, width: Width::B32 };
    assert_eq!(region.at(location(RegionBase::Loaded(root_cell))),
        Some(MemoryRegion { base: chain(SlotBase::Cell(root_cell), &[link]), ..region }));

    // An unbounded strided link is unchanged by a congruent displacement.
    let stride = Link { step: 4, ..link };
    let strided = MemoryRegion { base: chain(reg, &[stride]), ..region };
    assert_eq!(strided.at(forwarded.shift(8)),
        Some(MemoryRegion { base: chain(SlotBase::Register(RegId(1)), &[stride]), ..strided }));
    assert_eq!(strided.at(forwarded.shift(2)), None);

    // A non-repeated first link can move without moving a later + link.
    let prefix = Link { offset: 8, repeated: false, ..link };
    let after_prefix = MemoryRegion { base: chain(reg, &[prefix, link]), ..region };
    let cell = SlotBase::Cell(CellKey { address: 0x1008, width: Width::B32 });
    assert_eq!(after_prefix.at(global), Some(MemoryRegion { base: chain(cell, &[link]), ..region }));
    // Composing two one-load summaries is exact, not a local backedge widening.
    let once = Link { repeated: false, ..link };
    let inner = location(chain(reg, &[once]));
    assert_eq!(inner.access(Width::B32).at(inner).map(|placed| placed.base), Some(chain(reg, &[once, once])));
}

fn access(n: u64) -> ParameterAccess {
    ParameterAccess {
        terminal: None,
        region: Location::new(RegionBase::Register(RegId(0)), Width::B32)
            .shift(i64::try_from(n).expect("small offset")).region(Width::B32, None),
        leaf: LeafAccess {
            field: Some((0, n as i64)),
            function: Address { context: ContextId(0), pc: 0x1000 },
            site: (0, 0),
            source: None,
            width: Width::B32,
            write: false,
        },
    }
}

#[test]
fn imported_parameter_accesses_are_capped_by_distance_then_order() {
    let path = |hops| vec![(access(0).leaf.function, ir_core::ast::BlockId(0)); hops].into_boxed_slice();
    let total = PROPAGATED_PARAMETER_ACCESSES as u64 + 40;
    // Distances descend with the key, so key order alone would keep the farthest.
    let accesses: BTreeMap<_, _> = (0..total)
        .map(|n| (access(n), path(((total - 1 - n) % 8) as usize)))
        .collect();
    let effects = Effects { parameter_accesses: accesses.clone(), ..Effects::default() };
    let imported = effects.for_import();
    assert_eq!(imported.parameter_accesses.len(), PROPAGATED_PARAMETER_ACCESSES);
    assert!(!imported.unknown_memory_read && !imported.unknown_memory_write);
    assert!(imported.parameter_accesses_truncated, "the export cap omits witnesses");
    let worst_kept = imported.parameter_accesses.values().map(|p| p.len()).max().expect("nonempty");
    for (access, path) in &accesses {
        if path.len() < worst_kept {
            assert_eq!(imported.parameter_accesses.get(access), Some(path), "closer witness dropped");
        }
    }
    // Deterministic and idempotent on an already bounded summary.
    let again = Effects { parameter_accesses: accesses, ..Effects::default() }.for_import();
    assert_eq!(again.parameter_accesses, imported.parameter_accesses);
    let small: BTreeMap<_, _> = (0..4).map(|n| (access(n), path(3))).collect();
    let kept = Effects { parameter_accesses: small.clone(), ..Effects::default() }.for_import();
    assert_eq!(kept.parameter_accesses, small);
    assert!(!kept.parameter_accesses_truncated);
}

/// Every address a region may touch, for a small one: each byte of
/// each element, modulo the address width.
fn bytes(region: &MemoryRegion) -> BTreeSet<(Option<RegionBase>, u64)> {
    let modulus = mask(region.address_width);
    let (key, anchor) = match region.base {
        RegionBase::Global(address) => (None, address.wrapping_add(region.offset as u64)),
        base @ (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_)) =>
            (Some(base), region.offset as u64),
    };
    let indexes: Vec<i64> = match region.stride {
        None => vec![0],
        Some(Stride { step, index_bounds: Some((low, high)) }) => (low..=high).map(|i| step * i as i64).collect(),
        Some(Stride { index_bounds: None, .. }) => panic!("unbounded region"),
    };
    let width = u64::from(region.width.bits().div_ceil(8));
    indexes.into_iter().flat_map(|at| (0..width).map(move |byte| (key, anchor.wrapping_add(at as u64).wrapping_add(byte) & modulus)))
        .collect()
}

fn covered(regions: &BTreeSet<MemoryRegion>) -> BTreeSet<(Option<RegionBase>, u64)> {
    regions.iter().flat_map(bytes).collect()
}

/// Each element's start (modulo the address width) and width in bytes:
/// an access is held by an element at its start at least as wide, even
/// where its bytes pass the top of the address space.
fn elements(region: &MemoryRegion) -> Vec<(Option<RegionBase>, u64, u64)> {
    let width = u64::from(region.width.bits().div_ceil(8));
    let single = MemoryRegion { width: Width::B8, ..*region };
    // A one-byte region's bytes are its element starts.
    bytes(&single).into_iter().map(|(key, start)| (key, start, width)).collect()
}

/// Whether `regions` hold every element of each of `of`.
fn holds_elements<'a>(regions: &BTreeSet<MemoryRegion>, of: impl IntoIterator<Item = &'a MemoryRegion>) -> bool {
    let mut held = BTreeMap::new();
    for (key, start, width) in regions.iter().flat_map(elements) {
        let widest = held.entry((key, start)).or_insert(width);
        *widest = (*widest).max(width);
    }
    of.into_iter().flat_map(elements).all(|(key, start, width)| held.get(&(key, start)).is_some_and(|&w| w >= width))
}

/// Round 16: merged hulls hold every byte of what they replace, fit the
/// limit, and never merge across the top of a global address space;
/// absorbing a covered region changes nothing.
#[test]
fn coalesced_hulls_hold_every_byte_they_replace() {
    let mut seed = 0x1234_5678_9abc_def1u64;
    let mut next = |n: u64| { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; seed % n };
    let widths = [Width::B8, Width::B16, Width::B32, Width::B64];
    let mut merged_rounds = 0;
    for round in 0..64 {
        let address_width = if round % 2 == 0 { Width::B32 } else { Width::B64 };
        let mut regions = BTreeSet::new();
        for _ in 0..(40 + next(80)) {
            let base = match next(3) {
                0 => RegionBase::Global(0x0200_0000 + next(0x3000)),
                1 => RegionBase::Register(RegId(next(2) as u16)),
                _ => RegionBase::Global(mask(address_width) - next(6)),
            };
            let stride = (next(3) == 0).then(|| {
                let step = [1, -2, 4, 12][next(4) as usize];
                let low = next(4);
                Stride { step, index_bounds: Some((low, low + next(6))) }
            });
            regions.insert(MemoryRegion {
                base, offset: next(64) as i64 - 32, arithmetic: AddressArithmetic::Native,
                address_width, width: widths[next(4) as usize], stride,
            });
        }
        let limit = 8 + next(24) as usize;
        let before = covered(&regions);
        if let Some(merged) = coalesce(&regions, limit) {
            merged_rounds += 1;
            assert!(merged.len() <= limit, "round {round}: {} regions over {limit}", merged.len());
            assert!(before.is_subset(&covered(&merged)), "round {round}: a hull lost a byte");
            assert!(holds_elements(&merged, &regions), "round {round}: a hull lost an element");
            for region in &merged {
                if let RegionBase::Global(address) = region.base && region.stride.is_some() && !regions.contains(region) {
                    // A hull never wraps past the top of the address space.
                    let last = region.stride.and_then(|s| s.index_bounds).map_or(0, |(_, high)| high);
                    assert!(address.checked_add(last).is_some_and(|end| end <= mask(address_width)), "round {round}: wrapped hull");
                }
            }
        }
        let mut absorbed = regions.clone();
        for region in regions.iter().copied().take(12) {
            assert_eq!(absorb(&mut absorbed, region), extent(&region).map(|_| false), "round {round}: a held region changed the set");
        }
        // A new region past the limit is held, merged, or the effect is unknown.
        for &region in regions.iter().take(6) {
            let shifted = MemoryRegion { offset: region.offset.wrapping_add(1 + next(5) as i64), ..region };
            let (mut full, mut unknown, mut causes) = (regions.clone(), false, CauseSet::default());
            let limit = full.len();
            insert_bounded(&mut full, &mut unknown, &mut causes, Some(shifted), (limit, true), UnknownCause::CalleeRebase);
            let after = covered(&full);
            assert!(full.len() <= limit && before.is_subset(&after), "round {round}: absorbing lost a byte");
            assert!(unknown || bytes(&shifted).is_subset(&after) && holds_elements(&full, [&shifted]), "round {round}: {shifted:?} neither held nor unknown");
            assert!(holds_elements(&full, &regions), "round {round}: absorbing lost an element");
        }
    }
    assert!(merged_rounds >= 16, "only {merged_rounds} rounds merged");
    // A region that would wrap has no extent and merges with nothing.
    let top = MemoryRegion { base: RegionBase::Global(0xffff_fffe), offset: 0, arithmetic: AddressArithmetic::Native,
        address_width: Width::B32, width: Width::B32, stride: None };
    assert!(extent(&top).is_none());
}

/// The link-mode coverage a caller imports includes an export cut.
#[test]
fn link_mode_coverage_counts_the_export_cut() {
    let write = |n: u64| MemoryRegion { base: RegionBase::Global(0x0200_0000 + n * 0x2_0000), offset: 0,
        arithmetic: AddressArithmetic::Native, address_width: Width::B32, width: Width::B8, stride: None };
    let fixed = Some(FixedReturnCoverage { bit: true, bounded: Some((false, false, false)) });
    let near = Effects { fixed_return: fixed, memory_writes: (0..4).map(write).collect(), ..Effects::default() };
    assert_eq!(near.link_mode_coverage(), Some((true, (false, false, false))));
    let far = Effects { fixed_return: fixed, memory_writes: (0..=PROPAGATED_REGIONS as u64).map(write).collect(), ..Effects::default() };
    assert_eq!(far.link_mode_coverage(), Some((true, (false, false, true))));
    assert_eq!(far.clone().for_import().link_mode_coverage(), far.link_mode_coverage());
}

/// An overflowing import merges into its nearest region instead of
/// making the effect unknown; a far one still overflows.
#[test]
fn an_overflowing_region_merges_into_its_neighbor() {
    let at = |address: u64| MemoryRegion { base: RegionBase::Global(address), offset: 0, arithmetic: AddressArithmetic::Native,
        address_width: Width::B32, width: Width::B16, stride: None };
    let mut regions = BTreeSet::from([at(0x0200_0000), at(0x0300_0000)]);
    let (mut unknown, mut causes) = (false, CauseSet::default());
    assert!(insert_bounded(&mut regions, &mut unknown, &mut causes, Some(at(0x0200_0010)), (2, true), UnknownCause::CalleeRebase));
    assert!(!unknown && regions.len() == 2);
    assert!(covered(&regions).is_superset(&bytes(&at(0x0200_0010))) && covered(&regions).is_superset(&bytes(&at(0x0200_0000))));
    // Held already: nothing changes.
    assert!(!insert_bounded(&mut regions, &mut unknown, &mut causes, Some(at(0x0200_0008)), (2, true), UnknownCause::CalleeRebase));
    // Past the span cap of every neighbor: unknown, as before.
    assert!(insert_bounded(&mut regions, &mut unknown, &mut causes, Some(at(0x0400_0000)), (2, true), UnknownCause::CalleeRebase));
    assert!(unknown && causes.contains(UnknownCause::RegionLimit));
    // A hull keeps its widest member's width: a word near the top of the
    // address space keeps its bytes past the top once rebased there.
    let word = |offset| MemoryRegion { base: RegionBase::Register(RegId(0)), offset, arithmetic: AddressArithmetic::Native,
        address_width: Width::B32, width: Width::B32, stride: None };
    let merged = coalesce(&BTreeSet::from([word(0), word(8)]), 1).expect("one hull");
    assert_eq!(merged.iter().map(|r| (r.width, r.stride)).collect::<Vec<_>>(),
        [(Width::B32, Some(Stride { step: 1, index_bounds: Some((0, 8)) }))]);
    // A sparse element sequence does not hold the bytes between its elements.
    let sparse = MemoryRegion { width: Width::B8, stride: Some(Stride { step: 4, index_bounds: Some((0, 1)) }), ..at(0x0500_0000) };
    let mut gapped = BTreeSet::from([sparse, at(0x0300_0000)]);
    let (mut unknown, mut causes) = (false, CauseSet::default());
    let between = MemoryRegion { width: Width::B8, ..at(0x0500_0002) };
    assert!(insert_bounded(&mut gapped, &mut unknown, &mut causes, Some(between), (2, true), UnknownCause::CalleeRebase));
    assert!(unknown || covered(&gapped).is_superset(&bytes(&between)));
    // Bounded indices spanning more than a hull may are left as they are, without overflow.
    let wide = |step| MemoryRegion { base: RegionBase::Register(RegId(0)), offset: 0, arithmetic: AddressArithmetic::Native,
        address_width: Width::B64, width: Width::B8, stride: Some(Stride { step, index_bounds: Some((1 << 63, u64::MAX)) }) };
    assert!(extent(&wide(i64::MIN)).is_none() && extent(&wide(1 << 62)).is_none());
    // Two one-element regions far apart on one base compare without overflow.
    let far = |step| MemoryRegion { stride: Some(Stride { step, index_bounds: Some((u64::MAX, u64::MAX)) }), ..wide(step) };
    let mut apart = BTreeSet::from([far(i64::MIN)]);
    assert_eq!(absorb(&mut apart, far(1 << 62)), None);
    let mut huge = BTreeSet::from([wide(i64::MIN), wide(1 << 62)]);
    assert_eq!(absorb(&mut huge, wide(3)), None);
    assert_eq!(coalesce(&huge, 1), None);
    // Without merging, the limit makes the effect unknown at once.
    let (mut unknown, mut causes) = (false, CauseSet::default());
    let mut strict = BTreeSet::from([at(0x0200_0000), at(0x0300_0000)]);
    assert!(insert_region(&mut strict, &mut unknown, &mut causes, Some(at(0x0200_0010)), 2, UnknownCause::CalleeRebase));
    assert!(unknown);
}

fn analyze_fixture(
    functions: &BTreeMap<Address, ir_core::ast::Function>,
    abi: &arch_common::Abi<'_>,
    imports: &BTreeMap<Address, crate::module::Scheme>,
    declared: Option<Address>,
) -> Result<(crate::Analysis, BTreeMap<Address, crate::module::Scheme>), String> {
    let mut exports = BTreeMap::new();
    let code = crate::extract::CodeFacts {
        value: &|_| false, dead: &|_, _| false, declared_body: &|a| declared == Some(a),
        depends_on_declarations: &|_| declared.is_some(), bounded_returns: None,
    };
    let analysis = crate::module::analyze_region(functions, abi, 10_000, &BTreeMap::new(), None, crate::module::Region {
        imports, wanted: &functions.keys().copied().collect(), exports: &mut exports, code: Some(&code),
        times: &mut Default::default(), frame_contract: Default::default(), guard: None,
        counts: &mut Default::default(), footprint_only: false,
    }).map_err(|error| error.to_string())?;
    Ok((analysis, exports))
}

fn fixture_address(pc: u64) -> Address { Address { context: ContextId(0), pc } }

#[test]
fn exhaustive_trampoline_calls_compose_register_flow() -> Result<(), String> {
    use super::{Transfers, summarize::summarize_impl};
    use ir_core::{MemoryContract, ast::BlockId, text::parse};
    use std::sync::Arc;

    let abi = &arch_common::abi::AAPCS;
    let pc = abi.program_counter.expect("ABI program counter");
    let [caller, trampoline, first, second] = [4096, 8192, 12288, 16384].map(fixture_address);
    let mut functions = BTreeMap::from([
        (caller, parse("fn @caller(%pick: bv1) -> bv32 {
            entry: %target: bv32 = select %pick, 12288:bv32, 16384:bv32
                write_reg[3, bv32] %target
                write_reg[2, bv32] 17:bv32
                call 0:bv32, 8192:bv32, done
            done: %v: bv32 = read_reg[4, bv32]
                ret %v
        }")?),
        (first, parse("fn @first() -> bv32 {
            entry: %left: bv32 = read_reg[1, bv32]
                %right: bv32 = read_reg[2, bv32]
                %pc: bv32 = read_reg[15, bv32]
                %sum: bv32 = add %left, %right
                %result: bv32 = add %pc, %sum
                ret %result
        }")?),
    ]);
    let imported = Effects {
        raw_register_inputs: BTreeSet::from([RegId(5)]),
        register_inputs: BTreeSet::from([RegId(5)]),
        direct_inputs: BTreeSet::from([RegId(5)]),
        can_return: true,
        ..Effects::default()
    };
    let transfers = Transfers {
        trampolines: BTreeMap::from([((caller, BlockId(0)), vec![first, second])]),
        ..Transfers::default()
    };
    let (prefix, target) = (RegId(6), RegId(3));
    let body = |left, right| parse(&format!("fn @trampoline() -> () {{
        entry: %target: bv32 = read_reg[3, bv32]
            %branch: bv32 = read_reg[6, bv32]
            %cond: bv1 = eq %branch, 0:bv32
            br_if %cond, first, second
        first: {left}
            indirect_jump 0:bv32, %target
        second: {right}
            indirect_jump 0:bv32, %target
    }}"));
    let write = "write_reg[15, bv32] %target";
    for (left, right, overwritten) in [("", "", false), (write, "", false), (write, write, true)] {
        let body = body(left, right)?;
        assert!(crate::codeptr::Trampoline::recognize(&body, abi).is_some_and(|t| t.transparent(abi)));
        functions.insert(trampoline, body);
        let (analysis, _) = analyze_fixture(&functions, abi, &BTreeMap::new(), None)?;
        let prefix_effects = super::summarize(&functions, &analysis, abi)?[&trampoline].clone().for_import();
        for resident in [true, false] {
            if !resident { functions.remove(&trampoline); }
            let (analysis, _) = analyze_fixture(&functions, abi, &BTreeMap::new(), None)?;
            for (import, closed) in [
                (Some(imported.clone()), true),
                (None, false),
                (Some(Effects {
                    fixed_return: Some(FixedReturnCoverage { bit: true, bounded: Some((false, false, false)) }),
                    ..imported.clone()
                }), false),
            ] {
                let mut imports: BTreeMap<_, _> = import.into_iter().map(|e| (second, Arc::new(e))).collect();
                if !resident { imports.insert(trampoline, Arc::new(prefix_effects.clone())); }
                let summary = summarize_impl(&functions, &analysis, abi,
                    Some(super::local::Imports { generic: &imports, variants: None }), &transfers, None, MemoryContract::Normal)?;
                let effects = &summary.effects[&caller];
                let mut expected = BTreeSet::from([prefix, RegId(4)]);
                if closed {
                    expected.extend([RegId(1), RegId(5)]);
                    if !overwritten { expected.insert(pc); }
                    assert!(!effects.unresolved_indirect && !effects.register_observer);
                    assert_eq!(effects.raw_register_inputs.contains(&pc), !overwritten);
                    assert_eq!(effects.must_write_regs.contains(&pc), overwritten);
                } else {
                    assert_eq!(effects.opaque_may_read_register(pc), !overwritten);
                }
                assert_eq!(effects.direct_inputs, expected);
                assert!(effects.raw_register_inputs.contains(&prefix));
                assert!(!effects.raw_register_inputs.contains(&target));
                assert_eq!(effects.register_inputs_open, !closed);
                assert_eq!(effects.register_outputs.contains(&pc), !left.is_empty());
            }
        }
    }
    Ok(())
}

#[test]
fn resident_trampoline_correlates_pc_carry_with_the_dispatch_target() -> Result<(), String> {
    use super::{Transfers, summarize::summarize_impl};
    use ir_core::{MemoryContract, ast::BlockId, text::parse};
    use std::sync::Arc;

    let abi = &arch_common::abi::AAPCS;
    let pc = abi.program_counter.expect("ABI program counter");
    let [caller, trampoline, first, second] = [4096, 8192, 12288, 16384].map(fixture_address);
    let mut functions = BTreeMap::from([
        (trampoline, parse("fn @trampoline() -> () {
            entry: %target: bv32 = read_reg[3, bv32]
                %low: bv1 = ult %target, 16384:bv32
                br_if %low, overwrite, untouched
            overwrite: write_reg[15, bv32] %target
                indirect_jump 0:bv32, %target
            untouched: indirect_jump 0:bv32, %target
        }")?),
        (first, parse("fn @first() -> bv32 {
            entry: %pc: bv32 = read_reg[15, bv32]
                ret %pc
        }")?),
        (second, parse("fn @second() -> bv32 {
            entry: jump forever
            forever: jump forever
        }")?),
    ]);
    assert!(crate::codeptr::Trampoline::recognize(&functions[&trampoline], abi)
        .is_some_and(|t| t.transparent(abi)));
    let transfers = Transfers {
        trampolines: BTreeMap::from([((caller, BlockId(0)), vec![first, second])]),
        ..Transfers::default()
    };
    for continuation in ["ret 0:bv32", "%pc: bv32 = read_reg[15, bv32]\n ret %pc"] {
        functions.insert(caller, parse(&format!("fn @caller(%pick: bv1) -> bv32 {{
            entry: %target: bv32 = select %pick, 12288:bv32, 16384:bv32
                write_reg[3, bv32] %target
                call 0:bv32, 8192:bv32, done
            done: {continuation}
        }}"))?);
        let (analysis, _) = analyze_fixture(&functions, abi, &BTreeMap::new(), None)?;
        let imported = super::summarize(&functions, &analysis, abi)?[&first].clone().for_import();
        let opaque = Effects { register_observer: true, ..imported.clone() };
        let read_pc = functions.remove(&first).expect("resident target");
        for (target, observed) in [(Some(imported), false), (Some(opaque), true), (None, false)] {
            let imports: BTreeMap<_, _> = target.into_iter().map(|e| (first, Arc::new(e))).collect();
            if imports.is_empty() { functions.insert(first, read_pc.clone()); }
            let (analysis, _) = analyze_fixture(&functions, abi, &BTreeMap::new(), None)?;
            let summary = summarize_impl(&functions, &analysis, abi,
                Some(super::local::Imports { generic: &imports, variants: None }), &transfers, None, MemoryContract::Normal)?;
            let effects = &summary.effects[&caller];
            assert!(effects.can_return && !effects.register_inputs_open);
            assert_eq!(effects.register_observer, observed);
            assert_eq!(effects.must_write_regs.contains(&pc), !observed);
            assert!(!effects.may_read_register(pc));
            assert!(!effects.direct_inputs.contains(&pc));
        }
    }
    Ok(())
}

#[test]
fn shared_dispatch_exit_keeps_the_target_correlated_with_pc_writes() -> Result<(), String> {
    use super::{Transfers, summarize::summarize_impl};
    use ir_core::{MemoryContract, ast::BlockId, text::parse};
    use std::sync::Arc;

    let abi = &arch_common::abi::AAPCS;
    let pc = abi.program_counter.expect("ABI program counter");
    let [caller, trampoline, first, second] = [4096, 8192, 12288, 16384].map(fixture_address);
    let mut functions = BTreeMap::from([
        (caller, parse("fn @caller(%pick: bv1) -> bv32 {
            entry: %target: bv32 = select %pick, 12288:bv32, 16384:bv32
                write_reg[3, bv32] %target
                call 0:bv32, 8192:bv32, done
            done: %pc: bv32 = read_reg[15, bv32]
                ret %pc
        }")?),
        (first, parse("fn @first() -> bv32 {
            entry: %pc: bv32 = read_reg[15, bv32]
                ret %pc
        }")?),
        (second, parse("fn @second() -> bv32 {
            entry: jump forever
            forever: jump forever
        }")?),
    ]);
    let transfers = Transfers {
        trampolines: BTreeMap::from([((caller, BlockId(0)), vec![first, second])]),
        ..Transfers::default()
    };
    for (selector, carries_pc) in [("%target", false), ("%unknown", true)] {
        let prefix = parse(&format!("fn @trampoline() -> () {{
            entry: %target: bv32 = read_reg[3, bv32]
                %unknown: bv32 = read_reg[6, bv32]
                %low: bv1 = ult {selector}, 16384:bv32
                br_if %low, overwrite, untouched
            overwrite: write_reg[15, bv32] %target
                jump dispatch
            untouched: jump dispatch
            dispatch: indirect_jump 0:bv32, %target
        }}"))?;
        assert!(crate::codeptr::Trampoline::recognize(&prefix, abi).is_some_and(|t| t.transparent(abi)));
        functions.insert(trampoline, prefix);
        let (analysis, _) = analyze_fixture(&functions, abi, &BTreeMap::new(), None)?;
        let generic = super::summarize(&functions, &analysis, abi)?;
        let imports = BTreeMap::from([(trampoline, Arc::new(generic[&trampoline].clone().for_import()))]);
        for resident in [true, false] {
            if !resident { functions.remove(&trampoline); }
            let (analysis, _) = analyze_fixture(&functions, abi, &BTreeMap::new(), None)?;
            let summary = summarize_impl(&functions, &analysis, abi,
                Some(super::local::Imports { generic: &imports, variants: None }), &transfers, None, MemoryContract::Normal)?;
            let effects = &summary.effects[&caller];
            assert!(effects.can_return && !effects.register_inputs_open && !effects.register_observer);
            assert_eq!(effects.raw_register_inputs.contains(&pc), carries_pc, "{selector}, resident={resident}");
            assert_eq!(effects.direct_inputs.contains(&pc), carries_pc, "{selector}, resident={resident}");
            assert_eq!(effects.must_write_regs.contains(&pc), !carries_pc, "{selector}, resident={resident}");
        }
    }
    Ok(())
}

#[test]
fn opaque_calls_observe_only_entry_registers_that_can_reach_them_unwritten() -> Result<(), String> {
    use ir_core::text::parse;
    let rcx = RegId(1);
    let rdx = RegId(2);
    let opaque = "call 0:bv32, 0x5000:bv64, done";
    for (entry, killed, explicit) in [
        ("write_reg[1, bv64] 8:bv64", true, false),
        ("", false, false),
        ("%flag: bv1 = read_input[0, bv1]\n br_if %flag, overwrite, untouched\n
          overwrite: write_reg[1, bv64] 8:bv64\n jump untouched\n untouched:", false, false),
        ("%old: bv64 = read_reg[1, bv64]\n write_reg[1, bv64] 8:bv64", true, true),
        ("br_if 0:bv1, dead, overwrite\n dead: call 0:bv32, 0x5000:bv64, done\n overwrite: write_reg[1, bv64] 8:bv64",
            true, false),
    ] {
        let f = parse(&format!("fn @f() -> () {{ entry: {entry}\n {opaque}\n done: ret }}"))?;
        let key = fixture_address(4096);
        let functions = BTreeMap::from([(key, f)]);
        let abi = &arch_common::abi::WIN64;
        let analysis = crate::analyze(&functions, abi)?;
        let effects = super::summarize(&functions, &analysis, abi)?;
        let e = &effects[&key];
        assert!(e.unknown_call);
        assert_eq!(e.opaque_may_read_register(rcx), !killed, "{entry}");
        assert!(e.opaque_may_read_register(rdx), "{entry}");
        assert_eq!(e.register_inputs.contains(&rcx), explicit, "{entry}");
        assert_eq!(e.may_read_register(rcx), explicit || !killed, "{entry}");
        assert!(e.must_write_regs.is_empty());
    }
    Ok(())
}

#[test]
fn opaque_read_witnesses_propagate_through_resident_calls_and_recursion() -> Result<(), String> {
    use ir_core::text::parse;
    for (before_call, before_opaque, killed) in [
        ("write_reg[1, bv64] 8:bv64", "", true),
        ("", "write_reg[1, bv64] 8:bv64", true),
        ("", "", false),
    ] {
        let caller = parse(&format!("fn @f() -> () {{
            entry: {before_call}
                call 0:bv32, 0x2000:bv64, done
            done: ret
        }}"))?;
        let recursive = parse(&format!("fn @g() -> () {{
            entry: %again: bv1 = read_input[0, bv1]
                br_if %again, recurse, observe
            recurse: call 0:bv32, 0x2000:bv64, done
            observe: {before_opaque}
                call 0:bv32, 0x5000:bv64, done
            done: ret
        }}"))?;
        let f = fixture_address(4096);
        let g = fixture_address(8192);
        let functions = BTreeMap::from([(f, caller), (g, recursive)]);
        let abi = &arch_common::abi::WIN64;
        let analysis = crate::analyze(&functions, abi)?;
        let effects = super::summarize(&functions, &analysis, abi)?;
        assert_eq!(effects[&f].may_read_register(RegId(1)), !killed);
        assert_eq!(effects[&g].may_read_register(RegId(1)), before_opaque.is_empty());
        assert!(effects[&f].may_read_register(RegId(2)));
        assert!(effects[&g].may_read_register(RegId(2)));
    }
    Ok(())
}

const DECLARED_SINK: (u64, &str) = (8192, "fn @sink() -> () { entry: trap_exit[7] }");
const SINK_STORE: u64 = 0x300_0000;
const LOOP_STORE: u64 = 0x300_1000;

fn sink_fixture(programs: &[(u64, &str)]) -> Result<BTreeMap<Address, Effects>, String> {
    let functions = programs.iter().copied().chain([DECLARED_SINK])
        .map(|(pc, body)| Ok((fixture_address(pc), ir_core::text::parse(body)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    let abi = &arch_common::abi::AAPCS;
    let (analysis, _) = analyze_fixture(&functions, abi, &BTreeMap::new(), Some(fixture_address(DECLARED_SINK.0)))?;
    super::summarize(&functions, &analysis, abi).map_err(Into::into)
}

#[test]
fn mixed_returns_omit_declared_sink_effects_but_keep_sink_free_cycles() -> Result<(), String> {
    let code = format!("fn @mixed(%return: bv1, %stop: bv1) -> () {{
        entry: br_if %return, done, other
        other: br_if %stop, sink, spin
        sink:
            write_reg[5, bv32] 7:bv32
            write_mem[bv32, le, align=4] {SINK_STORE}:bv32, 7:bv32
            call 0:bv32, 8192:bv32, done
        spin:
            write_reg[6, bv32] 3:bv32
            write_mem[bv32, le, align=4] {LOOP_STORE}:bv32, 3:bv32
            jump spin
        done: ret
    }}");
    let effects = sink_fixture(&[(4096, &code)])?;
    let e = &effects[&fixture_address(4096)];
    assert!(e.normal_return_only && !e.unknown_memory_write);
    assert_eq!(e.memory_writes.iter().map(|r| r.base).collect::<Vec<_>>(), [RegionBase::Global(LOOP_STORE)]);
    assert!(e.register_outputs.contains(&RegId(6)) && !e.register_outputs.contains(&RegId(5)));
    Ok(())
}

#[test]
fn declared_sink_projection_keeps_the_callees_concrete_observation() -> Result<(), String> {
    let caller = "fn @mixed(%return: bv1) -> () {
        entry: br_if %return, done, sink
        sink: write_reg[0, bv32] 0x02000000:bv32
            call 0:bv32, 8192:bv32, done
        done: ret
    }";
    let sink = "fn @sink() -> () {
        entry: %ptr: bv32 = read_reg[0, bv32]
        %data: bv32 = read_mem[bv32, le, align=1] %ptr
        barrier[fence]
        trap_exit[7]
    }";
    let [caller_pc, sink_pc] = [fixture_address(4096), fixture_address(8192)];
    let functions = BTreeMap::from([
        (caller_pc, ir_core::text::parse(caller)?), (sink_pc, ir_core::text::parse(sink)?),
    ]);
    let abi = &arch_common::abi::AAPCS;
    let (analysis, _) = analyze_fixture(&functions, abi, &BTreeMap::new(), Some(sink_pc))?;
    let run = super::summarize::summarize_impl(&functions, &analysis, abi, None,
        &Default::default(), None, ir_core::MemoryContract::Normal)?;
    let e = &run.effects[&caller_pc];
    assert!(e.normal_return_only && e.arch_host_observer && !e.trap_resumes);
    assert!(run.calls[0].is_empty(), "excluded sink must not supply delegation or argument witnesses");
    assert!(e.memory_reads.is_empty(), "excluded sink memory leaked into the normal-return footprint");
    Ok(())
}

#[test]
fn declared_sink_wrappers_must_reach_the_sink_instead_of_spinning() -> Result<(), String> {
    let effects = sink_fixture(&[
        (4096, "fn @sink_or_loop(%stop: bv1) -> () {
            entry: br_if %stop, sink, spin
            sink: call 0:bv32, 8192:bv32, spin
            spin: jump spin
        }"),
        (12288, "fn @only_sink() -> () {
            entry: call 0:bv32, 8192:bv32, spin
            spin: jump spin
        }"),
    ])?;
    assert!(!effects[&fixture_address(4096)].declared_noreturn);
    assert!(effects[&fixture_address(12288)].declared_noreturn);
    Ok(())
}

#[test]
fn ordinary_calls_before_declared_sinks_do_not_hide_writes() -> Result<(), String> {
    let mixed = format!("fn @mixed(%return: bv1) -> () {{
        entry: br_if %return, done, write
        write:
            write_mem[bv32, le, align=4] {SINK_STORE}:bv32, 7:bv32
            call 0:bv32, 12288:bv32, sink
        sink: call 0:bv32, 8192:bv32, done
        done: ret
    }}");
    let effects = sink_fixture(&[(4096, &mixed), (12288, "fn @helper(%stop: bv1) -> () {
        entry: br_if %stop, done, spin
        spin: jump spin
        done: ret
    }")])?;
    assert!(effects[&fixture_address(4096)].memory_writes.iter().any(|r| r.base == RegionBase::Global(SINK_STORE)));
    Ok(())
}

#[test]
fn recursive_call_before_declared_sink_does_not_make_a_declared_wrapper() -> Result<(), String> {
    let effects = sink_fixture(&[(4096, "fn @recursive() -> () {
        entry: call 0:bv32, 4096:bv32, sink
        sink: call 0:bv32, 8192:bv32, sink
    }")])?;
    assert!(!effects[&fixture_address(4096)].declared_noreturn);
    Ok(())
}

#[test]
fn floating_point_before_declared_sink_blocks_pruning_and_promotion() -> Result<(), String> {
    let body = format!("write_mem[bv32, le, align=4] {SINK_STORE}:bv32, 7:bv32
        %r: bv32, %flags: bv5 = fadd[f32, ieee] 0:bv32, 0:bv32, %mode
        call 0:bv32, 8192:bv32, done");
    let mixed = format!("fn @mixed(%return: bv1, %mode: bv3) -> () {{
        entry: br_if %return, done, sink
        sink: {body}
        done: ret
    }}");
    let wrapper = format!("fn @wrapper(%mode: bv3) -> () {{
        entry: {body}
        done: trap_exit[9]
    }}");
    let effects = sink_fixture(&[(4096, &mixed), (12288, &wrapper)])?;
    for pc in [4096, 12288] {
        let e = &effects[&fixture_address(pc)];
        assert!(e.memory_writes.iter().any(|r| r.base == RegionBase::Global(SINK_STORE)));
        assert!(!e.declared_noreturn);
    }
    Ok(())
}

#[test]
fn caller_widens_a_pruned_callee_on_its_trapping_and_looping_paths() -> Result<(), String> {
    let mixed = format!("fn @mixed(%stop: bv1) -> () {{
        entry: br_if %stop, sink, done
        sink:
            write_mem[bv32, le, align=4] {SINK_STORE}:bv32, 7:bv32
            call 0:bv32, 8192:bv32, done
        done: ret
    }}");
    for (continuation, widened) in [
        ("ret", false),
        ("trap_exit[9]", true),
        ("jump next", true),
        ("br_if %good, out, trap\n out: ret\n trap: trap_exit[9]", true),
        ("call 0:bv32, 16384:bv32, impossible\n impossible: ret", true),
        ("call 0:bv32, 20480:bv32, out\n out: ret", true),
    ] {
        let caller = format!("fn @caller(%good: bv1) -> () {{
            entry: call 0:bv32, 4096:bv32, next
            next: {continuation}
        }}");
        let effects = sink_fixture(&[
            (4096, &mixed), (12288, &caller), (16384, "fn @trap() -> () { entry: trap_exit[9] }"),
            (20480, "fn @helper(%stop: bv1) -> () {
                entry: br_if %stop, done, spin
                spin: jump spin
                done: ret
            }"),
        ])?;
        let callee = &effects[&fixture_address(4096)];
        assert!(callee.normal_return_only && callee.memory_writes.is_empty() && !callee.unknown_memory_write);
        let caller = &effects[&fixture_address(12288)];
        assert!(!caller.declared_noreturn);
        assert_eq!((caller.unknown_call, caller.unknown_memory_read, caller.unknown_memory_write),
            (widened, widened, widened), "{continuation}");
        assert_eq!(caller.unknown_causes.write.contains(UnknownCause::UnknownCall), widened, "{continuation}");
    }
    Ok(())
}

#[test]
fn writing_through_a_second_factory_result_kills_the_first_results_field() -> Result<(), String> {
    use crate::project::contracts::Allocation;
    use ir_core::text::parse;
    use std::sync::Arc;
    let abi = &arch_common::abi::SYSV;
    let (factory, alloc, caller) = (fixture_address(4096), fixture_address(8192), fixture_address(12288));
    let functions = BTreeMap::from([
        (factory, parse("fn @factory() -> () {
            entry:
                write_reg[7, bv64] 8:bv64
                call 0:bv32, 8192:bv64, init
            init:
                %p: bv64 = read_reg[0, bv64]
                write_mem[bv64, le, align=8] %p, 42:bv64
                write_reg[2, bv64] %p
                ret
        }")?),
        (alloc, parse("fn @allocate() -> () {
            entry:
                %size: bv64 = read_reg[7, bv64]
                %p: bv64 = havoc[bv64]
                write_reg[0, bv64] %p
                ret
        }")?),
    ]);
    let (analysis, schemes) = analyze_fixture(&functions, abi, &BTreeMap::new(), None)?;
    let transfers = super::Transfers { allocators: BTreeMap::from([(alloc, Allocation::Allocate {
        bytes: 7, count: None, result: 0, nullable: false, zeroed: false, exclusive: false,
    })]), ..Default::default() };
    let effects = super::summarize_region(&functions, &analysis, abi, &BTreeMap::new(), &transfers, &BTreeMap::new(), Default::default())?.effects;
    assert!(abi.results.iter().all(|reg| effects[&factory].out_writes.iter()
        .any(|field| field.register == *reg && field.return_min_bytes == Some(8))));
    let imports = BTreeMap::from([(factory, Arc::new(effects[&factory].clone()))]);
    for (store, survives) in [("", true), ("write_mem[bv64, le, align=8] %p, 99:bv64", false)] {
        let f = parse(&format!("fn @caller() -> () {{
            entry: call 0:bv32, 4096:bv64, next
            next:
                %p: bv64 = read_reg[2, bv64]
                %is_null: bv1 = eq %p, 0:bv64
                br_if %is_null, null, success
            success:
                {store}
                ret
            null:
                write_reg[0, bv64] 0:bv64
                ret
        }}"))?;
        let functions = BTreeMap::from([(caller, f)]);
        let (analysis, _) = analyze_fixture(&functions, abi, &schemes, None)?;
        let e = super::summarize_region(&functions, &analysis, abi, &imports, &Default::default(),
            &BTreeMap::new(), Default::default())?.effects;
        assert_eq!(e[&caller].out_writes.iter().any(|field| field.register == RegId(0) && field.offset == 0
            && field.return_min_bytes == Some(8)), survives, "{store}: {:?}", e[&caller].out_writes);
        if !survives {
            let writes = &e[&caller].memory_writes;
            assert_eq!(writes.len(), 1, "{writes:?}");
            assert!(writes.iter().any(|r| matches!(r.base, RegionBase::Fresh(site) if site.register == RegId(2))));
        }
    }
    Ok(())
}

#[test]
fn stale_write_after_reallocation_kills_dispatch_evidence() -> Result<(), String> {
    use crate::project::contracts::Allocation;
    use ir_core::text::parse;
    use std::sync::Arc;
    let (caller, alloc, release) = (fixture_address(4096), fixture_address(8192), fixture_address(12288));
    let allocator = parse("fn @allocate() -> () {
        entry:
            %bytes: bv32 = read_reg[0, bv32]
            %p: bv32 = havoc[bv32]
            write_reg[0, bv32] %p
            ret
    }")?;
    let releaser = parse("fn @release() -> () {
        entry:
            %p: bv32 = read_reg[0, bv32]
            ret
    }")?;
    let transfers = super::Transfers { allocators: BTreeMap::from([
        (alloc, Allocation::Allocate { bytes: 0, count: None, result: 0, nullable: false, zeroed: false, exclusive: false }),
        (release, Allocation::Release { pointer: 0, null_noop: true }),
    ]), ..Default::default() };
    let abi = &arch_common::abi::AAPCS;
    let allocator_only = BTreeMap::from([(alloc, allocator)]);
    let (analysis, schemes) = analyze_fixture(&allocator_only, abi, &BTreeMap::new(), None)?;
    let mut effects = super::summarize_region(&allocator_only, &analysis, abi, &BTreeMap::new(), &transfers,
        &BTreeMap::new(), Default::default())?.effects;
    let mut allocator = effects.remove(&alloc).expect("analyzed allocator");
    let table = 0x300_2000;
    allocator.out_writes.push(super::OutWrite {
        register: RegId(0), return_min_bytes: Some(8), offset: 0,
        access: ir_core::ast::Access { width: Width::B32, endian: ir_core::ast::Endian::Little, align: 4 },
        value: None, origins: Vec::new(), dispatch_table: Some(table),
    });
    let imports = BTreeMap::from([(alloc, Arc::new(allocator))]);
    for (free, survives) in [("", true), ("call 0:bv32, 12288:bv32, birth\n birth:", false)] {
        let f = parse(&format!("fn @caller() -> () {{
            entry:
                write_reg[0, bv32] 8:bv32
                call 0:bv32, 8192:bv32, first
            first:
                %p: bv32 = read_reg[0, bv32]
                {free}
                write_reg[0, bv32] 8:bv32
                call 0:bv32, 8192:bv32, second
            second:
                %q: bv32 = read_reg[0, bv32]
                %before: bv32 = read_mem[bv32, le, align=4] %q
                write_mem[bv32, le, align=4] %p, 99:bv32
                %after: bv32 = read_mem[bv32, le, align=4] %q
                ret
        }}"))?;
        let functions = BTreeMap::from([(caller, f), (release, releaser.clone())]);
        let (analysis, _) = analyze_fixture(&functions, abi, &schemes, None)?;
        let effects = super::summarize_region(&functions, &analysis, abi, &imports, &transfers,
            &BTreeMap::new(), Default::default())?.effects;
        let expected = vec![(table, false); 1 + usize::from(survives)];
        assert_eq!(effects[&caller].dispatch_loads.values().copied().collect::<Vec<_>>(), expected);
    }
    Ok(())
}

#[test]
fn counted_allocation_must_fit_the_pointer_width() -> Result<(), String> {
    use crate::project::contracts::Allocation;
    use ir_core::text::parse;
    let (caller, alloc) = (fixture_address(4096), fixture_address(8192));
    let allocator = parse("fn @allocate() -> () {
        entry:
            %bytes: bv32 = read_reg[0, bv32]
            %count: bv32 = read_reg[1, bv32]
            %p: bv32 = havoc[bv32]
            write_reg[0, bv32] %p
            ret
    }")?;
    let transfers = super::Transfers { allocators: BTreeMap::from([(alloc, Allocation::Allocate {
        bytes: 0, count: Some(1), result: 0, nullable: false, zeroed: false, exclusive: false,
    })]), ..Default::default() };
    let abi = &arch_common::abi::AAPCS;
    for (count, admitted) in [(65535, true), (65536, false)] {
        let f = parse(&format!("fn @caller() -> () {{
            entry:
                write_reg[0, bv32] 65536:bv32
                write_reg[1, bv32] {count}:bv32
                call 0:bv32, 8192:bv32, next
            next:
                %p: bv32 = read_reg[0, bv32]
                write_mem[bv32, le, align=4] %p, 42:bv32
                ret
        }}"))?;
        let functions = BTreeMap::from([(caller, f), (alloc, allocator.clone())]);
        let analysis = crate::analyze(&functions, abi)?;
        let effects = super::summarize_region(&functions, &analysis, abi, &BTreeMap::new(), &transfers,
            &BTreeMap::new(), Default::default())?.effects;
        let e = &effects[&caller];
        assert_eq!(e.fresh_results.get(&RegId(0)).copied(), admitted.then_some(65536 * count));
        assert_eq!(e.memory_writes.iter().any(|r| matches!(r.base, RegionBase::Fresh(_))), admitted);
    }
    Ok(())
}
