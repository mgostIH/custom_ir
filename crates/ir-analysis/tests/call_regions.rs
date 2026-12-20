//! Callee footprints at call sites that pass loaded pointers, global addresses
//! and strided elements, and the `via_call` witnesses grounded there.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::Abi;
use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use arch_common::registers::mips::MIPS;
use arch_common::abi::O32;
use ir_analysis::{
    analyze,
    effects::{
        DelegationLimits, Effects, GroundedAccess, Link, MemoryRegion, RegionBase, RegionEffects, Slot, SlotBase, Stride, Transfers,
        summarize, summarize_region,
    },
    globals::CellKey,
    stride::AddressArithmetic,
};
use ir_core::{
    ast::{ContextId, Function, RegId, Width},
    provenance::Address,
    text::parse,
};

const CELL: u64 = 0x0300_5d8c;
const TABLE: u64 = 0x0202_4000;
const OBJECT: u64 = 0x0300_1000;

/// Reads `[r0 + 0x12]:8` and writes `[r0 + 0x18]:32`.
const FIELD: &str = "fn @field() -> () {
    entry:
        %p: bv32 = read_reg[0, bv32]
        %a: bv32 = add %p, 0x12:bv32
        %v: bv8 = read_mem[bv8, le, align=1] %a
        %b: bv32 = add %p, 0x18:bv32
        write_mem[bv32, le, align=4] %b, 7:bv32
        ret
}";

fn functions<const N: usize>(context: ContextId, sources: [(u64, &str); N]) -> Result<BTreeMap<Address, Function>, String> {
    sources.into_iter().map(|(pc, text)| Ok((Address { context, pc }, parse(text)?))).collect()
}

fn effects(context: ContextId, abi: &Abi<'_>, fs: &BTreeMap<Address, Function>) -> Result<BTreeMap<u64, Effects>, String> {
    let analysis = analyze(fs, abi)?;
    assert!(fs.keys().all(|a| a.context == context));
    Ok(summarize(fs, &analysis, abi)?.into_iter().map(|(a, e)| (a.pc, e)).collect())
}

fn region(fs: &BTreeMap<Address, Function>, abi: &Abi<'_>) -> Result<RegionEffects, String> {
    let analysis = analyze(fs, abi)?;
    summarize_region(fs, &analysis, abi, &BTreeMap::new(), &Transfers::default(), &BTreeMap::new(), DelegationLimits::default())
}

fn native(base: RegionBase, offset: i64, width: Width) -> MemoryRegion {
    MemoryRegion { base, offset, arithmetic: AddressArithmetic::Native, address_width: Width::B32, width, stride: None }
}

fn loaded(address: u64) -> RegionBase {
    RegionBase::Loaded(CellKey { address, width: Width::B32 })
}

#[test]
fn pointee_fields_of_a_loaded_cell_are_regions() -> Result<(), String> {
    let fs = functions(ARM, [(0x1000, &format!("fn @local() -> () {{
        entry:
            %p: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
            %a: bv32 = add %p, 0x12:bv32
            %v: bv8 = read_mem[bv8, le, align=1] %a
            %b: bv32 = add %p, 4:bv32
            write_mem[bv16, le, align=2] %b, 0:bv16
            ret
    }}"))])?;
    let summary = &effects(ARM, &AAPCS, &fs)?[&0x1000];
    assert_eq!(summary.memory_reads, BTreeSet::from([
        native(RegionBase::Global(CELL), 0, Width::B32),
        native(loaded(CELL), 0x12, Width::B8),
    ]));
    assert_eq!(summary.memory_writes, BTreeSet::from([native(loaded(CELL), 4, Width::B16)]));
    assert!(!summary.unknown_memory_read && !summary.unknown_memory_write);
    Ok(())
}

/// The pointer a word load at `[entry reg + offset]` left, as a base.
fn through(reg: u16, offset: i64) -> RegionBase {
    RegionBase::LoadedFrom(cell(SlotBase::Register(RegId(reg)), offset, 0))
}

/// The pointer a native 32-bit word load at `offset` (with `step`, some cell
/// of that sequence) from `base` left.
fn cell(base: SlotBase, offset: i64, step: u64) -> Slot {
    Slot::new(base, &[Link { offset, arithmetic: AddressArithmetic::Native, address: Width::B32, width: Width::B32, step, repeated: false }])
        .expect("one cell")
}

/// The pointer read through native 32-bit word cells at each of `offsets`
/// in turn, the first from `base`.
fn chain(base: SlotBase, offsets: &[i64]) -> RegionBase {
    let links: Vec<_> = offsets.iter().map(|&offset| Link {
        offset, arithmetic: AddressArithmetic::Native, address: Width::B32, width: Width::B32, step: 0, repeated: false,
    }).collect();
    RegionBase::LoadedFrom(Slot::new(base, &links).expect("a chain within the load depth"))
}

#[test]
fn a_narrow_load_is_not_a_pointer_root() -> Result<(), String> {
    // A byte from the cell, zero-extended, does not name where a pointer came from.
    let fs = functions(ARM, [(0x1000, &format!("fn @local() -> () {{
        entry:
            %n: bv8 = read_mem[bv8, le, align=1] {CELL}:bv32
            %wide: bv32 = zext[bv32] %n
            %v: bv8 = read_mem[bv8, le, align=1] %wide
            write_mem[bv8, le, align=1] %wide, 0:bv8
            ret
    }}"))])?;
    let summary = &effects(ARM, &AAPCS, &fs)?[&0x1000];
    assert!(summary.unknown_memory_read && summary.unknown_memory_write);
    assert!(summary.memory_reads.iter().chain(&summary.memory_writes).all(|r| !matches!(r.base, RegionBase::Loaded(_) | RegionBase::LoadedFrom(_))));
    Ok(())
}

#[test]
fn a_word_read_through_an_entry_register_is_a_root_three_loads_deep_and_no_deeper() -> Result<(), String> {
    let fs = functions(ARM, [(0x1000, "fn @local() -> () {
        entry:
            %q: bv32 = read_reg[5, bv32]
            %c: bv32 = add %q, 8:bv32
            %p: bv32 = read_mem[bv32, le, align=4] %c
            write_mem[bv8, le, align=1] %p, 0:bv8
            %f: bv32 = add %p, 4:bv32
            %v: bv16 = read_mem[bv16, le, align=2] %f
            %deep: bv32 = read_mem[bv32, le, align=4] %p
            write_mem[bv16, le, align=2] %deep, 0:bv16
            %g: bv32 = add %deep, 12:bv32
            %deeper: bv32 = read_mem[bv32, le, align=4] %g
            write_mem[bv8, le, align=1] %deeper, 0:bv8
            %deepest: bv32 = read_mem[bv32, le, align=4] %deeper
            write_mem[bv16, le, align=2] %deepest, 0:bv16
            ret
    }")])?;
    let summary = &effects(ARM, &AAPCS, &fs)?[&0x1000];
    let r5 = SlotBase::Register(RegId(5));
    assert_eq!(summary.memory_reads, BTreeSet::from([
        native(RegionBase::Register(RegId(5)), 8, Width::B32),
        native(through(5, 8), 4, Width::B16),
        native(through(5, 8), 0, Width::B32),
        native(chain(r5, &[8, 0]), 12, Width::B32),
        native(chain(r5, &[8, 0, 12]), 0, Width::B32),
    ]));
    assert!(!summary.unknown_memory_read);
    // The pointer read through a third loaded one has no described origin.
    assert_eq!(summary.memory_writes, BTreeSet::from([
        native(through(5, 8), 0, Width::B8),
        native(chain(r5, &[8, 0]), 0, Width::B16),
        native(chain(r5, &[8, 0, 12]), 0, Width::B8),
    ]));
    assert!(summary.unknown_memory_write);
    Ok(())
}

/// A byte index with no address form but a bound where it is used: the
/// access is some byte of a range from the table, of an index in that bound.
/// An index with no useful bound stays unknown.
#[test]
fn a_bounded_byte_index_from_a_known_root_is_a_range_and_an_unbounded_one_is_not() -> Result<(), String> {
    let fs = functions(ARM, [(0x1000, &format!("fn @local() -> () {{
        entry:
            %id: bv32 = read_reg[0, bv32]
            %low: bv32 = and %id, 1023:bv32
            %byte: bv32 = lshr %low, 3:bv32
            %at: bv32 = add %byte, {TABLE}:bv32
            %v: bv8 = read_mem[bv8, le, align=1] %at
            %p: bv32 = read_reg[1, bv32]
            %below: bv32 = sub %p, %byte
            write_mem[bv8, le, align=1] %below, %v
            %free: bv32 = lshr %id, 3:bv32
            %anywhere: bv32 = add %free, {TABLE}:bv32
            write_mem[bv8, le, align=1] %anywhere, %v
            %k: bv32 = add %byte, 4:bv32
            %scaled: bv32 = mul %k, 12:bv32
            %object: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
            %element: bv32 = add %object, %scaled
            %c: bv1 = extract[0, bv1] %id
            br_if %c, left, right
        left:
            jump join(%element)
        right:
            jump join({TABLE}:bv32)
        join(%q: bv32):
            %h: bv16 = read_mem[bv16, le, align=2] %q
            ret
    }}"))])?;
    let summary = &effects(ARM, &AAPCS, &fs)?[&0x1000];
    let range = |base, offset, high| MemoryRegion { stride: Some(Stride { step: 1, index_bounds: Some((0, high)) }), ..native(base, offset, Width::B8) };
    // Past a join, `(x + 4) * 12` keeps the bound of `x` through the product and the sum.
    let elements = MemoryRegion { stride: Some(Stride { step: 12, index_bounds: Some((0, 127)) }), ..native(loaded(CELL), 48, Width::B16) };
    assert_eq!(summary.memory_reads, BTreeSet::from([range(RegionBase::Global(TABLE), 0, 127),
        native(RegionBase::Global(CELL), 0, Width::B32), native(RegionBase::Global(TABLE), 0, Width::B16), elements]));
    assert!(!summary.unknown_memory_read);
    // `p - x` for `x` in 0..=127: the elements of a descending byte sequence from `p`.
    let down = MemoryRegion { stride: Some(Stride { step: -1, index_bounds: Some((0, 127)) }), ..native(RegionBase::Register(RegId(1)), 0, Width::B8) };
    assert_eq!(summary.memory_writes, BTreeSet::from([down]));
    assert!(summary.unknown_memory_write, "the unbounded index");
    Ok(())
}

/// One sum at a join, of a pointer and a byte index on one way in and of an
/// index and a table on the other: on each way, a byte of a bounded range.
#[test]
fn a_tail_merged_sum_is_taken_on_each_way_in() -> Result<(), String> {
    let fs = functions(ARM, [(0x1000, &format!("fn @local() -> () {{
        entry:
            %id: bv32 = read_reg[0, bv32]
            %low: bv32 = and %id, 0x3fff:bv32
            %big: bv1 = ult 0x1fff:bv32, %low
            br_if %big, special, saved
        saved:
            %byte: bv32 = lshr %low, 3:bv32
            %base: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
            %field: bv32 = add %byte, 0x1270:bv32
            jump at(%base, %field)
        special:
            %rest: bv32 = add %low, 0xffffe000:bv32
            %index: bv32 = lshr %rest, 3:bv32
            jump at(%index, {TABLE}:bv32)
        at(%a: bv32, %b: bv32):
            %p: bv32 = add %a, %b
            %v: bv8 = read_mem[bv8, le, align=1] %p
            write_mem[bv8, le, align=1] %p, %v
            ret
    }}"))])?;
    let summary = &effects(ARM, &AAPCS, &fs)?[&0x1000];
    let range = |base, offset| MemoryRegion { stride: Some(Stride { step: 1, index_bounds: Some((0, 1023)) }), ..native(base, offset, Width::B8) };
    let bytes = [range(loaded(CELL), 0x1270), range(RegionBase::Global(TABLE), 0)];
    assert_eq!(summary.memory_reads, BTreeSet::from([native(RegionBase::Global(CELL), 0, Width::B32), bytes[0], bytes[1]]));
    assert_eq!(summary.memory_writes, BTreeSet::from(bytes));
    assert!(!summary.unknown_memory_read && !summary.unknown_memory_write);
    Ok(())
}

/// A way into the join that a loop feeds: once the loop moves the pointer it
/// passes, the sum at the join is taken again, though the join's own
/// parameters, unknown on the other way, stay as they were.
#[test]
fn a_tail_merged_sum_follows_a_loop_on_one_way_in() -> Result<(), String> {
    let fs = functions(ARM, [(0x1000, "fn @local() -> () {
        entry:
            %p: bv32 = read_reg[1, bv32]
            %id: bv32 = read_reg[0, bv32]
            %small: bv32 = and %id, 15:bv32
            %c: bv1 = extract[0, bv1] %id
            br_if %c, number, walk(%p)
        number:
            jump at(%small, %p)
        walk(%q: bv32):
            %next: bv32 = add %q, 4:bv32
            %more: bv1 = extract[1, bv1] %id
            br_if %more, walk(%next), at(%q, 0:bv32)
        at(%a: bv32, %b: bv32):
            %x: bv32 = add %a, %b
            write_mem[bv8, le, align=1] %x, 0:bv8
            ret
    }")])?;
    let summary = &effects(ARM, &AAPCS, &fs)?[&0x1000];
    // The walk reaches `p + 16` and on: no bounded range from `p` holds it.
    assert!(summary.unknown_memory_write || summary.memory_writes.iter().any(|region|
        region.base == RegionBase::Register(RegId(1)) && region.stride.is_some_and(|stride| stride.index_bounds.is_none())),
        "{:?}", summary.memory_writes);
    Ok(())
}

/// What a function returns below a pointer: the pointer less a bounded
/// range counts up from the range's far end, and a borrow takes one more.
#[test]
fn a_bounded_range_subtracted_or_borrowed_counts_up_from_its_far_end() -> Result<(), String> {
    let fs = functions(ARM, [(0x1000, "fn @local() -> () {
        entry:
            %p: bv32 = read_reg[1, bv32]
            %x: bv32 = read_reg[0, bv32]
            %i: bv32 = and %x, 7:bv32
            %d: bv32 = add 0x10000:bv32, %i
            %r: bv32 = sub %p, %d
            write_reg[0, bv32] %r
            %s: bv32, %borrow: bv1, %overflow: bv1 = sbb %p, %i, 1:bv1
            write_reg[1, bv32] %s
            ret
    }")])?;
    let summary = &effects(ARM, &AAPCS, &fs)?[&0x1000];
    let below = |offset| MemoryRegion { stride: Some(Stride { step: 1, index_bounds: Some((0, 7)) }), ..native(RegionBase::Register(RegId(1)), offset, Width::B8) };
    let returned = |reg| summary.return_origins.get(&RegId(reg)).map(|places| places.iter().map(|place| (place.base, place.offset, place.stride)).collect::<Vec<_>>());
    // `p - (0x10000 + i)` for `i` in 0..=7: `p - 0x10007` and up.
    let r = below(-0x10007);
    assert_eq!(returned(0), Some(vec![(r.base, r.offset, r.stride)]));
    // `p - i - 1`: `p - 8` and up.
    let s = below(-8);
    assert_eq!(returned(1), Some(vec![(s.base, s.offset, s.stride)]));
    Ok(())
}

#[test]
fn the_rotation_of_an_armv4_word_load_keeps_the_root_and_no_other_rotation_does() -> Result<(), String> {
    // The lifted load turns the word by eight times the low bits of its own address.
    let store = |masked: &str| -> Result<(BTreeSet<MemoryRegion>, bool), String> {
        let fs = functions(ARM, [(0x1000, &format!("fn @local() -> () {{
            entry:
                %q: bv32 = read_reg[0, bv32]
                %c: bv32 = add %q, 8:bv32
                %l: bv32 = read_mem[bv32, le, align=1] %c
                %m: bv32 = and {masked}, 3:bv32
                %s: bv32 = shl %m, 3:bv32
                %p: bv32 = ror %l, %s
                write_mem[bv8, le, align=1] %p, 0:bv8
                ret
        }}"))])?;
        let summary = effects(ARM, &AAPCS, &fs)?.remove(&0x1000).ok_or("no summary")?;
        Ok((summary.memory_writes, summary.unknown_memory_write))
    };
    assert_eq!(store("%c")?, (BTreeSet::from([native(through(0, 8), 0, Width::B8)]), false));
    // Turned by the bits of another address, the word is some other value.
    assert_eq!(store("%q")?, (BTreeSet::new(), true));
    // Cleanup shares the turn computed in a dominating block: still the same load's.
    let fs = functions(ARM, [(0x1000, "fn @local() -> () {
        entry:
            %q: bv32 = read_reg[0, bv32]
            %c: bv32 = add %q, 8:bv32
            %m: bv32 = and %c, 3:bv32
            %s: bv32 = shl %m, 3:bv32
            jump next
        next:
            %l: bv32 = read_mem[bv32, le, align=1] %c
            %p: bv32 = ror %l, %s
            write_mem[bv8, le, align=1] %p, 0:bv8
            ret
    }")])?;
    let summary = effects(ARM, &AAPCS, &fs)?.remove(&0x1000).ok_or("no summary")?;
    assert_eq!((summary.memory_writes, summary.unknown_memory_write), (BTreeSet::from([native(through(0, 8), 0, Width::B8)]), false));
    Ok(())
}

#[test]
fn a_scaled_index_shifted_back_down_still_steps_through_a_table() -> Result<(), String> {
    // `TABLE[(u16) i]`, compiled as `(i << 16) >> 14`.
    let fs = functions(ARM, [(0x1000, &format!("fn @local() -> () {{
        entry:
            %i: bv32 = read_reg[1, bv32]
            %high: bv32 = shl %i, 16:bv32
            %scaled: bv32 = lshr %high, 14:bv32
            %slot: bv32 = add %scaled, {TABLE}:bv32
            %row: bv32 = read_mem[bv32, le, align=4] %slot
            write_mem[bv16, le, align=2] %row, 0:bv16
            %byte: bv32 = lshr %high, 16:bv32
            %other: bv32 = add %byte, {TABLE}:bv32
            %lost: bv32 = read_mem[bv32, le, align=4] %other
            %v: bv8 = read_mem[bv8, le, align=1] %lost
            ret
    }}"))])?;
    let summary = &effects(ARM, &AAPCS, &fs)?[&0x1000];
    let table = RegionBase::LoadedFrom(cell(SlotBase::Global(TABLE), 0, 4));
    assert_eq!(summary.memory_writes, BTreeSet::from([native(table, 0, Width::B16)]));
    assert!(!summary.unknown_memory_write);
    // Shifted all the way down, the index is the low half of `i`: some byte of
    // the table up to 0xffff, a range of bytes and not of words.
    let bytes = MemoryRegion { stride: Some(Stride { step: 1, index_bounds: Some((0, 0xffff)) }), ..native(RegionBase::Global(TABLE), 0, Width::B32) };
    assert!(summary.memory_reads.contains(&bytes), "{:?}", summary.memory_reads);
    Ok(())
}

#[test]
fn a_word_read_through_a_loaded_cell_or_a_table_is_a_root() -> Result<(), String> {
    // `*(*CELL + 12)`, and `*(TABLE + 4 * i)` for an index nothing bounds.
    let fs = functions(ARM, [(0x1000, &format!("fn @local() -> () {{
        entry:
            %s: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
            %c: bv32 = add %s, 12:bv32
            %p: bv32 = read_mem[bv32, le, align=4] %c
            write_mem[bv8, le, align=1] %p, 0:bv8
            %i: bv32 = read_reg[1, bv32]
            %scaled: bv32 = shl %i, 2:bv32
            %slot: bv32 = add %scaled, {TABLE}:bv32
            %row: bv32 = read_mem[bv32, le, align=4] %slot
            %g: bv32 = add %row, 6:bv32
            write_mem[bv16, le, align=2] %g, 0:bv16
            ret
    }}"))])?;
    let summary = &effects(ARM, &AAPCS, &fs)?[&0x1000];
    let slot = |base, offset, step| RegionBase::LoadedFrom(cell(base, offset, step));
    assert_eq!(summary.memory_writes, BTreeSet::from([
        native(slot(SlotBase::Cell(CellKey { address: CELL, width: Width::B32 }), 12, 0), 0, Width::B8),
        native(slot(SlotBase::Global(TABLE), 0, 4), 6, Width::B16),
    ]));
    assert!(!summary.unknown_memory_read && !summary.unknown_memory_write);
    Ok(())
}

fn callers() -> Result<BTreeMap<Address, Function>, String> {
    functions(ARM, [
        (0x1000, FIELD),
        (0x2000, &format!("fn @through_cell() -> () {{
            entry:
                %p: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
                write_reg[0, bv32] %p
                call 0:bv32, 0x1000:bv32, done
            done: ret
        }}")),
        (0x3000, &format!("fn @through_element() -> () {{
            entry:
                %i: bv32 = read_reg[1, bv32]
                %ok: bv1 = ult %i, 6:bv32
                br_if %ok, pass, done
            pass:
                %scaled: bv32 = mul %i, 0x58:bv32
                %e: bv32 = add {TABLE}:bv32, %scaled
                write_reg[0, bv32] %e
                call 0:bv32, 0x1000:bv32, done
            done: ret
        }}")),
        (0x4000, &format!("fn @through_global() -> () {{
            entry:
                write_reg[0, bv32] {OBJECT}:bv32
                call 0:bv32, 0x1000:bv32, done
            done: ret
        }}")),
    ])
}

#[test]
fn parameter_regions_rebase_onto_loaded_pointers_and_elements() -> Result<(), String> {
    let summaries = effects(ARM, &AAPCS, &callers()?)?;
    let cell = &summaries[&0x2000];
    assert!(cell.memory_reads.contains(&native(loaded(CELL), 0x12, Width::B8)));
    assert_eq!(cell.memory_writes, BTreeSet::from([native(loaded(CELL), 0x18, Width::B32)]));
    assert!(!cell.unknown_memory_read && !cell.unknown_memory_write);

    let stride = Some(Stride { step: 0x58, index_bounds: Some((0, 5)) });
    let element = &summaries[&0x3000];
    assert_eq!(element.memory_reads, BTreeSet::from([
        MemoryRegion { stride, ..native(RegionBase::Global(TABLE + 0x12), 0, Width::B8) },
    ]));
    assert_eq!(element.memory_writes, BTreeSet::from([
        MemoryRegion { stride, ..native(RegionBase::Global(TABLE + 0x18), 0, Width::B32) },
    ]));
    assert!(!element.unknown_memory_read && !element.unknown_memory_write);
    Ok(())
}

#[test]
fn an_indexed_callee_region_composes_with_an_element_argument_by_the_common_step() -> Result<(), String> {
    // Two index terms in one native sum step by their common divisor; the
    // callee's bound says nothing about the caller's index, so none is kept.
    let lookup = "fn @lookup() -> () {
        entry:
            %base: bv32 = read_reg[0, bv32]
            %j: bv32 = read_reg[2, bv32]
            %ok: bv1 = ult %j, 4:bv32
            br_if %ok, read, done
        read:
            %scaled: bv32 = shl %j, 2:bv32
            %a: bv32 = add %base, %scaled
            %v: bv32 = read_mem[bv32, le, align=4] %a
            jump done
        done: ret
    }";
    let caller = |index: &str| format!("fn @caller() -> () {{
        entry:
            %i: bv32 = read_reg[1, bv32]
            {index}
            %e: bv32 = add {TABLE}:bv32, %scaled
            write_reg[0, bv32] %e
            call 0:bv32, 0x1000:bv32, done
        done: ret
    }}");
    let fs = functions(ARM, [(0x1000, lookup), (0x2000, &caller("%scaled: bv32 = mul %i, 0x58:bv32"))])?;
    let summaries = effects(ARM, &AAPCS, &fs)?;
    let indexed = |step, index_bounds| MemoryRegion { stride: Some(Stride { step, index_bounds }), ..native(RegionBase::Global(TABLE), 0, Width::B32) };
    assert_eq!(summaries[&0x1000].memory_reads, BTreeSet::from([
        MemoryRegion { stride: Some(Stride { step: 4, index_bounds: Some((0, 3)) }), ..native(RegionBase::Register(RegId(0)), 0, Width::B32) },
    ]));
    assert_eq!(summaries[&0x2000].memory_reads, BTreeSet::from([indexed(4, None)]));
    assert!(!summaries[&0x2000].unknown_memory_read);

    // With one step and both indexes bounded, the sums of the bounds bound the sum.
    let bounded = caller("%masked: bv32 = and %i, 7:bv32\n            %scaled: bv32 = shl %masked, 2:bv32");
    let fs = functions(ARM, [(0x1000, lookup), (0x2000, &bounded)])?;
    let summaries = effects(ARM, &AAPCS, &fs)?;
    assert_eq!(summaries[&0x2000].memory_reads, BTreeSet::from([indexed(4, Some((0, 10)))]));
    assert!(!summaries[&0x2000].unknown_memory_read);
    Ok(())
}

#[test]
fn descending_elements_compose_in_their_own_direction() -> Result<(), String> {
    // Both the caller's element and the callee's index count downward by
    // four. The sum of the two bounded indexes counts downward too: a write
    // one element below the argument of a caller one element below the table
    // is two elements below the table, not above it.
    let store = "fn @store() -> () {
        entry:
            %base: bv32 = read_reg[0, bv32]
            %j: bv32 = read_reg[2, bv32]
            %ok: bv1 = ult %j, 4:bv32
            br_if %ok, write, done
        write:
            %scaled: bv32 = shl %j, 2:bv32
            %a: bv32 = sub %base, %scaled
            write_mem[bv32, le, align=4] %a, 0:bv32
            jump done
        done: ret
    }";
    let caller = format!("fn @caller() -> () {{
        entry:
            %i: bv32 = read_reg[1, bv32]
            %masked: bv32 = and %i, 3:bv32
            %scaled: bv32 = shl %masked, 2:bv32
            %e: bv32 = sub {TABLE}:bv32, %scaled
            write_reg[0, bv32] %e
            call 0:bv32, 0x1000:bv32, done
        done: ret
    }}");
    let fs = functions(ARM, [(0x1000, store), (0x2000, &caller)])?;
    let summaries = effects(ARM, &AAPCS, &fs)?;
    let writes = &summaries[&0x2000].memory_writes;
    assert!(!summaries[&0x2000].unknown_memory_write, "{writes:?}");
    // Every address the pair can reach: the table and the six words below it.
    let reaches = |address: u64| writes.iter().any(|region| {
        let RegionBase::Global(base) = region.base else { return false };
        let Some(stride) = region.stride else { return base == address };
        let distance = (address as i64 - base as i64 - region.offset) / stride.step;
        (address as i64 - base as i64 - region.offset) % stride.step == 0
            && stride.index_bounds.is_none_or(|(lo, hi)| distance >= 0 && (lo..=hi).contains(&(distance as u64)))
    });
    for below in 0..=6 {
        assert!(reaches(TABLE - 4 * below), "{below} words below the table: {writes:?}");
    }
    // A bound is kept only in that direction: nothing above the table is claimed with one.
    assert_eq!(writes.iter().filter_map(|region| region.stride).map(|stride| (stride.step, stride.index_bounds)).collect::<Vec<_>>(),
        [(-4, Some((0, 6)))], "{writes:?}");
    Ok(())
}

/// Stores a byte through the pointer at `[r0 + 4]`.
const SCRIBBLE: &str = "fn @scribble() -> () {
    entry:
        %p: bv32 = read_reg[0, bv32]
        %c: bv32 = add %p, 4:bv32
        %q: bv32 = read_mem[bv32, le, align=4] %c
        %f: bv32 = add %q, 2:bv32
        write_mem[bv8, le, align=1] %f, 0:bv8
        ret
}";

#[test]
fn a_callee_store_through_a_field_is_placed_by_where_the_caller_says_the_field_is() -> Result<(), String> {
    let caller = |argument: &str| format!("fn @caller() -> () {{
        entry:
            {argument}
            call 0:bv32, 0x1000:bv32, done
        done: ret
    }}");
    let writes = |argument: &str| -> Result<(BTreeSet<MemoryRegion>, bool), String> {
        let fs = functions(ARM, [(0x1000, SCRIBBLE), (0x2000, &caller(argument))])?;
        let summary = effects(ARM, &AAPCS, &fs)?.remove(&0x2000).ok_or("no caller")?;
        Ok((summary.memory_writes, summary.unknown_memory_write))
    };
    // A constant object: the field is a pointer cell at a constant address.
    assert_eq!(writes(&format!("write_reg[0, bv32] {OBJECT}:bv32"))?,
        (BTreeSet::from([native(loaded(OBJECT + 4), 2, Width::B8)]), false));
    // The caller's own argument, displaced: the cell moves with it.
    assert_eq!(writes("%a: bv32 = read_reg[1, bv32]\n            %b: bv32 = add %a, 16:bv32\n            write_reg[0, bv32] %b")?,
        (BTreeSet::from([native(through(1, 20), 2, Width::B8)]), false));
    // A pointer read from a constant cell: two loads from that cell.
    let cell = RegionBase::LoadedFrom(cell(SlotBase::Cell(CellKey { address: CELL, width: Width::B32 }), 4, 0));
    assert_eq!(writes(&format!("%s: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32\n            write_reg[0, bv32] %s"))?,
        (BTreeSet::from([native(cell, 2, Width::B8)]), false));
    // A cell off its alignment: an ISA may rotate what it loads there, which
    // is not the word the cell holds.
    assert_eq!(writes(&format!("write_reg[0, bv32] {}:bv32", OBJECT + 1))?, (BTreeSet::new(), true));
    // A pointer read through the caller's own argument: the callee's cell is
    // read through it, a chain of two cells from that register.
    assert_eq!(writes("%a: bv32 = read_reg[1, bv32]\n            %s: bv32 = read_mem[bv32, le, align=4] %a\n            write_reg[0, bv32] %s")?,
        (BTreeSet::from([native(chain(SlotBase::Register(RegId(1)), &[0, 4]), 2, Width::B8)]), false));
    // Past three distinct links there is no form, nor for an address in the caller's frame.
    for unplaced in [
        "%a: bv32 = read_reg[1, bv32]\n            %s: bv32 = read_mem[bv32, le, align=4] %a\n            \
            %field: bv32 = add %s, 8:bv32\n            %t: bv32 = read_mem[bv32, le, align=4] %field\n            \
            %u: bv32 = read_mem[bv32, le, align=4] %t\n            write_reg[0, bv32] %u",
        "%sp: bv32 = read_reg[13, bv32]\n            %l: bv32 = sub %sp, 16:bv32\n            write_reg[0, bv32] %l",
        "%x: bv32 = read_input[1, bv32]\n            write_reg[0, bv32] %x",
    ] {
        assert_eq!(writes(unplaced)?, (BTreeSet::new(), true), "{unplaced}");
    }
    Ok(())
}

#[test]
fn a_field_witness_is_grounded_at_the_cell_the_caller_names() -> Result<(), String> {
    let fs = functions(ARM, [(0x1000, SCRIBBLE), (0x2000, &format!("fn @caller() -> () {{
        entry:
            write_reg[0, bv32] {OBJECT}:bv32
            call 0:bv32, 0x1000:bv32, done
        done: ret
    }}"))])?;
    let effects = region(&fs, &AAPCS)?;
    let caller = Address { context: ARM, pc: 0x2000 };
    let witnesses: Vec<_> = effects.delegated.get(&caller).into_iter().flatten()
        .filter(|witness| witness.leaf.write).map(|witness| witness.region).collect();
    assert_eq!(witnesses, [native(loaded(OBJECT + 4), 2, Width::B8)]);
    Ok(())
}

fn witnesses(region: &RegionEffects, pc: u64) -> Vec<&GroundedAccess> {
    region.delegated.get(&Address { context: ARM, pc }).into_iter().flatten().collect()
}

#[test]
fn delegated_witnesses_ground_on_cells_globals_and_strided_elements() -> Result<(), String> {
    let fs = callers()?;
    let region = region(&fs, &AAPCS)?;
    assert!(region.delegation_truncated.is_empty(), "{:?}", region.delegation_truncated);
    let leaf = Address { context: ARM, pc: 0x1000 };
    let shape = |w: &GroundedAccess| (w.region, w.anchor, w.leaf.write);

    let cell: Vec<_> = witnesses(&region, 0x2000).into_iter().map(shape).collect();
    assert_eq!(cell, [
        (native(loaded(CELL), 0x12, Width::B8), None, false),
        (native(loaded(CELL), 0x18, Width::B32), None, true),
    ]);

    // The object the caller passed stays the witness's coordinate origin.
    let global: Vec<_> = witnesses(&region, 0x4000).into_iter().map(shape).collect();
    assert_eq!(global, [
        (native(RegionBase::Global(OBJECT + 0x12), 0, Width::B8), Some(OBJECT), false),
        (native(RegionBase::Global(OBJECT + 0x18), 0, Width::B32), Some(OBJECT), true),
    ]);

    let stride = Some(Stride { step: 0x58, index_bounds: Some((0, 5)) });
    let element: Vec<_> = witnesses(&region, 0x3000).into_iter().map(shape).collect();
    assert_eq!(element, [
        (MemoryRegion { stride, ..native(RegionBase::Global(TABLE + 0x12), 0, Width::B8) }, Some(TABLE), false),
        (MemoryRegion { stride, ..native(RegionBase::Global(TABLE + 0x18), 0, Width::B32) }, Some(TABLE), true),
    ]);
    for pc in [0x2000, 0x3000, 0x4000] {
        assert!(witnesses(&region, pc).iter().all(|w| w.callee == leaf && w.leaf.function == leaf), "{pc:#x}");
    }
    // A witness is a call path to the leaf's operation, never a local access.
    assert!(region.globals.pointer_cells.is_empty());
    Ok(())
}

#[test]
fn word_arithmetic_forwarding_keeps_o32_delegation() -> Result<(), String> {
    // The wrapper forwards `a0 + 8` computed in the 32-bit word and sign
    // extended, as O32 pointer moves are. The leaf reads `[a0 + 0x18]`.
    let fs = functions(MIPS, [
        (0x1000, "fn @leaf() -> () {
            entry:
                %p: bv64 = read_reg[4, bv64]
                %a: bv64 = add %p, 0x18:bv64
                %v: bv32 = read_mem[bv32, be, align=4] %a
                ret
        }"),
        (0x2000, "fn @wrapper() -> () {
            entry:
                %p: bv64 = read_reg[4, bv64]
                %low: bv32 = trunc[bv32] %p
                %sum: bv32 = add %low, 8:bv32
                %next: bv64 = sext[bv64] %sum
                write_reg[4, bv64] %next
                call 0:bv32, 0x1000:bv64, done
            done: ret
        }"),
        (0x3000, "fn @caller() -> () {
            entry:
                %word: bv32 = read_mem[bv32, be, align=4] 0xffffffff80361160:bv64
                %p: bv64 = sext[bv64] %word
                write_reg[4, bv64] %p
                call 0:bv32, 0x2000:bv64, done
            done: ret
        }"),
    ])?;
    let region = region(&fs, &O32)?;
    let at = |pc| Address { context: MIPS, pc };
    let word = AddressArithmetic::SignExtended { word: Width::B32, outer_offset: 0x18 };
    let cell = RegionBase::Loaded(CellKey { address: 0xffff_ffff_8036_1160, width: Width::B32 });
    let expected = MemoryRegion { base: cell, offset: 8, arithmetic: word, address_width: Width::B64, width: Width::B32, stride: None };
    let found: Vec<_> = region.delegated.get(&at(0x3000)).into_iter().flatten()
        .map(|w| (w.region, w.callee, w.leaf.function)).collect();
    assert_eq!(found, [(expected, at(0x2000), at(0x1000))]);
    // The same region is the caller's whole read footprint beyond the cell itself.
    let caller = &region.effects[&at(0x3000)];
    assert!(caller.memory_reads.contains(&expected) && !caller.unknown_memory_read);
    Ok(())
}
