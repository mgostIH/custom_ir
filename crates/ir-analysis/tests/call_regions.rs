//! Callee footprints at call sites that pass loaded pointers, global addresses
//! and strided elements, and the `via_call` witnesses grounded there.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::Abi;
use arch_gba::{AAPCS, ARM};
use arch_mips::{MIPS, O32};
use ir_analysis::{
    analyze,
    effects::{
        DelegationLimits, Effects, GroundedAccess, MemoryRegion, RegionBase, RegionEffects, Stride, Transfers,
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

#[test]
fn a_narrow_or_computed_load_is_not_a_pointer_root() -> Result<(), String> {
    // A byte from the cell, zero-extended, and a word loaded through an
    // unknown register: neither names where a pointer came from.
    let fs = functions(ARM, [(0x1000, &format!("fn @local() -> () {{
        entry:
            %n: bv8 = read_mem[bv8, le, align=1] {CELL}:bv32
            %wide: bv32 = zext[bv32] %n
            %v: bv8 = read_mem[bv8, le, align=1] %wide
            %q: bv32 = read_reg[5, bv32]
            %p: bv32 = read_mem[bv32, le, align=4] %q
            write_mem[bv8, le, align=1] %p, 0:bv8
            ret
    }}"))])?;
    let summary = &effects(ARM, &AAPCS, &fs)?[&0x1000];
    assert!(summary.unknown_memory_read && summary.unknown_memory_write);
    assert!(summary.memory_reads.iter().chain(&summary.memory_writes).all(|r| r.cell().is_none()));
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

#[test]
fn an_unknown_callee_store_stays_unknown_whatever_the_argument() -> Result<(), String> {
    let fs = functions(ARM, [
        (0x1000, "fn @scribble() -> () {
            entry:
                %p: bv32 = read_reg[0, bv32]
                %q: bv32 = read_mem[bv32, le, align=4] %p
                write_mem[bv8, le, align=1] %q, 0:bv8
                ret
        }"),
        (0x2000, &format!("fn @caller() -> () {{
            entry:
                write_reg[0, bv32] {OBJECT}:bv32
                call 0:bv32, 0x1000:bv32, done
            done: ret
        }}")),
    ])?;
    let summaries = effects(ARM, &AAPCS, &fs)?;
    let caller = &summaries[&0x2000];
    assert!(caller.unknown_memory_write, "the store through the loaded field has no region");
    assert!(caller.memory_reads.contains(&native(RegionBase::Global(OBJECT), 0, Width::B32)));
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
