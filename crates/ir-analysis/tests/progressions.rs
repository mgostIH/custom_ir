//! Pointers that advance around a loop, through several loops in turn, or
//! around a ring have no exact displacement. Their accesses are described by
//! the progression every incoming value belongs to, without an index bound;
//! where nothing describes every incoming value the access stays unknown.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::Abi;
use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use arch_common::registers::mips::MIPS;
use arch_common::abi::O32;
use ir_analysis::{
    analyze,
    effects::{Effects, MemoryRegion, RegionBase, Stride, summarize},
    stride::AddressArithmetic,
};
use ir_core::{
    ast::{ContextId, Function, RegId, Width},
    provenance::Address,
    text::parse,
};

const RING: u64 = 0x0300_0010;

fn effects(context: ContextId, abi: &Abi<'_>, sources: &[(u64, &str)]) -> Result<BTreeMap<u64, Effects>, String> {
    let fs: BTreeMap<Address, Function> = sources.iter()
        .map(|&(pc, text)| Ok((Address { context, pc }, parse(text)?))).collect::<Result<_, String>>()?;
    let analysis = analyze(&fs, abi)?;
    Ok(summarize(&fs, &analysis, abi)?.into_iter().map(|(a, e)| (a.pc, e)).collect())
}

fn region(base: RegionBase, offset: i64, width: Width, step: i64) -> MemoryRegion {
    MemoryRegion {
        base, offset, arithmetic: AddressArithmetic::Native, address_width: Width::B32, width,
        stride: (step != 0).then_some(Stride { step, index_bounds: None }),
    }
}

fn entry(reg: u16) -> RegionBase {
    RegionBase::Register(RegId(reg))
}

/// The source pointer lives in a register the loop reads and its backedge
/// writes; the destination is a block parameter. Both advance by one.
const COPY: &str = "fn @copy() -> () {
    entry:
        %dst: bv32 = read_reg[0, bv32]
        jump head(%dst)
    head(%to: bv32):
        %src: bv32 = read_reg[1, bv32]
        %byte: bv8 = read_mem[bv8, le, align=1] %src
        %end: bv1 = eq %byte, 255:bv8
        br_if %end, done, body
    body:
        write_mem[bv8, le, align=1] %to, %byte
        %to2: bv32 = add %to, 1:bv32
        %src2: bv32 = add %src, 1:bv32
        write_reg[1, bv32] %src2
        jump head(%to2)
    done:
        write_mem[bv8, le, align=1] %to, 255:bv8
        ret
}";

#[test]
fn a_pointer_advanced_around_a_loop_touches_its_progression() -> Result<(), String> {
    let copy = &effects(ARM, &AAPCS, &[(0x1000, COPY)])?[&0x1000];
    assert_eq!(copy.memory_reads, BTreeSet::from([region(entry(1), 0, Width::B8, 1)]));
    assert_eq!(copy.memory_writes, BTreeSet::from([region(entry(0), 0, Width::B8, 1)]));
    assert!(!copy.unknown_memory_read && !copy.unknown_memory_write);
    Ok(())
}

#[test]
fn stages_of_one_copy_share_the_entry_pointer_at_their_common_step() -> Result<(), String> {
    // Sixteen bytes at a time, then four, then one: each later loop enters
    // with whatever the earlier ones left, or with the entry pointer.
    let staged = "fn @staged() -> () {
        entry:
            %src: bv32 = read_reg[1, bv32]
            %n: bv32 = read_reg[2, bv32]
            %small: bv1 = ult %n, 16:bv32
            br_if %small, words(%src, %n), blocks(%src, %n)
        blocks(%p: bv32, %left: bv32):
            %a: bv32 = read_mem[bv32, le, align=1] %p
            %p4: bv32 = add %p, 4:bv32
            %b: bv32 = read_mem[bv32, le, align=1] %p4
            %p12: bv32 = add %p, 12:bv32
            %c: bv32 = read_mem[bv32, le, align=1] %p12
            %next: bv32 = add %p, 16:bv32
            %rest: bv32 = sub %left, 16:bv32
            %more: bv1 = ule 16:bv32, %rest
            br_if %more, blocks(%next, %rest), words(%next, %rest)
        words(%q: bv32, %count: bv32):
            %few: bv1 = ult %count, 4:bv32
            br_if %few, bytes(%q, %count), word
        word:
            %w: bv32 = read_mem[bv32, le, align=1] %q
            %q4: bv32 = add %q, 4:bv32
            %count4: bv32 = sub %count, 4:bv32
            jump words(%q4, %count4)
        bytes(%r: bv32, %tail: bv32):
            %none: bv1 = eq %tail, 0:bv32
            br_if %none, done, byte
        byte:
            %v: bv8 = read_mem[bv8, le, align=1] %r
            %r1: bv32 = add %r, 1:bv32
            %tail1: bv32 = sub %tail, 1:bv32
            jump bytes(%r1, %tail1)
        done: ret
    }";
    let staged = &effects(ARM, &AAPCS, &[(0x1000, staged)])?[&0x1000];
    assert_eq!(staged.memory_reads, BTreeSet::from([
        region(entry(1), 0, Width::B32, 16), region(entry(1), 4, Width::B32, 16), region(entry(1), 12, Width::B32, 16),
        region(entry(1), 0, Width::B32, 4), region(entry(1), 0, Width::B8, 1),
    ]));
    assert!(!staged.unknown_memory_read);
    Ok(())
}

#[test]
fn a_ring_of_slots_is_the_progression_from_its_table() -> Result<(), String> {
    // The cursor starts at a scaled slot, advances by one slot, and wraps to
    // the table's first: every value is the table plus a multiple of sixteen.
    let ring = format!("fn @ring() -> () {{
        entry:
            %start: bv32 = read_reg[0, bv32]
            %scaled: bv32 = shl %start, 4:bv32
            %first: bv32 = add %scaled, {RING}:bv32
            jump probe(%first, 0:bv32)
        probe(%slot: bv32, %tries: bv32):
            %flag: bv32 = add %slot, 8:bv32
            %busy: bv16 = read_mem[bv16, le, align=1] %flag
            %free: bv1 = eq %busy, 0:bv16
            br_if %free, take, step
        take:
            write_mem[bv32, le, align=1] %slot, 1:bv32
            write_mem[bv16, le, align=1] %flag, 3:bv16
            ret
        step:
            %after: bv32 = add %slot, 16:bv32
            %wraps: bv1 = eq %tries, 7:bv32
            %tried: bv32 = add %tries, 1:bv32
            %full: bv1 = eq %tried, 128:bv32
            br_if %full, done, again
        again:
            br_if %wraps, probe({RING}:bv32, %tried), probe(%after, %tried)
        done: ret
    }}");
    let ring = &effects(ARM, &AAPCS, &[(0x1000, &ring)])?[&0x1000];
    assert_eq!(ring.memory_reads, BTreeSet::from([region(RegionBase::Global(RING + 8), 0, Width::B16, 16)]));
    assert_eq!(ring.memory_writes, BTreeSet::from([
        region(RegionBase::Global(RING), 0, Width::B32, 16), region(RegionBase::Global(RING + 8), 0, Width::B16, 16),
    ]));
    assert!(!ring.unknown_memory_read && !ring.unknown_memory_write);
    Ok(())
}

#[test]
fn values_no_progression_holds_stay_unknown() -> Result<(), String> {
    // A cursor that alternates two different links cannot be expressed as
    // one repeated link. A scaled scalar has no pointer base at all.
    let cases = [
        ("link", "fn @link() -> () {
            entry:
                %head: bv32 = read_reg[0, bv32]
                jump walk(%head)
            walk(%node: bv32):
                %next: bv32 = read_mem[bv32, le, align=1] %node
                %field: bv32 = add %next, 8:bv32
                %after: bv32 = read_mem[bv32, le, align=1] %field
                %end: bv1 = eq %after, 0:bv32
                br_if %end, done, walk(%after)
            done: ret
        }", BTreeSet::new()),
        ("scaled", "fn @scaled() -> () {
            entry:
                %i: bv32 = read_reg[0, bv32]
                %address: bv32 = shl %i, 2:bv32
                %v: bv32 = read_mem[bv32, le, align=1] %address
                ret
        }", BTreeSet::new()),
    ];
    for (name, body, reads) in cases {
        let summary = &effects(ARM, &AAPCS, &[(0x1000, body)])?[&0x1000];
        assert!(summary.unknown_memory_read, "{name}");
        assert_eq!(summary.memory_reads, reads, "{name}");
    }
    Ok(())
}

#[test]
fn a_value_at_one_of_several_places_is_an_access_at_each() -> Result<(), String> {
    // Either of two arguments; and either of two fields of one, which no
    // loop walks: the two stay apart rather than become a sequence.
    let either = "fn @either() -> () {
        entry:
            %a: bv32 = read_reg[0, bv32]
            %b: bv32 = read_reg[1, bv32]
            %pick: bv32 = read_reg[2, bv32]
            %first: bv1 = eq %pick, 0:bv32
            br_if %first, read(%a), read(%b)
        read(%p: bv32):
            %v: bv32 = read_mem[bv32, le, align=1] %p
            %near: bv32 = add %a, 4:bv32
            %far: bv32 = add %a, 20:bv32
            %field: bv32 = select %first, %near, %far
            write_mem[bv8, le, align=1] %field, 0:bv8
            ret
    }";
    let summary = &effects(ARM, &AAPCS, &[(0x1000, either)])?[&0x1000];
    let exact = |reg: u16, offset: i64, width: Width| MemoryRegion {
        base: RegionBase::Register(RegId(reg)), offset, arithmetic: AddressArithmetic::Native, address_width: Width::B32, width, stride: None,
    };
    assert_eq!(summary.memory_reads, BTreeSet::from([exact(0, 0, Width::B32), exact(1, 0, Width::B32)]));
    assert_eq!(summary.memory_writes, BTreeSet::from([exact(0, 4, Width::B8), exact(0, 20, Width::B8)]));
    assert!(!summary.unknown_memory_read && !summary.unknown_memory_write);
    Ok(())
}

#[test]
fn a_null_is_one_place_until_a_branch_rules_it_out() -> Result<(), String> {
    // A pointer that is null on one path is read past a test for it, and
    // written without one: the write may be at the null too.
    let nullable = "fn @nullable() -> () {
        entry:
            %a: bv32 = read_reg[0, bv32]
            %pick: bv32 = read_reg[1, bv32]
            %none: bv1 = eq %pick, 0:bv32
            br_if %none, join(0:bv32), join(%a)
        join(%p: bv32):
            %f: bv32 = add %p, 8:bv32
            write_mem[bv8, le, align=1] %f, 0:bv8
            %null: bv1 = eq %p, 0:bv32
            br_if %null, done, read
        read:
            %g: bv32 = add %p, 12:bv32
            %v: bv16 = read_mem[bv16, le, align=1] %g
            ret
        done: ret
    }";
    let summary = &effects(ARM, &AAPCS, &[(0x1000, nullable)])?[&0x1000];
    let native = |base, offset, width| MemoryRegion {
        base, offset, arithmetic: AddressArithmetic::Native, address_width: Width::B32, width, stride: None,
    };
    assert_eq!(summary.memory_reads, BTreeSet::from([native(RegionBase::Register(RegId(0)), 12, Width::B16)]));
    assert_eq!(summary.memory_writes, BTreeSet::from([
        native(RegionBase::Global(8), 0, Width::B8), native(RegionBase::Register(RegId(0)), 8, Width::B8),
    ]));
    assert!(!summary.unknown_memory_read && !summary.unknown_memory_write);
    Ok(())
}

#[test]
fn a_callee_loop_is_placed_on_what_the_caller_passed() -> Result<(), String> {
    // The caller appends: it passes its own entry pointer advanced by a
    // bounded length, or a pointer its own loop advances.
    let append = "fn @append() -> () {
        entry:
            %dst: bv32 = read_reg[0, bv32]
            %len: bv32 = read_reg[2, bv32]
            %short: bv32 = and %len, 0xff:bv32
            %end: bv32 = add %dst, %short
            write_reg[0, bv32] %end
            call 0:bv32, 0x1000:bv32, done
        done: ret
    }";
    let each = "fn @each() -> () {
        entry:
            %row: bv32 = read_reg[0, bv32]
            jump head(%row, 0:bv32)
        head(%at: bv32, %i: bv32):
            %last: bv1 = eq %i, 4:bv32
            br_if %last, done, body
        body:
            write_reg[0, bv32] %at
            write_reg[4, bv32] %at
            write_reg[5, bv32] %i
            call 0:bv32, 0x1000:bv32, next
        next:
            %kept: bv32 = read_reg[4, bv32]
            %count: bv32 = read_reg[5, bv32]
            %after: bv32 = add %kept, 0x20:bv32
            %j: bv32 = add %count, 1:bv32
            jump head(%after, %j)
        done: ret
    }";
    let summaries = effects(ARM, &AAPCS, &[(0x1000, COPY), (0x2000, append), (0x3000, each)])?;
    // A unit step absorbs any other: the destination is the caller's pointer plus any number.
    assert_eq!(summaries[&0x2000].memory_writes, BTreeSet::from([region(entry(0), 0, Width::B8, 1)]));
    assert!(!summaries[&0x2000].unknown_memory_write);
    assert_eq!(summaries[&0x3000].memory_writes, BTreeSet::from([region(entry(0), 0, Width::B8, 1)]));
    assert!(!summaries[&0x3000].unknown_memory_write);
    Ok(())
}

#[test]
fn a_sign_extended_pointer_loop_keeps_its_word_and_refuses_what_it_cannot_say() -> Result<(), String> {
    // O32 advances a pointer in the 32-bit word and extends the sum. From a
    // loaded word the progression is inside the extension; from an entry
    // register nothing says the first value is itself an extended word.
    let walk = |first: &str| format!("fn @walk() -> () {{
        entry:
            {first}
            jump head(%p, 0:bv64)
        head(%at: bv64, %i: bv64):
            %v: bv8 = read_mem[bv8, be, align=1] %at
            %word: bv32 = trunc[bv32] %at
            %sum: bv32 = add %word, 1:bv32
            %next: bv64 = sext[bv64] %sum
            %j: bv64 = add %i, 1:bv64
            %more: bv1 = ult %j, 8:bv64
            br_if %more, head(%next, %j), done
        done: ret
    }}");
    let cell = 0xffff_ffff_8036_1160u64;
    let loaded = walk(&format!("%w: bv32 = read_mem[bv32, be, align=4] {cell}:bv64\n            %low: bv32 = add %w, 4:bv32\n            %p: bv64 = sext[bv64] %low"));
    let summary = &effects(MIPS, &O32, &[(0x1000, &loaded)])?[&0x1000];
    let word = AddressArithmetic::SignExtended { word: Width::B32, outer_offset: 0 };
    let cell_base = RegionBase::Loaded(ir_analysis::globals::CellKey { address: cell, width: Width::B32 });
    assert!(summary.memory_reads.contains(&MemoryRegion {
        base: cell_base, offset: 4, arithmetic: word, address_width: Width::B64, width: Width::B8,
        stride: Some(Stride { step: 1, index_bounds: None }),
    }), "{:?}", summary.memory_reads);
    assert!(!summary.unknown_memory_read);

    // From an entry register nothing says the first value is itself an
    // extended word: it stays one place, and the extended sums another.
    let register = walk("%p: bv64 = read_reg[4, bv64]");
    let summary = &effects(MIPS, &O32, &[(0x1000, &register)])?[&0x1000];
    let entry = RegionBase::Register(RegId(4));
    assert_eq!(summary.memory_reads, BTreeSet::from([
        MemoryRegion { base: entry, offset: 0, arithmetic: AddressArithmetic::Native, address_width: Width::B64, width: Width::B8, stride: None },
        MemoryRegion { base: entry, offset: 1, arithmetic: word, address_width: Width::B64, width: Width::B8,
            stride: Some(Stride { step: 1, index_bounds: None }) },
    ]));
    assert!(!summary.unknown_memory_read);
    Ok(())
}

#[test]
fn an_address_confined_to_a_short_range_is_its_members_whatever_computed_it() -> Result<(), String> {
    const TABLE: u64 = 0x0832_9f40;
    // A signed sixteen-bit selector scaled by two: no unsigned index bound,
    // but the sum is within 64 KiB either side of the table, at even addresses.
    let signed = format!("fn @signed() -> () {{
        entry:
            %raw: bv32 = read_reg[0, bv32]
            %high: bv32 = shl %raw, 16:bv32
            %index: bv32 = ashr %high, 15:bv32
            %address: bv32 = add %index, {TABLE}:bv32
            %v: bv16 = read_mem[bv16, le, align=1] %address
            ret
    }}");
    let summary = &effects(ARM, &AAPCS, &[(0x1000, &signed)])?[&0x1000];
    let bounded = |base: u64, width, step, last| MemoryRegion {
        stride: Some(Stride { step, index_bounds: Some((0, last)) }), ..region(RegionBase::Global(base), 0, width, 0)
    };
    assert_eq!(summary.memory_reads, BTreeSet::from([bounded(TABLE - 0x1_0000, Width::B16, 2, 0xffff)]));
    assert!(!summary.unknown_memory_read);

    // Two masked selectors and an odd displacement: every address is odd.
    let masked = format!("fn @masked() -> () {{
        entry:
            %a: bv32 = read_reg[0, bv32]
            %b: bv32 = read_reg[1, bv32]
            %row: bv32 = and %a, 0x7f8:bv32
            %column: bv32 = and %b, 0x1fe:bv32
            %both: bv32 = add %row, %column
            %address: bv32 = add %both, {}:bv32
            write_mem[bv8, le, align=1] %address, 0:bv8
            ret
    }}", TABLE + 1);
    let summary = &effects(ARM, &AAPCS, &[(0x1000, &masked)])?[&0x1000];
    assert_eq!(summary.memory_writes, BTreeSet::from([bounded(TABLE + 1, Width::B8, 2, 0x4fb)]));
    assert!(!summary.unknown_memory_write);

    // A range that is no shorter than its start, or that only fixes high
    // bits, names no object: the access stays unknown.
    for (name, address) in [
        ("wide", "%address: bv32 = lshr %raw, 4:bv32"),
        ("half", "%address: bv32 = or %raw, 0x80000000:bv32"),
        ("low", "%address: bv32 = and %raw, 0xffff:bv32"),
    ] {
        let body = format!("fn @open() -> () {{
            entry:
                %raw: bv32 = read_reg[0, bv32]
                {address}
                %v: bv8 = read_mem[bv8, le, align=1] %address
                ret
        }}");
        let summary = &effects(ARM, &AAPCS, &[(0x1000, &body)])?[&0x1000];
        assert!(summary.unknown_memory_read && summary.memory_reads.is_empty(), "{name}: {:?}", summary.memory_reads);
    }
    Ok(())
}
