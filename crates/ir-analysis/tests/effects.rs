use arch_gba::{AAPCS, ARM};
use ir_analysis::{
    analyze,
    effects::{Effects, MemoryRegion, RegionBase, Stride, summarize},
};
use ir_core::{
    ast::{RegId, Width},
    provenance::Address,
    text::parse,
};
use std::collections::{BTreeMap, BTreeSet};

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn run<const N: usize>(functions: [(u64, &str); N]) -> Result<BTreeMap<Address, Effects>, String> {
    let functions = functions
        .into_iter()
        .map(|(pc, body)| Ok((at(pc), parse(body)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    summarize(&functions, &analyze(&functions, &AAPCS)?, &AAPCS)
}

fn region(base: RegionBase, offset: i64, width: Width) -> MemoryRegion {
    MemoryRegion {
        base,
        offset,
        address_width: Width::B32,
        width,
        stride: None,
    }
}

fn reg(reg: u16) -> RegionBase {
    RegionBase::Register(RegId(reg))
}

#[test]
fn scc_saturates_effects_and_keeps_direct_edges_separate() -> Result<(), String> {
    let effects = run([
        (
            4096,
            "fn @a() -> () {
        entry:
            %base: bv32 = read_reg[0, bv32]
            %field: bv32 = add %base, 4:bv32
            %x: bv16 = read_mem[bv16, le, align=2] %field
            write_reg[7, bv32] 1:bv32
            call 0:bv32, 8192:bv32, done
        done:
            ret
        }",
        ),
        (
            8192,
            "fn @b() -> () {
        entry:
            %base: bv32 = read_reg[0, bv32]
            %field: bv32 = add %base, 12:bv32
            write_mem[bv32, le, align=4] %field, 1:bv32
            write_mem[bv16, le, align=2] 12288:bv32, 2:bv16
            %again: bv1 = eq %base, 0:bv32
            br_if %again, recurse, done
        recurse:
            call 0:bv32, 4096:bv32, done
        done:
            %x: bv8 = read_input[1, bv8]
            %y: bv8 = device_read[2, bv8]
            device_write[3, bv8] %x
            barrier[fence]
            trap_exit[1]
        }",
        ),
        (
            16384,
            "fn @parent() -> () {
        entry:
            call 0:bv32, 4096:bv32, done
        done:
            ret
        }",
        ),
    ])?;
    let a = &effects[&at(4096)];
    let b = &effects[&at(8192)];
    let parent = &effects[&at(16384)];
    assert_eq!(a.direct_callees, BTreeSet::from([at(8192)]));
    assert_eq!(b.direct_callees, BTreeSet::from([at(4096)]));
    assert_eq!(parent.direct_callees, BTreeSet::from([at(4096)]));
    for e in [a, b, parent] {
        assert_eq!(e.transitive_callees, BTreeSet::from([at(4096), at(8192)]));
        assert!(e.trap && e.device_read && e.device_write && e.barrier && e.read_input);
        assert!(!e.unknown_call && !e.unknown_memory_read && !e.unknown_memory_write);
        assert_eq!(e.register_inputs, BTreeSet::from([RegId(0)]));
        assert_eq!(e.register_outputs, BTreeSet::from([RegId(7)]));
        assert_eq!(
            e.memory_reads,
            BTreeSet::from([region(reg(0), 4, Width::B16)])
        );
        assert_eq!(
            e.memory_writes,
            BTreeSet::from([
                region(reg(0), 12, Width::B32),
                region(RegionBase::Global(12288), 0, Width::B16),
            ])
        );
    }
    Ok(())
}

#[test]
fn calls_instantiate_separate_swapped_register_values() -> Result<(), String> {
    let effects = run([
        (
            4096,
            "fn @caller() -> () {
        entry:
            %a: bv32 = read_reg[0, bv32]
            %b: bv32 = read_reg[1, bv32]
            %x: bv32 = add %b, 8:bv32
            %y: bv32 = add %a, 16:bv32
            write_reg[0, bv32] %x
            write_reg[1, bv32] %y
            call 0:bv32, 8192:bv32, second
        second:
            %p: bv32 = add %a, 32:bv32
            %q: bv32 = add %b, 64:bv32
            write_reg[0, bv32] %p
            write_reg[1, bv32] %q
            call 0:bv32, 8192:bv32, done
        done:
            ret
        }",
        ),
        (
            8192,
            "fn @callee() -> () {
        entry:
            %a: bv32 = read_reg[0, bv32]
            %b: bv32 = read_reg[1, bv32]
            %r: bv32 = add %a, 4:bv32
            %w: bv32 = add %b, 2:bv32
            %x: bv16 = read_mem[bv16, le, align=2] %r
            write_mem[bv16, le, align=2] %w, %x
            ret
        }",
        ),
    ])?;
    let caller = &effects[&at(4096)];
    assert_eq!(caller.direct_callees, BTreeSet::from([at(8192)]));
    assert_eq!(
        caller.memory_reads,
        BTreeSet::from([
            region(reg(1), 12, Width::B16),
            region(reg(0), 36, Width::B16),
        ])
    );
    assert_eq!(
        caller.memory_writes,
        BTreeSet::from([
            region(reg(0), 18, Width::B16),
            region(reg(1), 66, Width::B16),
        ])
    );
    assert!(!caller.unknown_memory_read && !caller.unknown_memory_write);
    Ok(())
}

#[test]
fn rebasing_keeps_strides_and_uses_actual_entry_register_reads() -> Result<(), String> {
    let effects = run([
        (
            4096,
            "fn @lookup() -> () {
        entry:
            %base: bv32 = read_reg[0, bv32]
            %i: bv32 = read_reg[1, bv32]
            %ok: bv1 = ult %i, 8:bv32
            br_if %ok, lookup, done
        lookup:
            %scaled: bv32 = shl %i, 2:bv32
            %element: bv32 = add %base, %scaled
            %field: bv32 = add %element, 4:bv32
            %x: bv8 = read_mem[bv8, le, align=1] %field
            jump done
        done:
            ret
        }",
        ),
        (
            8192,
            "fn @global() -> () {
        entry:
            write_reg[0, bv32] 4294967294:bv32
            %local: bv32 = read_reg[0, bv32]
            %callee: bv32 = add 4092:bv32, 4:bv32
            call 0:bv32, %callee, done
        done:
            ret
        }",
        ),
        (
            12288,
            "fn @explicit(%p: bv32) -> () {
        entry:
            %at: bv32 = sub %p, 2:bv32
            write_mem[bv16, le, align=2] %at, 0:bv16
            ret
        }",
        ),
    ])?;
    let stride = Some(Stride {
        step: 4,
        index_bounds: Some((0, 7)),
    });
    let relative = &effects[&at(4096)];
    assert_eq!(
        relative.memory_reads,
        BTreeSet::from([MemoryRegion {
            stride,
            ..region(reg(0), 4, Width::B8)
        },])
    );
    assert_eq!(
        relative.register_inputs,
        BTreeSet::from([RegId(0), RegId(1)])
    );
    let global = &effects[&at(8192)];
    assert_eq!(global.direct_callees, BTreeSet::from([at(4096)]));
    assert_eq!(global.register_inputs, BTreeSet::from([RegId(1)]));
    assert_eq!(global.register_outputs, BTreeSet::from([RegId(0)]));
    assert_eq!(
        global.memory_reads,
        BTreeSet::from([MemoryRegion {
            stride,
            ..region(RegionBase::Global(2), 0, Width::B8)
        },])
    );
    assert!(!global.unknown_memory_read);
    assert_eq!(
        effects[&at(12288)].memory_writes,
        BTreeSet::from([region(RegionBase::Parameter(0), -2, Width::B16),])
    );
    Ok(())
}

#[test]
fn ambiguous_memory_and_opaque_calls_do_not_invent_regions() -> Result<(), String> {
    let effects = run([
        (
            4096,
            "fn @open(%which: bv1, %target: bv32) -> () {
        entry:
            %a: bv32 = read_reg[0, bv32]
            %b: bv32 = read_reg[1, bv32]
            %p: bv32 = select %which, %a, %b
            %v: bv8 = read_mem[bv8, le, align=1] %p
            br_if 0:bv1, dead, done
        dead:
            trap[1]
            ret
        done:
            indirect_jump 0:bv32, %target
        }",
        ),
        (
            8192,
            "fn @missing() -> () {
        entry:
            call 0:bv32, 32768:bv32, done
        done:
            ret
        }",
        ),
        (
            12288,
            "fn @dynamic(%next: bv32) -> () {
        entry:
            call 0:bv32, %next, done
        done:
            ret
        }",
        ),
        (
            16384,
            "fn @opaque_argument() -> () {
        entry:
            %ptr: bv32 = read_input[1, bv32]
            write_reg[0, bv32] %ptr
            call 0:bv32, 20480:bv32, done
        done:
            ret
        }",
        ),
        (
            20480,
            "fn @loads() -> () {
        entry:
            %ptr: bv32 = read_reg[0, bv32]
            %v: bv8 = read_mem[bv8, le, align=1] %ptr
            ret
        }",
        ),
    ])?;
    let open = &effects[&at(4096)];
    assert!(open.unresolved_indirect && open.unknown_memory_read);
    assert!(!open.trap && !open.unknown_memory_write && !open.unknown_call);
    assert!(open.memory_reads.is_empty());
    let missing = &effects[&at(8192)];
    let dynamic = &effects[&at(12288)];
    assert_eq!(missing.direct_callees, BTreeSet::from([at(32768)]));
    assert!(dynamic.direct_callees.is_empty());
    for unknown in [missing, dynamic] {
        assert!(
            unknown.unknown_call && unknown.unknown_memory_read && unknown.unknown_memory_write
        );
        assert!(unknown.memory_reads.is_empty() && unknown.memory_writes.is_empty());
    }
    let opaque = &effects[&at(16384)];
    assert!(opaque.read_input && opaque.unknown_memory_read);
    assert!(!opaque.unknown_call && !opaque.unknown_memory_write);
    assert!(opaque.memory_reads.is_empty() && opaque.register_inputs.is_empty());
    Ok(())
}

#[test]
fn recursive_displacement_keeps_known_offsets_and_widens() -> Result<(), String> {
    let effects = run([(
        4096,
        "fn @step() -> () {
        entry:
            %p: bv32 = read_reg[0, bv32]
            %x: bv32 = read_mem[bv32, le, align=4] %p
            %next: bv32 = add %p, 4:bv32
            write_reg[0, bv32] %next
            call 0:bv32, 4096:bv32, done
        done:
            ret
    }",
    )])?;
    let step = &effects[&at(4096)];
    assert!(step.unknown_memory_read && !step.unknown_memory_write);
    for offset in [0, 4, 8] {
        assert!(
            step.memory_reads
                .contains(&region(reg(0), offset, Width::B32))
        );
    }
    assert!(!step.unknown_call);
    Ok(())
}
