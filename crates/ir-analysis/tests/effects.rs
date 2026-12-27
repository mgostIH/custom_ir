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
    ast::{ContextId, RegId, Width},
    provenance::Address,
    text::parse,
};
use std::collections::{BTreeMap, BTreeSet};

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn run<const N: usize>(functions: [(u64, &str); N]) -> Result<BTreeMap<Address, Effects>, String> {
    run_for(ARM, &AAPCS, functions)
}

fn run_for<const N: usize>(
    context: ContextId,
    abi: &Abi<'_>,
    functions: [(u64, &str); N],
) -> Result<BTreeMap<Address, Effects>, String> {
    let functions = functions
        .into_iter()
        .map(|(pc, body)| Ok((Address { context, pc }, parse(body)?)))
        .collect::<Result<BTreeMap<_, _>, String>>()?;
    summarize(&functions, &analyze(&functions, abi)?, abi).map_err(Into::into)
}

fn region(base: RegionBase, offset: i64, width: Width) -> MemoryRegion {
    MemoryRegion {
        base,
        offset,
        arithmetic: AddressArithmetic::Native,
        address_width: Width::B32,
        width,
        stride: None,
    }
}

fn reg(reg: u16) -> RegionBase {
    RegionBase::Register(RegId(reg))
}

#[test]
fn host_observation_distinguishes_terminating_faults_from_callbacks() -> Result<(), String> {
    use ir_analysis::{analyze_with_options, effects::summarize_with_memory, frame::FrameContract};
    use ir_core::MemoryContract;
    let cases = [
        ("trap_exit[1]", true, false, false),
        ("trap_exit[unimplemented]", true, true, false),
        ("trap[unimplemented]\ntrap_exit[unimplemented]", true, true, false),
        ("trap[unimplemented]\nret", true, true, true),
        ("call 0:bv32, 4112:bv32, done\ndone: ret", true, true, false),
        ("trap[1]\nret", true, true, true),
        ("trap[4]\ntrap_exit[4]", true, true, false),
        ("barrier[fence]\nret", false, true, true),
        ("%v: bv8 = device_read[2, bv8]\nret", false, true, true),
        ("device_write[3, bv8] 0:bv8\nret", false, true, true),
        ("call 0:bv32, 32768:bv32, done\ndone: trap_exit[1]", true, true, false),
        ("%target: bv32 = read_reg[4, bv32]\nindirect_jump 0:bv32, %target", false, true, false),
        ("call 0:bv32, 4096:bv32, done\ndone: ret", true, false, false),
        ("br_if 0:bv1, dead, done\ndead: barrier[fence]\nret\ndone: ret", false, false, false),
        ("%r: bv32, %flags: bv5 = fadd[f32, ieee] 0:bv32, 0:bv32, 7:bv3\nret", true, true, false),
        ("%r: bv32, %flags: bv5 = fadd[f32, ieee] 0:bv32, 0:bv32, 0:bv3\nret", false, false, false),
    ];
    let functions: BTreeMap<_, _> = cases.iter().enumerate().map(|(i, (instructions, ..))| {
        Ok((at(4096 + 16 * i as u64), parse(&format!("fn @f() -> () {{\nentry:\n{instructions}\n}}"))?))
    }).collect::<Result<_, String>>()?;
    for (frame, memory) in [
        (FrameContract::AbiPrivateLocals, MemoryContract::Normal),
        (FrameContract::StrictFlatMemory, MemoryContract::Normal),
        (FrameContract::AbiPrivateLocals, MemoryContract::PreciseFaults),
    ] {
        let analysis = analyze_with_options(&functions, &AAPCS, 100_000, &BTreeMap::new(), frame)?;
        let effects = summarize_with_memory(&functions, &analysis, &AAPCS, memory)?;
        for ((_, got), (instructions, trap, observer, concrete)) in effects.iter().zip(cases) {
            let conservative_exit = trap && (frame != FrameContract::AbiPrivateLocals || memory != MemoryContract::Normal);
            assert_eq!(got.trap, trap, "{instructions}");
            assert_eq!(got.host_observer, observer || conservative_exit, "{instructions}: {frame:?} {memory:?}");
            assert_eq!(got.arch_host_observer, concrete || conservative_exit, "{instructions}: {frame:?} {memory:?}");
        }
    }
    Ok(())
}

#[test]
fn concrete_host_observation_propagates_through_a_recursive_component() -> Result<(), String> {
    let effects = run([
        (4096, "fn @caller() -> () {
            entry: call 0:bv32, 8192:bv32, done
            done: ret
        }"),
        (8192, "fn @first() -> () {
            entry: call 0:bv32, 12288:bv32, done
            done: ret
        }"),
        (12288, "fn @second(%again: bv1) -> () {
            entry: br_if %again, recurse, observe
            recurse: call 0:bv32, 8192:bv32, done
            observe: trap[1]
                ret
            done: ret
        }"),
    ])?;
    for pc in [4096, 8192, 12288] {
        let e = &effects[&at(pc)];
        assert!(e.arch_host_observer && e.host_observer_for(None), "PC {pc}");
        assert!(e.trap_resumes, "PC {pc}");
    }
    Ok(())
}

#[test]
fn private_reload_keeps_parameter_relative_effects() -> Result<(), String> {
    let effects = run([(4096, "fn @spilled_arg() -> bv8 {
        entry:
            %arg: bv32 = read_reg[0, bv32]
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, %arg
            jump body
        body:
            %back: bv32 = read_mem[bv32, le, align=4] %slot
            %field: bv32 = add %back, 8:bv32
            %byte: bv8 = read_mem[bv8, le, align=1] %field
            write_reg[13, bv32] %sp
            ret %byte
    }")])?;
    assert!(effects[&at(4096)].memory_reads.contains(&region(reg(0), 8, Width::B8)));
    Ok(())
}

#[test]
fn trap_only_path_does_not_clobber_the_returning_caller() -> Result<(), String> {
    let effects = run([
        (4096, "fn @caller() -> () {
        entry:
            write_reg[4, bv32] 0x02001000:bv32
            call 0:bv32, 8192:bv32, next
        next:
            %base: bv32 = read_reg[4, bv32]
            %field: bv8 = read_mem[bv8, le, align=1] %base
            ret
        }"),
        (8192, "fn @callee(%bad: bv1) -> () {
        entry:
            br_if %bad, fault, normal
        fault:
            write_reg[4, bv32] 99:bv32
            jump terminal
        terminal:
            trap[1]
            trap_exit[1]
        normal:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 4:bv32
            %saved: bv32 = read_reg[4, bv32]
            write_mem[bv32, le, align=4] %slot, %saved
            write_reg[4, bv32] 0:bv32
            %back: bv32 = read_mem[bv32, le, align=4] %slot
            write_reg[4, bv32] %back
            ret
        }"),
    ])?;
    assert!(effects[&at(8192)].preserves(RegId(4)));
    let caller = &effects[&at(4096)];
    assert!(caller.trap);
    assert!(caller.memory_reads.contains(&region(RegionBase::Global(0x02001000), 0, Width::B8)));
    Ok(())
}

#[test]
fn resolved_jump_is_not_a_modeled_memory_exit() -> Result<(), String> {
    let effects = run([(4096, "fn @tail() -> () {
    entry:
        %address: bv32 = const 8192
        indirect_jump 0:bv32, %address
    }"), (8192, "fn @other() -> () { entry: ret }")])?;
    let tail = &effects[&at(4096)];
    assert!(tail.unresolved_indirect && tail.unknown_memory_read && tail.unknown_memory_write);
    assert!(!tail.preserves(RegId(4)));
    Ok(())
}

#[test]
fn open_wrapper_preserves_only_independently_restored_lanes() -> Result<(), String> {
    let effects = run([
        (4096, "fn @caller() -> () {
        entry:
            write_reg[4, bv32] 0x02001000:bv32
            write_reg[5, bv32] 0x02002000:bv32
            call 0:bv32, 8192:bv32, next
        next:
            %kept: bv32 = read_reg[4, bv32]
            %unknown: bv32 = read_reg[5, bv32]
            write_mem[bv8, le, align=1] %kept, 0:bv8
            write_mem[bv8, le, align=1] %unknown, 0:bv8
            ret
        }"),
        (8192, "fn @wrapper() -> () {
        entry:
            %saved: bv32 = read_reg[4, bv32]
            write_reg[8, bv32] %saved
            call 0:bv32, 12288:bv32, next
        next:
            %back: bv32 = read_reg[8, bv32]
            write_reg[4, bv32] %back
            ret
        }"),
        (12288, "fn @restores_carrier() -> () {
        entry:
            %carrier: bv32 = read_reg[8, bv32]
            call 0:bv32, 16384:bv32, next
        next:
            write_reg[8, bv32] %carrier
            ret
        }"),
    ])?;
    let inner = &effects[&at(8192)];
    assert!(inner.returning_writes.is_none() && inner.unknown_call);
    assert!(inner.preserves(RegId(4)) && !inner.preserves(RegId(5)));
    let outer = &effects[&at(4096)];
    assert!(outer.memory_writes.contains(&region(RegionBase::Global(0x02001000), 0, Width::B8)));
    assert!(!outer.memory_writes.contains(&region(RegionBase::Global(0x02002000), 0, Width::B8)));
    assert!(outer.unknown_memory_write);
    Ok(())
}

#[test]
fn saved_lane_overwritten_by_known_callee_loses_its_entry_origin() -> Result<(), String> {
    for event in ["", "barrier[fence]"] {
    let setter = format!("fn @other() -> () {{
        entry: write_reg[4, bv32] 0x02002000:bv32
            {event}
            ret
    }}");
    let effects = run([
        (4096, "fn @caller() -> () {
            entry: %p: bv32 = read_reg[4, bv32]
                write_reg[2, bv32] %p
                call 0:bv32, 8192:bv32, next
            next: %q: bv32 = read_reg[4, bv32]
                %b: bv8 = read_mem[bv8, le, align=1] %q
                ret
        }"),
        (8192, &setter),
    ])?;
    let e = &effects[&at(4096)];
    assert!(!e.memory_reads.iter().any(|r| r.base == reg(4)));
    assert!(e.unknown_memory_read || e.memory_reads.contains(&region(RegionBase::Global(0x02002000), 0, Width::B8)));
    }
    Ok(())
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
    assert!(open.unresolved_indirect && open.unknown_memory_read && open.unknown_memory_write);
    assert!(!open.trap && !open.unknown_call);
    // The read is at one of the two registers, which one is not known.
    assert_eq!(open.memory_reads.iter().map(|region| region.base).collect::<Vec<_>>(),
        [RegionBase::Register(RegId(0)), RegionBase::Register(RegId(1))]);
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

#[test]
fn must_overwrite_intersects_exits_and_rejects_an_earlier_read() -> Result<(), String> {
    let e = run([(4096, "fn @diamond(%choose: bv1) -> bv32 {
        entry: %before: bv32 = read_reg[3, bv32]
            write_reg[3, bv32] 3:bv32
            br_if %choose, left, right
        left: write_reg[1, bv32] 1:bv32
            write_reg[2, bv32] 2:bv32
            ret %before
        right: write_reg[2, bv32] 4:bv32
            ret %before
    }")])?;
    let e = &e[&at(4096)];
    assert_eq!(e.register_outputs, BTreeSet::from([RegId(1), RegId(2), RegId(3)]));
    assert_eq!(e.register_inputs, BTreeSet::from([RegId(3)]));
    assert_eq!(e.must_write_regs, BTreeSet::from([RegId(2)]));
    Ok(())
}

#[test]
fn must_overwrite_handles_zero_iteration_loops_and_recursive_normal_exits() -> Result<(), String> {
    let e = run([
        (4096, "fn @looping(%again: bv1) -> () {
            entry: write_reg[2, bv32] 2:bv32
                jump head
            head: br_if %again, next, done
            next: write_reg[1, bv32] 1:bv32
                jump head
            done: ret
        }"),
        (8192, "fn @recursive(%again: bv1) -> () {
            entry: br_if %again, recurse, base
            recurse: call 0:bv32, 12288:bv32, done
            base: write_reg[1, bv32] 1:bv32
                jump done
            done: ret
        }"),
        (12288, "fn @peer() -> () {
            entry: call 0:bv32, 8192:bv32, done
            done: ret
        }"),
        (16384, "fn @no_base() -> () {
            entry: write_reg[1, bv32] 1:bv32
                call 0:bv32, 16384:bv32, done
            done: ret
        }"),
        (20480, "fn @no_exit() -> () {
            entry: jump spin
            spin: write_reg[1, bv32] 1:bv32
                jump spin
        }"),
    ])?;
    for (pc, expected) in [(4096, &[RegId(2)][..]), (8192, &[RegId(1)]), (12288, &[RegId(1)]),
        (16384, &[]), (20480, &[])] {
        assert_eq!(e[&at(pc)].must_write_regs.iter().copied().collect::<Vec<_>>(), expected, "{pc}");
    }
    Ok(())
}

#[test]
fn entry_reads_pass_through_may_writes_but_not_proved_kills() -> Result<(), String> {
    for (callee, killed) in [
        ("write_reg[1, bv32] 1:bv32\nret", true),
        ("%arg: bv32 = read_reg[1, bv32]\nwrite_reg[1, bv32] 1:bv32\nwrite_reg[0, bv32] %arg\nret", false),
        ("write_reg[1, bv32] 1:bv32\nbarrier[fence]\nret", false),
        ("write_reg[1, bv32] 1:bv32\ntrap[1]\nret", false),
        ("write_reg[1, bv32] 1:bv32\ncall 0:bv32, 28672:bv32, exit\nexit: ret", false),
        ("write_reg[1, bv32] 1:bv32\nindirect_jump 0:bv32, 24576:bv32", false),
    ] {
        let callee_body = format!("fn @callee() -> () {{ entry: {callee} }}");
        let e = run([
            (4096, "fn @caller() -> () {
                entry: call 0:bv32, 8192:bv32, second
                second: call 0:bv32, 12288:bv32, exit
                exit: ret
            }"),
            (8192, &callee_body),
            (12288, "fn @consumer() -> bv32 {
                entry: %arg: bv32 = read_reg[1, bv32]
                    ret %arg
            }"),
        ])?;
        assert_eq!(e[&at(8192)].must_write_regs.contains(&RegId(1)), killed, "{callee}");
        assert_eq!(e[&at(4096)].register_inputs.contains(&RegId(1)), !killed, "{callee}");
        assert_eq!(e[&at(4096)].direct_inputs.contains(&RegId(1)), !killed, "{callee}");
    }
    Ok(())
}

#[test]
fn only_closed_noreturn_calls_stop_direct_reads_and_openness_at_the_continuation() -> Result<(), String> {
    for (reason, open) in [("1", false), ("unimplemented", true)] {
        let callee = format!("fn @callee() -> () {{
            entry: %arg: bv32 = read_reg[1, bv32]
                write_reg[0, bv32] %arg
                trap_exit[{reason}]
        }}");
        let effects = run([
            (4096, "fn @caller() -> bv32 {
                entry: call 0:bv32, 8192:bv32, next
                next: %arg: bv32 = read_reg[2, bv32]
                    call 0:bv32, 32768:bv32, done
                done: ret %arg
            }"),
            (8192, &callee),
        ])?;
        let caller = &effects[&at(4096)];
        let expected = BTreeSet::from([RegId(if open { 2 } else { 1 })]);
        assert_eq!(caller.direct_inputs, expected);
        assert_eq!(caller.register_inputs.contains(&RegId(2)), open);
        assert_eq!(caller.register_inputs_open, open);
        assert!(!effects[&at(8192)].declared_noreturn);
        assert!(!effects[&at(8192)].can_return);
    }
    Ok(())
}

#[test]
fn precise_x86_faults_block_an_otherwise_known_register_kill() -> Result<(), String> {
    use arch_common::registers::x86::LONG;
    use arch_common::abi::SYSV;
    use ir_analysis::effects::summarize_with_memory;
    use ir_core::MemoryContract;
    let at = |pc| Address { context: LONG, pc };
    let reg = SYSV.results[0];
    let callee = format!("fn @callee() -> () {{
        entry: %data: bv64 = read_mem[bv64, le, align=8] 8192:bv64
            write_reg[{}, bv64] %data
            ret
    }}", reg.0);
    let caller = format!("fn @caller() -> bv64 {{
        entry: call {}:bv32, 8192:bv64, next
        next: %data: bv64 = read_reg[{}, bv64]
            ret %data
    }}", LONG.0, reg.0);
    let fs = BTreeMap::from([(at(4096), parse(&caller)?), (at(8192), parse(&callee)?)]);
    let analysis = analyze(&fs, &SYSV)?;
    let normal = summarize_with_memory(&fs, &analysis, &SYSV, MemoryContract::Normal)?;
    let precise = summarize_with_memory(&fs, &analysis, &SYSV, MemoryContract::PreciseFaults)?;
    assert!(normal[&at(8192)].must_write_regs.contains(&reg));
    assert!(!normal[&at(4096)].register_inputs.contains(&reg));
    assert!(!normal[&at(8192)].host_observer && !normal[&at(4096)].host_observer);
    assert!(!normal[&at(8192)].arch_host_observer && !normal[&at(4096)].arch_host_observer);
    assert!(precise[&at(8192)].must_write_regs.is_empty());
    assert!(precise[&at(4096)].register_inputs.contains(&reg));
    assert!(precise[&at(8192)].host_observer && precise[&at(4096)].host_observer);
    assert!(precise[&at(8192)].arch_host_observer && precise[&at(4096)].arch_host_observer);
    Ok(())
}

fn word_region(base: RegionBase, offset: i64, outer_offset: i64) -> MemoryRegion {
    MemoryRegion {
        address_width: Width::B64,
        arithmetic: AddressArithmetic::SignExtended {
            word: Width::B32,
            outer_offset,
        },
        ..region(base, offset, Width::B8)
    }
}

#[test]
fn word_call_rebases_constants_without_collapsing_native_addresses() -> Result<(), String> {
    let effects = run_for(
        MIPS,
        &O32,
        [
            (
                4096,
                "fn @caller() -> () {
            entry:
                write_reg[4, bv64] 0x7ffffffc:bv64
                call 0:bv32, 8192:bv64, tagged
            tagged:
                write_reg[4, bv64] 0x123456787ffffffc:bv64
                call 0:bv32, 8192:bv64, wrap
            wrap:
                write_reg[4, bv64] 0xfffffffffffffffc:bv64
                call 0:bv32, 8192:bv64, done
            done:
                ret
            }",
            ),
            (
                8192,
                "fn @callee() -> () {
            entry:
                %base: bv64 = read_reg[4, bv64]
                %native: bv64 = add %base, 4:bv64
                %low: bv32 = trunc[bv32] %base
                %word: bv32 = add %low, 4:bv32
                %extended: bv64 = sext[bv64] %word
                %outer: bv64 = add %extended, 8:bv64
                %n: bv8 = read_mem[bv8, be, align=1] %native
                %w: bv8 = read_mem[bv8, be, align=1] %extended
                %o: bv8 = read_mem[bv8, be, align=1] %outer
                ret
            }",
            ),
        ],
    )?;
    let caller = &effects[&Address { context: MIPS, pc: 4096 }];
    let callee = &effects[&Address { context: MIPS, pc: 8192 }];
    let native = |base, offset| MemoryRegion {
        address_width: Width::B64,
        ..region(base, offset, Width::B8)
    };
    assert_eq!(
        callee.memory_reads,
        BTreeSet::from([
            native(reg(4), 4),
            word_region(reg(4), 4, 0),
            word_region(reg(4), 4, 8),
        ])
    );
    assert_eq!(
        caller.memory_reads,
        BTreeSet::from(
            [
                0x0000_0000_8000_0000,
                0x1234_5678_8000_0000,
                0xffff_ffff_8000_0000,
                0xffff_ffff_8000_0008,
                0,
                8,
            ]
            .map(|address| native(RegionBase::Global(address), 0))
        )
    );
    assert!(!caller.unknown_memory_read && !callee.unknown_memory_read);
    Ok(())
}

#[test]
fn word_call_projects_offsets_without_moving_native_stride_inside_sext() -> Result<(), String> {
    let effects = run_for(
        MIPS,
        &O32,
        [
            (
                4096,
                "fn @caller() -> () {
            entry:
                %root: bv64 = read_reg[6, bv64]
                %native: bv64 = add %root, 0x17ffffff0:bv64
                %low: bv32 = trunc[bv32] %native
                %word: bv32 = add %low, 8:bv32
                %extended: bv64 = sext[bv64] %word
                %outer: bv64 = add %extended, 4:bv64
                write_reg[4, bv64] %outer
                call 0:bv32, 8192:bv64, tagged
            tagged:
                write_reg[4, bv64] 0x123456787ffffff0:bv64
                call 0:bv32, 8192:bv64, done
            done:
                ret
            }",
            ),
            (
                8192,
                "fn @callee() -> () {
            entry:
                %base: bv64 = read_reg[4, bv64]
                %index: bv64 = read_reg[5, bv64]
                %base_low: bv32 = trunc[bv32] %base
                %index_low: bv32 = trunc[bv32] %index
                %scale: bv32 = shl %index_low, 2:bv32
                %sum: bv32 = add %base_low, %scale
                %inner: bv32 = add %sum, 12:bv32
                %ext: bv64 = sext[bv64] %inner
                %elem: bv64 = add %ext, 4:bv64
                %v: bv8 = read_mem[bv8, be, align=1] %elem
                %off: bv64 = add %base, 20:bv64
                write_mem[bv8, be, align=1] %off, %v
                %wide: bv64 = shl %index, 3:bv64
                %array: bv64 = add %base, %wide
                write_mem[bv8, be, align=1] %array, %v
                ret
            }",
            ),
        ],
    )?;
    let caller = &effects[&Address { context: MIPS, pc: 4096 }];
    let callee = &effects[&Address { context: MIPS, pc: 8192 }];
    let stride = Some(Stride {
        step: 4,
        index_bounds: None,
    });
    assert_eq!(
        callee.memory_reads,
        BTreeSet::from([MemoryRegion {
            stride,
            ..word_region(reg(4), 12, 4)
        }])
    );
    assert_eq!(
        caller.memory_reads,
        BTreeSet::from([
            MemoryRegion {
                stride,
                ..word_region(reg(6), -0x7fff_fff8, 4)
            },
            MemoryRegion {
                stride,
                ..word_region(RegionBase::Global(0x7fff_fffc), 0, 4)
            },
        ])
    );
    assert_eq!(
        caller.memory_writes,
        BTreeSet::from([
            word_region(reg(6), 0x7fff_fff8, 24),
            MemoryRegion {
                address_width: Width::B64,
                ..region(RegionBase::Global(0x1234_5678_8000_0004), 0, Width::B8)
            },
            MemoryRegion {
                address_width: Width::B64,
                stride: Some(Stride {
                    step: 8,
                    index_bounds: None,
                }),
                ..region(RegionBase::Global(0x1234_5678_7fff_fff0), 0, Width::B8)
            },
        ])
    );
    assert!(!caller.unknown_memory_read);
    assert!(!callee.unknown_memory_write);
    assert!(caller.unknown_memory_write);
    Ok(())
}

/// A leaf returns one of two global addresses; its caller stores a byte
/// through the result.
const TWO_PLACE_LEAF: &str = "fn @pick() -> () {
    entry:
        %which: bv1 = read_input[1, bv1]
        %p: bv32 = select %which, 0x02000000:bv32, 0x03000004:bv32
        write_reg[0, bv32] %p
        ret
}";
const STORE_THROUGH_RESULT: &str = "fn @store() -> () {
    entry:
        call 0:bv32, 8192:bv32, done
    done:
        %p: bv32 = read_reg[0, bv32]
        write_mem[bv8, le, align=1] %p, 1:bv8
        ret
}";

/// Round 16: a live module analyzes a resident callee before its caller,
/// so the caller places a store through what the callee returns, as an
/// index built one component at a time does, instead of leaving it unknown.
#[test]
fn a_resident_callee_return_places_the_callers_store() -> Result<(), String> {
    let effects = run([(4096, STORE_THROUGH_RESULT), (8192, TWO_PLACE_LEAF)])?;
    let caller = &effects[&at(4096)];
    assert!(!caller.unknown_memory_write, "{caller:?}");
    for address in [0x0200_0000, 0x0300_0004] {
        assert!(caller.memory_writes.contains(&region(RegionBase::Global(address), 0, Width::B8)), "{caller:?}");
    }
    // The caller's own store is placed at one of two places, both listed.
    let [placed] = caller.placed_accesses.as_slice() else { panic!("one placed store: {caller:?}") };
    assert!(placed.write && placed.places == 2 && placed.regions.len() == 2, "{placed:?}");
    Ok(())
}

/// What a body touches relative to its arguments or frame is counted, not
/// listed, and the null pointer among several places is never listed.
#[test]
fn relative_and_null_places_are_counted_not_listed() -> Result<(), String> {
    let effects = run([(4096, "fn @rel() -> () {
        entry:
            %arg: bv32 = read_reg[0, bv32]
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 8:bv32
            write_mem[bv32, le, align=4] %slot, %arg
            %which: bv1 = read_input[1, bv1]
            %maybe: bv32 = select %which, 0:bv32, 0x02000000:bv32
            write_mem[bv8, le, align=1] %maybe, 1:bv8
            %v: bv32 = read_mem[bv32, le, align=4] %arg
            write_reg[1, bv32] %v
            ret
    }")])?;
    let e = &effects[&at(4096)];
    assert_eq!(e.relative_places.entry, [1, 0], "{e:?}");
    assert_eq!(e.relative_places.frame, [0, 0], "private slot: {e:?}");
    assert_eq!(e.relative_places.other, [0, 1], "omitted low address: {e:?}");
    let [placed] = e.placed_accesses.as_slice() else { panic!("one placed store: {e:?}") };
    assert_eq!((placed.places, placed.regions.as_slice()), (2, &[region(RegionBase::Global(0x0200_0000), 0, Width::B8)][..]));
    Ok(())
}

/// Round 16: a declared byte range is one access at a bounded index, so a
/// 512-byte declaration is one region instead of 512.
#[test]
fn a_declared_range_is_one_bounded_region() -> Result<(), String> {
    let contract: ir_analysis::project::contracts::CalleeContract = serde_json::from_str(r#"{
        "address": [0, 8192], "evidence": "test", "reads": [0], "writes": [],
        "memory_reads": {"ranges": [{"register": 0, "start": 4, "end": 12}]},
        "memory_writes": {"ranges": [{"start": 50363904, "end": 50364416}, {"start": 67109384, "end": 67109385}]}
    }"#).map_err(|e| e.to_string())?;
    let body = contract.model(Width::B32, &|reg| (reg.0 < 16).then_some(Width::B32))?;
    let functions = BTreeMap::from([(at(8192), body)]);
    let effects = summarize(&functions, &analyze(&functions, &AAPCS)?, &AAPCS)?;
    let e = &effects[&at(8192)];
    let bounded = |base, offset, high| MemoryRegion { stride: Some(Stride { step: 1, index_bounds: Some((0, high)) }), ..region(base, offset, Width::B8) };
    assert_eq!(e.memory_writes, BTreeSet::from([bounded(RegionBase::Global(0x0300_7e00), 0, 511),
        region(RegionBase::Global(0x0400_0208), 0, Width::B8)]), "{e:?}");
    assert_eq!(e.memory_reads, BTreeSet::from([bounded(reg(0), 4, 7)]), "{e:?}");
    assert!(!e.unknown_memory_read && !e.unknown_memory_write);
    Ok(())
}

#[test]
fn guarded_select_fields_are_instantiated_only_at_proved_calls() -> Result<(), Box<dyn std::error::Error>> {
    use ir_analysis::{
        AccessKind, Field,
        effects::{DelegationLimits, Transfers, summarize_region_with_variants},
        module::{AnalysisTimes, Region, analyze_region},
        specialization::{self, Build, Catalog, Counts, Footprints, RegisterContext},
    };
    use std::sync::Arc;

    let callee = at(8192);
    let leaf = BTreeMap::from([(callee, parse("fn @access() -> () {
        entry:
            %base: bv32 = read_reg[0, bv32]
            %tag: bv32 = read_reg[1, bv32]
            %zero: bv1 = eq %tag, 0:bv32
            %left: bv32 = add %base, 4:bv32
            %right: bv32 = add %base, 12:bv32
            %address: bv32 = select %zero, %left, %right
            %value: bv32 = read_mem[bv32, le, align=4] %address
            write_mem[bv32, le, align=4] %address, %value
            ret
    }")?)]);
    let callers = BTreeMap::from([
        (at(12288), parse("fn @exact() -> () {
            entry:
                write_reg[1, bv32] 0:bv32
                call 0:bv32, 8192:bv32, done
            done:
                ret
        }")?),
        (at(16384), parse("fn @interval() -> () {
            entry:
                %tag: bv32 = read_reg[1, bv32]
                %nonzero: bv1 = ne %tag, 0:bv32
                br_if %nonzero, upper, done
            upper:
                %small: bv1 = ule %tag, 3:bv32
                br_if %small, invoke, done
            invoke:
                call 0:bv32, 8192:bv32, done
            done:
                ret
        }")?),
        (at(20480), parse("fn @unproved() -> () {
            entry:
                call 0:bv32, 8192:bv32, done
            done:
                ret
        }")?),
    ]);

    let context = RegisterContext { abi: &AAPCS, image: None };
    let bodies: Vec<_> = leaf.values().chain(callers.values()).collect();
    let addresses = leaf.keys().chain(callers.keys()).copied().zip(0..).collect();
    let mut catalog: Vec<_> = bodies.iter().map(|f| Catalog::inspect(f, &AAPCS)).collect();
    let demands = specialization::plan(&mut catalog, &addresses, &[vec![0], vec![1], vec![2], vec![3]],
        &[0, 1, 2, 3], &AAPCS, |i, item, masks, _| item.resolve(bodies[i], context, masks).expect("same-catalog masks"))
        .expect("matching layouts");

    let mut counts = Counts::default();
    let mut times = AnalysisTimes::default();
    let mut schemes = BTreeMap::new();
    let sources = BTreeMap::new();
    let generic = analyze_region(&leaf, &AAPCS, 100_000, &sources, None, Region {
        imports: &BTreeMap::new(), wanted: &BTreeSet::from([callee]), exports: &mut schemes,
        times: &mut times, frame_contract: Default::default(), guard: None, counts: &mut counts,
        code: None, footprint_only: false,
    })?;
    let generic_effects = summarize(&leaf, &generic, &AAPCS)?;
    let imported = BTreeMap::from([(callee, Arc::new(generic_effects[&callee].clone().for_import()))]);
    let build = Build {
        addr: callee, function: bodies[0], source: &Default::default(), context, frame: &generic.frames[&callee],
        private_stack_values: false, demand: &demands[0], imports: &BTreeMap::new(), code: None,
    };
    let scheme = schemes.get_mut(&callee).ok_or("missing generic scheme")?;
    specialization::build(build, scheme, &mut times, &mut counts);
    let limits = DelegationLimits::default();
    let footprints = specialization::footprints(build, scheme, Footprints {
        imports: &imported, variants: &BTreeMap::new(), limits,
    }, &mut times);
    let variants = BTreeMap::from([(callee, Arc::new(footprints))]);
    let analysis = analyze_region(&callers, &AAPCS, 100_000, &sources, None, Region {
        imports: &schemes, wanted: &BTreeSet::new(), exports: &mut BTreeMap::new(),
        times: &mut times, frame_contract: Default::default(), guard: None, counts: &mut counts,
        code: None, footprint_only: false,
    })?;
    let effects = summarize_region_with_variants(&callers, &analysis, &AAPCS, &imported, Some(&variants),
        &Transfers::default(), &sources, limits)?.effects;

    for (pc, offsets) in [(12288, &[4][..]), (16384, &[12][..]), (20480, &[4, 12][..])] {
        let caller = at(pc);
        let ty = &analysis.types[analysis.signatures[&caller].inputs[&RegId(0)].0];
        let effect = &effects[&caller];
        let regions: BTreeSet<_> = offsets.iter().map(|&offset| region(reg(0), offset, Width::B32)).collect();
        assert_eq!(effect.memory_reads, regions, "{caller:?}");
        assert_eq!(effect.memory_writes, regions, "{caller:?}");
        assert!(!effect.unknown_memory_read && !effect.unknown_memory_write, "{caller:?}");
        for offset in [4, 12] {
            for access in [AccessKind::Load, AccessKind::Store] {
                let field = Field { offset, width: Width::B32, access, big_endian: false };
                assert_eq!(ty.field(&field).is_some(), offsets.contains(&offset), "{caller:?}: {field:?}");
            }
        }
    }
    Ok(())
}
