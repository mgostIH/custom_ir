use arch_common::abi::AAPCS;
use ir_analysis::{
    frame::{FrameContract, SlotLifetime, recover, recover_with_contract},
    slice::{MemoryPolicy, Seed, SliceGraph},
};
use ir_core::{
    ast::{Bits, BlockId, Function, Operand, RegId, ValueId, Width},
    provenance::Site,
    text::parse,
    verify::verify,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use std::collections::{BTreeMap, BTreeSet};

fn fixture(text: &str) -> Result<Function, String> {
    let f = parse(text)?;
    verify(&f)?;
    Ok(f)
}

fn inst(block: u32, point: usize) -> Site {
    Site::Inst(BlockId(block), point)
}

fn term(block: u32) -> Site {
    Site::Term(BlockId(block))
}

fn value(f: &Function, block: usize, point: usize) -> ValueId {
    f.blocks[block].insts[point].results[0].id
}

fn evaluate(
    executable: &Executable<'_>,
    args: &[Bits],
    mut host: impl MachineEnv,
) -> Result<Vec<u64>, String> {
    match executable.start(args)?.run(&mut host, 100)? {
        Exit::Return(values) => Ok(values.iter().map(Bits::low_u64).collect()),
        exit @ (Exit::IndirectJump(_) | Exit::Call(_) | Exit::Trap(_)) => {
            Err(format!("expected a normal return, got {exit:?}"))
        }
    }
}

#[test]
fn terminal_traps_observe_stack_and_registers_without_clobbering_the_other_arm() -> Result<(), String>
{
    for (after_trap, lifetime) in [
        ("trap_exit[7]", SlotLifetime::NonEscaping),
        ("jump done", SlotLifetime::Escaping),
    ] {
        let f = fixture(&format!(
            "fn @trap(%take: bv1) -> bv32 {{
            entry:
                %sp: bv32 = read_reg[13, bv32]
                %slot: bv32 = sub %sp, 8:bv32
                write_reg[11, bv32] %slot
                write_mem[bv32, le, align=4] %slot, 42:bv32
                br_if %take, fault, done
            fault:
                trap[7]
                {after_trap}
            done:
                %value: bv32 = read_mem[bv32, le, align=4] %slot
                ret %value
            }}"
        ))?;
        let frame = recover(&f, &AAPCS)?;
        assert_eq!(frame.slots[&(-8, Width::B32)].lifetime, lifetime);
        assert_eq!(
            frame.scoped.len(),
            usize::from(lifetime == SlotLifetime::NonEscaping)
        );
        let graph = SliceGraph::with_policy(
            &f,
            MemoryPolicy::PlainRam {
                frame: Some(&frame),
            },
        )?;
        let trap = graph.backward(Seed::Site(inst(1, 0)))?;
        assert!(
            trap.sites.contains(&inst(0, 2)),
            "trap observes register write"
        );
        assert!(trap.sites.contains(&inst(0, 3)), "trap observes stack store");
    }
    Ok(())
}

#[test]
fn independent_inputs_and_ram_do_not_change_the_sliced_result() -> Result<(), String> {
    let f = fixture(
        "fn @independent(%addr: bv32, %noise_addr: bv32, %ignored: bv8) -> bv8 {
        entry:
            %deadreg: bv8 = read_reg[3, bv8]
            %deadmem: bv8 = read_mem[bv8, le, align=1] %noise_addr
            %piece: bv8 = xor %deadreg, %deadmem
            %discard: bv8 = xor %piece, %ignored
            %initial: bv8 = read_reg[0, bv8]
            %data: bv8 = read_mem[bv8, le, align=1] %addr
            %result: bv8 = add %initial, %data
            write_reg[4, bv8] %result
            %visible: bv8 = read_reg[4, bv8]
            ret %visible
        }",
    )?;
    let graph = SliceGraph::with_policy(&f, MemoryPolicy::PlainRam { frame: None })?;
    let backward = graph.backward(Seed::Operand(&Operand::Value(value(&f, 0, 8))))?;
    assert_eq!(backward.sites, (4..=8).map(|p| inst(0, p)).collect());
    assert_eq!(backward.params, BTreeSet::from([f.params[0].id]));
    assert_eq!(backward.input_regs, BTreeSet::from([RegId(0)]));
    assert_eq!(backward.memory_reads, BTreeSet::from([inst(0, 5)]));
    assert!(backward.entry_memory);
    let forward = graph.forward(Seed::Site(inst(0, 7)))?;
    assert_eq!(
        forward.sites,
        BTreeSet::from([inst(0, 7), inst(0, 8), term(0)])
    );
    assert!(
        graph
            .forward(Seed::Value(f.params[1].id))?
            .sites
            .contains(&inst(0, 3))
    );
    assert!(
        !graph
            .forward(Seed::Value(f.params[1].id))?
            .sites
            .contains(&inst(0, 7))
    );

    let exe = Executable::new(&f)?;
    let run = |addr, noise_addr, noise, input, data| {
        evaluate(
            &exe,
            &[
                Bits::from_u64(Width::B32, addr),
                Bits::from_u64(Width::B32, noise_addr),
                Bits::from_u64(Width::B8, noise),
            ],
            Ram {
                base: 0,
                bytes: vec![data, 91, noise as u8, !noise as u8],
                regs: BTreeMap::from([
                    (RegId(0), Bits::from_u64(Width::B8, input)),
                    (RegId(3), Bits::from_u64(Width::B8, noise + 1)),
                ]),
            },
        )
    };
    for noise in [0, 11, 99, 255] {
        for noise_addr in [2, 3] {
            assert_eq!(run(0, noise_addr, noise, 7, 42)?, [49]);
        }
    }
    assert_eq!(run(0, 2, 11, 8, 42)?, [50]);
    assert_eq!(run(0, 2, 11, 7, 43)?, [50]);
    assert_eq!(run(1, 2, 11, 7, 42)?, [98]);
    Ok(())
}

#[derive(Default)]
struct StatefulBus {
    memory_events: u64,
    state: u64,
}

impl MachineEnv for StatefulBus {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadMem(address, access) => {
                self.memory_events += 1;
                let result = Bits::from_u64(access.width, self.state);
                self.state += address;
                Ok(Some(result))
            }
            Event::WriteMem(_, _, value) => {
                self.memory_events += 1;
                self.state += value.low_u64();
                Ok(None)
            }
            Event::ReadInput(id, width) => {
                self.state += u64::from(id) * self.memory_events;
                Ok(Some(Bits::from_u64(width, self.memory_events)))
            }
            other @ (Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::Trap(_)
            | Event::Barrier(_)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..)) => Err(format!("unexpected bus event {other:?}")),
        }
    }
}

#[test]
fn generic_bus_slices_ordered_memory_and_input_effects_together() -> Result<(), String> {
    let f = fixture(
        "fn @ordered(%first: bv1, %feed: bv1, %addr: bv32, %payload: bv8) -> (bv8, bv8) {
        entry:
            write_mem[bv8, le, align=1] 0:bv32, %payload
            br_if %first, pop, next
        pop:
            %unused_pop: bv8 = read_mem[bv8, le, align=1] %addr
            jump next
        next:
            br_if %feed, input, finish
        input:
            %unused_input: bv8 = read_input[7, bv8]
            jump finish
        finish:
            %result: bv8 = read_mem[bv8, le, align=1] 0:bv32
            %count: bv8 = read_input[1, bv8]
            ret %result, %count
        }",
    )?;
    let graph = SliceGraph::new(&f)?;
    let read = inst(4, 0);
    let count = inst(4, 1);
    let slice = graph.backward(Seed::Site(read))?;
    assert_eq!(slice.memory_reads, BTreeSet::from([inst(1, 0), read]));
    assert_eq!(slice.input_reads, BTreeSet::from([inst(3, 0)]));
    assert_eq!(slice.params, f.params.iter().map(|p| p.id).collect());
    assert!(slice.entry_memory && slice.entry_host_state);
    for source in [inst(0, 0), inst(1, 0), inst(3, 0)] {
        assert!(slice.sites.contains(&source));
        let forward = graph.forward(Seed::Site(source))?;
        assert!(forward.sites.contains(&read) && forward.sites.contains(&count));
    }

    let exe = Executable::new(&f)?;
    for (first, feed, expected) in [(1, 1, [29, 3]), (1, 0, [15, 3]), (0, 1, [17, 2])] {
        let args = [
            Bits::from_u64(Width::B1, first),
            Bits::from_u64(Width::B1, feed),
            Bits::from_u64(Width::B32, 5),
            Bits::from_u64(Width::B8, 10),
        ];
        assert_eq!(evaluate(&exe, &args, StatefulBus::default())?, expected);
    }
    Ok(())
}

#[test]
fn phi_inputs_carry_empty_arm_control_and_not_sibling_operands() -> Result<(), String> {
    let f = fixture(
        "fn @diamond(%pick: bv1, %left_value: bv8, %right_value: bv8, %ignore: bv8) -> bv8 {
        entry:
            br_if %pick, left, right
        left:
            jump join(%left_value, %ignore)
        right:
            jump join(%right_value, %ignore)
        join(%out: bv8, %other: bv8):
            write_reg[0, bv8] %out
            ret %out
        }",
    )?;
    let graph = SliceGraph::new(&f)?;
    let write = inst(3, 0);
    let branch = Seed::BranchCondition(BlockId(0));
    let slice = graph.backward(Seed::Site(write))?;
    assert_eq!(
        slice.sites,
        BTreeSet::from([term(0), term(1), term(2), write])
    );
    assert_eq!(slice.blocks, (0..4).map(BlockId).collect());
    assert_eq!(slice.params, f.params[..3].iter().map(|p| p.id).collect());
    assert_eq!(
        slice.block_params,
        BTreeSet::from([(BlockId(3), f.blocks[3].params[0].id)])
    );
    assert_eq!(
        graph.backward(branch)?.params,
        BTreeSet::from([f.params[0].id])
    );
    assert!(graph.forward(branch)?.sites.contains(&write));
    assert!(
        !graph
            .forward(Seed::Value(f.params[3].id))?
            .sites
            .contains(&write)
    );
    let exe = Executable::new(&f)?;
    for (pick, expected) in [(0, 22), (1, 11)] {
        assert_eq!(
            evaluate(
                &exe,
                &[
                    Bits::from_u64(Width::B1, pick),
                    Bits::from_u64(Width::B8, 11),
                    Bits::from_u64(Width::B8, 22),
                    Bits::from_u64(Width::B8, 33),
                ],
                Ram::default()
            )?,
            [expected]
        );
    }
    Ok(())
}

#[test]
fn parallel_edges_and_loop_parameters_keep_their_own_version() -> Result<(), String> {
    let f = fixture(
        "fn @parallel(%pick: bv1, %a: bv8, %b: bv8) -> bv8 {
        entry:
            br_if %pick, rotate(%a, %b, 1:bv1), rotate(%b, %a, 1:bv1)
        rotate(%x: bv8, %y: bv8, %again: bv1):
            br_if %again, rotate(%y, %x, 0:bv1), done(%y)
        done(%out: bv8):
            ret %out
        }",
    )?;
    let graph = SliceGraph::new(&f)?;
    let backward = graph.backward(Seed::Site(term(2)))?;
    assert_eq!(backward.params, f.params.iter().map(|p| p.id).collect());
    assert_eq!(backward.block_params.len(), 4);
    assert!(
        graph
            .forward(Seed::BranchCondition(BlockId(0)))?
            .sites
            .contains(&term(2))
    );
    let exe = Executable::new(&f)?;
    for (pick, expected) in [(0, 22), (1, 11)] {
        assert_eq!(
            evaluate(
                &exe,
                &[
                    Bits::from_u64(Width::B1, pick),
                    Bits::from_u64(Width::B8, 11),
                    Bits::from_u64(Width::B8, 22),
                ],
                Ram::default()
            )?,
            [expected]
        );
    }
    Ok(())
}

#[test]
fn register_join_keeps_only_reaching_writes_and_the_empty_arm_choice() -> Result<(), String> {
    let f = fixture(
        "fn @registers(%pick: bv1, %dead: bv8, %live: bv8) -> bv8 {
        entry:
            write_reg[1, bv8] %dead
            write_reg[1, bv8] 7:bv8
            br_if %pick, keep, set
        keep:
            jump join
        set:
            write_reg[1, bv8] %live
            jump join
        join:
            %result: bv8 = read_reg[1, bv8]
            ret %result
        }",
    )?;
    let graph = SliceGraph::new(&f)?;
    let read = inst(3, 0);
    let slice = graph.backward(Seed::Site(read))?;
    assert_eq!(
        slice.params,
        BTreeSet::from([f.params[0].id, f.params[2].id])
    );
    assert!(slice.input_regs.is_empty());
    for site in [inst(0, 1), inst(2, 0), term(0), term(1)] {
        assert!(slice.sites.contains(&site));
        assert!(graph.forward(Seed::Site(site))?.sites.contains(&read));
    }
    assert!(!slice.sites.contains(&inst(0, 0)));
    assert!(!graph.forward(Seed::Site(inst(0, 0)))?.sites.contains(&read));
    Ok(())
}

#[test]
fn a_backedge_to_entry_keeps_the_external_register_version() -> Result<(), String> {
    let f = fixture(
        "fn @entry_loop() -> bv8 {
        entry:
            %r: bv8 = read_reg[1, bv8]
            %again: bv1 = eq %r, 0:bv8
            br_if %again, update, done
        update:
            write_reg[1, bv8] 1:bv8
            jump entry
        done:
            ret %r
        }",
    )?;
    let slice = SliceGraph::new(&f)?.backward(Seed::Site(term(2)))?;
    assert_eq!(slice.input_regs, BTreeSet::from([RegId(1)]));
    assert!(slice.sites.contains(&inst(1, 0)));
    Ok(())
}

#[test]
fn stack_loads_use_exact_reaching_defs_even_within_one_web() -> Result<(), String> {
    let f = fixture(
        "fn @stack(%pick: bv1, %old: bv32, %new: bv32, %last: bv32) -> (bv32, bv32, bv32) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_mem[bv32, le, align=4] %slot, %old
            %early: bv32 = read_mem[bv32, le, align=4] %slot
            br_if %pick, update, keep
        update:
            write_mem[bv32, le, align=4] %slot, %new
            jump join
        keep:
            jump join
        join:
            %late: bv32 = read_mem[bv32, le, align=4] %slot
            write_mem[bv32, le, align=4] %slot, %last
            %final: bv32 = read_mem[bv32, le, align=4] %slot
            ret %early, %late, %final
        }",
    )?;
    let frame = recover(&f, &AAPCS)?;
    let [connected, reused] = frame.scoped.as_slice() else {
        panic!("expected two stack webs")
    };
    assert_eq!(connected.reads, [inst(0, 3), inst(3, 0)]);
    assert_eq!(connected.writes, [inst(0, 2), inst(1, 0)]);
    assert_eq!(reused.reads, [inst(3, 2)]);
    let graph = SliceGraph::with_policy(
        &f,
        MemoryPolicy::PlainRam {
            frame: Some(&frame),
        },
    )?;
    let early = graph.backward(Seed::Value(value(&f, 0, 3)))?;
    let late = graph.backward(Seed::Value(value(&f, 3, 0)))?;
    let final_load = graph.backward(Seed::Value(value(&f, 3, 2)))?;
    assert_eq!(early.params, BTreeSet::from([f.params[1].id]));
    assert_eq!(late.params, f.params[..3].iter().map(|p| p.id).collect());
    assert_eq!(final_load.params, BTreeSet::from([f.params[3].id]));
    assert_eq!(final_load.input_regs, BTreeSet::from([RegId(13)]));
    assert!(!early.sites.contains(&inst(1, 0)));
    assert!(!final_load.sites.contains(&inst(0, 2)));
    assert!(!early.entry_memory && !late.entry_memory && !final_load.entry_memory);
    let forward = graph.forward(Seed::Site(inst(0, 2)))?;
    assert_eq!(
        forward.memory_reads,
        BTreeSet::from([inst(0, 3), inst(3, 0)])
    );
    let coarse = SliceGraph::with_policy(&f, MemoryPolicy::PlainRam { frame: None })?
        .backward(Seed::Site(inst(3, 2)))?;
    assert!(coarse.entry_memory && coarse.sites.contains(&inst(0, 2)));

    let exe = Executable::new(&f)?;
    for (pick, old, new, last, expected_late) in [(0, 5, 6, 7, 5), (1, 8, 9, 7, 9)] {
        for noise in [0xff, 0x11] {
            let ram = Ram {
                base: 0,
                bytes: vec![noise; 32],
                regs: BTreeMap::from([(RegId(13), Bits::from_u64(Width::B32, 32))]),
            };
            let args = [
                Bits::from_u64(Width::B1, pick),
                Bits::from_u64(Width::B32, old),
                Bits::from_u64(Width::B32, new),
                Bits::from_u64(Width::B32, last),
            ];
            assert_eq!(evaluate(&exe, &args, ram)?, [old, expected_late, last]);
        }
    }
    Ok(())
}

#[test]
fn private_stack_slice_keeps_a_reaching_store_across_a_call_and_unrelated_write()
-> Result<(), String> {
    let f = fixture(
        "fn @private(%object: bv32, %old: bv32, %new: bv32) -> (bv32, bv32) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_reg[13, bv32] %slot
            write_mem[bv32, le, align=4] %slot, %old
            write_mem[bv32, le, align=4] %object, %new
            write_reg[0, bv32] %object
            call 0:bv32, 4096:bv32, resume(%slot)
        resume(%address: bv32):
            %local: bv32 = read_mem[bv32, le, align=4] %address
            %incoming: bv32 = read_mem[bv32, le, align=4] %sp
            ret %local, %incoming
        }",
    )?;
    let private = recover(&f, &AAPCS)?;
    let strict = recover_with_contract(&f, &AAPCS, FrameContract::StrictFlatMemory)?;
    let graph = SliceGraph::with_policy(
        &f,
        MemoryPolicy::PlainRam {
            frame: Some(&private),
        },
    )?;
    let local = graph.backward(Seed::Site(inst(1, 0)))?;
    assert_eq!(local.params, BTreeSet::from([f.params[1].id]));
    assert_eq!(local.input_regs, BTreeSet::from([RegId(13)]));
    assert!(local.sites.contains(&inst(0, 3)));
    assert!(!local.sites.contains(&inst(0, 4)));
    assert!(local.opaque_sites.is_empty() && !local.entry_memory);
    assert!(
        !graph
            .forward(Seed::Site(inst(0, 4)))?
            .sites
            .contains(&inst(1, 0))
    );
    assert!(
        graph
            .forward(Seed::Site(inst(0, 3)))?
            .sites
            .contains(&inst(1, 0))
    );
    let incoming = graph.backward(Seed::Site(inst(1, 1)))?;
    assert!(incoming.opaque_sites.contains(&term(0)));
    assert!(incoming.sites.contains(&inst(0, 4)) && incoming.entry_memory);

    for policy in [
        MemoryPolicy::Generic,
        MemoryPolicy::PlainRam { frame: None },
        MemoryPolicy::PlainRam {
            frame: Some(&strict),
        },
    ] {
        let graph = SliceGraph::with_policy(&f, policy)?;
        let local = graph.backward(Seed::Site(inst(1, 0)))?;
        assert_eq!(
            local.params,
            f.params.iter().map(|param| param.id).collect()
        );
        assert!(local.opaque_sites.contains(&term(0)));
        assert!(local.sites.contains(&inst(0, 4)) && local.entry_memory);
    }
    Ok(())
}

#[test]
fn a_private_frame_does_not_drop_opaque_or_exposed_slot_clobbers() -> Result<(), String> {
    for (event, arg) in [("barrier[7]", "%object"), ("", "%slot")] {
        let f = fixture(&format!(
            "fn @exposed(%object: bv32, %old: bv32) -> bv32 {{
            entry:
                %sp: bv32 = read_reg[13, bv32]
                %slot: bv32 = sub %sp, 16:bv32
                write_reg[13, bv32] %slot
                write_mem[bv32, le, align=4] %slot, %old
                write_reg[0, bv32] {arg}
                {event}
                call 0:bv32, 4096:bv32, resume
            resume:
                %local: bv32 = read_mem[bv32, le, align=4] %slot
                ret %local
            }}"
        ))?;
        let frame = recover(&f, &AAPCS)?;
        assert!(frame.scoped.is_empty());
        let graph = SliceGraph::with_policy(
            &f,
            MemoryPolicy::PlainRam {
                frame: Some(&frame),
            },
        )?;
        let local = graph.backward(Seed::Site(inst(1, 0)))?;
        assert!(local.sites.contains(&inst(0, 3)) && local.entry_memory);
        assert!(local.opaque_sites.contains(&term(0)));
        if !event.is_empty() {
            assert!(local.opaque_sites.contains(&inst(0, 5)));
        }
    }
    Ok(())
}

#[test]
fn unresolved_reads_and_overlapping_stores_keep_possible_aliases() -> Result<(), String> {
    let f = fixture(
        "fn @aliases(%unknown: bv32, %word: bv32, %byte: bv8) -> (bv32, bv8) {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            %partial: bv32 = add %slot, 1:bv32
            write_mem[bv32, le, align=4] %slot, %word
            write_mem[bv8, le, align=1] %partial, %byte
            %word_result: bv32 = read_mem[bv32, le, align=4] %slot
            %unknown_result: bv8 = read_mem[bv8, le, align=1] %unknown
            ret %word_result, %unknown_result
        }",
    )?;
    let frame = recover(&f, &AAPCS)?;
    assert!(
        frame
            .slots
            .values()
            .all(|slot| slot.lifetime == SlotLifetime::Escaping)
    );
    let graph = SliceGraph::with_policy(
        &f,
        MemoryPolicy::PlainRam {
            frame: Some(&frame),
        },
    )?;
    for read in [inst(0, 5), inst(0, 6)] {
        let slice = graph.backward(Seed::Site(read))?;
        assert!(slice.sites.contains(&inst(0, 3)) && slice.sites.contains(&inst(0, 4)));
    }
    Ok(())
}

#[test]
fn unresolved_load_can_read_a_proven_exact_stack_store() -> Result<(), String> {
    let f = fixture(
        "fn @unresolved(%unknown: bv32, %value: bv32) -> bv8 {
        entry:
            %sp: bv32 = read_reg[13, bv32]
            %slot: bv32 = sub %sp, 16:bv32
            write_mem[bv32, le, align=4] %slot, %value
            %result: bv8 = read_mem[bv8, le, align=1] %unknown
            ret %result
        }",
    )?;
    let frame = recover(&f, &AAPCS)?;
    assert_eq!(
        frame.slots[&(-16, Width::B32)].lifetime,
        SlotLifetime::NonEscaping
    );
    let graph = SliceGraph::with_policy(
        &f,
        MemoryPolicy::PlainRam {
            frame: Some(&frame),
        },
    )?;
    let slice = graph.backward(Seed::Site(inst(0, 3)))?;
    assert!(slice.sites.contains(&inst(0, 2)) && slice.entry_memory);
    assert!(
        graph
            .forward(Seed::Site(inst(0, 2)))?
            .memory_reads
            .contains(&inst(0, 3))
    );
    Ok(())
}

#[test]
fn opaque_observations_and_clobbers_preserve_both_directions() -> Result<(), String> {
    let f = fixture(
        "fn @opaque(%ptr: bv32, %reg: bv8, %mem: bv8, %passed: bv8) -> (bv8, bv8, bv8, bv8) {
        entry:
            %input: bv8 = read_input[42, bv8]
            write_reg[2, bv8] %reg
            write_mem[bv8, le, align=1] %ptr, %mem
            %device: bv8 = device_read[7, bv8]
            call 0:bv32, 4096:bv32, resumed(%passed)
        resumed(%explicit: bv8):
            %reg_after: bv8 = read_reg[2, bv8]
            %mem_after: bv8 = read_mem[bv8, le, align=1] %ptr
            %input_after: bv8 = read_input[42, bv8]
            ret %reg_after, %mem_after, %input_after, %explicit
        }",
    )?;
    for policy in [
        MemoryPolicy::Generic,
        MemoryPolicy::PlainRam { frame: None },
    ] {
        let graph = SliceGraph::with_policy(&f, policy)?;
        for point in 0..3 {
            let slice = graph.backward(Seed::Site(inst(1, point)))?;
            assert_eq!(slice.params, f.params[..3].iter().map(|p| p.id).collect());
            assert_eq!(slice.opaque_sites, BTreeSet::from([inst(0, 3), term(0)]));
            assert!(slice.input_reads.contains(&inst(0, 0)));
            assert!(slice.entry_memory && slice.other_input_regs && slice.entry_host_state);
        }
        let independent = graph.backward(Seed::Value(f.blocks[1].params[0].id))?;
        assert!(independent.opaque_sites.is_empty());
        assert_eq!(independent.params, BTreeSet::from([f.params[3].id]));
        for site in [inst(0, 1), inst(0, 2), inst(0, 3), term(0)] {
            assert!(graph.forward(Seed::Site(site))?.sites.contains(&inst(1, 0)));
        }
    }
    Ok(())
}

#[test]
fn no_exit_regions_still_carry_reached_seed_control() -> Result<(), String> {
    let f = fixture(
        "fn @no_exit(%choose: bv1) -> () {
        entry:
            br_if %choose, arm, done
        arm:
            jump loop
        loop:
            write_reg[0, bv8] 7:bv8
            jump loop
        done:
            ret
        }",
    )?;
    let graph = SliceGraph::new(&f)?;
    assert_eq!(
        graph.backward(Seed::Site(inst(2, 0)))?.params,
        BTreeSet::from([f.params[0].id])
    );
    Ok(())
}

#[test]
fn budget_errors_and_named_results_do_not_conflate_siblings() -> Result<(), String> {
    let f = fixture(
        "fn @adc(%a: bv8) -> bv8 {
        entry:
            %sum: bv8, %carry: bv1, %overflow: bv1 = adc %a, 1:bv8, 0:bv1
            write_reg[1, bv1] %carry
            ret %sum
        }",
    )?;
    assert!(
        matches!(SliceGraph::build_bounded(&f, MemoryPolicy::Generic, 1), Err(e) if e.contains("budget"))
    );
    let graph = SliceGraph::new(&f)?;
    let forward = graph.forward(Seed::Value(value(&f, 0, 0)))?;
    assert_eq!(forward.sites, BTreeSet::from([inst(0, 0), term(0)]));
    assert!(graph.backward(Seed::BranchCondition(BlockId(0))).is_err());
    assert!(
        graph
            .backward(Seed::Operand(&Operand::Imm(Bits::from_u64(Width::B8, 5))))?
            .sites
            .is_empty()
    );
    Ok(())
}
