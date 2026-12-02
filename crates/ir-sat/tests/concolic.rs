use std::collections::{BTreeMap, BTreeSet};

use ir_core::ast::{Bits, Width};
use ir_core::provenance::Address;
use ir_core::text::parse;
use ir_eval::memory::Ram;
use ir_eval::trace::Request;
use ir_eval::{Event, Exit, MachineEnv};
use ir_sat::concolic::{Concolic, Config, Coverage, Goal, InputRead, Inputs, Limits};

fn u8_bits(byte: u8) -> Bits {
    Bits::from_u64(Width::B8, u64::from(byte))
}

fn ram(inputs: &Inputs) -> Result<Ram, String> {
    let mut ram = Ram {
        bytes: vec![0; 64],
        ..Ram::default()
    };
    for (&address, &byte) in &inputs.memory {
        let address = usize::try_from(address).map_err(|error| error.to_string())?;
        let cell = ram.bytes.get_mut(address).ok_or("test input out of RAM")?;
        *cell = byte;
    }
    Ok(ram)
}

#[test]
fn concrete_execution_replays_exactly_without_a_graph() -> Result<(), String> {
    let f = parse(
        "fn @concrete(%x: bv8) -> bv8 {
        entry:
            %sum: bv8 = add %x, 7:bv8
            write_reg[3, bv8] %sum
            %v: bv8 = read_reg[3, bv8]
            %cond: bv1 = eq %v, 13:bv8
            br_if %cond, join(%v), join(0:bv8)
        join(%out: bv8):
            ret %out
    }",
    )?;
    let program = Concolic::new(&f, Config::default())?;
    let seed = Inputs {
        params: vec![u8_bits(6)],
        ..Inputs::default()
    };
    let mut records = Vec::new();
    let run = program.record(&seed, &mut Ram::default(), 10, &mut records)?;
    assert!(!run.has_symbolic_inputs());
    let expected = Exit::Return(vec![u8_bits(13)]);
    assert_eq!(run.execution().exit, expected);
    assert_eq!(run.execution().branches().len(), 1);
    assert!(run.execution().branches()[0].taken);
    let alternatives = run.alternatives(&Coverage::default(), 0)?;
    assert!(alternatives.branches.is_empty() && alternatives.indirect_complete);
    assert_eq!(records.len(), 2);
    let replayed = program.replay(&seed, records.clone(), &expected, 10)?;
    assert!(!replayed.has_symbolic_inputs());
    assert_eq!(replayed.execution().branches(), run.execution().branches());
    assert!(
        matches!(program.replay(&seed, records[..1].iter().cloned(), &expected, 10), Err(error) if error.contains("trace ended"))
    );
    assert!(
        matches!(program.replay(&seed, records.iter().cloned().chain(records[..1].iter().cloned()), &expected, 10), Err(error) if error.contains("unconsumed trace"))
    );
    assert!(
        matches!(program.replay(&seed, records.clone(), &Exit::Return(vec![u8_bits(0)]), 10), Err(error) if error.contains("replay exit"))
    );
    let changed = Inputs {
        params: vec![u8_bits(5)],
        ..Inputs::default()
    };
    assert!(
        matches!(program.replay(&changed, records, &expected, 10), Err(error) if error.contains("trace event 0"))
    );
    Ok(())
}

#[test]
fn overwritten_initial_ram_does_not_create_symbols_and_mismatches_fail_closed() -> Result<(), String>
{
    let f = parse(
        "fn @overwrite() -> bv8 {
        entry:
            write_mem[bv8, le, align=1] 16:bv16, 42:bv8
            %out: bv8 = read_mem[bv8, le, align=1] 16:bv16
            ret %out
    }",
    )?;
    let config = Config {
        ram: std::iter::once(0..=63).collect(),
        ..Config::default()
    };
    let program = Concolic::new(&f, config.clone())?;
    let seed = Inputs {
        memory: BTreeMap::from([(16, 13)]),
        ..Inputs::default()
    };
    let run = program.run(&seed, &mut ram(&seed)?, 4)?;
    assert!(!run.has_symbolic_inputs());
    assert_eq!(run.execution().exit, Exit::Return(vec![u8_bits(42)]));

    let load = parse(
        "fn @load() -> bv8 {
        entry:
            %in: bv8 = read_mem[bv8, le, align=1] 16:bv16
            ret %in
    }",
    )?;
    let program = Concolic::new(&load, config)?;
    assert!(
        matches!(program.run(&seed, &mut ram(&Inputs::default())?, 4), Err(error) if error.contains("RAM differs from shadow"))
    );
    Ok(())
}

#[test]
fn a_branch_flip_keeps_the_symbolic_prefix_and_selected_same_block_edge() -> Result<(), String> {
    let f = parse(
        "fn @prefix(%x: bv8) -> bv8 {
        entry:
            %low: bv1 = ult %x, 128:bv8
            br_if %low, check(%x), check(255:bv8)
        check(%val: bv8):
            %sum: bv8, %carry: bv1, %overflow: bv1 = adc %val, 1:bv8, 0:bv1
            br_if %carry, finish(%sum), finish(%val)
        finish(%out: bv8):
            ret %out
    }",
    )?;
    let program = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            ..Config::default()
        },
    )?;
    let seed = Inputs {
        params: vec![u8_bits(15)],
        ..Inputs::default()
    };
    let run = program.run(&seed, &mut Ram::default(), 8)?;
    assert_eq!(run.execution().exit, Exit::Return(vec![u8_bits(15)]));
    let alternatives = run.alternatives(&Coverage::default(), 0)?;
    let [candidate] = alternatives.branches.as_slice() else {
        return Err("the prefix makes the second branch unflippable".into());
    };
    let Goal::Branch(branch) = candidate.goal else {
        return Err("expected a branch goal".into());
    };
    assert_eq!(branch.site, run.execution().branches()[0].site);
    assert!(!branch.taken);
    let witness = program.run(&candidate.inputs, &mut Ram::default(), 8)?;
    assert!(candidate.reaches(witness.execution()));
    assert_eq!(witness.execution().exit, Exit::Return(vec![u8_bits(0)]));
    assert!(witness.execution().branches()[1].taken);
    Ok(())
}

#[test]
fn exploration_shadows_endian_memory_registers_and_parallel_loop_arguments() -> Result<(), String> {
    let f = parse(
        "fn @bytes() -> bv8 {
        entry:
            %in: bv16 = read_mem[bv16, be, align=1] 16:bv16
            write_mem[bv16, le, align=1] 18:bv16, %in
            write_mem[bv8, le, align=1] 19:bv16, 52:bv8
            %out: bv16 = read_mem[bv16, be, align=1] 18:bv16
            write_reg[4, bv16] %out
            %r: bv16 = read_reg[4, bv16]
            jump turn(%r, 0:bv16, 0:bv8)
        turn(%a: bv16, %b: bv16, %i: bv8):
            %next: bv8 = add %i, 1:bv8
            %first: bv1 = eq %i, 0:bv8
            br_if %first, turn(%b, %a, %next), check(%a, %b)
        check(%zero: bv16, %test: bv16):
            %swapped: bv1 = eq %zero, 0:bv16
            br_if %swapped, test(%test), fail
        test(%word: bv16):
            %ok: bv1 = eq %word, 0xa534:bv16
            br_if %ok, success, fail
        success:
            ret 1:bv8
        fail:
            ret 0:bv8
    }",
    )?;
    let program = Concolic::new(
        &f,
        Config {
            ram: std::iter::once(0..=63).collect(),
            ..Config::default()
        },
    )?;
    let seed = Inputs {
        memory: BTreeMap::from([(16, 0x40), (17, 0x12)]),
        ..Inputs::default()
    };
    let limits = Limits {
        fuel: 40,
        runs: 1,
        indirect_targets: 0,
    };
    let bounded = program.explore(seed.clone(), limits, ram)?;
    assert!(bounded.run_limit_reached);
    assert_eq!(bounded.runs.len(), 1);
    let exploration = program.explore(seed, Limits { runs: 4, ..limits }, ram)?;
    assert!(exploration.failures.is_empty());
    assert!(!exploration.run_limit_reached);
    assert!(exploration.indirect_complete);
    let [first, second] = exploration.runs.as_slice() else {
        return Err("expected one alternate run".into());
    };
    assert_eq!(first.exit, Exit::Return(vec![u8_bits(0)]));
    assert_eq!(second.exit, Exit::Return(vec![u8_bits(1)]));
    assert_eq!(second.inputs.memory.get(&17), Some(&0xa5));
    assert_eq!(
        second
            .branches()
            .iter()
            .map(|branch| branch.taken)
            .collect::<Vec<_>>(),
        [true, false, true, true]
    );
    assert_eq!(exploration.coverage.branches.len(), 5);

    let mut records = Vec::new();
    program.record(
        &second.inputs,
        &mut ram(&second.inputs)?,
        limits.fuel,
        &mut records,
    )?;
    let replay = program.replay(&second.inputs, records, &second.exit, limits.fuel)?;
    assert_eq!(replay.execution().branches(), second.branches());
    assert!(replay.has_symbolic_inputs());
    Ok(())
}

struct InputHost {
    inputs: BTreeMap<InputRead, Bits>,
    next: usize,
}

impl InputHost {
    fn new(inputs: &Inputs) -> Self {
        Self {
            inputs: inputs.reads.clone(),
            next: 0,
        }
    }
}

impl MachineEnv for InputHost {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadInput(id, Width::B8) => {
                let read = InputRead {
                    id,
                    occurrence: self.next,
                };
                self.next += 1;
                Ok(Some(
                    self.inputs
                        .get(&read)
                        .cloned()
                        .unwrap_or_else(|| u8_bits(0x10)),
                ))
            }
            Event::DeviceRead(7, Width::B8) => Ok(Some(u8_bits(0x10))),
            Event::DeviceWrite(8, value) if value == &u8_bits(0x10) => Ok(None),
            Event::ReadInput(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..)
            | Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadMem(..)
            | Event::WriteMem(..)
            | Event::Trap(_)
            | Event::Barrier(_) => Err(format!("unexpected event {event:?}")),
        }
    }
}

#[test]
fn input_occurrences_and_opaque_devices_stay_distinct() -> Result<(), String> {
    let f = parse(
        "fn @inputs(%p: bv8) -> bv8 {
        entry:
            %first: bv8 = read_input[7, bv8]
            device_write[8, bv8] %first
            %dev: bv8 = device_read[7, bv8]
            %second: bv8 = read_input[7, bv8]
            %same: bv1 = eq %first, %dev
            br_if %same, check, fail
        check:
            %sum: bv8 = add %second, %p
            %wanted: bv1 = eq %sum, 0xa5:bv8
            br_if %wanted, success, fail
        success:
            ret 1:bv8
        fail:
            ret 0:bv8
    }",
    )?;
    let config = Config {
        parameters: BTreeSet::from([0]),
        read_inputs: BTreeSet::from([7]),
        ..Config::default()
    };
    let program = Concolic::new(&f, config)?;
    let seed = Inputs {
        params: vec![u8_bits(0)],
        ..Inputs::default()
    };
    let mut original_records = Vec::new();
    let run = program.record(&seed, &mut InputHost::new(&seed), 20, &mut original_records)?;
    let alternatives = run.alternatives(&Coverage::default(), 0)?;
    let [candidate] = alternatives.branches.as_slice() else {
        return Err("device write must fix the first read".into());
    };
    let first = InputRead {
        id: 7,
        occurrence: 0,
    };
    let second = InputRead {
        id: 7,
        occurrence: 1,
    };
    assert_eq!(candidate.inputs.reads.len(), 2);
    assert_eq!(candidate.inputs.reads[&first], u8_bits(0x10));
    assert_eq!(
        (candidate.inputs.reads[&second].low_u64() + candidate.inputs.params[0].low_u64()) as u8,
        0xa5
    );
    assert_eq!(
        original_records[0].request,
        Request::ReadInput(7, Width::B8)
    );
    assert_eq!(
        original_records[2].request,
        Request::DeviceRead(7, Width::B8)
    );
    assert_eq!(
        original_records[3].request,
        Request::ReadInput(7, Width::B8)
    );
    assert!(
        program
            .replay(
                &candidate.inputs,
                original_records,
                &run.execution().exit,
                20
            )
            .is_err()
    );

    let mut records = Vec::new();
    let changed = program.record(
        &candidate.inputs,
        &mut InputHost::new(&candidate.inputs),
        20,
        &mut records,
    )?;
    assert_eq!(changed.execution().exit, Exit::Return(vec![u8_bits(1)]));
    assert!(candidate.reaches(changed.execution()));
    let re = program.replay(&candidate.inputs, records, &changed.execution().exit, 20)?;
    assert!(candidate.reaches(re.execution()));
    Ok(())
}

#[test]
fn indirect_enumeration_is_distinct_bounded_and_address_constrained() -> Result<(), String> {
    let f = parse(
        "fn @dispatch(%addr: bv8, %choice: bv3, %mode: bv1) -> () {
        entry:
            %loaded: bv8 = read_mem[bv8, le, align=1] %addr
            %fixed: bv1 = eq %addr, 16:bv8
            br_if %fixed, jump, fail
        jump:
            %pc: bv3 = and %choice, 3:bv3
            %context: bv32 = zext[bv32] %mode
            indirect_jump %context, %pc
        fail:
            ret
    }",
    )?;
    let config = Config {
        parameters: BTreeSet::from([0, 1, 2]),
        ram: std::iter::once(0..=63).collect(),
        ..Config::default()
    };
    let program = Concolic::new(&f, config)?;
    let seed = Inputs {
        params: vec![
            u8_bits(16),
            Bits::from_u64(Width::B3, 0),
            Bits::from_u64(Width::B1, 0),
        ],
        ..Inputs::default()
    };
    let run = program.run(&seed, &mut ram(&seed)?, 10)?;
    let observed = run.execution().indirect.ok_or("missing concrete target")?;
    let mut coverage = Coverage::default();
    coverage.record(run.execution());
    let bounded = program_limits(&run, &coverage, 0, 0, false)?;
    assert!(bounded.branches.is_empty());
    program_limits(&run, &coverage, 2, 2, false)?;
    let all = program_limits(&run, &coverage, 7, 7, true)?;
    let mut seen = BTreeSet::from([observed.address]);
    for candidate in all.indirect {
        let Goal::Indirect(goal) = candidate.goal else {
            return Err("expected an indirect goal".into());
        };
        assert_eq!(candidate.inputs.params[0], u8_bits(16));
        let witness = program.run(&candidate.inputs, &mut ram(&candidate.inputs)?, 10)?;
        assert!(candidate.reaches(witness.execution()));
        assert!(seen.insert(goal.address));
        assert_eq!(goal.site, observed.site);
        assert!(goal.address.context.0 <= 1 && goal.address.pc <= 3);
    }
    let covered = Address {
        pc: 3,
        ..observed.address
    };
    coverage.indirect.insert(ir_sat::concolic::Indirect {
        address: covered,
        ..observed
    });
    let remaining = program_limits(&run, &coverage, 6, 6, true)?;
    assert!(remaining.indirect.iter().all(|candidate| candidate.goal
        != Goal::Indirect(ir_sat::concolic::Indirect {
            address: covered,
            ..observed
        })));
    Ok(())
}

fn program_limits(
    run: &ir_sat::concolic::Run,
    coverage: &Coverage,
    limit: usize,
    count: usize,
    complete: bool,
) -> Result<ir_sat::concolic::Alternatives, String> {
    let result = run.alternatives(coverage, limit)?;
    assert_eq!(result.indirect.len(), count);
    assert_eq!(result.indirect_complete, complete);
    Ok(result)
}

#[test]
fn traps_host_failures_and_fuel_do_not_generate_coverage() -> Result<(), String> {
    let f = parse(
        "fn @trap(%x: bv1) -> () {
        entry:
            br_if %x, bad, good
        good:
            ret
        bad:
            trap[7]
            trap_exit[7]
    }",
    )?;
    let program = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            ..Config::default()
        },
    )?;
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B1, 0)],
        ..Inputs::default()
    };
    let explored = program.explore(
        seed,
        Limits {
            fuel: 10,
            runs: 5,
            indirect_targets: 0,
        },
        ram,
    )?;
    assert_eq!(explored.runs.len(), 1);
    assert_eq!(explored.failures.len(), 1);
    assert_eq!(explored.coverage.branches.len(), 1);
    let failure = &explored.failures[0];
    assert!(failure.error.contains("unhandled trap"));
    let mut records = Vec::new();
    assert!(
        program
            .record(
                &failure.candidate.inputs,
                &mut Ram::default(),
                10,
                &mut records
            )
            .is_err()
    );
    assert_eq!(records.len(), 1);
    assert!(records[0].outcome.is_err());

    let trap = parse("fn @trap_exit() -> () { entry:\n trap_exit[7]\n }\n")?;
    let trapped = Concolic::new(&trap, Config::default())?;
    assert!(
        matches!(trapped.run(&Inputs::default(), &mut Ram::default(), 5), Err(error) if error.contains("concolic trap"))
    );

    let spin = parse("fn @spin() -> () { entry:\n jump loop\n loop:\n jump loop\n }")?;
    let spins = Concolic::new(&spin, Config::default())?;
    assert!(
        matches!(spins.run(&Inputs::default(), &mut Ram::default(), 5), Err(error) if error.contains("fuel exhausted"))
    );
    Ok(())
}
