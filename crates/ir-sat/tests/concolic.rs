use std::collections::{BTreeMap, BTreeSet};

use ir_core::ast::{Access, Bits, Endian, Width};
use ir_core::provenance::Address;
use ir_core::text::parse;
use ir_eval::memory::Ram;
use ir_eval::trace::Request;
use ir_eval::{Event, Exit, MachineEnv};
use ir_sat::concolic::{Concolic, Config, Coverage, Goal, InputRead, Inputs, Limits, OrderedRead};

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

const ORDERED_ADDRESS: u64 = 16;
const ORDERED_ACCESS: Access = Access {
    width: Width::B16,
    endian: Endian::Little,
    align: 2,
};

fn ordered_read(occurrence: usize) -> OrderedRead {
    OrderedRead {
        address: ORDERED_ADDRESS,
        access: ORDERED_ACCESS,
        occurrence,
    }
}

fn u16_bits(value: u16) -> Bits {
    Bits::from_u64(Width::B16, u64::from(value))
}

struct OrderedHost<'a> {
    supplied: &'a Inputs,
    next: usize,
    wrote: bool,
}

impl<'a> OrderedHost<'a> {
    fn new(supplied: &'a Inputs) -> Self {
        Self {
            supplied,
            next: 0,
            wrote: false,
        }
    }
}

impl MachineEnv for OrderedHost<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadMem(ORDERED_ADDRESS, ORDERED_ACCESS) => {
                let fallback = match (self.next, self.wrote) {
                    (0, false) => 0xa423,
                    (1, true) => 0x5b82,
                    (2, true) => 0x1122,
                    _ => return Err(format!("ordered read {} out of sequence", self.next)),
                };
                let read = ordered_read(self.next);
                self.next += 1;
                Ok(Some(
                    self.supplied
                        .ordered_reads
                        .get(&read)
                        .cloned()
                        .unwrap_or_else(|| u16_bits(fallback)),
                ))
            }
            Event::WriteMem(ORDERED_ADDRESS, ORDERED_ACCESS, value)
                if self.next == 1 && !self.wrote && value == &u16_bits(0xa423) =>
            {
                self.wrote = true;
                Ok(None)
            }
            Event::ReadMem(..)
            | Event::WriteMem(..)
            | Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadInput(..)
            | Event::Trap(_)
            | Event::Barrier(_)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => Err(format!("unexpected event {event:?}")),
        }
    }
}

#[test]
fn selected_memory_replies_are_masked_occurrences_of_ordered_reads() -> Result<(), String> {
    let f = parse(
        "fn @ordered() -> bv8 {
        entry:
            %first: bv16 = read_mem[bv16, le, align=2] 16:bv16
            write_mem[bv16, le, align=2] 16:bv16, %first
            %second: bv16 = read_mem[bv16, le, align=2] 16:bv16
            %write_changed: bv1 = ne %first, 0xa423:bv16
            br_if %write_changed, success, check_fixed_bits
        check_fixed_bits:
            %fixed: bv16 = and %second, 0xfffa:bv16
            %fixed_changed: bv1 = ne %fixed, 0x5b82:bv16
            br_if %fixed_changed, success, check_mask
        check_mask:
            %wanted: bv1 = eq %second, 0x5b87:bv16
            br_if %wanted, success, fallback
        fallback:
            %third: bv16 = read_mem[bv16, le, align=2] 16:bv16
            ret 0:bv8
        success:
            ret 1:bv8
    }",
    )?;
    let program = Concolic::new(&f, Config::default())?
        .with_ordered_read(ORDERED_ADDRESS, ORDERED_ACCESS, u16_bits(0x0005))?;
    let seed = Inputs::default();
    let mut rejected = Vec::new();
    assert!(
        matches!(program.record(&seed, &mut Ram::default(), 20, &mut rejected),
            Err(error) if error.contains("unmapped access"))
    );
    let [fault] = rejected.as_slice() else {
        return Err("a failed ordered read should not be retried".into());
    };
    assert_eq!(fault.request, Request::ReadMem(ORDERED_ADDRESS, ORDERED_ACCESS));
    assert!(fault.outcome.is_err());
    let mut records = Vec::new();
    let run = program.record(&seed, &mut OrderedHost::new(&seed), 20, &mut records)?;
    let execution = run.execution();
    assert_eq!(execution.exit, Exit::Return(vec![u8_bits(0)]));
    assert_eq!(
        execution.inputs.ordered_reads,
        BTreeMap::from([
            (ordered_read(0), u16_bits(0xa423)),
            (ordered_read(1), u16_bits(0x5b82)),
            (ordered_read(2), u16_bits(0x1122)),
        ])
    );
    let request = Request::ReadMem(ORDERED_ADDRESS, ORDERED_ACCESS);
    assert_eq!(
        records.iter().map(|record| &record.request).collect::<Vec<_>>(),
        [
            &request,
            &Request::WriteMem(ORDERED_ADDRESS, ORDERED_ACCESS, u16_bits(0xa423)),
            &request,
            &request,
        ]
    );
    program.replay(&seed, records.iter().cloned(), &execution.exit, 20)?;
    let alternatives = run.alternatives(&Coverage::default(), 0)?;
    let [candidate] = alternatives.branches.as_slice() else {
        return Err("only a change within the second read's mask should be possible".into());
    };
    assert_eq!(
        candidate.inputs.ordered_reads,
        BTreeMap::from([
            (ordered_read(0), u16_bits(0xa423)),
            (ordered_read(1), u16_bits(0x5b87)),
        ])
    );
    assert!(
        matches!(program.replay(&candidate.inputs, records, &execution.exit, 20),
            Err(error) if error.contains("host did not supply selected ordered read"))
    );
    let mut changed_records = Vec::new();
    let changed = program.record(
        &candidate.inputs,
        &mut OrderedHost::new(&candidate.inputs),
        20,
        &mut changed_records,
    )?;
    assert_eq!(changed.execution().exit, Exit::Return(vec![u8_bits(1)]));
    assert!(candidate.reaches(changed.execution()));
    assert_eq!(changed_records.len(), 3);
    program.replay(&candidate.inputs, changed_records, &changed.execution().exit, 20)?;
    Ok(())
}

#[test]
fn nonmatching_memory_accesses_stay_concrete_and_selectors_cannot_collide() -> Result<(), String> {
    let f = parse(
        "fn @unselected() -> bv16 {
        entry:
            write_mem[bv16, le, align=2] 16:bv16, 5:bv16
            %byte: bv8 = read_mem[bv8, le, align=2] 16:bv16
            %big: bv16 = read_mem[bv16, be, align=2] 16:bv16
            %aligned: bv16 = read_mem[bv16, le, align=1] 16:bv16
            %other: bv16 = read_mem[bv16, le, align=2] 18:bv16
            ret %other
    }",
    )?;
    let new = |config| Concolic::new(&f, config);
    fn select(program: Concolic<'_>) -> Result<Concolic<'_>, String> {
        program.with_ordered_read(ORDERED_ADDRESS, ORDERED_ACCESS, u16_bits(1))
    }
    let program = select(new(Config::default())?)?;
    let seed = Inputs::default();
    let concrete = program.run(&seed, &mut ram(&seed)?, 10)?;
    assert!(!concrete.has_symbolic_inputs());
    assert!(concrete.execution().inputs.ordered_reads.is_empty());
    let unexpected_access = OrderedRead {
        access: Access {
            align: 1,
            ..ORDERED_ACCESS
        },
        ..ordered_read(0)
    };
    let inputs = Inputs {
        ordered_reads: BTreeMap::from([(unexpected_access, u16_bits(0))]),
        ..Inputs::default()
    };
    assert!(
        matches!(program.run(&inputs, &mut ram(&seed)?, 10),
            Err(error) if error.contains("unselected ordered read"))
    );
    assert!(
        matches!(select(program), Err(error) if error.contains("duplicate ordered read selector"))
    );
    let ram_config = |range| Config {
        parameters: BTreeSet::new(),
        read_inputs: BTreeSet::new(),
        ram: vec![range],
        ..Config::default()
    };
    assert!(
        matches!(select(new(ram_config(16..=31))?), Err(error) if error.contains("overlaps declared RAM"))
    );
    assert!(
        matches!(select(new(ram_config(17..=31))?), Err(error) if error.contains("declared RAM boundary"))
    );
    assert!(
        matches!(new(Config::default())?.with_ordered_read(ORDERED_ADDRESS, ORDERED_ACCESS, u8_bits(1)),
            Err(error) if error.contains("mask of the access width"))
    );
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

struct RegHost {
    regs: BTreeMap<ir_core::ast::RegId, Bits>,
}

impl RegHost {
    fn from_inputs(inputs: &Inputs) -> Self {
        Self {
            regs: inputs.registers.clone(),
        }
    }
}

impl MachineEnv for RegHost {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(id, width) => Ok(Some(
                self.regs
                    .get(&id)
                    .cloned()
                    .unwrap_or_else(|| Bits::from_u64(width, 0)),
            )),
            Event::WriteReg(id, val) => {
                self.regs.insert(id, val.clone());
                Ok(None)
            }
            Event::Trap(_) => Ok(None),
            Event::Barrier(_) => Ok(None),
            Event::ReadMem(..)
            | Event::WriteMem(..)
            | Event::ReadInput(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => Err(format!("unexpected event {event:?}")),
        }
    }
}

#[test]
fn symbolic_entry_registers_and_concrete_overwrite_stay_sound() -> Result<(), String> {
    use ir_core::ast::RegId;
    use ir_sat::concolic::TargetGoal;
    let f = parse(
        "fn @regs() -> bv32 {
        entry:
            %a: bv32 = read_reg[2, bv32]
            %is_magic: bv1 = eq %a, 0x12345678:bv32
            br_if %is_magic, hit, miss
        hit:
            write_reg[2, bv32] 7:bv32
            %after: bv32 = read_reg[2, bv32]
            %is_seven: bv1 = eq %after, 7:bv32
            br_if %is_seven, trap_blk, miss
        trap_blk:
            trap[5]
            trap_exit[5]
        miss:
            ret 0:bv32
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            registers: BTreeSet::from([RegId(2)]),
            record_traps: true,
            ..Config::default()
        },
    )?
    .with_target(TargetGoal::Trap);
    let explored = engine.explore(
        Inputs::default(),
        Limits {
            fuel: 32,
            runs: 8,
            indirect_targets: 0,
        },
        |inputs| Ok(RegHost::from_inputs(inputs)),
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(explored.target_reached);
    let win = &explored.runs[explored.winning_run.ok_or("missing winning run")?];
    assert_eq!(win.exit, Exit::Trap(ir_core::ast::TrapReason::Arch(5)));
    assert_eq!(
        win.inputs.registers.get(&RegId(2)),
        Some(&Bits::from_u64(Width::B32, 0x1234_5678))
    );
    Ok(())
}

#[test]
fn interprocedural_calls_preserve_state_and_scope_coverage() -> Result<(), String> {
    use ir_core::ast::{ContextId, RegId};
    use ir_sat::concolic::TargetGoal;
    let callee_addr = Address {
        context: ContextId(0),
        pc: 0x2000,
    };
    let caller = parse(
        "fn @caller() -> bv32 {
        entry:
            %x: bv32 = read_reg[1, bv32]
            write_reg[1, bv32] %x
            call 0:bv32, 0x2000:bv64, after
        after:
            %y: bv32 = read_reg[0, bv32]
            %ok: bv1 = eq %y, 0x42:bv32
            br_if %ok, bad, good
        bad:
            trap[9]
            trap_exit[9]
        good:
            ret %y
    }",
    )?;
    let callee = parse(
        "fn @callee() -> () {
        entry:
            %v: bv32 = read_reg[1, bv32]
            %bumped: bv32 = add %v, 2:bv32
            %eq42: bv1 = eq %bumped, 0x42:bv32
            br_if %eq42, set_hit, set_miss
        set_hit:
            write_reg[0, bv32] %bumped
            ret
        set_miss:
            write_reg[0, bv32] 0:bv32
            ret
    }",
    )?;
    let callees = BTreeMap::from([(callee_addr, callee)]);
    let config = Config {
        registers: BTreeSet::from([RegId(1)]),
        record_traps: true,
        ..Config::default()
    };
    // Depth 0 must fail closed on Term::Call.
    let no_calls = Concolic::new(&caller, config.clone())?.with_callees(&callees, 0)?;
    assert!(
        matches!(no_calls.run(&Inputs::default(), &mut RegHost::from_inputs(&Inputs::default()), 32),
            Err(error) if error.contains("external dispatch"))
    );
    // Unmapped callee must fail closed.
    let empty = BTreeMap::new();
    let unmapped = Concolic::new(&caller, config.clone())?.with_callees(&empty, 2)?;
    assert!(
        matches!(unmapped.run(&Inputs::default(), &mut RegHost::from_inputs(&Inputs::default()), 32),
            Err(error) if error.contains("unmapped call target"))
    );
    let engine = Concolic::new(&caller, config)?
        .with_callees(&callees, 2)?
        .with_target(TargetGoal::Trap);
    let explored = engine.explore(
        Inputs::default(),
        Limits {
            fuel: 64,
            runs: 8,
            indirect_targets: 0,
        },
        |inputs| Ok(RegHost::from_inputs(inputs)),
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(explored.target_reached);
    assert!(explored.coverage.total_branches() > explored.coverage.branches.len());
    let win = &explored.runs[explored.winning_run.ok_or("missing winning run")?];
    assert_eq!(
        win.inputs.registers.get(&RegId(1)),
        Some(&Bits::from_u64(Width::B32, 0x40))
    );
    Ok(())
}

#[test]
fn rom_table_reads_enumerate_indirect_targets_without_pinning_index() -> Result<(), String> {
    struct RomHost {
        table: Vec<u8>,
        base: u64,
    }
    impl MachineEnv for RomHost {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                Event::ReadMem(addr, access) => {
                    let off = usize::try_from(addr - self.base).map_err(|_| "oob")?;
                    let size = usize::from(access.width.bits() / 8);
                    Ok(Some(Bits::from_le_bytes(access.width, &self.table[off..off + size])))
                }
                Event::WriteMem(..)
                | Event::ReadReg(..)
                | Event::WriteReg(..)
                | Event::ReadInput(..)
                | Event::DeviceRead(..)
                | Event::DeviceWrite(..)
                | Event::Trap(_)
                | Event::Barrier(_) => Err(format!("unexpected event {event:?}")),
            }
        }
    }
    let f = parse(
        "fn @tbl(%idx: bv64) -> () {
        entry:
            %m: bv64 = and %idx, 3:bv64
            %off: bv64 = shl %m, 3:bv64
            %addr: bv64 = add 0x1000:bv64, %off
            %tgt: bv64 = read_mem[bv64, le, align=8] %addr
            indirect_jump 0:bv32, %tgt
    }",
    )?;
    let mut table = Vec::new();
    for target in [0x2010u64, 0x2020, 0x2030, 0x2040] {
        table.extend_from_slice(&target.to_le_bytes());
    }
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            ..Config::default()
        },
    )?
    .with_rom_regions(vec![(0x1000, std::sync::Arc::from(table.as_slice()))])?;
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B64, 0)],
        ..Inputs::default()
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 8,
            indirect_targets: 8,
        },
        |_| {
            Ok(RomHost {
                table: table.clone(),
                base: 0x1000,
            })
        },
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(explored.indirect_complete);
    let pcs: BTreeSet<u64> = explored
        .coverage
        .indirect
        .iter()
        .map(|ind| ind.address.pc)
        .collect();
    assert_eq!(pcs, BTreeSet::from([0x2010, 0x2020, 0x2030, 0x2040]));
    Ok(())
}

#[test]
fn budget_clipping_reports_unknown_and_incomplete_without_hanging() -> Result<(), String> {
    let f = parse(
        "fn @hard(%x: bv32, %y: bv32) -> bv32 {
        entry:
            %p: bv32 = mul %x, %y
            %ok: bv1 = eq %p, 0x17f1a123:bv32
            br_if %ok, hit, miss
        hit:
            ret 1:bv32
        miss:
            ret 0:bv32
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0, 1]),
            ..Config::default()
        },
    )?
    .with_solver_limits(2, 16);
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B32, 3), Bits::from_u64(Width::B32, 5)],
        ..Inputs::default()
    };
    let run = engine.run(&seed, &mut Ram::default(), 16)?;
    let alts = run.alternatives(&Coverage::default(), 0)?;
    assert!(alts.branches.is_empty());
    assert!(alts.solver_stats.clipped_queries > 0);
    assert!(alts.solver_stats.unknown > 0);
    Ok(())
}

#[test]
fn rom_regions_and_ordered_reads_reject_overlap_in_either_order() -> Result<(), String> {
    let f = parse("fn @nop() -> () { entry:\n ret\n }")?;
    let rom: Vec<(u64, std::sync::Arc<[u8]>)> = vec![(0x1000, std::sync::Arc::from(&[1u8; 8][..]))];
    let access = Access {
        width: Width::B16,
        endian: Endian::Little,
        align: 2,
    };
    let mask = Bits::from_u64(Width::B16, 0xff);
    // Ordered read first, then overlapping ROM region.
    assert!(
        matches!(
            Concolic::new(&f, Config::default())?
                .with_ordered_read(0x1004, access, mask.clone())?
                .with_rom_regions(rom.clone()),
            Err(err) if err.contains("overlaps ordered read")
        )
    );
    // ROM region first, then overlapping ordered read.
    assert!(
        matches!(
            Concolic::new(&f, Config::default())?
                .with_rom_regions(rom)?
                .with_ordered_read(0x1006, access, mask),
            Err(err) if err.contains("overlaps ROM region")
        )
    );
    Ok(())
}

#[test]
fn coverage_pruning_is_counted_when_shared_join_hides_trap() -> Result<(), String> {
    use ir_sat::concolic::TargetGoal;
    // Branch A enters join and covers join->trap (or join->safe); branch B also reaches join,
    // so global coverage prunes flipping join under B even though a different target could sit
    // behind a second path. Either way, `coverage_pruned` must be nonzero whenever global branch
    // coverage skips a flip not seen on the current run.
    let f = parse(
        "fn @join_prune(%a: bv1, %b: bv1) -> bv8 {
        entry:
            br_if %a, left, right
        left:
            jump join
        right:
            jump join
        join:
            br_if %b, hit, miss
        hit:
            ret 1:bv8
        miss:
            ret 0:bv8
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0, 1]),
            ..Config::default()
        },
    )?
    .with_target(TargetGoal::Block {
        function: None,
        block: ir_core::ast::BlockId(99),
    });
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B1, 0), Bits::from_u64(Width::B1, 0)],
        ..Inputs::default()
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 8,
            indirect_targets: 0,
        },
        ram,
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(!explored.target_reached);
    assert!(explored.coverage_pruned > 0, "expected coverage_pruned > 0");
    Ok(())
}

#[test]
fn target_goal_any_matches_second_copy_in_callee() -> Result<(), String> {
    use ir_core::ast::{BlockId, ContextId};
    use ir_sat::concolic::TargetGoal;
    let callee_addr = Address {
        context: ContextId(0),
        pc: 0x3000,
    };
    let caller = parse(
        "fn @caller(%go: bv1) -> () {
        entry:
            br_if %go, call_it, skip
        call_it:
            call 0:bv32, 0x3000:bv64, done
        skip:
            ret
        done:
            ret
    }",
    )?;
    let callee = parse(
        "fn @callee() -> () {
        entry:
            ret
    }",
    )?;
    let callees = BTreeMap::from([(callee_addr, callee)]);
    let engine = Concolic::new(
        &caller,
        Config {
            parameters: BTreeSet::from([0]),
            ..Config::default()
        },
    )?
    .with_callees(&callees, 1)?
    .with_target(TargetGoal::Any(vec![
        TargetGoal::Block {
            function: None,
            block: BlockId(99),
        },
        TargetGoal::Block {
            function: Some(callee_addr),
            block: BlockId(0),
        },
    ]));
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B1, 0)],
        ..Inputs::default()
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 4,
            indirect_targets: 0,
        },
        |inputs| Ok(RegHost::from_inputs(inputs)),
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(explored.target_reached);
    assert_eq!(explored.winning_run, Some(1));
    Ok(())
}

#[test]
fn sign_extend_addresses_normalizes_ram_and_rom_consistently() -> Result<(), String> {
    struct SignExtHost {
        ram: BTreeMap<u64, u8>,
        rom: (u64, Vec<u8>),
    }
    impl MachineEnv for SignExtHost {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                Event::ReadMem(addr, access) => {
                    let norm = addr as i32 as i64 as u64;
                    let size = usize::from(access.width.bits() / 8);
                    if norm >= self.rom.0 && norm + size as u64 <= self.rom.0 + self.rom.1.len() as u64 {
                        let off = (norm - self.rom.0) as usize;
                        return Ok(Some(Bits::from_le_bytes(
                            access.width,
                            &self.rom.1[off..off + size],
                        )));
                    }
                    let mut bytes = Vec::with_capacity(size);
                    for i in 0..size {
                        bytes.push(*self.ram.get(&(norm + i as u64)).unwrap_or(&0));
                    }
                    Ok(Some(Bits::from_le_bytes(access.width, &bytes)))
                }
                Event::WriteMem(..)
                | Event::ReadReg(..)
                | Event::WriteReg(..)
                | Event::ReadInput(..)
                | Event::DeviceRead(..)
                | Event::DeviceWrite(..)
                | Event::Trap(_)
                | Event::Barrier(_) => Err(format!("unexpected event {event:?}")),
            }
        }
    }
    let f = parse(
        "fn @n64_read(%idx: bv32) -> bv8 {
        entry:
            %ptr: bv32 = add 0x80001000:bv32, %idx
            %b: bv8 = read_mem[bv8, le, align=1] %ptr
            %hit: bv1 = eq %b, 0x5a:bv8
            br_if %hit, ok, no
        ok:
            ret 1:bv8
        no:
            ret 0:bv8
    }",
    )?;
    let base = 0xffff_ffff_8000_1000u64;
    let rom_bytes = vec![0x11u8, 0x22, 0x5a, 0x44];
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            sign_extend_addresses: true,
            ..Config::default()
        },
    )?
    .with_rom_regions(vec![(base, std::sync::Arc::from(rom_bytes.as_slice()))])?;
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B32, 0)],
        ..Inputs::default()
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 4,
            indirect_targets: 0,
        },
        |_| {
            Ok(SignExtHost {
                ram: BTreeMap::new(),
                rom: (base, rom_bytes.clone()),
            })
        },
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(
        explored.runs.iter().any(|r| r.exit == Exit::Return(vec![u8_bits(1)])),
        "expected sign-extended ROM read to discover index 2"
    );
    Ok(())
}

#[test]
fn multi_rom_union_discovers_target_in_second_disjoint_table() -> Result<(), String> {
    struct MultiRomHost {
        tables: Vec<(u64, Vec<u8>)>,
    }
    impl MachineEnv for MultiRomHost {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                Event::ReadMem(addr, access) => {
                    let size = usize::from(access.width.bits() / 8);
                    for (base, bytes) in &self.tables {
                        if addr >= *base && addr + size as u64 <= *base + bytes.len() as u64 {
                            let off = (addr - *base) as usize;
                            return Ok(Some(Bits::from_le_bytes(
                                access.width,
                                &bytes[off..off + size],
                            )));
                        }
                    }
                    Err(format!("unmapped read {addr:#x}"))
                }
                Event::WriteMem(..)
                | Event::ReadReg(..)
                | Event::WriteReg(..)
                | Event::ReadInput(..)
                | Event::DeviceRead(..)
                | Event::DeviceWrite(..)
                | Event::Trap(_)
                | Event::Barrier(_) => Err(format!("unexpected event {event:?}")),
            }
        }
    }
    let f = parse(
        "fn @two_tables(%sel: bv1) -> bv8 {
        entry:
            %addr: bv64 = select %sel, 0x2000:bv64, 0x1000:bv64
            %v: bv8 = read_mem[bv8, le, align=1] %addr
            %ok: bv1 = eq %v, 0xab:bv8
            br_if %ok, hit, miss
        hit:
            ret 1:bv8
        miss:
            ret 0:bv8
    }",
    )?;
    let t0 = vec![0x10u8];
    let t1 = vec![0xabu8];
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            ..Config::default()
        },
    )?
    .with_rom_regions(vec![
        (0x1000, std::sync::Arc::from(t0.as_slice())),
        (0x2000, std::sync::Arc::from(t1.as_slice())),
    ])?;
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B1, 0)],
        ..Inputs::default()
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 4,
            indirect_targets: 0,
        },
        |_| {
            Ok(MultiRomHost {
                tables: vec![(0x1000, t0.clone()), (0x2000, t1.clone())],
            })
        },
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert_eq!(explored.rom_table_restricted, 0);
    assert!(
        explored.runs.iter().any(|r| r.exit == Exit::Return(vec![u8_bits(1)])),
        "expected union over two ROM tables to discover table 1"
    );
    Ok(())
}

#[test]
fn unimplemented_trap_is_excluded_from_trap_target_and_recorded() -> Result<(), String> {
    use ir_core::ast::TrapReason;
    use ir_sat::concolic::TargetGoal;
    let f = parse(
        "fn @unimpl(%x: bv1) -> bv8 {
        entry:
            br_if %x, bad, ok
        bad:
            trap[unimplemented]
            trap_exit[unimplemented]
        ok:
            ret 0:bv8
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            record_traps: true,
            ..Config::default()
        },
    )?
    .with_target(TargetGoal::Trap);
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B1, 0)],
        ..Inputs::default()
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 4,
            indirect_targets: 0,
        },
        |inputs| Ok(RegHost::from_inputs(inputs)),
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(!explored.target_reached, "Unimplemented must not satisfy TargetGoal::Trap");
    assert_eq!(explored.unimplemented_traps, 1);
    assert!(
        explored
            .runs
            .iter()
            .any(|r| r.exit == Exit::Trap(TrapReason::Unimplemented))
    );
    Ok(())
}

#[test]
fn op_trap_followed_by_ret_records_event_and_unrelated_trap_exit_does_not_reuse_site()
-> Result<(), String> {
    use ir_core::ast::{BlockId, TrapReason};
    use ir_core::provenance::Site;
    // Case 1: Op::Trap followed by `ret`.
    let trap_ret = parse(
        "fn @trap_then_ret() -> bv8 {
        entry:
            trap[5]
            ret 1:bv8
    }",
    )?;
    let engine = Concolic::new(
        &trap_ret,
        Config {
            record_traps: true,
            ..Config::default()
        },
    )?;
    let run = engine.run(&Inputs::default(), &mut RegHost::from_inputs(&Inputs::default()), 16)?;
    assert_eq!(run.execution().exit, Exit::Return(vec![u8_bits(1)]));
    assert_eq!(run.execution().trap_events.len(), 1);
    assert_eq!(run.execution().trap_events[0].site, Site::Inst(BlockId(0), 0));
    assert_eq!(run.execution().trap_events[0].reason, TrapReason::Arch(5));

    // Case 2: Op::Trap(5) in bb0, then unrelated Term::TrapExit(9) in bb1.
    let mismatch = parse(
        "fn @mismatch() -> () {
        entry:
            trap[5]
            jump finish
        finish:
            trap_exit[9]
    }",
    )?;
    let engine = Concolic::new(
        &mismatch,
        Config {
            record_traps: true,
            ..Config::default()
        },
    )?;
    let run = engine.run(&Inputs::default(), &mut RegHost::from_inputs(&Inputs::default()), 16)?;
    assert_eq!(run.execution().trap_events.len(), 1);
    assert_eq!(run.execution().trap_events[0].site, Site::Inst(BlockId(0), 0));
    let trap = run.execution().trap.ok_or("missing terminal trap")?;
    assert_eq!(trap.site, Site::Term(BlockId(1)));
    assert_eq!(trap.reason, TrapReason::Arch(9));
    Ok(())
}

#[test]
fn branch_clipping_sets_indirect_complete_false() -> Result<(), String> {
    let f = parse(
        "fn @clip_flag(%x: bv32, %y: bv32) -> bv32 {
        entry:
            %p: bv32 = mul %x, %y
            %ok: bv1 = eq %p, 0x17f1a123:bv32
            br_if %ok, hit, miss
        hit:
            ret 1:bv32
        miss:
            ret 0:bv32
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0, 1]),
            ..Config::default()
        },
    )?
    .with_solver_limits(2, 16);
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B32, 3), Bits::from_u64(Width::B32, 5)],
        ..Inputs::default()
    };
    let run = engine.run(&seed, &mut Ram::default(), 16)?;
    let alts = run.alternatives(&Coverage::default(), 0)?;
    assert!(alts.solver_stats.clipped_queries > 0);
    assert!(!alts.indirect_complete);
    Ok(())
}

#[test]
fn two_iteration_loop_counts_coverage_pruned_and_shared_join_is_reachable() -> Result<(), String> {
    use ir_sat::concolic::TargetGoal;
    // Two-iteration loop: seeded with n=1 executes cond=true (iter 0) and cond=false (iter 1),
    // so both static outcomes appear in `found`; pruning must still report `coverage_pruned > 0`.
    let loop_ir = parse(
        "fn @loop_trap(%n: bv8) -> () {
        entry:
            jump header(0:bv8)
        header(%i: bv8):
            %cont: bv1 = ult %i, %n
            br_if %cont, body, done
        body:
            %next: bv8 = add %i, 1:bv8
            jump header(%next)
        done:
            %is_two: bv1 = eq %i, 2:bv8
            br_if %is_two, bad, ok
        bad:
            trap[5]
            trap_exit[5]
        ok:
            ret
    }",
    )?;
    let engine = Concolic::new(
        &loop_ir,
        Config {
            parameters: BTreeSet::from([0]),
            record_traps: true,
            ..Config::default()
        },
    )?
    .with_target(TargetGoal::Trap);
    let seed = Inputs {
        params: vec![u8_bits(1)],
        ..Inputs::default()
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 64,
            runs: 8,
            indirect_targets: 0,
        },
        |inputs| Ok(RegHost::from_inputs(inputs)),
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(!explored.target_reached);
    assert!(
        explored.coverage_pruned > 0,
        "loop same-run pruning must report coverage_pruned > 0"
    );

    // Reachable trap behind a shared join when branch A reaches the trap.
    let join_ir = parse(
        "fn @join_hit(%a: bv1, %b: bv1) -> () {
        entry:
            br_if %a, left, right
        left:
            jump join
        right:
            jump join
        join:
            br_if %b, bad, ok
        bad:
            trap[7]
            trap_exit[7]
        ok:
            ret
    }",
    )?;
    let join_engine = Concolic::new(
        &join_ir,
        Config {
            parameters: BTreeSet::from([0, 1]),
            record_traps: true,
            ..Config::default()
        },
    )?
    .with_target(TargetGoal::Trap);
    let join_seed = Inputs {
        params: vec![Bits::from_u64(Width::B1, 0), Bits::from_u64(Width::B1, 0)],
        ..Inputs::default()
    };
    let join_explored = join_engine.explore(
        join_seed,
        Limits {
            fuel: 16,
            runs: 8,
            indirect_targets: 0,
        },
        |inputs| Ok(RegHost::from_inputs(inputs)),
    )?;
    assert!(join_explored.failures.is_empty(), "{:?}", join_explored.failures);
    assert!(join_explored.target_reached);
    Ok(())
}

#[test]
fn rom_read_with_mapped_ram_marks_address_class_restricted() -> Result<(), String> {
    struct RomAndRamHost {
        rom: (u64, Vec<u8>),
        ram: (u64, Vec<u8>),
    }
    impl MachineEnv for RomAndRamHost {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                Event::ReadMem(addr, access) => {
                    let size = usize::from(access.width.bits() / 8);
                    for (base, buf) in [&self.rom, &self.ram] {
                        if addr >= *base && addr + size as u64 <= *base + buf.len() as u64 {
                            let off = (addr - *base) as usize;
                            return Ok(Some(Bits::from_le_bytes(
                                access.width,
                                &buf[off..off + size],
                            )));
                        }
                    }
                    Err(format!("unmapped read {addr:#x}"))
                }
                Event::WriteMem(..)
                | Event::ReadReg(..)
                | Event::WriteReg(..)
                | Event::ReadInput(..)
                | Event::DeviceRead(..)
                | Event::DeviceWrite(..)
                | Event::Trap(_)
                | Event::Barrier(_) => Err(format!("unexpected event {event:?}")),
            }
        }
    }
    let f = parse(
        "fn @rom_or_ram(%sel: bv1) -> bv8 {
        entry:
            %addr: bv64 = select %sel, 0x2000:bv64, 0x1000:bv64
            %v: bv8 = read_mem[bv8, le, align=1] %addr
            %ok: bv1 = eq %v, 0xab:bv8
            br_if %ok, hit, miss
        hit:
            ret 1:bv8
        miss:
            ret 0:bv8
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            ram: std::iter::once(0x2000..=0x2000).collect(),
            ..Config::default()
        },
    )?
    .with_rom_regions(vec![(0x1000, std::sync::Arc::from(&[0x10u8][..]))])?;
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B1, 0)],
        memory: BTreeMap::from([(0x2000, 0xab)]),
        ..Inputs::default()
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 4,
            indirect_targets: 0,
        },
        |_| {
            Ok(RomAndRamHost {
                rom: (0x1000, vec![0x10]),
                ram: (0x2000, vec![0xab]),
            })
        },
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(
        explored.rom_address_class_restricted > 0,
        "ROM lowering with mapped RAM must mark rom_address_class_restricted"
    );
    Ok(())
}

#[test]
fn trapping_symbolic_fp_seed_marks_fp_trap_exit_pruned() -> Result<(), String> {
    let f = parse(
        "fn @fp_rm(%rm: bv3) -> bv32 {
        entry:
            %y: bv32, %flags: bv5 = ffma[f32, daz=off, ftz=off, nan=first, tininess=after, trap_subnormal=off] 0x3f800000:bv32, 0x3f800000:bv32, 0x40000000:bv32, %rm
            %ok: bv1 = eq %rm, 0:bv3
            br_if %ok, hit, miss
        hit:
            ret %y
        miss:
            ret 0:bv32
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            record_traps: true,
            ..Config::default()
        },
    )?;
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B3, 4)],
        ..Inputs::default()
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 4,
            indirect_targets: 0,
        },
        |inputs| Ok(RegHost::from_inputs(inputs)),
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(
        explored.fp_trap_exit_pruned > 0,
        "trapping symbolic FP seed must set fp_trap_exit_pruned"
    );
    Ok(())
}

#[test]
fn small_tick_bv8_query_clips_without_exhaustive_scan() -> Result<(), String> {
    let f = parse(
        "fn @bv8_clip(%x: bv8) -> bv8 {
        entry:
            %ok: bv1 = eq %x, 0xfe:bv8
            br_if %ok, hit, miss
        hit:
            ret 1:bv8
        miss:
            ret 0:bv8
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            ..Config::default()
        },
    )?
    .with_solver_limits(4, 16);
    let seed = Inputs {
        params: vec![u8_bits(0)],
        ..Inputs::default()
    };
    let run = engine.run(&seed, &mut Ram::default(), 16)?;
    let alts = run.alternatives(&Coverage::default(), 0)?;
    assert!(alts.solver_stats.clipped_queries > 0);
    assert!(
        alts.solver_stats.ticks < 256,
        "small-tick bv8 query must not scan 256 exhaustive points, got ticks={}",
        alts.solver_stats.ticks
    );
    Ok(())
}

#[test]
fn sign_extended_record_and_replay_preserve_normalized_addresses() -> Result<(), String> {
    struct SignExtRamHost {
        byte: u8,
        expected_addr: u64,
    }
    impl MachineEnv for SignExtRamHost {
        fn memory_address(&self, operand: &Bits) -> u64 {
            operand.low_u64() as i32 as i64 as u64
        }
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            match event {
                Event::ReadMem(addr, access) => {
                    assert_eq!(addr, self.expected_addr);
                    Ok(Some(Bits::from_u64(access.width, u64::from(self.byte))))
                }
                Event::WriteMem(..)
                | Event::ReadReg(..)
                | Event::WriteReg(..)
                | Event::ReadInput(..)
                | Event::DeviceRead(..)
                | Event::DeviceWrite(..)
                | Event::Trap(_)
                | Event::Barrier(_) => Err(format!("unexpected event {event:?}")),
            }
        }
    }
    let f = parse(
        "fn @n64_rec() -> bv8 {
        entry:
            %b: bv8 = read_mem[bv8, le, align=1] 0x80001000:bv32
            ret %b
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            sign_extend_addresses: true,
            ..Config::default()
        },
    )?;
    let mut records = Vec::new();
    let mut host = SignExtRamHost {
        byte: 0x33,
        expected_addr: 0xffff_ffff_8000_1000,
    };
    let run = engine.record(&Inputs::default(), &mut host, 16, &mut records)?;
    assert_eq!(run.execution().exit, Exit::Return(vec![u8_bits(0x33)]));
    engine.replay(&Inputs::default(), records, &run.execution().exit, 16)?;
    Ok(())
}

#[test]
fn adjacent_symbolic_and_fixed_ram_supports_multibyte_load() -> Result<(), String> {
    let f = parse(
        "fn @adj() -> bv16 {
        entry:
            %w: bv16 = read_mem[bv16, le, align=1] 0x100:bv64
            %ok: bv1 = eq %w, 0xab42:bv16
            br_if %ok, hit, miss
        hit:
            ret %w
        miss:
            ret 0:bv16
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            ram: std::iter::once(0x100..=0x101).collect(),
            symbolic_ram: Some(std::iter::once(0x100..=0x100).collect()),
            ..Config::default()
        },
    )?;
    let seed = Inputs {
        memory: BTreeMap::from([(0x100, 0)]),
        ..Inputs::default()
    };
    let make_host = |inputs: &Inputs| -> Result<Ram, String> {
        let mut r = Ram {
            bytes: vec![0; 0x102],
            ..Ram::default()
        };
        r.bytes[0x101] = 0xab;
        if let Some(&b) = inputs.memory.get(&0x100) {
            r.bytes[0x100] = b;
        }
        Ok(r)
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 4,
            indirect_targets: 0,
        },
        make_host,
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    let win = explored
        .runs
        .iter()
        .find(|r| r.exit == Exit::Return(vec![Bits::from_u64(Width::B16, 0xab42)]))
        .ok_or("expected adjacent load to reach 0xab42")?;
    assert_eq!(win.inputs.memory.get(&0x100), Some(&0x42));
    assert!(!win.inputs.memory.contains_key(&0x101));
    Ok(())
}

#[test]
fn guided_indirect_enumeration_stops_on_first_queue_rejection() -> Result<(), String> {
    use ir_sat::concolic::TargetGoal;
    let f = parse(
        "fn @wide_indirect(%x: bv8) -> () {
        entry:
            %m: bv8 = and %x, 127:bv8
            %pc: bv64 = zext[bv64] %m
            indirect_jump 0:bv32, %pc
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            ..Config::default()
        },
    )?
    .with_target(TargetGoal::Trap);
    let seed = Inputs {
        params: vec![u8_bits(0)],
        ..Inputs::default()
    };
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 2,
            indirect_targets: 100,
        },
        ram,
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(!explored.indirect_complete);
    assert!(explored.run_limit_reached);
    // Queue cap for runs=2 is 64; enumeration must stop on target 65 instead of scanning all 128.
    assert!(
        explored.solver_stats.queries <= 66,
        "expected guided indirect loop to stop on first rejection, got {} queries",
        explored.solver_stats.queries
    );
    Ok(())
}

#[test]
fn nontrapping_symbolic_fp_marks_consistency_unevaluated() -> Result<(), String> {
    let f = parse(
        "fn @fp_ok(%rm: bv3) -> bv32 {
        entry:
            %y: bv32, %flags: bv5 = ffma[f32, daz=off, ftz=off, nan=first, tininess=after, trap_subnormal=off] 0x3f800000:bv32, 0x3f800000:bv32, 0x40000000:bv32, %rm
            %ok: bv1 = eq %y, 0x40400000:bv32
            br_if %ok, hit, miss
        hit:
            ret %y
        miss:
            ret 0:bv32
    }",
    )?;
    let engine = Concolic::new(
        &f,
        Config {
            parameters: BTreeSet::from([0]),
            record_traps: true,
            ..Config::default()
        },
    )?;
    let seed = Inputs {
        params: vec![Bits::from_u64(Width::B3, 0)],
        ..Inputs::default()
    };
    let single = engine.run(&seed, &mut RegHost::from_inputs(&seed), 16)?;
    assert!(
        single.consistency_unevaluated() > 0,
        "single run must expose consistency_unevaluated > 0"
    );
    let explored = engine.explore(
        seed,
        Limits {
            fuel: 16,
            runs: 2,
            indirect_targets: 0,
        },
        |inputs| Ok(RegHost::from_inputs(inputs)),
    )?;
    assert!(explored.failures.is_empty(), "{:?}", explored.failures);
    assert!(
        explored.consistency_unevaluated > 0,
        "expected Kind::Fp root to mark consistency_unevaluated > 0"
    );
    Ok(())
}
