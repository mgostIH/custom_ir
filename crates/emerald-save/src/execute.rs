use std::time::{Duration, Instant};

use arch_gba::THUMB;
use ir_core::{
    ast::{Function, RegId, Term},
    provenance::Address,
};
use ir_cranelift::Native;
use ir_eval::{
    Executable, Exit, MachineEnv,
    trace::{Record, Recorder, Replay},
};
use ir_sat::concolic::{Concolic, Config, Inputs, Limits};

use crate::{
    SECTOR, SENTINEL,
    host::Host,
    image::{Image, Pipeline},
};

const SECTOR_SIZE: usize = 4096;
const DATA_SIZE: usize = 3968;
const ID: usize = SECTOR_SIZE - 12;
const CHECKSUM: usize = SECTOR_SIZE - 10;
const SIGNATURE: usize = SECTOR_SIZE - 8;
const COUNTER: usize = SECTOR_SIZE - 4;
const SYMBOLIC_PAYLOAD: std::ops::Range<usize> = 4..6;
const SECTOR_ID: u16 = 1;
const SAVE_COUNTER: u32 = 7;
const VALID_MASK: u64 = 1 << SECTOR_ID;
const EVAL_FUEL: usize = 250_000;
const NATIVE_BLOCKS: u64 = 50_000;

fn checksum_reference(data: &[u8]) -> u16 {
    let sum = data.as_chunks::<4>().0.iter().fold(0u32, |sum, &word| {
        sum.wrapping_add(u32::from_le_bytes(word))
    });
    sum.wrapping_add(sum >> 16) as u16
}

fn thumb(pc: u64) -> Address {
    Address { context: THUMB, pc }
}

fn require_exit(actual: Exit, expected: &Exit, label: &str) -> Result<(), String> {
    if &actual == expected {
        Ok(())
    } else {
        Err(format!("{label}: expected {expected:?}, got {actual:?}"))
    }
}

fn require_state(actual: &Host<'_>, expected: &Host<'_>, label: &str) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!(
            "{label}: register or RAM mismatch: {actual:?} vs {expected:?}"
        ))
    }
}

struct Backends<'f> {
    evaluator: Executable<'f>,
    native: Native<'f>,
}

impl<'f> Backends<'f> {
    fn new(function: &'f Function) -> Result<Self, String> {
        Ok(Self {
            evaluator: Executable::new(function)?,
            native: Native::compile(function)?,
        })
    }

    fn verify(&self, host: &mut Host<'_>, expected: &Exit, label: &str) -> Result<usize, String> {
        let mut native_host = host.clone();
        let mut records = Vec::new();
        let exit = self.evaluator.start(&[])?.run(
            &mut Recorder::new(host, |event, reply| {
                records.push(Record::capture(event, reply));
                Ok(())
            }),
            EVAL_FUEL,
        )?;
        require_exit(exit, expected, label)?;

        let len = records.len();
        let mut replay = Replay::new(records.into_iter());
        // Check the requests and replies against a strict replay while letting the
        // real native host apply writes, so we can also compare its final state.
        let exit = self.native.start(&[])?.run(
            &mut Recorder::new(&mut native_host, |event, live_reply| {
                let traced_reply = replay.event(event)?;
                if live_reply.as_ref() == Ok(&traced_reply) {
                    Ok(())
                } else {
                    Err(format!("{label}: replay reply mismatch for {event:?}: {live_reply:?} vs {traced_reply:?}"))
                }
            }),
            NATIVE_BLOCKS,
        )?;
        replay.finish()?;
        require_exit(exit, expected, label)?;
        require_state(&native_host, host, label)?;
        Ok(len)
    }
}

fn require_checksum(host: &Host<'_>, expected: u64) -> Result<(), String> {
    let actual = host.reg(RegId(0));
    if actual == expected {
        Ok(())
    } else {
        Err(format!(
            "checksum return r0: expected {expected:#06x}, got {actual:#x}"
        ))
    }
}

fn time_checksum<'i, M>(
    initial: &Host<'i>,
    iterations: usize,
    checksum: u64,
    expected: &Exit,
    mut start: impl FnMut() -> Result<M, String>,
    mut run: impl FnMut(&mut M, &mut Host<'i>) -> Result<Exit, String>,
) -> Result<Duration, String> {
    let mut elapsed = Duration::ZERO;
    for _ in 0..iterations {
        let mut machine = start()?;
        let mut host = initial.clone();
        let begin = Instant::now();
        let exit = run(&mut machine, &mut host);
        elapsed += begin.elapsed();
        require_exit(exit?, expected, "timed checksum")?;
        require_checksum(&host, checksum)?;
    }
    Ok(elapsed)
}

fn showcase_checksum(
    image: &Image,
    pipeline: &Pipeline,
    raw_checksum: &Executable<'_>,
    iterations: usize,
) -> Result<(), String> {
    let sector = std::array::from_fn(|i| (i.wrapping_mul(73) ^ (i >> 4) ^ 0xa5) as u8);
    let initial = Host::checksum(image, &sector, SECTOR_SIZE as u16)?;
    let checksum = u64::from(checksum_reference(&sector));
    let expected = Exit::IndirectJump(thumb(SENTINEL));
    let backends = Backends::new(&pipeline.checksum)?;
    let mut interpreted = initial.clone();
    let events = backends.verify(&mut interpreted, &expected, "optimized checksum")?;
    require_checksum(&interpreted, checksum)?;

    let mut raw = initial.clone();
    let exit = raw_checksum.start(&[])?.run(&mut raw, EVAL_FUEL)?;
    require_exit(exit, &expected, "L0 checksum")?;
    require_state(&raw, &interpreted, "L0 vs optimized checksum")?;

    let evaluator_time = time_checksum(
        &initial,
        iterations,
        checksum,
        &expected,
        || backends.evaluator.start(&[]),
        |machine, host| machine.run(host, EVAL_FUEL),
    )?;
    let native_time = time_checksum(
        &initial,
        iterations,
        checksum,
        &expected,
        || backends.native.start(&[]),
        |machine, host| machine.run(host, NATIVE_BLOCKS),
    )?;
    let speedup = evaluator_time.as_secs_f64() / native_time.as_secs_f64();
    println!(
        "checksum: {SECTOR_SIZE} bytes => {checksum:#06x}; {events} exact replay events; L0/optimized/native registers, RAM and exit agree"
    );
    println!(
        "checksum timing ({iterations} iterations, execution only): evaluator {evaluator_time:?}, Cranelift {native_time:?}, {speedup:.2}x speedup"
    );
    Ok(())
}

fn apply_inputs(seed: &[u8; SECTOR_SIZE], inputs: &Inputs) -> Result<[u8; SECTOR_SIZE], String> {
    let mut sector = *seed;
    for (&address, &byte) in &inputs.memory {
        let cell = address
            .checked_sub(SECTOR)
            .and_then(|offset| usize::try_from(offset).ok())
            .and_then(|offset| sector.get_mut(offset))
            .ok_or_else(|| format!("symbolic byte {address:#x} is outside the sector"))?;
        *cell = byte;
    }
    Ok(sector)
}

fn require_rejected(host: &Host<'_>, label: &str) -> Result<(), String> {
    let mask = host.reg(RegId(6));
    if mask == 0 {
        Ok(())
    } else {
        Err(format!("{label}: expected rejection, got r6={mask:#x}"))
    }
}

fn require_accepted(host: &Host<'_>) -> Result<(), String> {
    let (mask, counter) = (host.reg(RegId(6)), host.reg(RegId(8)));
    if (mask, counter) == (VALID_MASK, u64::from(SAVE_COUNTER)) {
        Ok(())
    } else {
        Err(format!(
            "witness: expected r6={VALID_MASK:#x}, r8={SAVE_COUNTER}, got r6={mask:#x}, r8={counter}"
        ))
    }
}

fn showcase_validator(
    image: &Image,
    pipeline: &Pipeline,
    raw_checksum: &Executable<'_>,
) -> Result<[u8; SECTOR_SIZE], String> {
    let expected = Exit::IndirectJump(thumb(image.stop));
    let backends = Backends::new(&pipeline.validator)?;
    let raw_entry = Executable::new(&pipeline.validator_l0.function)?;
    let raw_resume = Executable::new(&pipeline.resume_l0.function)?;
    let run_raw = |host: &mut Host<'_>| -> Result<(), String> {
        let mut exit = raw_entry.start(&[])?.run(host, EVAL_FUEL)?;
        // BL and BX are ordinary guest jumps in L0. The fused Thumb BL
        // reads LR, so the static linker leaves its target to the dispatcher.
        if exit == Exit::IndirectJump(thumb(image.checksum)) {
            require_exit(
                raw_checksum.start(&[])?.run(host, EVAL_FUEL)?,
                &Exit::IndirectJump(thumb(image.resume)),
                "L0 checksum return to predicate",
            )?;
            exit = raw_resume.start(&[])?.run(host, EVAL_FUEL)?;
        }
        require_exit(exit, &expected, "L0 sector predicate")
    };
    let run_evaluator = |sector: &[u8; SECTOR_SIZE]| {
        let mut host = Host::validator(image, sector)?;
        let exit = backends.evaluator.start(&[])?.run(&mut host, EVAL_FUEL)?;
        require_exit(exit, &expected, "optimized sector predicate")?;
        Ok::<_, String>(host)
    };

    let mut seed = [0; SECTOR_SIZE];
    // Signature and checksum start at zero. This fixed byte keeps the checksum
    // invalid even if only the signature is repaired.
    seed[0] = 0x5b;
    seed[ID..CHECKSUM].copy_from_slice(&SECTOR_ID.to_le_bytes());
    seed[COUNTER..].copy_from_slice(&SAVE_COUNTER.to_le_bytes());
    let seed_host = run_evaluator(&seed)?;
    require_rejected(&seed_host, "zero-signature seed")?;
    let mut raw_seed = Host::validator(image, &seed)?;
    run_raw(&mut raw_seed)?;
    require_state(&raw_seed, &seed_host, "L0 vs optimized predicate for seed")?;

    let inputs = Inputs {
        memory: SYMBOLIC_PAYLOAD
            .chain(CHECKSUM..COUNTER)
            .map(|offset| (SECTOR + offset as u64, seed[offset]))
            .collect(),
        ..Inputs::default()
    };
    let symbolic_bits = inputs.memory.len() * 8;
    let concolic = Concolic::new(
        &pipeline.validator,
        Config {
            ram: vec![0x0200_0000..=0x0203_ffff, 0x0300_0000..=0x0300_7fff],
            ..Config::default()
        },
    )?;
    let limits = Limits {
        fuel: EVAL_FUEL,
        runs: 8,
        indirect_targets: 0,
    };
    let begin = Instant::now();
    let exploration = concolic.explore(inputs, limits, |inputs| {
        Host::validator(image, &apply_inputs(&seed, inputs)?)
    });
    let elapsed = begin.elapsed();
    let exploration = exploration?;
    if let Some(failure) = exploration.failures.first() {
        return Err(format!(
            "concolic candidate {:?}: {}",
            failure.candidate.goal, failure.error
        ));
    }
    let branch_outcomes = pipeline
        .validator
        .blocks
        .iter()
        .filter(|block| matches!(block.term, Term::BranchIf { .. }))
        .count()
        * 2;
    println!(
        "SAT/concolic exploration: {elapsed:?}, {symbolic_bits} symbolic input bits; {} runs (limit {}, reached {}), {} / {branch_outcomes} branch outcomes; fuel {}, indirect target limit {} (complete {})",
        exploration.runs.len(),
        limits.runs,
        exploration.run_limit_reached,
        exploration.coverage.branches.len(),
        limits.fuel,
        limits.indirect_targets,
        exploration.indirect_complete
    );

    let mut witness = None;
    for run in exploration.runs.iter().skip(1) {
        require_exit(run.exit.clone(), &expected, "concolic sector predicate")?;
        let sector = apply_inputs(&seed, &run.inputs)?;
        if run_evaluator(&sector)?.reg(RegId(6)) == VALID_MASK {
            witness = Some(sector);
            break;
        }
    }
    let sector = witness.ok_or("concolic exploration found no accepting sector")?;
    let stored_checksum = u16::from_le_bytes([sector[CHECKSUM], sector[CHECKSUM + 1]]);
    let reference = checksum_reference(&sector[..DATA_SIZE]);
    if stored_checksum != reference {
        return Err(format!(
            "witness stored checksum {stored_checksum:#06x} != reference {reference:#06x}"
        ));
    }

    let mut interpreted = Host::validator(image, &sector)?;
    let events = backends.verify(&mut interpreted, &expected, "accepted predicate")?;
    require_accepted(&interpreted)?;
    let mut raw_witness = Host::validator(image, &sector)?;
    run_raw(&mut raw_witness)?;
    require_state(
        &raw_witness,
        &interpreted,
        "L0 vs optimized predicate for witness",
    )?;

    let mut signature_only = seed;
    signature_only[SIGNATURE..COUNTER].copy_from_slice(&sector[SIGNATURE..COUNTER]);
    require_rejected(&run_evaluator(&signature_only)?, "signature-only repair")?;
    for (offset, label) in [
        (SIGNATURE, "one-bit signature corruption"),
        (CHECKSUM, "one-bit checksum corruption"),
    ] {
        let mut corrupt = sector;
        corrupt[offset] ^= 1;
        require_rejected(&run_evaluator(&corrupt)?, label)?;
    }
    let signature = u32::from_le_bytes(
        sector[SIGNATURE..COUNTER]
            .try_into()
            .expect("four-byte signature"),
    );
    println!(
        "predicate: seed, signature-only repair, and separate one-bit signature/checksum corruptions rejected"
    );
    println!(
        "witness: id={SECTOR_ID}, signature={signature:#010x}, checksum={stored_checksum:#06x} (reference agrees), payload[4..6]={:02x?}, r6={VALID_MASK:#x}, r8={SAVE_COUNTER}; {events} exact replay events; L0/optimized/native registers, RAM and exit agree",
        &sector[SYMBOLIC_PAYLOAD]
    );
    Ok(sector)
}

pub fn showcase(
    image: &Image,
    pipeline: &Pipeline,
    iterations: usize,
) -> Result<[u8; 4096], String> {
    let raw_checksum = Executable::new(&pipeline.checksum_l0.function)?;
    showcase_checksum(image, pipeline, &raw_checksum, iterations)?;
    showcase_validator(image, pipeline, &raw_checksum)
}
