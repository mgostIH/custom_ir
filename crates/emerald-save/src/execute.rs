use std::time::{Duration, Instant};

use arch_common::registers::gba::THUMB;
use ir_core::{
    ast::{Endian, Function, Op, RegId, Term, Width},
    provenance::Address,
};
use ir_cranelift::{CompileOptions, Native};
use ir_eval::{
    Executable, Exit, MachineEnv,
    trace::{Record, Recorder, Replay},
};
use ir_sat::concolic::{Concolic, Config, Inputs, Limits};

use crate::{
    SECTOR, SENTINEL,
    host::{FAST_REGIONS, Host},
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

fn supports_gba_fast_accesses(function: &Function) -> bool {
    // NaturalOnly covers address translation for ordinary GBA RAM/ROM, but
    // cannot enforce the CPU access shapes that GbaBus accepts. Decide once,
    // before compiling; incompatible functions keep the callback backend.
    function
        .blocks
        .iter()
        .flat_map(|block| &block.insts)
        .all(|inst| {
            if let Op::ReadMem(access) | Op::WriteMem(access) = inst.op {
                access.endian == Endian::Little
                    && access.align == 1
                    && matches!(access.width, Width::B8 | Width::B16 | Width::B32)
            } else {
                true
            }
        })
}

struct Backends<'f> {
    evaluator: Executable<'f>,
    native: Native<'f>,
    fast: Option<Native<'f>>,
}

impl<'f> Backends<'f> {
    fn new(function: &'f Function) -> Result<Self, String> {
        Ok(Self {
            evaluator: Executable::new(function)?,
            native: Native::compile(function)?,
            fast: supports_gba_fast_accesses(function)
                .then(|| {
                    Native::compile_with(
                        function,
                        CompileOptions {
                            fast_regions: FAST_REGIONS,
                        },
                    )
                })
                .transpose()?,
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

    fn verify_fast(
        &self,
        initial: &Host<'_>,
        baseline: &Host<'_>,
        expected: &Exit,
        label: &str,
    ) -> Result<(), String> {
        let Some(fast) = &self.fast else {
            // The strict callback comparison is the only supported run.
            return Ok(());
        };
        let mut host = initial.clone();
        let exit = host.run_fast(&mut fast.start(&[])?, NATIVE_BLOCKS)?;
        require_exit(exit, expected, label)?;
        require_state(&host, baseline, label)
    }

    fn compared_backends(&self) -> &'static str {
        if self.fast.is_some() {
            "L0/optimized/native/fast-RAM"
        } else {
            "L0/optimized/native"
        }
    }

    fn time(
        &self,
        initial: &Host<'_>,
        baseline: &Host<'_>,
        iterations: usize,
        expected: &Exit,
        label: &str,
    ) -> Result<(), String> {
        let interpreter = time_runs(
            initial,
            baseline,
            iterations,
            expected,
            label,
            || self.evaluator.start(&[]),
            |machine, host| machine.run(host, EVAL_FUEL),
        )?;
        let callbacks = time_runs(
            initial,
            baseline,
            iterations,
            expected,
            label,
            || self.native.start(&[]),
            |machine, host| machine.run(host, NATIVE_BLOCKS),
        )?;
        let interpreter_secs = interpreter.as_secs_f64();
        let callback_secs = callbacks.as_secs_f64();
        let callback_speedup = interpreter_secs / callback_secs;
        let Some(fast) = &self.fast else {
            println!(
                "{label} timing ({iterations} iterations, execution only): interpreter {interpreter:?}, Cranelift callbacks {callbacks:?} ({callback_speedup:.2}x); fast-RAM unavailable for non-GBA transfers"
            );
            return Ok(());
        };
        let fast = time_runs(
            initial,
            baseline,
            iterations,
            expected,
            label,
            || fast.start(&[]),
            |machine, host| host.run_fast(machine, NATIVE_BLOCKS),
        )?;
        let fast_secs = fast.as_secs_f64();
        let fast_speedup = interpreter_secs / fast_secs;
        let memory_speedup = callback_secs / fast_secs;
        println!(
            "{label} timing ({iterations} iterations, execution only): interpreter {interpreter:?}, Cranelift callbacks {callbacks:?}, Cranelift fast-RAM {fast:?}; callbacks {callback_speedup:.2}x and fast-RAM {fast_speedup:.2}x vs interpreter; fast-RAM {memory_speedup:.2}x vs callbacks"
        );
        Ok(())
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

fn time_runs<'i, M>(
    initial: &Host<'i>,
    baseline: &Host<'_>,
    iterations: usize,
    expected: &Exit,
    label: &str,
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
        require_exit(exit?, expected, label)?;
        require_state(&host, baseline, label)?;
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
    backends.verify_fast(&initial, &interpreted, &expected, "fast-RAM checksum")?;

    println!(
        "checksum: {SECTOR_SIZE} bytes => {checksum:#06x}; {events} exact replay events; {} registers, RAM and exit agree",
        backends.compared_backends()
    );
    backends.time(&initial, &interpreted, iterations, &expected, "checksum")?;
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

fn showcase_validator<'i>(
    image: &'i Image,
    pipeline: &Pipeline,
    raw_checksum: &Executable<'_>,
    iterations: usize,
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
    let verify_case = |initial: &Host<'i>, label: &str| {
        let mut interpreted = initial.clone();
        let events = backends.verify(&mut interpreted, &expected, label)?;
        let mut raw = initial.clone();
        run_raw(&mut raw)?;
        require_state(&raw, &interpreted, label)
            .map_err(|error| format!("L0 vs optimized: {error}"))?;
        backends
            .verify_fast(initial, &interpreted, &expected, label)
            .map_err(|error| format!("fast-RAM: {error}"))?;
        Ok::<_, String>((events, interpreted))
    };
    let reject = |sector: &[u8; SECTOR_SIZE], label: &str| {
        let (_, host) = verify_case(&Host::validator(image, sector)?, label)?;
        require_rejected(&host, label)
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
    reject(&seed, "zero-signature seed")?;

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

    let initial = Host::validator(image, &sector)?;
    let (events, interpreted) = verify_case(&initial, "accepted predicate")?;
    require_accepted(&interpreted)?;

    let mut signature_only = seed;
    signature_only[SIGNATURE..COUNTER].copy_from_slice(&sector[SIGNATURE..COUNTER]);
    reject(&signature_only, "signature-only repair")?;
    for (offset, label) in [
        (SIGNATURE, "one-bit signature corruption"),
        (CHECKSUM, "one-bit checksum corruption"),
    ] {
        let mut corrupt = sector;
        corrupt[offset] ^= 1;
        reject(&corrupt, label)?;
    }
    let signature = u32::from_le_bytes(
        sector[SIGNATURE..COUNTER]
            .try_into()
            .expect("four-byte signature"),
    );
    println!(
        "predicate: seed, signature-only repair, and separate one-bit signature/checksum corruptions rejected; {} registers, RAM and exit agree",
        backends.compared_backends()
    );
    println!(
        "witness: id={SECTOR_ID}, signature={signature:#010x}, checksum={stored_checksum:#06x} (reference agrees), payload[4..6]={:02x?}, r6={VALID_MASK:#x}, r8={SAVE_COUNTER}; {events} exact replay events; {} registers, RAM and exit agree",
        &sector[SYMBOLIC_PAYLOAD],
        backends.compared_backends()
    );
    backends.time(
        &initial,
        &interpreted,
        iterations,
        &expected,
        "predicate (accepted witness)",
    )?;
    Ok(sector)
}

pub fn showcase(
    image: &Image,
    pipeline: &Pipeline,
    iterations: usize,
) -> Result<[u8; 4096], String> {
    let raw_checksum = Executable::new(&pipeline.checksum_l0.function)?;
    showcase_checksum(image, pipeline, &raw_checksum, iterations)?;
    showcase_validator(image, pipeline, &raw_checksum, iterations)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::ast::{Access, Bits, Block, Inst, Operand};

    #[test]
    fn non_gba_transfers_keep_the_callback_error() -> Result<(), String> {
        let image = Image::fixture()?;
        let word = Access {
            width: Width::B32,
            endian: Endian::Little,
            align: 1,
        };
        for access in [
            Access {
                width: Width::B64,
                ..word
            },
            Access {
                endian: Endian::Big,
                ..word
            },
            // Neither the CPU's unaligned contract (1) nor checked natural alignment (4).
            Access { align: 2, ..word },
        ] {
            let function = Function {
                name: "non_gba_store".into(),
                params: vec![],
                returns: vec![],
                blocks: vec![Block {
                    params: vec![],
                    insts: vec![Inst {
                        results: vec![],
                        op: Op::WriteMem(access),
                        args: vec![
                            Operand::Imm(Bits::from_u64(Width::B32, SECTOR)),
                            Operand::Imm(Bits::from_u64(access.width, 0)),
                        ],
                    }],
                    term: Term::Return(vec![]),
                }],
            };
            let backends = Backends::new(&function)?;
            assert!(backends.fast.is_none());
            let mut host = Host::checksum(&image, &[0; SECTOR_SIZE], 0)?;
            let result = backends.native.start(&[])?.run(&mut host, NATIVE_BLOCKS);
            assert_eq!(result, Err("invalid GBA CPU memory access".into()));
        }
        Ok(())
    }
}
