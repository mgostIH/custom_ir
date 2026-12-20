//! Replay an mGBA observation through the GBA lifter, interpreter, and native backend.
//! Separate from `gba-image` because its checked levels need the canonicalizer,
//! fact-guided optimization and Cranelift.
pub mod cpu;
mod machine;
mod native;
pub mod ram;

use arch_common::{Lifted, Lifter, Window};
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::{Gba, trace::{Boundary, Step, Trace}};
use cpu::CpuFile;
use ir_analysis::value::optimize_with_facts;
use ir_core::{ast::{Function, Operand, Term}, provenance::{Address, Site}};
use ir_cranelift::Native;
use ir_eval::{Executable, Exit, Step as EvalStep};
use ir_passes::{MemoryContract};
use machine::{Observe, StepHost};
use ram::{FastWindows, Ram, check_bus};
use std::{collections::{BTreeMap, btree_map::Entry}, fmt};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Stats {
    pub steps: usize,
    pub bus: usize,
    pub dma: usize,
    pub irq: usize,
    pub fast_hits: usize,
}

impl Stats {
    fn count_boundaries(&mut self, events: &[Boundary]) {
        for event in events {
            match event {
                Boundary::Dma { .. } => self.dma += 1,
                Boundary::Irq { .. } => self.irq += 1,
            }
        }
    }
}

impl fmt::Display for Stats {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out,
            concat!(
                "{} steps, {} CPU bus actions, {} DMA actions, {} IRQ transitions, {} audited native fast hits; ",
                "exit/CPU/RAM/ordered bus checked at L0, canonical PreciseFaults, fact-guided L1 and native audit; ",
                "uninstrumented native fast checked for exit/CPU/RAM and ordered fallbacks"
            ),
            self.steps, self.bus, self.dma, self.irq, self.fast_hits,
        )
    }
}

struct Stage<'a> {
    cpu: CpuFile,
    ram: &'a Ram,
    windows: Option<FastWindows<'a>>,
}

impl<'a> Stage<'a> {
    fn new(trace: &Trace, ram: &'a Ram, fast: bool) -> Result<Self, String> {
        let mut stage = Self {
            cpu: CpuFile::new(&trace.initial)?,
            ram,
            windows: fast.then(|| ram.fast_windows()),
        };
        stage.boundary(&trace.initial_events).map_err(|error| format!("initial boundary: {error}"))?;
        Ok(stage)
    }

    fn boundary(&mut self, events: &[Boundary]) -> Result<(), String> {
        for (index, event) in events.iter().enumerate() {
            match event {
                Boundary::Dma { channel, event } if *channel <= 3 => self.ram.dma(event),
                Boundary::Dma { channel, .. } => Err(format!("invalid DMA channel {channel}")),
                Boundary::Irq { entered, state } => self.cpu.irq(*entered, state),
            }.map_err(|error| format!("boundary event {index}: {error}"))?;
        }
        Ok(())
    }

    fn step(
        &mut self, step: &Step, observe: Observe<'_>,
        execute: impl FnOnce(&mut StepHost<'_>) -> Result<Exit, String>,
    ) -> Result<(), String> {
        let actual = self.cpu.address()?;
        if actual != step.address {
            return Err(format!("instruction start: expected {:?}, got {actual:?}", step.address));
        }
        self.ram.check_fetch(step.address, step.opcode)?;
        let mut host = StepHost::new(&mut self.cpu, self.ram, self.windows.as_ref(), &step.bus, observe);
        let exit = execute(&mut host)?;
        host.finish()?;
        let expected = step.state.address();
        if exit != Exit::IndirectJump(expected) {
            return Err(format!("exit: expected jump to {expected:?}, got {exit:?}"));
        }
        if let Some(target) = step.indirect && exit != Exit::IndirectJump(target) {
            return Err(format!("recorded indirect edge to {target:?} does not match {exit:?}"));
        }
        self.cpu.expect(&step.state)?;
        // Both exit and the entire pre-boundary architectural state must agree
        // before any externally observed DMA or IRQ change is applied.
        self.boundary(&step.after)
    }

    fn finish(&self, trace: &Trace) -> Result<(), String> {
        self.cpu.expect(&trace.final_state)?;
        self.ram.finish(trace)
    }
}

type Key = (Address, u32);

struct Programs {
    l0: Function,
    canonical: Function,
    facts: Function,
    audit: Function,
}

pub fn lift_step(step: &Step) -> Result<Lifted, String> {
    let count = match step.address.context {
        ARM => 4,
        THUMB if step.opcode <= u32::from(u16::MAX) => 2,
        THUMB => return Err("oversized Thumb opcode".into()),
        _ => return Err("unknown GBA trace context".into()),
    };
    let bytes = step.opcode.to_le_bytes();
    // The hardware records Thumb BL halves as independent instructions.
    Gba.lift(Window { address: step.address, bytes: &bytes[..count] })
}

impl Programs {
    fn lift(step: &Step) -> Result<Self, String> {
        let l0 = lift_step(step)?.function;
        let canonical = ir_passes::canonical_body(&l0, &ir_passes::ObservationContract::canonical(MemoryContract::PreciseFaults, ir_passes::HostBus::GenericBus))?;
        let facts = optimize_with_facts(canonical.clone())?;
        let audit = native::instrument(&facts)?;
        Ok(Self { l0, canonical, facts, audit })
    }
}

fn run_l0(
    exec: &Executable<'_>, function: &Function, host: &mut StepHost<'_>,
    step: &Step, previous: Option<&Step>,
) -> Result<Exit, String> {
    let mut machine = exec.start(&[])?;
    if step.indirect.is_none() {
        return machine.run(host, 1024);
    }

    // The capture treats an adjacent BL prefix/suffix as a static branch,
    // but a suffix entered on its own actually uses the incoming LR.
    let op = step.opcode;
    let thumb = step.address.context == THUMB;
    let paired_bl = thumb && op & 0xf800 == 0xf800 && previous.is_some_and(|prev| {
        prev.address.context == THUMB
            && prev.address.pc + 2 == step.address.pc
            && prev.opcode & 0xf800 == 0xf000
            && !prev.after.iter().any(|event| matches!(event, Boundary::Irq { .. }))
    });
    let direct = if thumb {
        op & 0xf800 == 0xe000 || op & 0xf000 == 0xd000 && op & 0x0f00 < 0x0e00 || paired_bl
    } else {
        op & 0x0e00_0000 == 0x0a00_0000
    };
    if direct {
        return Err("indirect edge annotation on a direct branch".into());
    }

    let fallthrough = Address {
        pc: u64::from((step.address.pc as u32).wrapping_add(if thumb { 2 } else { 4 })),
        ..step.address
    };
    for _ in 0..1024 {
        let site = machine.site();
        if let EvalStep::Exit(exit) = machine.step(host)? {
            if let Some(Site::Term(block)) = site
                && matches!(exit, Exit::IndirectJump(_))
                && (exit != Exit::IndirectJump(fallthrough)
                    || matches!(function.blocks[block.0 as usize].term,
                        Term::IndirectJump { target: Operand::Value(_), .. }))
            {
                return Ok(exit);
            }
            return Err(format!("indirect edge annotation on an executed non-branch: {exit:?}"));
        }
    }
    Err("execution fuel exhausted".into())
}

struct Compiled<'a> {
    l0: Executable<'a>,
    canonical: Executable<'a>,
    facts: Executable<'a>,
    native: Option<Result<(Native<'a>, Native<'a>), String>>,
}

/// Check a captured execution independently at each IR level and in native code.
/// Reads of unmodeled devices, BIOS, and cartridge are supplied by the trace;
/// ordinary backed memory is checked against the trace, never overwritten by it.
pub fn verify(trace: &Trace) -> Result<Stats, String> {
    if trace.steps.is_empty() {
        return Err("trace contains no guest instructions".into());
    }
    let ram = Ram::new(trace)?;
    let backings = [ram.clone(), ram.clone(), ram.clone(), ram.clone(), ram];
    let mut stages = [
        Stage::new(trace, &backings[0], false)?,
        Stage::new(trace, &backings[1], false)?,
        Stage::new(trace, &backings[2], false)?,
        Stage::new(trace, &backings[3], true)?,
        Stage::new(trace, &backings[4], true)?,
    ];
    let names = ["L0", "canonical PreciseFaults", "fact-guided L1", "native audit", "native fast"];
    let mut programs = BTreeMap::<Key, Programs>::new();
    for (index, step) in trace.steps.iter().enumerate() {
        if let Entry::Vacant(slot) = programs.entry((step.address, step.opcode)) {
            slot.insert(Programs::lift(step).map_err(|error| format!("lift step {index} at {:?}: {error}", step.address))?);
        }
    }
    let mut cache = BTreeMap::<Key, Compiled<'_>>::new();
    let mut stats = Stats::default();
    let mut hits = Vec::new();
    stats.count_boundaries(&trace.initial_events);
    for (index, step) in trace.steps.iter().enumerate() {
        let failed = |stage: &str, error: String| format!("{stage} step {index} at {:?}: {error}", step.address);
        for bus in &step.bus {
            check_bus(bus).map_err(|error| failed("physical record", error))?;
        }
        let key = (step.address, step.opcode);
        let program = &programs[&key];
        let compiled = match cache.entry(key) {
            Entry::Occupied(slot) => slot.into_mut(),
            Entry::Vacant(slot) => slot.insert(Compiled {
                l0: Executable::new(&program.l0).map_err(|error| failed(names[0], error))?,
                canonical: Executable::new(&program.canonical).map_err(|error| failed(names[1], error))?,
                facts: Executable::new(&program.facts).map_err(|error| failed(names[2], error))?,
                native: None,
            }),
        };
        let previous = index.checked_sub(1).map(|index| &trace.steps[index]);
        stages[0].step(step, Observe::Interpret, |host| run_l0(&compiled.l0, &program.l0, host, step, previous))
            .map_err(|error| failed(names[0], error))?;
        for ((stage, exec), name) in stages[1..3].iter_mut().zip([&compiled.canonical, &compiled.facts]).zip(&names[1..3]) {
            stage.step(step, Observe::Interpret, |host| exec.start(&[])?.run(host, 1024))
                .map_err(|error| failed(name, error))?;
        }
        let (audit, fast) = compiled.native.get_or_insert_with(|| {
            Ok((native::compile(&program.audit)?, native::compile(&program.facts)?))
        }).as_ref().map_err(|error| failed("native compilation", error.clone()))?;
        hits.clear();
        stages[3].step(step, Observe::Audit(&mut hits), |host| native::run(audit, host))
            .map_err(|error| failed(names[3], error))?;
        // The uninstrumented run consumes the actual fallbacks with the audited
        // inline subsequence omitted, and checks its own CPU and RAM. It does
        // not claim to have emitted the audited accesses.
        stages[4].step(step, Observe::Fast(&hits), |host| native::run(fast, host))
            .map_err(|error| failed(names[4], error))?;
        stats.steps += 1;
        stats.bus += step.bus.len();
        stats.fast_hits += hits.len();
        stats.count_boundaries(&step.after);
    }
    for (stage, name) in stages.iter().zip(names) {
        stage.finish(trace).map_err(|error| format!("{name} final: {error}"))?;
    }
    Ok(stats)
}

#[cfg(test)]
pub(crate) fn audit_test(f: &Function, trace: &Trace) -> Result<Vec<usize>, String> {
    let mut hits = Vec::new();
    native_test(f, trace, Observe::Audit(&mut hits))?;
    Ok(hits)
}

#[cfg(test)]
pub(crate) fn fast_test(f: &Function, trace: &Trace, hits: &[usize]) -> Result<(), String> {
    native_test(f, trace, Observe::Fast(hits))
}

#[cfg(test)]
fn native_test(f: &Function, trace: &Trace, observe: Observe<'_>) -> Result<(), String> {
    let [step] = trace.steps.as_slice() else { return Err("expected a one-step test trace".into()); };
    for bus in &step.bus {
        check_bus(bus)?;
    }
    let ram = Ram::new(trace)?;
    let mut stage = Stage::new(trace, &ram, true)?;
    let instrumented;
    let f = if matches!(observe, Observe::Audit(_)) {
        instrumented = native::instrument(f)?;
        &instrumented
    } else {
        f
    };
    let code = native::compile(f)?;
    stage.step(step, observe, |host| native::run(&code, host))?;
    stage.finish(trace)
}
