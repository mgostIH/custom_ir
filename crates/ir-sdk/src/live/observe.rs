//! One-shot runtime observations and original-instruction probe binding.
use super::linux::{
    ElfPlacementMode, LinuxLaunchConfig, build_elf_contract, collect_linux_recording,
};
use super::process::{StderrPolicy, locate_linux_adapter};
use crate::{
    program::Program,
    target::{Elf64, Target},
};
use arch_common::{Lifted, Lifter, MachineTarget, Transfer, Window};
use ir_core::{
    ast::{ContextId, Operand, Term},
    provenance::Address,
};
use ir_image::ImageBytes;
use ir_protocol::{Coord, ProbeSpec, Recording, TransferKind};
pub use ir_runtime::engines::{Comparison, find_divergence};
use ir_workbench::ProbePlanOptions;
use std::{
    path::Path,
    time::{Duration, Instant},
};
const GBA_ROM_BASE: u64 = gba_image::ROM;
const MAX_PLANNED_PROBES: usize = 256;
struct Boot<'a> {
    rom_bytes: &'a [u8],
}
impl Boot<'_> {
    fn decode_unit(&self, at: Coord) -> Option<Lifted> {
        let off = usize::try_from(at.addr.checked_sub(GBA_ROM_BASE)?).ok()?;
        let ctx = ContextId(at.context);
        let len = if ctx == arch_common::registers::gba::THUMB {
            // Pass both halves of a Thumb BL pair so `arch-gba` resolves the direct call target.
            let first =
                u16::from_le_bytes([*self.rom_bytes.get(off)?, *self.rom_bytes.get(off + 1)?]);
            let second_is_suffix = off + 4 <= self.rom_bytes.len()
                && (u16::from_le_bytes([self.rom_bytes[off + 2], self.rom_bytes[off + 3]])
                    & 0xf800)
                    == 0xf800;
            if (first & 0xf800) == 0xf000 && second_is_suffix {
                4
            } else {
                2
            }
        } else if ctx == arch_common::registers::gba::ARM {
            4
        } else {
            return None;
        };
        let bytes = self.rom_bytes.get(off..off + len)?;
        arch_gba::Gba
            .lift(Window {
                address: Address {
                    context: ctx,
                    pc: at.addr,
                },
                bytes,
            })
            .ok()
    }

    fn machine_transfer(&self, at: Coord) -> Option<TransferKind> {
        let off = usize::try_from(at.addr.checked_sub(GBA_ROM_BASE)?).ok()?;
        let ctx = ContextId(at.context);
        let len = if ctx == arch_common::registers::gba::THUMB {
            2
        } else if ctx == arch_common::registers::gba::ARM {
            4
        } else {
            return None;
        };
        let bytes = self.rom_bytes.get(off..off + len)?;
        let src = ir_core::provenance::SourceInst {
            address: Address {
                context: ctx,
                pc: at.addr,
            },
            bytes: Box::from(bytes),
        };
        if arch_common::registers::gba::return_encoding(&src)
            == Some(arch_common::registers::gba::ReturnEncoding::Conventional)
        {
            return None;
        }
        let unit = self.decode_unit(at)?;
        match unit.exits.transfer {
            Transfer::DirectCall(_) => Some(TransferKind::DirectCall),
            Transfer::ComputedCall(_) => Some(TransferKind::IndirectCall),
            Transfer::Jump
                if unit
                    .function
                    .blocks
                    .iter()
                    .any(|b| matches!(b.term, Term::IndirectJump { .. })) =>
            {
                Some(TransferKind::IndirectJump)
            }
            Transfer::Jump | Transfer::Other => None,
        }
    }
}
/// Resolve candidates against instructions, not just projected semantic exits.
/// Apply the cap after de-duplicating manual and automatic transfer probes.
pub fn transfer_plan<T: Target>(
    program: &Program<T>,
    index: &ir_index::Index,
    options: ProbePlanOptions,
    mut specs: Vec<ProbeSpec>,
) -> Result<Vec<ProbeSpec>, String> {
    let image = program.image();
    crate::index::check_index_binding(image, &index.header).map_err(|error| error.to_string())?;
    if specs.len() > MAX_PLANNED_PROBES
        || !(1..=MAX_PLANNED_PROBES).contains(&options.max_probes)
        || specs.len() > options.max_probes
    {
        return Err(format!(
            "expected a probe budget in 1..={MAX_PLANNED_PROBES} large enough for explicit probes"
        ));
    }
    let mut sites: Vec<_> = options.transfer_sites(index).map(|(_, at, _)| at).collect();
    sites.sort_unstable();
    sites.dedup();
    for mut at in sites {
        if specs.len() == options.max_probes {
            break;
        }
        let kind = match image.bytes() {
            ImageBytes::Elf(elf) => {
                at.addr = at
                    .addr
                    .checked_sub(index.header.semantic_contract.placement.load_base())
                    .ok_or("probe plan address precedes index load base")?;
                elf_transfer(elf, at)?
            }
            ImageBytes::Gba { rom, .. } => Boot { rom_bytes: rom }.machine_transfer(at),
            ImageBytes::Pe(_) | ImageBytes::N64(_) => {
                return Err("local plans require ELF or GBA machine bytes".into());
            }
        };
        if let Some(kind) = kind {
            let spec = ProbeSpec::transfer(at, kind);
            if !specs.contains(&spec) {
                specs.push(spec);
            }
        }
    }
    for probe in &specs {
        probe
            .validate_for_arch(T::MACHINE)
            .map_err(|e| e.to_string())?;
    }
    Ok(specs)
}
fn elf_transfer(
    elf: &ir_image::elf::Executable,
    at: Coord,
) -> Result<Option<TransferKind>, String> {
    let pc = elf
        .base
        .checked_add(at.addr)
        .ok_or("transfer address overflows")?;
    let address = Address { pc, ..at.into() };
    let unit = elf
        .decode(address, None, &arch_x86::X86)?
        .ok_or_else(|| format!("no instruction at transfer site {:#x}", at.addr))?;
    Ok(match unit.exits.transfer {
        Transfer::DirectCall(_) => Some(TransferKind::DirectCall),
        Transfer::ComputedCall(_) => Some(TransferKind::IndirectCall),
        Transfer::Jump
            if unit.function.blocks.iter().any(|b| {
                matches!(
                    b.term,
                    Term::IndirectJump {
                        target: Operand::Value(_),
                        ..
                    }
                )
            }) =>
        {
            Some(TransferKind::IndirectJump)
        }
        Transfer::Jump | Transfer::Other => None,
    })
}
/// Collect one validated, bounded ELF observation. PIE coordinates remain module-relative.
pub fn observe_linux(
    program: &Program<Elf64>,
    path: &Path,
    specs: &[ProbeSpec],
    config: &LinuxLaunchConfig,
) -> crate::error::Result<Recording> {
    if !(1..=super::MAX_EVENTS).contains(&config.max_events)
        || !(1..=super::MAX_TIMEOUT_MS).contains(&config.timeout_ms)
        || specs.len() > MAX_PLANNED_PROBES
    {
        return Err(crate::error::SdkError::invalid_argument(
            "invalid event, timeout or probe budget",
        ));
    }
    let placement = if matches!(program.image().bytes(), ImageBytes::Elf(e) if e.pie) {
        ElfPlacementMode::Pie
    } else {
        ElfPlacementMode::Fixed
    };
    let adapter = locate_linux_adapter(config.adapter.as_deref())?;
    collect_linux_recording(
        path,
        &build_elf_contract(program)?,
        placement,
        &adapter,
        specs,
        &config.args,
        config.max_events,
        Instant::now() + Duration::from_millis(config.timeout_ms),
        StderrPolicy::from_forward_flag(config.forward_stderr),
    )
}
#[cfg(unix)]
mod gba {
    use super::*;
    use crate::live::{
        mgba::{MgbaLaunchConfig, build_gba_contract, open_mgba_process},
        process::AdapterProcess,
    };
    use crate::target::Gba;
    use ir_core::ast::{Bits, RegId, Width};
    use ir_protocol::{
        MemSpanQuery, MemoryMap, MutableMachine, ObservableMachine, PRIMARY_INPUT_PORT, ProbeMode,
        Projection, ReturnGoal, RunUntil, StateDelta, StateQuery, StopReason, Trigger,
        TruncationReason,
    };
    use ir_runtime::{
        IrEvalMachine,
        engines::{DiffConfig, DifferentialReport, StackWindow, diff_exec, find_branch_divergence},
    };
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    const GBA_MAX_ROM_BYTES: u64 = 0x0200_0000;
    const GBA_REG_IME: u64 = 0x0400_0208;
    // Unused aligned address completely outside the 32 MiB Game Pak window and
    // all GBA mirrors so synthetic `--force-entry` calls never collide with code.
    const GBA_FORCE_ENTRY_SENTINEL_LR: u64 = 0x1000_0000;
    const MAX_GBA_LIFT_UNITS: usize = 512;
    fn lift_closure(target: &Boot<'_>, entry: Coord) -> BTreeMap<Coord, Lifted> {
        let mut out = BTreeMap::new();
        let mut queue = VecDeque::new();
        let mut seen = BTreeSet::new();
        queue.push_back(entry);
        seen.insert(entry);
        while let Some(coord) = queue.pop_front() {
            if out.len() >= MAX_GBA_LIFT_UNITS {
                break;
            }
            let Some(unit) = target.decode_unit(coord) else {
                continue;
            };
            let mut nexts = Vec::new();
            if let Some(call) = unit.exits.direct_call() {
                nexts.push(Coord::from(call.target));
                nexts.push(Coord::from(call.resume));
            } else if let Some((_, resume)) = unit.exits.call_site() {
                nexts.push(Coord::from(resume));
            }
            for b in &unit.function.blocks {
                if let Term::IndirectJump {
                    target: Operand::Imm(val),
                    ..
                } = &b.term
                {
                    let raw = val.low_u64();
                    let ctx = if raw & 1 != 0 { 1 } else { coord.context };
                    let pc = raw & if ctx == 1 { !1 } else { !3 };
                    if (GBA_ROM_BASE..GBA_ROM_BASE + GBA_MAX_ROM_BYTES).contains(&pc) {
                        nexts.push(Coord {
                            context: ctx,
                            addr: pc,
                        });
                    }
                }
            }
            out.insert(coord, unit);
            for n in nexts {
                if seen.insert(n) {
                    queue.push_back(n);
                }
            }
        }
        out
    }
    /// The boot inputs, admitted bytes and optional initial state for one run.
    pub struct GbaRun<'a> {
        pub program: &'a Program<Gba>,
        pub rom: &'a Path,
        pub config: &'a MgbaLaunchConfig,
    }
    #[derive(Default)]
    pub struct GbaDiff {
        pub registers: BTreeMap<RegId, Bits>,
        pub memory: Vec<MemSpanQuery>,
        pub entry_mode: EntryMode,
    }
    #[derive(Default)]
    pub enum EntryMode {
        #[default]
        Natural,
        Force,
    }
    impl GbaRun<'_> {
        fn open(&self, specs: &[ProbeSpec]) -> Result<(AdapterProcess, u64), String> {
            if specs.len() > MAX_PLANNED_PROBES {
                return Err("too many GBA probes".into());
            }
            for probe in specs {
                probe
                    .validate_for_arch(MachineTarget::GBA)
                    .map_err(|e| e.to_string())?;
            }
            let expected = build_gba_contract(self.program).map_err(|e| e.to_string())?;
            let (mut proc, limit) =
                open_mgba_process(self.rom, &expected, self.config).map_err(|e| e.to_string())?;
            for spec in specs {
                proc.machine()
                    .install(spec.clone())
                    .map_err(|e| e.to_string())?;
            }
            Ok((proc, limit))
        }
        pub fn record(&self, specs: &[ProbeSpec]) -> Result<Recording, String> {
            let (mut proc, max_steps) = self.open(specs)?;
            let machine = proc.machine();
            let contract = machine.contract().clone();
            let stop = machine
                .run(RunUntil::Steps(max_steps))
                .map_err(|e| e.to_string())?;
            let events = machine.drain_events().map_err(|e| e.to_string())?;
            Ok(Recording::with_attestation(
                contract,
                machine.attestation(),
                Vec::new(),
                events,
                stop,
                TruncationReason::StepLimit,
            ))
        }
        /// Compare two button interventions from the same checkpoint, with no second boot.
        pub fn diverge(&self, specs: &[ProbeSpec], keys: [&str; 2]) -> Result<Comparison, String> {
            let [mask_a, mask_b] = keys.map(crate::live::parse_gba_key_mask);
            let mask_a = mask_a.map_err(|e| e.to_string())?;
            let mask_b = mask_b.map_err(|e| e.to_string())?;
            let (mut proc, max_steps) = self.open(specs)?;
            let machine = proc.machine();
            let delta_a = StateDelta {
                inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, mask_a)]),
                ..StateDelta::default()
            };
            let delta_b = StateDelta {
                inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, mask_b)]),
                ..StateDelta::default()
            };
            let outcome =
                find_branch_divergence(machine, &delta_a, &delta_b, RunUntil::Steps(max_steps))
                    .map_err(|e| e.to_string())?;

            Ok(outcome)
        }
        /// Compare a real return against lifted instruction semantics. Forced entry is an
        /// explicit harness with masked interrupts, never a natural execution observation.
        pub fn compare(
            &self,
            pc: arch_common::target::ExecutionPc,
            diff: GbaDiff,
        ) -> Result<DifferentialReport, String> {
            let f = self.program.function_at(pc).map_err(|e| e.to_string())?;
            let entry = Coord::from(f.address());
            let target = &Boot {
                rom_bytes: self.program.source_bytes(),
            };
            let (mut proc, max_steps) = self.open(&[])?;
            let machine = proc.machine();
            let reg_overrides = diff.registers;
            if matches!(diff.entry_mode, EntryMode::Force) {
                // Synthetic function-entry harness: mask hardware interrupts (IME = 0)
                // so pending VBlank IRQs at frame end cannot preempt the forced call,
                // and install a clean sentinel LR unless the caller explicitly overrode it.
                let mut delta = StateDelta {
                    regs: reg_overrides,
                    mem: vec![(GBA_REG_IME, vec![0, 0])],
                    ..StateDelta::default()
                };
                delta
                    .regs
                    .entry(arch_common::registers::gba::LR)
                    .or_insert_with(|| {
                        Bits::from_u64(
                            Width::B32,
                            GBA_FORCE_ENTRY_SENTINEL_LR | u64::from(entry.context),
                        )
                    });
                delta.regs.insert(
                    arch_common::registers::gba::T,
                    Bits::from_u64(Width::B1, u64::from(entry.context)),
                );
                delta.regs.insert(
                    arch_common::registers::gba::PC,
                    Bits::from_u64(Width::B32, entry.addr),
                );
                machine.apply(&delta).map_err(|e| e.to_string())?;
            } else {
                // Wait naturally for mGBA to reach the requested entry point.
                let hit = machine
                    .install(ProbeSpec {
                        trigger: Trigger::Exec(entry),
                        projections: vec![Projection::Count],
                        mode: ProbeMode::Break,
                    })
                    .map_err(|e| e.to_string())?;
                let stop = machine
                    .run(RunUntil::Trigger(hit))
                    .map_err(|e| e.to_string())?;
                let _ = machine.remove(hit);
                let _ = machine.drain_events();
                if stop.reason != StopReason::ProbeHit(hit) {
                    return Err(format!(
                        "GBA entry {}:{:#x} was not reached (stop={}, step budget={max_steps}); check the entry mode and boot inputs",
                        entry.context,
                        entry.addr,
                        format_args!("{:?}", stop.reason),
                    ));
                }
                if !reg_overrides.is_empty() {
                    machine
                        .apply(&StateDelta {
                            regs: reg_overrides,
                            ..StateDelta::default()
                        })
                        .map_err(|e| e.to_string())?;
                }
            }

            let all_regs: Vec<RegId> = (0u16..=20).map(RegId).collect();
            let mem_queries = diff.memory;
            let mut read_only_image = MemoryMap::default();
            let rom_len = (target.rom_bytes.len() as u64).min(GBA_MAX_ROM_BYTES) as usize;
            read_only_image
                .insert(GBA_ROM_BASE, target.rom_bytes[..rom_len].to_vec(), false)
                .map_err(|e| e.to_string())?;

            let config = DiffConfig {
                entry_query: StateQuery {
                    regs: all_regs,
                    mem_spans: mem_queries,
                },
                final_regs: (0u16..=14).chain(16u16..=20).map(RegId).collect(),
                mem_spans: Vec::new(),
                stack_window: Some(StackWindow {
                    sp: arch_common::registers::gba::SP,
                    below: 256,
                    above: 64,
                }),
                read_only_image,
            };

            use ir_core::observation::{
                Addressing, ExecutionPolicy, HostBus, IoPolicy, ObservationContract, ReadPolicy,
            };
            let observation = ObservationContract::instruction(ExecutionPolicy::new(
                ir_core::MemoryContract::PreciseFaults,
                ReadPolicy::Fallible,
                Addressing::GbaPhysical,
                IoPolicy::ExternalBoundary,
                HostBus::GenericBus,
            ))
            .map_err(|error| error.to_string())?;
            let units = lift_closure(target, entry);
            let contract = machine.contract().clone();
            let report = diff_exec(
                machine,
                |seed| {
                    IrEvalMachine::new(contract, (&units, &observation), seed)
                        .map(|m| m.with_fuel(max_steps))
                },
                ReturnGoal::Abi,
                &config,
            )
            .map_err(|e| e.to_string())?;

            Ok(report)
        }
    }
}
#[cfg(unix)]
pub use gba::{EntryMode, GbaDiff, GbaRun};
