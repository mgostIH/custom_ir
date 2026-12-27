//! Optional `ir-cranelift` JIT parity comparison against the interpreter.
//!
//! Compiles the exact same lifted (or standalone) verified IR function with
//! `ir-cranelift` and executes it from identical initial registers, memory,
//! and observation state. Features outside the parity host's model (such as
//! `stop_at`, bump allocators, or opaque callee-saved register reads) are
//! reported explicitly as [`CraneliftParityStatus::Unsupported`] rather than
//! claimed as matched.

use std::collections::{BTreeMap, BTreeSet};

use ir_core::{
    ast::{Access, BarrierReason, Bits, Function, RegId},
    provenance::Address,
};
use ir_cranelift::Native;
use ir_eval::{
    Event, Exit, MachineEnv, ObservationState,
    sandbox::{self, MemoryRegion, ResolvedFunction, SandboxConfig},
};
use ir_image::AdmittedImage;

use crate::error::{Result, SdkError};

use super::{
    EvalResult, EvalStop, GuestEvalSpec,
    guest::{ANALYST_MEM, Guest, MAX_MAPPED_BYTES, MAX_MEMORY_BYTES, MAX_MEMORY_REGIONS, MAX_REGS, MAX_STEPS, Resolver, cartridge_elf},
    snapshot,
    standalone::{StandaloneIrEvalRequest, eval_ir_with_options},
};

/// Outcome of comparing the `ir-eval` interpreter against `ir-cranelift`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CraneliftParityStatus {
    /// Termination status, return values, defined registers, observations, and
    /// initialized memory bytes matched identically.
    Matched,
    /// Both backends finished but diverged on at least one observable value.
    Mismatch {
        /// Human-readable description of every observed difference.
        differences: Vec<String>,
    },
    /// The Cranelift parity host declined comparison for an explicit reason.
    Unsupported {
        /// Reason native parity execution was skipped.
        reason: String,
    },
}

/// Combined interpreter result and Cranelift JIT parity verdict.
#[derive(Clone, Debug)]
pub struct CraneliftParityReport {
    /// Authoritative owned result produced by the `ir-eval` interpreter.
    pub interpreted: EvalResult,
    /// Result of compiling and running the same IR with `ir-cranelift`.
    pub status: CraneliftParityStatus,
}

impl CraneliftParityReport {
    /// Returns `true` when the interpreter and Cranelift matched identically.
    pub fn matched(&self) -> bool {
        matches!(self.status, CraneliftParityStatus::Matched)
    }
}

/// Evaluate a guest function through both the interpreter and `ir-cranelift`.
pub fn eval_with_cranelift_parity(
    image: &AdmittedImage,
    spec: GuestEvalSpec,
) -> Result<CraneliftParityReport> {
    let interpreted = super::guest::execute_guest_eval(image, spec.clone(), None, None)?;
    if spec.stop_at.is_some() {
        return Ok(CraneliftParityReport {
            interpreted,
            status: CraneliftParityStatus::Unsupported {
                reason: "stop_at boundaries are not modeled by the Cranelift parity host".to_owned(),
            },
        });
    }
    if spec.allocator.is_some() {
        return Ok(CraneliftParityReport {
            interpreted,
            status: CraneliftParityStatus::Unsupported {
                reason: "bump allocator hooks are not modeled by the Cranelift parity host".to_owned(),
            },
        });
    }
    if !(1..=MAX_STEPS).contains(&spec.max_steps) || spec.registers.len() > MAX_REGS {
        return Err(SdkError::invalid_argument("eval parity limits exceeded"));
    }
    if spec.memory.len() > MAX_MEMORY_REGIONS {
        return Err(SdkError::invalid_argument("eval parity memory region cap exceeded"));
    }
    let elf = cartridge_elf(image).map_err(SdkError::analysis)?;
    let guest = Guest::new(image, elf.as_ref()).map_err(SdkError::analysis)?;
    let mut cfg = guest
        .config(spec.max_steps, spec.assume_default_mxcsr, spec.include_initial_data)
        .map_err(SdkError::invalid_argument)?;

    let mut remaining = MAX_MEMORY_BYTES;
    let first = cfg.regions.len();
    for (addr, bytes) in spec.memory {
        if bytes.is_empty() {
            continue;
        }
        remaining = remaining
            .checked_sub(bytes.len())
            .ok_or_else(|| SdkError::invalid_argument("memory regions exceed the 1 MiB cap"))?;
        let start = ir_index::GuestDataAddr::span(guest.abi, addr, bytes.len() as u64)
            .map_err(SdkError::invalid_argument)?
            .get();
        cfg.regions.push(MemoryRegion {
            start,
            bytes,
            writable: true,
            name: ANALYST_MEM.into(),
        });
    }
    if first < cfg.regions.len() {
        snapshot::check_image_code(guest.image, &cfg.regions[first..])
            .map_err(SdkError::invalid_argument)?;
    }
    if cfg.regions.iter().map(|r| r.bytes.len()).sum::<usize>() > MAX_MAPPED_BYTES {
        return Err(SdkError::invalid_argument("memory regions exceed the 128 MiB cap"));
    }
    for (reg_id, value) in spec.registers {
        cfg.initial_regs.insert(reg_id, value);
    }
    for buf in spec.buffers {
        let name = guest.reg_name(buf.reg).map_err(SdkError::target)?;
        cfg.buffers.push((
            buf.reg,
            sandbox::ScratchBufferSpec {
                name: name.to_owned(),
                initial_bytes: buf.initial_bytes,
                size: buf.size,
                uninitialized: buf.uninitialized,
            },
        ));
    }
    cfg.buffers.sort_unstable_by_key(|(reg, _)| *reg);

    let mut resolver = Resolver::new(&guest, &cfg.regions[first..]);
    let entry = spec.entry;
    let Some(root_body) = ir_eval::sandbox::CalleeResolver::resolve(&mut resolver, entry)
        .map_err(SdkError::analysis)?
    else {
        return Err(SdkError::target(format!("no executable body at {:#x}", entry.pc)));
    };
    let state = match sandbox::initial_state(&cfg, entry) {
        Ok(state) => state,
        Err(reason) => {
            return Ok(CraneliftParityReport {
                interpreted,
                status: CraneliftParityStatus::Unsupported { reason },
            });
        }
    };
    let mut host = ParityHost::from_sandbox_state(
        &cfg,
        &state,
        guest.abi.callee_saved.iter().copied().collect(),
        true,
    );
    let jit_run = run_jit_guest(
        &root_body,
        &cfg,
        state.return_to,
        &mut host,
        &mut resolver,
    );
    let status = match jit_run {
        Ok(jit_outcome) => compare_guest_outcomes(&interpreted, &jit_outcome, &host),
        Err(JitAbort::Unsupported(reason)) => CraneliftParityStatus::Unsupported { reason },
        Err(JitAbort::Compile(reason)) => CraneliftParityStatus::Unsupported { reason },
    };
    Ok(CraneliftParityReport {
        interpreted,
        status,
    })
}

/// Evaluate a standalone verified L1 IR function through both `ir-eval` and `ir-cranelift`.
pub fn eval_ir_with_cranelift_parity(
    function: &Function,
    req: StandaloneIrEvalRequest,
) -> Result<CraneliftParityReport> {
    let args = req.arguments.clone();
    let max_steps = req.max_steps;
    let interpreted = eval_ir_with_options(function, req.clone())?;
    let mut buffers = Vec::with_capacity(req.buffers.len());
    for buf in req.buffers {
        buffers.push((
            buf.reg,
            sandbox::ScratchBufferSpec {
                name: buf.name,
                initial_bytes: buf.initial_bytes,
                size: buf.size,
                uninitialized: buf.uninitialized,
            },
        ));
    }
    buffers.sort_unstable_by_key(|(reg, _)| *reg);
    let cfg = SandboxConfig {
        addr_bits: req.addr_bits,
        arguments: args.clone(),
        initial_regs: req.registers,
        buffers,
        max_steps,
        ..SandboxConfig::default()
    };
    let state = match sandbox::initial_state(&cfg, super::standalone::STANDALONE_ENTRY) {
        Ok(state) => state,
        Err(reason) => {
            return Ok(CraneliftParityReport {
                interpreted,
                status: CraneliftParityStatus::Unsupported { reason },
            });
        }
    };
    let mut host = ParityHost::from_sandbox_state(&cfg, &state, BTreeSet::new(), false);
    let native = match Native::compile(function) {
        Ok(native) => native,
        Err(reason) => {
            return Ok(CraneliftParityReport {
                interpreted,
                status: CraneliftParityStatus::Unsupported { reason },
            });
        }
    };
    let mut machine = match native.start(&args) {
        Ok(machine) => machine,
        Err(reason) => {
            return Ok(CraneliftParityReport {
                interpreted,
                status: CraneliftParityStatus::Unsupported { reason },
            });
        }
    };
    let status = match machine.run(&mut host, max_steps as u64) {
        Ok(Exit::Return(values)) => {
            let outcome = JitOutcome {
                stop: EvalStop::Returned,
                return_values: values,
            };
            compare_guest_outcomes(&interpreted, &outcome, &host)
        }
        Ok(Exit::Trap(reason)) => {
            let outcome = JitOutcome {
                stop: EvalStop::Trapped { reason, pc: None },
                return_values: Vec::new(),
            };
            compare_guest_outcomes(&interpreted, &outcome, &host)
        }
        Ok(Exit::Call(target)) => {
            let outcome = JitOutcome {
                stop: EvalStop::UnmodeledCall { target, pc: None },
                return_values: Vec::new(),
            };
            compare_guest_outcomes(&interpreted, &outcome, &host)
        }
        Ok(Exit::IndirectJump(target)) => {
            let outcome = JitOutcome {
                stop: EvalStop::UnmodeledEvent {
                    detail: format!("unexpected standalone indirect jump to {:#x}", target.pc),
                    pc: None,
                },
                return_values: Vec::new(),
            };
            compare_guest_outcomes(&interpreted, &outcome, &host)
        }
        Err(reason) => match host.abort_reason.take() {
            Some(JitAbort::Unsupported(why)) => CraneliftParityStatus::Unsupported { reason: why },
            Some(JitAbort::Compile(why)) => CraneliftParityStatus::Unsupported { reason: why },
            None => {
                if let Some(stop) = host.fault.take() {
                    let outcome = JitOutcome {
                        stop,
                        return_values: Vec::new(),
                    };
                    compare_guest_outcomes(&interpreted, &outcome, &host)
                } else {
                    CraneliftParityStatus::Unsupported { reason }
                }
            }
        },
    };
    Ok(CraneliftParityReport {
        interpreted,
        status,
    })
}

enum JitAbort {
    Unsupported(String),
    Compile(String),
}

struct JitOutcome {
    stop: EvalStop,
    return_values: Vec<Bits>,
}

#[derive(Clone)]
struct HostRegion {
    start: u64,
    bytes: Vec<u8>,
    writable: bool,
}

impl HostRegion {
    fn contains(&self, addr: u64, len: usize) -> Option<usize> {
        let off = usize::try_from(addr.checked_sub(self.start)?).ok()?;
        let end = off.checked_add(len)?;
        (end <= self.bytes.len()).then_some(off)
    }
}

struct ParityHost {
    regs: BTreeMap<RegId, Bits>,
    regions: Vec<HostRegion>,
    observations: ObservationState,
    inputs: BTreeMap<u32, Bits>,
    callee_saved: BTreeSet<RegId>,
    sign_extended_pointers: bool,
    allow_guest_faults: bool,
    fault: Option<EvalStop>,
    abort_reason: Option<JitAbort>,
}

impl ParityHost {
    fn from_sandbox_state(
        cfg: &SandboxConfig,
        state: &sandbox::SandboxState<'_>,
        callee_saved: BTreeSet<RegId>,
        allow_guest_faults: bool,
    ) -> Self {
        let mut regions = Vec::new();
        for &(start, bytes) in &cfg.regions.iter().map(|r| (r.start, r.bytes.as_slice())).collect::<Vec<_>>() {
            regions.push(HostRegion {
                start,
                bytes: bytes.to_vec(),
                writable: cfg.regions.iter().any(|r| r.start == start && r.writable),
            });
        }
        // Overlay initialized stack/buffer spans synthesized by `initial_state` that
        // are not already present in `cfg.regions` (stack, return slot, scratch buffers).
        for (start, bytes) in state.memory.regions() {
            let overlaps = regions
                .iter()
                .any(|r| start < r.start + r.bytes.len() as u64 && r.start < start + bytes.len() as u64);
            if !overlaps {
                regions.push(HostRegion {
                    start,
                    bytes: bytes.to_vec(),
                    writable: true,
                });
            }
        }
        // Ensure zeroed stack bytes and uninitialized scratch regions exist identically.
        if cfg.captured_return.is_none() && allow_guest_faults {
            let (stack_base, stack_top) = match (cfg.addr_bits, cfg.sign_extended_pointers) {
                (32, false) | (64, true) => (0x7f00_0000u64, 0x7f00_0000u64 + (cfg.stack_size as u64 & !15)),
                _ => (
                    0x7fff_0000_0000u64,
                    0x7fff_0000_0000u64 + (cfg.stack_size as u64 & !15),
                ),
            };
            let stack_len = (stack_top - stack_base) as usize;
            let mut stack = vec![0u8; stack_len];
            for (s, b) in state.memory.regions() {
                if s >= stack_base && s + b.len() as u64 <= stack_top {
                    let off = (s - stack_base) as usize;
                    stack[off..off + b.len()].copy_from_slice(b);
                }
            }
            regions.retain(|r| !(r.start >= stack_base && r.start + r.bytes.len() as u64 <= stack_top));
            regions.push(HostRegion {
                start: stack_base,
                bytes: stack,
                writable: true,
            });
            if cfg.stack_home_size != 0 {
                regions.push(HostRegion {
                    start: stack_top,
                    bytes: vec![0u8; usize::from(cfg.stack_home_size)],
                    writable: true,
                });
            }
        }
        regions.sort_unstable_by_key(|r| r.start);
        Self {
            regs: state.registers.clone(),
            regions,
            observations: state.observations.clone(),
            inputs: cfg.inputs.clone(),
            callee_saved,
            sign_extended_pointers: cfg.sign_extended_pointers,
            allow_guest_faults,
            fault: None,
            abort_reason: None,
        }
    }

    fn read_mem(&mut self, addr: u64, access: Access) -> std::result::Result<Bits, String> {
        let size = usize::from(access.width.bits() / 8);
        if !addr.is_multiple_of(u64::from(access.align)) {
            self.fault = Some(EvalStop::UnmodeledEvent {
                detail: format!("misaligned memory access at {addr:#x}"),
                pc: None,
            });
            return Err("parity memory fault".into());
        }
        for region in &self.regions {
            if let Some(off) = region.contains(addr, size) {
                let slice = &region.bytes[off..off + size];
                return Ok(match access.endian {
                    ir_core::ast::Endian::Little => Bits::from_le_bytes(access.width, slice),
                    ir_core::ast::Endian::Big => Bits::from_be_bytes(access.width, slice),
                });
            }
        }
        self.fault = Some(EvalStop::UnmappedRead {
            addr,
            size,
            pc: None,
        });
        Err("parity memory fault".into())
    }

    fn write_mem(
        &mut self,
        addr: u64,
        access: Access,
        value: &Bits,
    ) -> std::result::Result<(), String> {
        let size = usize::from(access.width.bits() / 8);
        if !addr.is_multiple_of(u64::from(access.align)) {
            self.fault = Some(EvalStop::UnmodeledEvent {
                detail: format!("misaligned memory access at {addr:#x}"),
                pc: None,
            });
            return Err("parity memory fault".into());
        }
        for region in &mut self.regions {
            if let Some(off) = region.contains(addr, size) {
                if !region.writable {
                    self.fault = Some(EvalStop::ReadOnlyWrite {
                        addr,
                        size,
                        pc: None,
                    });
                    return Err("parity memory fault".into());
                }
                let raw = value.to_le_bytes();
                let dst = &mut region.bytes[off..off + size];
                match access.endian {
                    ir_core::ast::Endian::Little => dst.copy_from_slice(&raw[..size]),
                    ir_core::ast::Endian::Big => {
                        for (i, slot) in dst.iter_mut().enumerate() {
                            *slot = raw[size - 1 - i];
                        }
                    }
                }
                return Ok(());
            }
        }
        self.fault = Some(EvalStop::UnmappedWrite {
            addr,
            size,
            pc: None,
        });
        Err("parity memory fault".into())
    }

    fn read_byte(&self, addr: u64) -> Option<u8> {
        for region in &self.regions {
            if let Some(off) = region.contains(addr, 1) {
                return Some(region.bytes[off]);
            }
        }
        None
    }
}

impl MachineEnv for ParityHost {
    fn observations(&mut self) -> Option<&mut ObservationState> {
        Some(&mut self.observations)
    }

    fn memory_address(&self, operand: &Bits) -> u64 {
        if self.sign_extended_pointers {
            operand.low_u64() as i32 as i64 as u64
        } else {
            operand.low_u64()
        }
    }

    fn event(&mut self, event: Event<'_>) -> std::result::Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(reg, width) => match self.regs.get(&reg) {
                Some(val) if val.width() == width => Ok(Some(val.clone())),
                Some(val) => {
                    self.fault = Some(EvalStop::UnmodeledEvent {
                        detail: format!("register {} width mismatch: expected {width}, got {}", reg.0, val.width()),
                        pc: None,
                    });
                    Err("parity register width mismatch".into())
                }
                None if self.allow_guest_faults && self.callee_saved.contains(&reg) => {
                    self.abort_reason = Some(JitAbort::Unsupported(format!(
                        "opaque callee-saved register {} read is not modeled by Cranelift parity",
                        reg.0
                    )));
                    Err("opaque register read".into())
                }
                None => {
                    self.fault = Some(EvalStop::UnmodeledEvent {
                        detail: format!("uninitialized register {} ({width})", reg.0),
                        pc: None,
                    });
                    Err("uninitialized register".into())
                }
            },
            Event::WriteReg(reg, val) => {
                self.regs.insert(reg, val.clone());
                Ok(None)
            }
            Event::ReadMem(addr, access) => self.read_mem(addr, access).map(Some),
            Event::WriteMem(addr, access, val) => self.write_mem(addr, access, val).map(|()| None),
            Event::ReadInput(id, width) => self
                .inputs
                .get(&id)
                .filter(|v| v.width() == width)
                .cloned()
                .map(Some)
                .ok_or_else(|| {
                    self.fault = Some(EvalStop::UnmodeledEvent {
                        detail: format!("unconfigured or wrong-width input {id}"),
                        pc: None,
                    });
                    "unconfigured input".into()
                }),
            Event::Trap(reason) => {
                self.fault = Some(EvalStop::Trapped { reason, pc: None });
                Err("parity trap".into())
            }
            Event::Barrier(BarrierReason::Fence) => Ok(None),
            Event::Barrier(reason) => {
                self.fault = Some(EvalStop::UnmodeledEvent {
                    detail: format!("barrier {reason}"),
                    pc: None,
                });
                Err("parity barrier".into())
            }
            Event::DeviceRead(id, _) => {
                self.fault = Some(EvalStop::UnmodeledEvent {
                    detail: format!("device read {id}"),
                    pc: None,
                });
                Err("parity device read".into())
            }
            Event::DeviceWrite(id, _) => {
                self.fault = Some(EvalStop::UnmodeledEvent {
                    detail: format!("device write {id}"),
                    pc: None,
                });
                Err("parity device write".into())
            }
        }
    }
}

fn run_jit_guest(
    root: &ResolvedFunction,
    cfg: &SandboxConfig,
    return_to: Option<Address>,
    host: &mut ParityHost,
    resolver: &mut Resolver<'_, '_, '_>,
) -> std::result::Result<JitOutcome, JitAbort> {
    let root_native = Native::compile(&root.function).map_err(JitAbort::Compile)?;
    let mut budget = cfg.max_steps as u64;

    // Recursive execution bounded by `cfg.max_call_depth` keeps each `Native`
    // lifetime scoped cleanly without unsafe code.
    fn step_frame(
        native: &Native<'_>,
        return_to: Option<Address>,
        host: &mut ParityHost,
        resolver: &mut Resolver<'_, '_, '_>,
        budget: &mut u64,
        depth: usize,
        max_depth: usize,
    ) -> std::result::Result<JitOutcome, JitAbort> {
        let mut machine = native.start(&[]).map_err(JitAbort::Compile)?;
        loop {
            if *budget == 0 {
                return Ok(JitOutcome {
                    stop: EvalStop::StepLimit { pc: None },
                    return_values: Vec::new(),
                });
            }
            let exit = machine.run(host, *budget);
            *budget = machine.remaining_fuel();
            match exit {
                Ok(Exit::Return(values)) => {
                    return Ok(JitOutcome {
                        stop: EvalStop::Returned,
                        return_values: values,
                    });
                }
                Ok(Exit::IndirectJump(target)) => {
                    if return_to == Some(target) {
                        return Ok(JitOutcome {
                            stop: EvalStop::Returned,
                            return_values: Vec::new(),
                        });
                    }
                    let Some(next) = ir_eval::sandbox::CalleeResolver::resolve(resolver, target)
                        .map_err(JitAbort::Unsupported)?
                    else {
                        return Ok(JitOutcome {
                            stop: EvalStop::UnmodeledCall { target, pc: None },
                            return_values: Vec::new(),
                        });
                    };
                    let next_native = Native::compile(&next.function).map_err(JitAbort::Compile)?;
                    return step_frame(
                        &next_native,
                        return_to,
                        host,
                        resolver,
                        budget,
                        depth,
                        max_depth,
                    );
                }
                Ok(Exit::Call(target)) => {
                    if depth >= max_depth {
                        return Ok(JitOutcome {
                            stop: EvalStop::CallDepthLimit { depth, pc: None },
                            return_values: Vec::new(),
                        });
                    }
                    let Some(callee) = ir_eval::sandbox::CalleeResolver::resolve(resolver, target)
                        .map_err(JitAbort::Unsupported)?
                    else {
                        return Ok(JitOutcome {
                            stop: EvalStop::UnmodeledCall { target, pc: None },
                            return_values: Vec::new(),
                        });
                    };
                    let callee_native =
                        Native::compile(&callee.function).map_err(JitAbort::Compile)?;
                    let sub = step_frame(
                        &callee_native,
                        return_to,
                        host,
                        resolver,
                        budget,
                        depth + 1,
                        max_depth,
                    )?;
                    if sub.stop != EvalStop::Returned {
                        return Ok(sub);
                    }
                }
                Ok(Exit::Trap(reason)) => {
                    return Ok(JitOutcome {
                        stop: EvalStop::Trapped { reason, pc: None },
                        return_values: Vec::new(),
                    });
                }
                Err(reason) => {
                    if let Some(abort) = host.abort_reason.take() {
                        return Err(abort);
                    }
                    if let Some(stop) = host.fault.take() {
                        return Ok(JitOutcome {
                            stop,
                            return_values: Vec::new(),
                        });
                    }
                    if reason.contains("budget exhausted") {
                        return Ok(JitOutcome {
                            stop: EvalStop::StepLimit { pc: None },
                            return_values: Vec::new(),
                        });
                    }
                    return Err(JitAbort::Unsupported(reason));
                }
            }
        }
    }

    step_frame(
        &root_native,
        return_to,
        host,
        resolver,
        &mut budget,
        0,
        cfg.max_call_depth,
    )
}

fn compare_guest_outcomes(
    interpreted: &EvalResult,
    jit: &JitOutcome,
    host: &ParityHost,
) -> CraneliftParityStatus {
    let mut differences = Vec::new();
    let stop_matches = match (&interpreted.stop, &jit.stop) {
        (EvalStop::Returned, EvalStop::Returned)
        | (EvalStop::StoppedAtPc, EvalStop::StoppedAtPc) => true,
        (EvalStop::Trapped { reason: a, .. }, EvalStop::Trapped { reason: b, .. }) => a == b,
        (EvalStop::StepLimit { .. }, EvalStop::StepLimit { .. }) => true,
        (EvalStop::UnmodeledCall { target: a, .. }, EvalStop::UnmodeledCall { target: b, .. }) => {
            a == b
        }
        (
            EvalStop::UnmappedRead { addr: a1, size: s1, .. },
            EvalStop::UnmappedRead { addr: a2, size: s2, .. },
        )
        | (
            EvalStop::UnmappedWrite { addr: a1, size: s1, .. },
            EvalStop::UnmappedWrite { addr: a2, size: s2, .. },
        )
        | (
            EvalStop::ReadOnlyWrite { addr: a1, size: s1, .. },
            EvalStop::ReadOnlyWrite { addr: a2, size: s2, .. },
        ) => a1 == a2 && s1 == s2,
        (EvalStop::CallDepthLimit { depth: a, .. }, EvalStop::CallDepthLimit { depth: b, .. }) => {
            a == b
        }
        (
            EvalStop::UnmodeledEvent { detail: a, .. },
            EvalStop::UnmodeledEvent { detail: b, .. },
        ) => a == b,
        _ => false,
    };
    if !stop_matches {
        differences.push(format!(
            "stop mismatch: interpreter={:?}, cranelift={:?}",
            interpreted.stop, jit.stop
        ));
    }
    if interpreted.return_values != jit.return_values {
        differences.push(format!(
            "return_values mismatch: interpreter={:?}, cranelift={:?}",
            interpreted.return_values, jit.return_values
        ));
    }
    for (id, expected) in interpreted.defined_registers() {
        match host.regs.get(&id) {
            Some(actual) if actual == expected => {}
            Some(actual) => differences.push(format!(
                "register r{} mismatch: interpreter={expected:?}, cranelift={actual:?}",
                id.0
            )),
            None => differences.push(format!(
                "register r{} missing from Cranelift final state (interpreter={expected:?})",
                id.0
            )),
        }
    }
    for (start, bytes) in interpreted.memory.spans() {
        for (off, &expected) in bytes.iter().enumerate() {
            let addr = start + off as u64;
            match host.read_byte(addr) {
                Some(actual) if actual == expected => {}
                Some(actual) => {
                    differences.push(format!(
                        "memory byte {addr:#x} mismatch: interpreter={expected:#04x}, cranelift={actual:#04x}"
                    ));
                    break;
                }
                None => {
                    differences.push(format!(
                        "memory byte {addr:#x} missing from Cranelift state (interpreter={expected:#04x})"
                    ));
                    break;
                }
            }
        }
    }
    if interpreted.observations != host.observations {
        differences.push(format!(
            "observation state mismatch: interpreter={:?}, cranelift={:?}",
            interpreted.observations, host.observations
        ));
    }
    if differences.is_empty() {
        CraneliftParityStatus::Matched
    } else {
        CraneliftParityStatus::Mismatch { differences }
    }
}
