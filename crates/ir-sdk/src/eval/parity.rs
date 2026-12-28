//! Optional `ir-cranelift` JIT parity comparison against the interpreter.
//!
//! Compiles the exact same lifted (or standalone) verified IR function with
//! `ir-cranelift` and executes it from identical initial registers, memory,
//! and observation state. Features outside the parity host's model (such as
//! `stop_at`, bump allocators, or opaque callee-saved register reads) are
//! [`CraneliftParityStatus::Unsupported`]. A native compiler rejection, including
//! `Op::Observe` replay observers, is [`CraneliftParityStatus::CompileFailed`].
//!
//! `ir-cranelift::Machine::run` does not expose guest instruction provenance
//! (`pc: None`) or `Term::Call` continuation metadata, so [`CraneliftParityStatus::Matched`]
//! establishes agreement on projected stop/trap kinds, reasons, fault
//! addresses/sizes, return values, defined registers, observations, and
//! initialized memory bytes. When both sides supply a guest PC, PCs are also
//! compared.

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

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
    EvalResult, EvalStop, GuestEvalSpec, GuestMappings,
    guest::{ANALYST_MEM, Guest, MAX_MAPPED_BYTES, MAX_MEMORY_BYTES, MAX_MEMORY_REGIONS, MAX_REGS, MAX_STEPS, Resolver, cartridge_elf},
    snapshot,
    standalone::{StandaloneIrEvalRequest, eval_ir_with_options},
};

/// Outcome of comparing the `ir-eval` interpreter against `ir-cranelift`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CraneliftParityStatus {
    /// Projected termination status, return values, defined registers,
    /// observations, and initialized memory bytes matched identically.
    ///
    /// Guest PCs are compared wherever both backends report them; native exits
    /// omit instruction provenance (`pc: None`).
    Matched,
    /// Both backends finished but diverged on at least one observable value.
    Mismatch {
        /// Human-readable description of every observed difference.
        differences: Vec<String>,
    },
    /// The native backend could not compile or start a frame.
    CompileFailed {
        /// Original backend diagnostic.
        reason: String,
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
    let interpreted = super::guest::execute_guest_eval(image, spec.clone(), None, None, None)?;
    if matches!(interpreted.stop, EvalStop::StepLimit { .. }) {
        return Ok(CraneliftParityReport {
            interpreted,
            status: CraneliftParityStatus::Unsupported {
                reason: "interpreter hit IR step limit while Cranelift counts entered IR blocks"
                    .to_owned(),
            },
        });
    }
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
        .config(
            spec.max_steps,
            GuestMappings {
                assume_default_mxcsr: spec.assume_default_mxcsr,
                include_initial_data: spec.include_initial_data,
            },
        )
        .map_err(SdkError::invalid_argument)?;

    let mut remaining = MAX_MEMORY_BYTES;
    let first = cfg.regions.len();
    for (addr, bytes) in spec.memory {
        if bytes.is_empty() {
            return Err(SdkError::invalid_argument(
                "memory region bytes cannot be empty",
            ));
        }
        remaining = remaining
            .checked_sub(bytes.len())
            .ok_or_else(|| SdkError::invalid_argument("memory regions exceed the 1 MiB cap"))?;
        let len = bytes.len() as u64;
        let start = ir_index::GuestDataAddr::span(guest.abi, addr, len)
            .map_err(SdkError::invalid_argument)?
            .get();
        start
            .checked_add(len)
            .ok_or_else(|| SdkError::invalid_argument("memory region address overflows"))?;
        cfg.regions.push(MemoryRegion {
            start,
            bytes,
            writable: true,
            name: ANALYST_MEM.into(),
        });
    }
    let supplied = &mut cfg.regions[first..];
    supplied.sort_unstable_by_key(|r| r.start);
    if supplied
        .windows(2)
        .any(|w| w[0].start + w[0].bytes.len() as u64 > w[1].start)
    {
        return Err(SdkError::invalid_argument("overlapping --mem regions"));
    }
    if first < cfg.regions.len() {
        snapshot::check_image_code(guest.image, &cfg.regions[first..])
            .map_err(SdkError::invalid_argument)?;
        if let ir_image::ImageBytes::N64(n64) = guest.image.bytes() {
            snapshot::check_boot_code(n64, spec.entry, None, &cfg.regions[first..])
                .map_err(SdkError::invalid_argument)?;
        }
    }
    if cfg.regions.iter().map(|r| r.bytes.len()).sum::<usize>() > MAX_MAPPED_BYTES {
        return Err(SdkError::invalid_argument("memory regions exceed the 128 MiB cap"));
    }
    for (reg_id, value) in spec.registers {
        cfg.initial_regs.insert(reg_id, value);
    }
    for buf in spec.buffers {
        let name = if buf.name.is_empty() {
            guest.reg_name(buf.reg).map_err(SdkError::target)?.to_owned()
        } else {
            buf.name
        };
        cfg.buffers.push((
            buf.reg,
            sandbox::ScratchBufferSpec {
                name,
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
    // Mirror `ir-eval/src/sandbox.rs:844-847`: probe the return sentinel before
    // running so resolver lift-cache accounting matches the interpreter exactly.
    if let Some(boundary) = state.return_to
        && cfg.captured_return.is_none()
        && ir_eval::sandbox::CalleeResolver::resolve(&mut resolver, boundary)
            .map_err(SdkError::analysis)?
            .is_some()
    {
        return Ok(CraneliftParityReport {
            interpreted,
            status: CraneliftParityStatus::Unsupported {
                reason: "sandbox return sentinel collides with resolvable code".to_owned(),
            },
        });
    }
    let mut host = ParityHost::from_sandbox_state(
        &cfg,
        &state,
        guest.abi.callee_saved.iter().copied().collect(),
        true,
    );
    let jit_run = run_jit_guest(
        entry,
        &root_body,
        &guest,
        &cfg,
        state.return_to,
        &mut host,
        &mut resolver,
    );
    let status = match jit_run {
        Ok(jit_outcome) => compare_guest_outcomes(&interpreted, &jit_outcome, &host),
        Err(abort) => abort.into(),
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
    if matches!(interpreted.stop, EvalStop::StepLimit { .. }) {
        return Ok(CraneliftParityReport {
            interpreted,
            status: CraneliftParityStatus::Unsupported {
                reason: "interpreter hit IR step limit while Cranelift counts entered IR blocks"
                    .to_owned(),
            },
        });
    }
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
    let mut regs = req.registers;
    let mut next = match req.addr_bits {
        32 => 0x7000_0000u64,
        64 => 0x7000_0000_0000u64,
        other => {
            return Ok(CraneliftParityReport {
                interpreted,
                status: CraneliftParityStatus::Unsupported {
                    reason: format!("unsupported standalone address width {other}"),
                },
            });
        }
    };
    let addr_width = match ir_core::ast::Width::new(req.addr_bits) {
        Some(width) => width,
        None => {
            return Ok(CraneliftParityReport {
                interpreted,
                status: CraneliftParityStatus::Unsupported {
                    reason: format!("invalid standalone address width {}", req.addr_bits),
                },
            });
        }
    };
    // Match `sandbox::evaluate_standalone` (which calls `prepare_state(config, None, abi)`):
    // map only declared scratch buffers and initial registers, with no guest stack or `sp`.
    let mut regions = Vec::with_capacity(buffers.len());
    for (reg, spec) in buffers {
        let addr = next;
        next = match next
            .checked_add(spec.size as u64)
            .and_then(|n| n.checked_add(15))
            .map(|n| n & !15)
        {
            Some(v) => v,
            None => {
                return Ok(CraneliftParityReport {
                    interpreted,
                    status: CraneliftParityStatus::Unsupported {
                        reason: "standalone scratch buffer address overflow".to_owned(),
                    },
                });
            }
        };
        let mut bytes = vec![0u8; spec.size];
        bytes[..spec.initial_bytes.len()].copy_from_slice(&spec.initial_bytes);
        let mut region = HostRegion {
            start: addr,
            bytes,
            writable: true,
            initialized: spec.uninitialized.then(|| vec![0u64; spec.size.div_ceil(64)]),
        };
        if spec.uninitialized {
            region.mark_initialized(0, spec.initial_bytes.len());
        }
        regions.push(region);
        regs.insert(reg, Bits::from_u64(addr_width, addr));
    }
    let mut host = ParityHost {
        regs,
        regions,
        observations: ObservationState::default(),
        inputs: BTreeMap::new(),
        callee_saved: BTreeSet::new(),
        sign_extended_pointers: false,
        allow_guest_faults: false,
        fault: None,
        abort_reason: None,
    };
    let native = match Native::compile(function) {
        Ok(native) => native,
        Err(reason) => {
            return Ok(CraneliftParityReport {
                interpreted,
                status: CraneliftParityStatus::CompileFailed { reason },
            });
        }
    };
    let mut machine = match native.start(&args) {
        Ok(machine) => machine,
        Err(reason) => {
            return Ok(CraneliftParityReport {
                interpreted,
                status: CraneliftParityStatus::CompileFailed { reason },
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
                stop: EvalStop::UnmodeledCall { target, pc: None },
                return_values: Vec::new(),
            };
            compare_guest_outcomes(&interpreted, &outcome, &host)
        }
        Err(reason) => match host.abort_reason.take() {
            Some(abort) => abort.into(),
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

impl From<JitAbort> for CraneliftParityStatus {
    fn from(abort: JitAbort) -> Self {
        match abort {
            JitAbort::Unsupported(reason) => Self::Unsupported { reason },
            JitAbort::Compile(reason) => Self::CompileFailed { reason },
        }
    }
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
    /// Per-byte initialization bitmap for scratch buffers declared `uninitialized: true`.
    initialized: Option<Vec<u64>>,
}

impl HostRegion {
    fn contains(&self, addr: u64, len: usize) -> Option<usize> {
        let off = usize::try_from(addr.checked_sub(self.start)?).ok()?;
        let end = off.checked_add(len)?;
        (end <= self.bytes.len()).then_some(off)
    }

    fn is_initialized(&self, off: usize) -> bool {
        self.initialized
            .as_ref()
            .is_none_or(|bits| bits[off / 64] & (1 << (off % 64)) != 0)
    }

    fn initialized_prefix(&self, off: usize, len: usize) -> usize {
        if self.initialized.is_none() {
            return len;
        }
        (0..len).position(|i| !self.is_initialized(off + i)).unwrap_or(len)
    }

    fn mark_initialized(&mut self, off: usize, len: usize) {
        if let Some(bits) = &mut self.initialized {
            for byte in off..off + len {
                bits[byte / 64] |= 1 << (byte % 64);
            }
        }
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
        let mut regions: Vec<HostRegion> = cfg
            .regions
            .iter()
            .map(|r| HostRegion {
                start: r.start,
                bytes: r.bytes.clone(),
                writable: r.writable,
                initialized: None,
            })
            .collect();
        // Ensure zeroed stack bytes and ABI home area match `sandbox::initial_state`.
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
                initialized: None,
            });
            if cfg.stack_home_size != 0 && cfg.stack_buffer.is_none() {
                regions.push(HostRegion {
                    start: stack_top,
                    bytes: vec![0u8; usize::from(cfg.stack_home_size)],
                    writable: true,
                    initialized: None,
                });
            }
        }
        // Map every scratch buffer span (including `uninitialized: true` buffers,
        // which `state.memory.regions()` omits until written).
        for (name, buf) in &state.buffers {
            let end = buf.addr.saturating_add(buf.size as u64);
            let overlaps = regions
                .iter()
                .any(|r| buf.addr < r.start.saturating_add(r.bytes.len() as u64) && r.start < end);
            if overlaps {
                continue;
            }
            let uninit = cfg
                .buffers
                .iter()
                .find(|(_, spec)| spec.name.as_str() == *name)
                .is_some_and(|(_, spec)| spec.uninitialized);
            let mut region = HostRegion {
                start: buf.addr,
                bytes: vec![0u8; buf.size],
                writable: true,
                initialized: uninit.then(|| vec![0u64; buf.size.div_ceil(64)]),
            };
            for (s, b) in state.memory.regions() {
                if s >= buf.addr && s.saturating_add(b.len() as u64) <= end {
                    let off = (s - buf.addr) as usize;
                    region.bytes[off..off + b.len()].copy_from_slice(b);
                    region.mark_initialized(off, b.len());
                }
            }
            regions.push(region);
        }
        // Overlay any remaining initialized spans synthesized by `initial_state`
        // (such as standalone stack/return slots or allocator heaps).
        for (start, bytes) in state.memory.regions() {
            let overlaps = regions
                .iter()
                .any(|r| start < r.start + r.bytes.len() as u64 && r.start < start + bytes.len() as u64);
            if !overlaps {
                regions.push(HostRegion {
                    start,
                    bytes: bytes.to_vec(),
                    writable: true,
                    initialized: None,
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
        let mut buf = [0u8; 32];
        let mut scratch = Vec::new();
        let out: &mut [u8] = if size <= buf.len() {
            &mut buf[..size]
        } else {
            scratch.resize(size, 0);
            &mut scratch
        };
        for (i, slot) in out.iter_mut().enumerate() {
            let Some(cur) = addr.checked_add(i as u64) else {
                self.fault = Some(EvalStop::UnmappedRead {
                    addr,
                    size,
                    pc: None,
                });
                return Err("parity memory fault".into());
            };
            let Some(region) = self.regions.iter().find(|r| r.contains(cur, 1).is_some()) else {
                self.fault = Some(EvalStop::UnmappedRead {
                    addr,
                    size,
                    pc: None,
                });
                return Err("parity memory fault".into());
            };
            let off = (cur - region.start) as usize;
            if !region.is_initialized(off) {
                self.fault = Some(EvalStop::UnmodeledEvent {
                    detail: "read of uninitialized caller-frame buffer".to_owned(),
                    pc: None,
                });
                return Err("parity memory fault".into());
            }
            *slot = region.bytes[off];
        }
        Ok(match access.endian {
            ir_core::ast::Endian::Little => Bits::from_le_bytes(access.width, out),
            ir_core::ast::Endian::Big => Bits::from_be_bytes(access.width, out),
        })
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
        // Validate every byte is mapped first (`UnmappedWrite` takes precedence
        // over `ReadOnlyWrite`), then validate writability before mutating.
        for i in 0..size {
            let Some(cur) = addr.checked_add(i as u64) else {
                self.fault = Some(EvalStop::UnmappedWrite {
                    addr,
                    size,
                    pc: None,
                });
                return Err("parity memory fault".into());
            };
            if !self.regions.iter().any(|r| r.contains(cur, 1).is_some()) {
                self.fault = Some(EvalStop::UnmappedWrite {
                    addr,
                    size,
                    pc: None,
                });
                return Err("parity memory fault".into());
            }
        }
        for i in 0..size {
            let cur = addr + i as u64;
            if self
                .regions
                .iter()
                .find(|r| r.contains(cur, 1).is_some())
                .is_some_and(|region| !region.writable)
            {
                self.fault = Some(EvalStop::ReadOnlyWrite {
                    addr,
                    size,
                    pc: None,
                });
                return Err("parity memory fault".into());
            }
        }
        let raw = value.to_le_bytes();
        for i in 0..size {
            let cur = addr + i as u64;
            let byte = match access.endian {
                ir_core::ast::Endian::Little => raw[i],
                ir_core::ast::Endian::Big => raw[size - 1 - i],
            };
            if let Some(region) = self.regions.iter_mut().find(|r| r.contains(cur, 1).is_some()) {
                let off = (cur - region.start) as usize;
                region.bytes[off] = byte;
                region.mark_initialized(off, 1);
            }
        }
        Ok(())
    }

    fn read_byte(&self, addr: u64) -> Option<u8> {
        for region in &self.regions {
            if let Some(off) = region.contains(addr, 1) {
                return region.is_initialized(off).then(|| region.bytes[off]);
            }
        }
        None
    }

    fn initialized_spans(&self) -> Vec<(u64, &[u8])> {
        let mut out = Vec::new();
        for region in &self.regions {
            let mut off = 0usize;
            while off < region.bytes.len() {
                while off < region.bytes.len() && !region.is_initialized(off) {
                    off += 1;
                }
                let start = off;
                off += region.initialized_prefix(off, region.bytes.len() - off);
                if start < off {
                    out.push((region.start + start as u64, &region.bytes[start..off]));
                }
            }
        }
        out
    }

    fn read_return_pointer(&self, cfg: &SandboxConfig) -> std::result::Result<u64, String> {
        if let Some(link) = cfg.link_reg {
            return self
                .regs
                .get(&link)
                .map(Bits::low_u64)
                .ok_or_else(|| "missing link register for nested call".to_owned());
        }
        let sp = self
            .regs
            .get(&cfg.sp_reg)
            .map(Bits::low_u64)
            .ok_or_else(|| "missing stack pointer for nested call".to_owned())?;
        let size = usize::from(cfg.addr_bits / 8);
        if !sp.is_multiple_of(size as u64) {
            return Err(format!("misaligned return slot at {sp:#x} for nested call"));
        }
        let mut buf = [0u8; 8];
        for (i, slot) in buf[..size].iter_mut().enumerate() {
            let cur = sp
                .checked_add(i as u64)
                .ok_or_else(|| format!("return slot overflow at {sp:#x}"))?;
            let Some(region) = self.regions.iter().find(|r| r.contains(cur, 1).is_some()) else {
                return Err(format!("unmapped return slot at {sp:#x} for nested call"));
            };
            let off = (cur - region.start) as usize;
            if !region.is_initialized(off) {
                return Err("uninitialized return slot for nested call".to_owned());
            }
            *slot = region.bytes[off];
        }
        Ok(match cfg.endian {
            ir_core::ast::Endian::Little => u64::from_le_bytes(buf),
            ir_core::ast::Endian::Big => u64::from_be_bytes(buf) >> (64 - cfg.addr_bits),
        })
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

const MAX_JIT_COMPILES: usize = 256;

fn run_jit_guest(
    entry: Address,
    root: &ResolvedFunction,
    guest: &Guest<'_, '_>,
    cfg: &SandboxConfig,
    return_to: Option<Address>,
    host: &mut ParityHost,
    resolver: &mut Resolver<'_, '_, '_>,
) -> std::result::Result<JitOutcome, JitAbort> {
    let mut budget = cfg.max_steps as u64;
    let mut compiles = 0usize;

    // Indirect tail jumps run iteratively inside `'tail` (with zero recursion
    // and bounded compilation count); nested `Exit::Call` frames remain bounded
    // by `cfg.max_call_depth`.
    #[allow(clippy::too_many_arguments)]
    fn step_frame(
        entry: Address,
        function: Arc<Function>,
        guest: &Guest<'_, '_>,
        cfg: &SandboxConfig,
        return_to: Option<Address>,
        return_sp: Option<u64>,
        root_sentinel: Option<Address>,
        host: &mut ParityHost,
        resolver: &mut Resolver<'_, '_, '_>,
        budget: &mut u64,
        compiles: &mut usize,
        depth: usize,
        max_depth: usize,
    ) -> std::result::Result<JitOutcome, JitAbort> {
        let mut cur_entry = entry;
        let mut cur_fn = function;
        'tail: loop {
            *compiles += 1;
            if *compiles > MAX_JIT_COMPILES {
                return Err(JitAbort::Unsupported(format!(
                    "Cranelift parity exceeded {MAX_JIT_COMPILES} compiled frames/tail transitions"
                )));
            }
            let native = Native::compile(&cur_fn).map_err(JitAbort::Compile)?;
            let mut machine = native.start(&[]).map_err(JitAbort::Compile)?;
            loop {
                if *budget == 0 {
                    return Err(JitAbort::Unsupported(
                        "Cranelift counts entered IR blocks rather than interpreter steps; budget exhaustion is not comparable"
                            .to_owned(),
                    ));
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
                        if target == cur_entry {
                            machine = native.start(&[]).map_err(JitAbort::Compile)?;
                            continue;
                        }
                        if !cfg.contains_address_range(target.pc, target.pc) {
                            return Ok(JitOutcome {
                                stop: EvalStop::UnmodeledCall { target, pc: None },
                                return_values: Vec::new(),
                            });
                        }
                        let Some(next) =
                            ir_eval::sandbox::CalleeResolver::resolve(resolver, target)
                                .map_err(JitAbort::Unsupported)?
                        else {
                            return Ok(JitOutcome {
                                stop: EvalStop::UnmodeledCall { target, pc: None },
                                return_values: Vec::new(),
                            });
                        };
                        cur_entry = target;
                        cur_fn = next.function;
                        continue 'tail;
                    }
                    Ok(Exit::Call(target)) => {
                        if return_to.is_none() {
                            return Ok(JitOutcome {
                                stop: EvalStop::UnmodeledCall { target, pc: None },
                                return_values: Vec::new(),
                            });
                        }
                        if cfg.implicit_call_setup {
                            return Err(JitAbort::Unsupported(
                                "nested call continuation PC is not exposed by ir-cranelift for implicit call setup"
                                    .to_owned(),
                            ));
                        }
                        let raw_ret = host.read_return_pointer(cfg).map_err(JitAbort::Unsupported)?;
                        let callee_return_to = guest.captured_pc(raw_ret).map_err(|e| {
                            JitAbort::Unsupported(format!(
                                "nested call return pointer {raw_ret:#x} cannot be decoded: {e}"
                            ))
                        })?;
                        let cur_sp = cfg
                            .link_reg
                            .is_none()
                            .then(|| host.regs.get(&cfg.sp_reg).map(Bits::low_u64))
                            .flatten();
                        if Some(callee_return_to) == root_sentinel {
                            return Err(JitAbort::Unsupported(
                                "nested call return pointer collides with sandbox return sentinel"
                                    .to_owned(),
                            ));
                        }
                        let same_frame_return = Some(callee_return_to) == return_to
                            && (cfg.link_reg.is_some() || return_sp == cur_sp);
                        if same_frame_return {
                            return Err(JitAbort::Unsupported(
                                "nested call return pointer matches caller return boundary; linked tail call cannot be distinguished without ir-cranelift call-site metadata"
                                    .to_owned(),
                            ));
                        }
                        let next_depth = depth + 1;
                        if next_depth > max_depth {
                            return Ok(JitOutcome {
                                stop: EvalStop::CallDepthLimit {
                                    depth: next_depth,
                                    pc: None,
                                },
                                return_values: Vec::new(),
                            });
                        }
                        if !cfg.contains_address_range(target.pc, target.pc)
                            || Some(target) == root_sentinel
                        {
                            return Ok(JitOutcome {
                                stop: EvalStop::UnmodeledCall { target, pc: None },
                                return_values: Vec::new(),
                            });
                        }
                        let Some(callee) =
                            ir_eval::sandbox::CalleeResolver::resolve(resolver, target)
                                .map_err(JitAbort::Unsupported)?
                        else {
                            return Ok(JitOutcome {
                                stop: EvalStop::UnmodeledCall { target, pc: None },
                                return_values: Vec::new(),
                            });
                        };
                        let sub = step_frame(
                            target,
                            callee.function,
                            guest,
                            cfg,
                            Some(callee_return_to),
                            cur_sp,
                            root_sentinel,
                            host,
                            resolver,
                            budget,
                            compiles,
                            next_depth,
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
                            return Err(JitAbort::Unsupported(
                                "Cranelift counts entered IR blocks rather than interpreter steps; budget exhaustion is not comparable"
                                    .to_owned(),
                            ));
                        }
                        return Err(JitAbort::Unsupported(reason));
                    }
                }
            }
        }
    }

    let initial_sp = cfg
        .link_reg
        .is_none()
        .then(|| host.regs.get(&cfg.sp_reg).map(Bits::low_u64))
        .flatten();
    step_frame(
        entry,
        Arc::clone(&root.function),
        guest,
        cfg,
        return_to,
        initial_sp,
        return_to,
        host,
        resolver,
        &mut budget,
        &mut compiles,
        0,
        cfg.max_call_depth,
    )
}

fn compare_guest_outcomes(
    interpreted: &EvalResult,
    jit: &JitOutcome,
    host: &ParityHost,
) -> CraneliftParityStatus {
    if matches!(interpreted.stop, EvalStop::StepLimit { .. }) {
        return CraneliftParityStatus::Unsupported {
            reason: "interpreter hit IR step limit while Cranelift counts entered IR blocks"
                .to_owned(),
        };
    }
    let mut differences = Vec::new();
    let pc_matches = |a: &Option<Address>, b: &Option<Address>| match (a, b) {
        (Some(x), Some(y)) => x == y,
        _ => true,
    };
    let stop_matches = match (&interpreted.stop, &jit.stop) {
        (EvalStop::Returned, EvalStop::Returned)
        | (EvalStop::StoppedAtPc, EvalStop::StoppedAtPc) => true,
        (
            EvalStop::Trapped { reason: a, pc: pa },
            EvalStop::Trapped { reason: b, pc: pb },
        ) => a == b && pc_matches(pa, pb),
        (EvalStop::StepLimit { pc: pa }, EvalStop::StepLimit { pc: pb }) => pc_matches(pa, pb),
        (
            EvalStop::UnmodeledCall { target: a, pc: pa },
            EvalStop::UnmodeledCall { target: b, pc: pb },
        ) => a == b && pc_matches(pa, pb),
        (
            EvalStop::UnmappedRead { addr: a1, size: s1, pc: pa },
            EvalStop::UnmappedRead { addr: a2, size: s2, pc: pb },
        )
        | (
            EvalStop::UnmappedWrite { addr: a1, size: s1, pc: pa },
            EvalStop::UnmappedWrite { addr: a2, size: s2, pc: pb },
        )
        | (
            EvalStop::ReadOnlyWrite { addr: a1, size: s1, pc: pa },
            EvalStop::ReadOnlyWrite { addr: a2, size: s2, pc: pb },
        ) => a1 == a2 && s1 == s2 && pc_matches(pa, pb),
        (
            EvalStop::CallDepthLimit { depth: a, pc: pa },
            EvalStop::CallDepthLimit { depth: b, pc: pb },
        ) => a == b && pc_matches(pa, pb),
        (
            EvalStop::UnmodeledEvent { detail: a, pc: pa },
            EvalStop::UnmodeledEvent { detail: b, pc: pb },
        ) => a == b && pc_matches(pa, pb),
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
    let interp_defined = interpreted.defined_registers();
    let jit_defined: BTreeMap<RegId, &Bits> = host
        .regs
        .iter()
        .filter(|&(&id, _)| {
            !(interpreted.contract.undefined_status_is_not_observed
                && ir_workbench::eval_status::X86_LAYOUT
                    .slot(id)
                    .is_some_and(|slot| !host.observations.valid(slot)))
        })
        .map(|(&id, bits)| (id, bits))
        .collect();
    for (&id, &expected) in &interp_defined {
        match jit_defined.get(&id) {
            Some(&actual) if actual == expected => {}
            Some(&actual) => differences.push(format!(
                "register r{} mismatch: interpreter={expected:?}, cranelift={actual:?}",
                id.0
            )),
            None => differences.push(format!(
                "register r{} missing from Cranelift final state (interpreter={expected:?})",
                id.0
            )),
        }
    }
    for (&id, &actual) in &jit_defined {
        if !interp_defined.contains_key(&id) {
            differences.push(format!(
                "register r{} present in Cranelift final state ({actual:?}) but absent from interpreter",
                id.0
            ));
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
    for (start, bytes) in host.initialized_spans() {
        for (off, &actual) in bytes.iter().enumerate() {
            let addr = start + off as u64;
            match interpreted.memory.read_bytes(addr, 1) {
                Some([expected]) if *expected == actual => {}
                Some([expected]) => {
                    differences.push(format!(
                        "memory byte {addr:#x} mismatch: cranelift={actual:#04x}, interpreter={expected:#04x}"
                    ));
                    break;
                }
                _ => {
                    differences.push(format!(
                        "memory byte {addr:#x} initialized in Cranelift ({actual:#04x}) but absent from interpreter"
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::{EvalContract, OwnedMemorySnapshot};
    use arch_common::MachineTarget;
    use ir_core::ast::Width;
    use ir_eval::{Event, Executable, MachineEnv};
    use ir_workbench::eval_status::{X86_LAYOUT, layout as status_layout};

    struct ObsEnv(ObservationState);
    impl MachineEnv for ObsEnv {
        fn observations(&mut self) -> Option<&mut ObservationState> {
            Some(&mut self.0)
        }
        fn event(&mut self, _event: Event<'_>) -> std::result::Result<Option<Bits>, String> {
            Ok(None)
        }
    }

    fn invalid_state(slot: ir_core::observation::StatusSlot) -> ObservationState {
        let f = ir_core::text::parse(&format!(
            "fn @inv() -> () {{\n  entry:\n    invalidate[{}]\n    ret\n}}",
            slot.index()
        ))
        .expect("parse invalidate IR");
        let replay = status_layout(true, &[]);
        let exec = Executable::bind(&f, Some(&replay)).expect("bind invalidate IR");
        let mut env = ObsEnv(ObservationState::default());
        exec.start(&[]).expect("start").run(&mut env, 16).expect("run invalidate IR");
        assert!(!env.0.valid(slot));
        env.0
    }

    fn empty_eval_result(
        regs: BTreeMap<RegId, Bits>,
        observations: ObservationState,
    ) -> EvalResult {
        EvalResult {
            stop: EvalStop::Returned,
            registers: regs,
            memory: OwnedMemorySnapshot::default(),
            contract: EvalContract {
                abi: "sysv".to_owned(),
                addr_bits: 64,
                max_steps: 100,
                include_initial_data: false,
                relro_assumed: false,
                assume_default_mxcsr: false,
                initial_code_mapped: false,
                stack_bytes: 0,
                register_home_bytes: 0,
                max_call_depth: 1,
                undefined_status_is_not_observed: true,
                max_lifted_functions: 1,
                stop_at: None,
                allocator: None,
                external_callees: false,
                captured: false,
                inline_ir: false,
            },
            steps: 1,
            return_values: Vec::new(),
            buffers: BTreeMap::new(),
            inspected_memory: Vec::new(),
            observations,
            entry: None,
            stop_pc: None,
            image_sha1: None,
            machine_target: Some(MachineTarget::X86_SYSV),
            smt_concretization: None,
            initial_regs: BTreeMap::new(),
            initial_buffers: Vec::new(),
            initial_inputs: BTreeMap::new(),
            supplied_memory: Vec::new(),
        }
    }

    fn empty_parity_host(
        regs: BTreeMap<RegId, Bits>,
        observations: ObservationState,
    ) -> ParityHost {
        ParityHost {
            regs,
            regions: Vec::new(),
            observations,
            inputs: BTreeMap::new(),
            callee_saved: BTreeSet::new(),
            sign_extended_pointers: false,
            allow_guest_faults: false,
            fault: None,
            abort_reason: None,
        }
    }

    #[test]
    fn compare_guest_outcomes_filters_undefined_x86_flags_symmetrically() {
        let cf = arch_common::registers::x86::CF;
        let cf_slot = X86_LAYOUT.slot(cf).expect("CF slot");
        let invalid = invalid_state(cf_slot);
        let valid = ObservationState::default();
        let outcome = JitOutcome {
            stop: EvalStop::Returned,
            return_values: Vec::new(),
        };

        // Both invalid with different raw CF bits: must match symmetrically.
        let interp_both_inv = empty_eval_result(
            BTreeMap::from([(cf, Bits::from_u64(Width::B1, 0))]),
            invalid.clone(),
        );
        let host_both_inv = empty_parity_host(
            BTreeMap::from([(cf, Bits::from_u64(Width::B1, 1))]),
            invalid,
        );
        assert_eq!(
            compare_guest_outcomes(&interp_both_inv, &outcome, &host_both_inv),
            CraneliftParityStatus::Matched
        );

        // Interpreter defines CF, Cranelift leaves CF invalid: must mismatch.
        let interp_def = empty_eval_result(
            BTreeMap::from([(cf, Bits::from_u64(Width::B1, 0))]),
            valid.clone(),
        );
        assert!(matches!(
            compare_guest_outcomes(&interp_def, &outcome, &host_both_inv),
            CraneliftParityStatus::Mismatch { .. }
        ));

        // Cranelift defines CF, interpreter leaves CF invalid: must mismatch.
        let host_def = empty_parity_host(
            BTreeMap::from([(cf, Bits::from_u64(Width::B1, 0))]),
            valid,
        );
        assert!(matches!(
            compare_guest_outcomes(&interp_both_inv, &outcome, &host_def),
            CraneliftParityStatus::Mismatch { .. }
        ));
    }
}
