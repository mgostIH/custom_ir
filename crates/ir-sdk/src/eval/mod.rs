//! Concrete guest and standalone L1 IR evaluation over [`FuncRef`].
//!
//! `ir_sdk::eval` extracts the bounded sandbox orchestration from `ir-eval`,
//! `ir-image`, `ir-analysis`, `ir-passes`, `ir-sat`, and `ir-workbench` into
//! owned, lifetime-free results ([`EvalResult`]).
//!
//! When the optional `cranelift` feature is enabled,
//! `eval_with_cranelift_parity` and `eval_ir_with_cranelift_parity` execute
//! the exact same lifted or standalone IR through both the interpreter and
//! `ir-cranelift` native JIT code and compare their outcomes honestly.

use std::collections::BTreeMap;

use arch_common::target::MachineTarget;
use ir_core::{
    ast::{Bits, RegId, TrapReason, Width},
    provenance::Address,
};
use ir_eval::{
    ObservationState,
    sandbox::{MemoryRegion, SandboxConfig, Verdict},
};
use ir_image::{AdmittedImage, ImageBytes};

use crate::{
    error::{Result, SdkError},
    options::ByteLen,
    program::CodeState,
    target::{Register, Target, X86Target},
    view::FuncRef,
};

mod batch;
mod evidence;
mod guest;
#[cfg(feature = "cranelift")]
mod parity;
mod selector;
mod snapshot;
mod standalone;

#[cfg(test)]
#[path = "../../tests/inspect_support/eval_elf.rs"]
#[allow(dead_code, reason = "only the ordinary executable fixture is needed")]
pub(crate) mod test_elf;

pub use batch::{
    BatchCallSite, BatchOptions, BatchReport, BatchSiteOutcome, BatchSiteResult, CallerFacts,
    EvidenceProvenance, evaluate_call_sites, lifted_input_registers, site_inputs,
};
pub use evidence::{Eligibility, EvaluationRecord, IndexedEvaluation, evaluate_indexed};
pub use guest::{
    ANALYST_MEM, CallNormalization, FRAME_BACKING, FRAME_BACKING_NAME, FRAME_BUFFER, Guest, GuestMappings, IMMUTABLE, INITIAL,
    INITIAL_CODE, MAX_BUFFER, MAX_BUFFERS, MAX_FUNCTIONS, MAX_INSPECTIONS, MAX_MAPPED_BYTES,
    MAX_MEMORY_BYTES, MAX_MEMORY_REGIONS, MAX_PREDECESSOR_LIFTS, MAX_REGS, MAX_SITES, MAX_STEPS,
    MAX_TOTAL_STEPS, RESERVED_EXECUTION_LIFTS, Resolver, cartridge_elf, concrete_readonly,
    guard_loader_bytes, interwork_return, lift_body, normalize_x86, prepare_x86, preserve_uses,
    token_widths, unverified_instruction, verified_instruction,
};
#[cfg(feature = "cranelift")]
pub use parity::{
    CraneliftParityReport, CraneliftParityStatus, eval_ir_with_cranelift_parity,
    eval_with_cranelift_parity,
};
pub use selector::Selector;
pub use snapshot::{
    check_boot_code, check_captured_code, check_image_code, evaluate_snapshot, evaluate_trace,
    prepare_capture, resolve_captured_entry,
};
pub use standalone::{
    IMAGE_IR_SOURCE, MAX_INLINE_IR_BYTES, MAX_INLINE_LANES, MAX_INLINE_WIDTH, STANDALONE_ABI,
    STANDALONE_ENTRY, STANDALONE_SOURCE, StandaloneIrEvalRequest, diagnostic_kind, diagnostic_term,
    eval_image_ir, eval_ir, eval_ir_with_options, image_ir_input_widths, inline_ir,
    inline_ir_structure, parameter_index,
};

/// Discovery can return a partial graph even when a decoder or analysis failed.
/// Do not treat those failures as an ordinary unavailable optional body.
pub(crate) fn discovery_error(d: &ir_analysis::discover::Diagnostic) -> Option<String> {
    use ir_analysis::discover::DiagnosticKind;
    match &d.kind {
        DiagnosticKind::DecodeFailed(_)
        | DiagnosticKind::InvalidLift(_)
        | DiagnosticKind::InvalidTarget
        | DiagnosticKind::ValueAnalysisFailed(_)
        | DiagnosticKind::ResolverFailed(_) => Some(format!(
            "discovery at {}: {:?}",
            ir_analysis::Pc::from(d.target.unwrap_or(d.source)),
            d.kind
        )),
        DiagnosticKind::Unavailable
        | DiagnosticKind::UnsupportedInstruction
        | DiagnosticKind::MxcsrControlGuard
        | DiagnosticKind::FunctionLimit
        | DiagnosticKind::BlockLimit
        | DiagnosticKind::IndirectLimit
        | DiagnosticKind::IndirectAnalysisLimit
        | DiagnosticKind::ReadOnlyBytesUnavailable
        | DiagnosticKind::ValueBudgetExceeded
        | DiagnosticKind::ResolverStopped(_)
        | DiagnosticKind::MachineReturn
        | DiagnosticKind::ResidualIndirect
        | DiagnosticKind::ObservedGuard
        | DiagnosticKind::ObservedExternalEntry => None,
    }
}

/// Maximum default step budget for a single concrete evaluation.
pub const DEFAULT_EVAL_STEPS: usize = 100_000;
/// Maximum byte length accepted for buffer and inspection previews.
pub const MAX_PREVIEW_BYTES: usize = 4096;

/// Owned termination status projected from [`Verdict`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EvalStop {
    /// Execution returned through its ABI return boundary or standalone `ret`.
    Returned,
    /// Execution stopped before entering the requested `stop_at` instruction.
    StoppedAtPc,
    /// Execution raised an architectural or IR trap.
    Trapped {
        /// Trap cause reported by the machine or IR.
        reason: TrapReason,
        /// Guest PC associated with the trap site, when provenance exists.
        pc: Option<Address>,
    },
    /// Execution exhausted its configured IR step budget.
    StepLimit {
        /// Guest PC reached when the budget ran out, when provenance exists.
        pc: Option<Address>,
    },
    /// Execution attempted to call an address without a resolved body or model.
    UnmodeledCall {
        /// Target address that could not be resolved.
        target: Address,
        /// Call-site guest PC, when provenance exists.
        pc: Option<Address>,
    },
    /// Execution read from an unmapped or uninitialized guest address.
    UnmappedRead {
        /// Faulting guest address.
        addr: u64,
        /// Requested access size in bytes.
        size: usize,
        /// Faulting instruction PC, when provenance exists.
        pc: Option<Address>,
    },
    /// Execution wrote to an unmapped guest address.
    UnmappedWrite {
        /// Faulting guest address.
        addr: u64,
        /// Requested access size in bytes.
        size: usize,
        /// Faulting instruction PC, when provenance exists.
        pc: Option<Address>,
    },
    /// Execution wrote to a read-only mapping.
    ReadOnlyWrite {
        /// Faulting guest address.
        addr: u64,
        /// Requested access size in bytes.
        size: usize,
        /// Faulting instruction PC, when provenance exists.
        pc: Option<Address>,
    },
    /// Execution emitted an unmodeled host event.
    UnmodeledEvent {
        /// Diagnostic description of the unmodeled event.
        detail: String,
        /// Guest PC associated with the event, when provenance exists.
        pc: Option<Address>,
    },
    /// Execution exceeded the configured nested call depth limit.
    CallDepthLimit {
        /// Call depth reached at the fault.
        depth: usize,
        /// Guest PC associated with the call, when provenance exists.
        pc: Option<Address>,
    },
}

impl EvalStop {
    /// Returns `true` when execution returned normally.
    pub fn is_returned(&self) -> bool {
        matches!(self, Self::Returned)
    }

    /// Returns `true` when execution terminated via a trap.
    pub fn is_trap(&self) -> bool {
        matches!(self, Self::Trapped { .. })
    }

    /// Convert back to the borrowed-free `ir_eval::sandbox::Verdict` value.
    pub fn to_verdict(&self) -> Verdict {
        match self {
            Self::Returned => Verdict::Returned,
            Self::StoppedAtPc => Verdict::StoppedAtPc,
            Self::Trapped { reason, pc } => Verdict::Trapped {
                reason: *reason,
                pc: *pc,
            },
            Self::StepLimit { pc } => Verdict::StepLimit { pc: *pc },
            Self::UnmodeledCall { target, pc } => Verdict::UnmodeledCall {
                target: *target,
                pc: *pc,
            },
            Self::UnmappedRead { addr, size, pc } => Verdict::UnmappedRead {
                addr: *addr,
                size: *size,
                pc: *pc,
            },
            Self::UnmappedWrite { addr, size, pc } => Verdict::UnmappedWrite {
                addr: *addr,
                size: *size,
                pc: *pc,
            },
            Self::ReadOnlyWrite { addr, size, pc } => Verdict::ReadOnlyWrite {
                addr: *addr,
                size: *size,
                pc: *pc,
            },
            Self::UnmodeledEvent { detail, pc } => Verdict::UnmodeledEvent {
                detail: detail.clone(),
                pc: *pc,
            },
            Self::CallDepthLimit { depth, pc } => Verdict::CallDepthLimit {
                depth: *depth,
                pc: *pc,
            },
        }
    }
}

impl From<&Verdict> for EvalStop {
    fn from(verdict: &Verdict) -> Self {
        match verdict {
            Verdict::Returned => Self::Returned,
            Verdict::StoppedAtPc => Self::StoppedAtPc,
            Verdict::Trapped { reason, pc } => Self::Trapped {
                reason: *reason,
                pc: *pc,
            },
            Verdict::StepLimit { pc } => Self::StepLimit { pc: *pc },
            Verdict::UnmodeledCall { target, pc } => Self::UnmodeledCall {
                target: *target,
                pc: *pc,
            },
            Verdict::UnmappedRead { addr, size, pc } => Self::UnmappedRead {
                addr: *addr,
                size: *size,
                pc: *pc,
            },
            Verdict::UnmappedWrite { addr, size, pc } => Self::UnmappedWrite {
                addr: *addr,
                size: *size,
                pc: *pc,
            },
            Verdict::ReadOnlyWrite { addr, size, pc } => Self::ReadOnlyWrite {
                addr: *addr,
                size: *size,
                pc: *pc,
            },
            Verdict::UnmodeledEvent { detail, pc } => Self::UnmodeledEvent {
                detail: detail.clone(),
                pc: *pc,
            },
            Verdict::CallDepthLimit { depth, pc } => Self::CallDepthLimit {
                depth: *depth,
                pc: *pc,
            },
        }
    }
}

/// Owned snapshot of all initialized guest byte spans at termination.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct OwnedMemorySnapshot {
    spans: Vec<(u64, Vec<u8>)>,
}

impl OwnedMemorySnapshot {
    /// Construct from sorted, disjoint `(start_address, bytes)` spans.
    pub(crate) fn from_spans(spans: Vec<(u64, Vec<u8>)>) -> Self {
        Self { spans }
    }

    /// Borrow all initialized `(start_address, bytes)` spans in address order.
    pub fn spans(&self) -> &[(u64, Vec<u8>)] {
        &self.spans
    }

    /// Returns `true` when no initialized memory spans were captured.
    pub fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }

    /// Return up to `max_len` contiguous initialized bytes starting at `addr`.
    pub fn read_bytes(&self, addr: u64, max_len: usize) -> Option<&[u8]> {
        let idx = self
            .spans
            .partition_point(|(start, _)| *start <= addr)
            .checked_sub(1)?;
        let (start, bytes) = &self.spans[idx];
        let off = usize::try_from(addr.checked_sub(*start)?).ok()?;
        if off >= bytes.len() {
            return None;
        }
        let end = off.saturating_add(max_len).min(bytes.len());
        Some(&bytes[off..end])
    }

    /// Return bytes preceding the first NUL within the same span and `max_len`.
    pub fn read_c_string(&self, addr: u64, max_len: usize) -> Option<&[u8]> {
        let bytes = self.read_bytes(addr, max_len)?;
        let nul = bytes.iter().position(|&b| b == 0)?;
        Some(&bytes[..nul])
    }
}

/// Owned snapshot of one declared scratch buffer at termination.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnedScratchBuffer {
    /// Buffer name (typically the architectural register name).
    pub name: String,
    /// Guest base address assigned to the scratch buffer.
    pub addr: u64,
    /// Total allocated size of the scratch buffer in bytes.
    pub size: usize,
    /// Initialized prefix read back from the buffer (up to `MAX_PREVIEW_BYTES`).
    pub bytes: Vec<u8>,
    /// True when more than `MAX_PREVIEW_BYTES` bytes were initialized.
    pub truncated: bool,
    /// True when reading stopped before `size` due to an uninitialized byte.
    pub stopped_at_uninitialized_byte: bool,
}

/// Owned memory inspection read through a register at termination.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InspectedMemory {
    /// Register ID inspected at termination.
    pub reg: RegId,
    /// Display name of the inspected register.
    pub register: String,
    /// Pointer address loaded from the register, when pointer-width and defined.
    pub address: Option<u64>,
    /// Requested byte length.
    pub requested_length: usize,
    /// Initialized bytes copied from guest memory.
    pub bytes: Vec<u8>,
    /// True when fewer than `requested_length` bytes were obtained.
    pub truncated: bool,
    /// True when reading stopped at an uninitialized byte.
    pub stopped_at_uninitialized_byte: bool,
    /// Error message when the pointer was unknown or unmapped.
    pub error: Option<String>,
}

/// Owned description of an input scratch buffer supplied to evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EvalBufferSpec {
    /// Register bound to the buffer pointer.
    pub reg: RegId,
    /// Human-readable buffer name.
    pub name: String,
    /// Initial byte contents (prefix; remaining bytes are zeroed unless uninitialized).
    pub initial_bytes: Vec<u8>,
    /// Total allocated byte size.
    pub size: usize,
    /// True when unwritten bytes start uninitialized instead of zero.
    pub uninitialized: bool,
}

/// Summary of the private bump allocator model attached to an evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EvalAllocatorSummary {
    /// Base guest address of the private heap.
    pub heap_base: u64,
    /// Size of the private heap in bytes.
    pub heap_size: usize,
    /// Entry points modeled as allocation calls.
    pub alloc_entries: Vec<Address>,
    /// Entry points modeled as no-op free calls.
    pub free_entries: Vec<Address>,
}

/// Explicit sandbox contract under which an [`EvalResult`] was produced.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EvalContract {
    /// ABI identifier (`"sysv"`, `"win64"`, `"aapcs"`, `"o32"`, or `"none"`).
    pub abi: String,
    /// Pointer width in bits (32 or 64).
    pub addr_bits: u16,
    /// Step budget allocated to the run.
    pub max_steps: usize,
    /// Whether initial writable image data (or N64 boot payload) was mapped.
    pub include_initial_data: bool,
    /// Whether eager `PT_GNU_RELRO` protection was assumed on ELF.
    pub relro_assumed: bool,
    /// Whether default x86 MXCSR controls (`0x1f80`) were supplied when unset.
    pub assume_default_mxcsr: bool,
    /// Whether N64 boot code was mapped read-only.
    pub initial_code_mapped: bool,
    /// Synthetic stack size in bytes (0 for captured snapshot and standalone IR runs).
    pub stack_bytes: usize,
    /// ABI call-stack home area size in bytes (0 for captured snapshot and standalone IR runs).
    pub register_home_bytes: u16,
    /// Maximum nested call depth.
    pub max_call_depth: usize,
    /// Whether undefined x86 status flags were tracked and hidden on exit.
    pub undefined_status_is_not_observed: bool,
    /// Maximum lifted functions across the run.
    pub max_lifted_functions: usize,
    /// Requested instruction stop boundary, if any.
    pub stop_at: Option<Address>,
    /// Private bump allocator configuration, if enabled.
    pub allocator: Option<EvalAllocatorSummary>,
    /// Whether external callee resolution was enabled.
    pub external_callees: bool,
    /// True when replaying a captured runtime snapshot.
    pub captured: bool,
    /// True when replaying caller-supplied image-backed inline machine IR
    /// (`false` for standalone IR via [`eval_ir`] / [`eval_ir_with_options`]).
    pub inline_ir: bool,
}

/// Replay-verified witness inputs captured by SMT output concretization.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SmtWitness {
    /// Concrete entry registers reproducing the output value.
    pub inputs: BTreeMap<RegId, Bits>,
    /// Replayed output register value.
    pub value: Bits,
}

/// Outcome of an optional `--smt-concretize` uniqueness query.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SmtConcretizeVerdict {
    /// Observed value is unique under the modeled inputs and limits.
    Unique {
        /// Unique output value.
        value: Bits,
        /// Replay-verified witness achieving the value.
        witness: SmtWitness,
        /// Number of solver calls performed.
        solver_calls: usize,
    },
    /// Two distinct replay-verified outputs are reachable.
    Ambiguous {
        /// First replay-verified witness.
        witness_a: SmtWitness,
        /// Second replay-verified witness.
        witness_b: SmtWitness,
        /// Number of solver calls performed.
        solver_calls: usize,
    },
    /// No feasible path reached the observed output site.
    Unfeasible {
        /// Number of solver calls performed.
        solver_calls: usize,
    },
    /// Query could not be decided (or witness replay failed).
    Unknown {
        /// Reason the query remained unknown.
        reason: String,
        /// Number of solver calls performed.
        solver_calls: usize,
    },
}

/// Report for an optional SMT output concretization check.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SmtConcretizeReport {
    /// Queried register ID.
    pub reg: RegId,
    /// Queried architectural register name.
    pub register: String,
    /// Concretization verdict.
    pub verdict: SmtConcretizeVerdict,
}

/// Owned result of a concrete guest or standalone IR evaluation.
///
/// All values are copied out of `ir_eval`'s borrowed `SandboxResult` so callers
/// retain no lifetime tied to `SandboxConfig`.
#[derive(Clone, Debug)]
pub struct EvalResult {
    /// Termination status, trap/fault details, or requested stop boundary.
    pub stop: EvalStop,
    /// Final register values produced by the run.
    pub registers: BTreeMap<RegId, Bits>,
    /// Owned snapshot of initialized mapped memory spans at termination.
    pub memory: OwnedMemorySnapshot,
    /// Explicit execution contract under which this result was produced.
    pub contract: EvalContract,
    /// Executed IR step count.
    pub steps: usize,
    /// Return values produced by a standalone IR `Term::Return`.
    pub return_values: Vec<Bits>,
    /// Final snapshots of declared scratch buffers (excluding internal backing storage).
    pub buffers: BTreeMap<String, OwnedScratchBuffer>,
    /// Memory previews read through final pointer registers.
    pub inspected_memory: Vec<InspectedMemory>,
    /// Final status-flag validity state (for x86 undefined-flag tracking).
    pub observations: ObservationState,
    /// Resolved guest entry PC (`None` for standalone IR).
    pub entry: Option<Address>,
    /// Resolved stop PC (set only when `stop == EvalStop::StoppedAtPc`).
    pub stop_pc: Option<Address>,
    /// Active image digest (base SHA-1 or revision effective SHA-1) for guest runs.
    pub image_sha1: Option<String>,
    /// Target architecture owning [`Self::registers`] (`None` for standalone IR).
    pub machine_target: Option<MachineTarget>,
    /// Optional SMT output concretization report.
    pub smt_concretization: Option<SmtConcretizeReport>,
    /// Effective initial register values supplied to the sandbox.
    pub initial_regs: BTreeMap<RegId, Bits>,
    /// Effective scratch buffer specifications supplied to the sandbox.
    pub initial_buffers: Vec<EvalBufferSpec>,
    /// Effective `read_input` bindings (for image-backed inline IR).
    pub initial_inputs: BTreeMap<u32, Bits>,
    /// Analyst-supplied writable memory regions mapped for this run.
    pub supplied_memory: Vec<MemoryRegion>,
}

impl EvalResult {
    /// Return the final value of architectural register `reg` when defined and
    /// belonging to this result's target register bank.
    ///
    /// Foreign register types (for example querying [`crate::target::GbaReg`]
    /// on an x86-64 result) and standalone IR results always return `None`;
    /// use [`Self::raw_register`] for untyped access.
    ///
    /// On x86-64, status flags marked invalid in [`Self::observations`] are
    /// omitted so undefined architectural flags are never reported as concrete.
    pub fn register<R: Register + 'static>(&self, reg: R) -> Option<&Bits> {
        let target = self.machine_target?;
        let type_id = std::any::TypeId::of::<R>();
        let bank_ok = match target {
            MachineTarget::X86_SYSV | MachineTarget::X86_WIN64 => {
                type_id == std::any::TypeId::of::<crate::target::X86Reg>()
            }
            MachineTarget::GBA => type_id == std::any::TypeId::of::<crate::target::GbaReg>(),
            MachineTarget::MIPS_O32 => type_id == std::any::TypeId::of::<crate::target::MipsReg>(),
            _ => false,
        };
        if !bank_ok {
            return None;
        }
        let id = reg.id();
        if self.contract.undefined_status_is_not_observed
            && let Some(slot) = ir_workbench::eval_status::X86_LAYOUT.slot(id)
            && !self.observations.valid(slot)
        {
            return None;
        }
        self.registers.get(&id)
    }

    /// Return the final value of raw register `id` without status filtering.
    pub fn raw_register(&self, id: RegId) -> Option<&Bits> {
        self.registers.get(&id)
    }

    /// Return a map of defined final registers with undefined x86 flags excluded.
    pub fn defined_registers(&self) -> BTreeMap<RegId, &Bits> {
        self.registers
            .iter()
            .filter(|&(&id, _)| {
                !(self.contract.undefined_status_is_not_observed
                    && ir_workbench::eval_status::X86_LAYOUT
                        .slot(id)
                        .is_some_and(|slot| !self.observations.valid(slot)))
            })
            .map(|(&id, bits)| (id, bits))
            .collect()
    }
}

/// Non-generic specification for a single concrete guest evaluation.
#[derive(Clone, Debug)]
pub struct GuestEvalSpec {
    /// Resolved guest entry address.
    pub entry: Address,
    /// Explicit initial register values (`RegId` -> `Bits`).
    pub registers: BTreeMap<RegId, Bits>,
    /// Disjoint writable analyst memory spans `(start_addr, bytes)`.
    pub memory: Vec<(u64, Vec<u8>)>,
    /// Scratch buffer specifications bound to ABI argument registers.
    pub buffers: Vec<EvalBufferSpec>,
    /// Pointer registers to inspect at termination (`(reg, byte_len)`).
    pub inspect_mem: Vec<(RegId, usize)>,
    /// Maximum IR step budget.
    pub max_steps: usize,
    /// Assume default x86 MXCSR controls (`0x1f80`) unless overridden.
    pub assume_default_mxcsr: bool,
    /// Map writable initial ELF/PE data or read-only N64 boot payload.
    pub include_initial_data: bool,
    /// Optional stop boundary address.
    pub stop_at: Option<Address>,
    /// Optional bump allocator entry points `(alloc_entries, free_entries)`.
    pub allocator: Option<(Vec<Address>, Vec<Address>)>,
    /// Optional register to check for SMT output uniqueness.
    pub smt_concretize: Option<RegId>,
}

impl Default for GuestEvalSpec {
    fn default() -> Self {
        Self {
            entry: Address {
                context: ir_core::ast::ContextId(0),
                pc: 0,
            },
            registers: BTreeMap::new(),
            memory: Vec::new(),
            buffers: Vec::new(),
            inspect_mem: Vec::new(),
            max_steps: DEFAULT_EVAL_STEPS,
            assume_default_mxcsr: false,
            include_initial_data: false,
            stop_at: None,
            allocator: None,
            smt_concretize: None,
        }
    }
}

/// Typed concrete evaluation builder bound to one [`FuncRef`].
pub struct EvalRequest<'a, T: Target, K: CodeState> {
    func: FuncRef<'a, T, K>,
    spec: GuestEvalSpec,
    snapshot: Option<ir_index::trace::Snapshot>,
}

impl<'a, T: Target, K: CodeState> FuncRef<'a, T, K> {
    /// Begin building a concrete sandbox evaluation request for this function.
    pub fn eval(&self) -> EvalRequest<'a, T, K> {
        let spec = GuestEvalSpec {
            entry: self.address(),
            ..GuestEvalSpec::default()
        };
        EvalRequest {
            func: *self,
            spec,
            snapshot: None,
        }
    }
}

impl<'a, T: Target, K: CodeState> EvalRequest<'a, T, K> {
    /// Set an explicit initial value for architectural register `reg`.
    pub fn reg(mut self, reg: T::Reg, value: Bits) -> Result<Self> {
        let width = reg
            .width()
            .ok_or_else(|| SdkError::target(format!("register {:?} has unknown width", reg)))?;
        if value.width() != width {
            return Err(SdkError::invalid_argument(format!(
                "register {:?} expects width {width}, got {}",
                reg,
                value.width()
            )));
        }
        if self.spec.registers.insert(reg.id(), value).is_some() {
            return Err(SdkError::invalid_argument(format!(
                "duplicate initial value for register {:?}",
                reg
            )));
        }
        Ok(self)
    }

    /// Convenience helper setting an integer register from a `u64` value.
    pub fn reg_u64(self, reg: T::Reg, value: u64) -> Result<Self> {
        let width = reg
            .width()
            .ok_or_else(|| SdkError::target(format!("register {:?} has unknown width", reg)))?;
        if width.bits() < 64 && (value >> width.bits()) != 0 {
            return Err(SdkError::invalid_argument(format!(
                "value {value:#x} does not fit register {:?} ({width})",
                reg
            )));
        }
        self.reg(reg, Bits::from_u64(width, value))
    }

    /// Map a disjoint writable analyst memory span `[addr, addr + bytes.len())`.
    pub fn memory(mut self, addr: u64, bytes: impl Into<Vec<u8>>) -> Self {
        self.spec.memory.push((addr, bytes.into()));
        self
    }

    /// Bind a zeroed scratch buffer of `size` bytes to ABI argument register `reg`.
    pub fn buffer(mut self, reg: T::Reg, size: ByteLen) -> Result<Self> {
        let size = size.get();
        if !(1..=MAX_BUFFER).contains(&size) {
            return Err(SdkError::invalid_argument(format!(
                "buffer size must be in 1..={MAX_BUFFER}"
            )));
        }
        self.spec.buffers.push(EvalBufferSpec {
            reg: reg.id(),
            name: String::new(),
            initial_bytes: Vec::new(),
            size,
            uninitialized: false,
        });
        Ok(self)
    }

    /// Bind an initialized scratch buffer to ABI argument register `reg`.
    pub fn buffer_bytes(mut self, reg: T::Reg, bytes: impl Into<Vec<u8>>) -> Result<Self> {
        let bytes = bytes.into();
        if !(1..=MAX_BUFFER).contains(&bytes.len()) {
            return Err(SdkError::invalid_argument(format!(
                "buffer size must be in 1..={MAX_BUFFER}"
            )));
        }
        let size = bytes.len();
        self.spec.buffers.push(EvalBufferSpec {
            reg: reg.id(),
            name: String::new(),
            initial_bytes: bytes,
            size,
            uninitialized: false,
        });
        Ok(self)
    }

    /// Read up to `len` bytes through final pointer register `reg`.
    pub fn inspect_mem(mut self, reg: T::Reg, len: ByteLen) -> Result<Self> {
        let len = len.get();
        if !(1..=MAX_PREVIEW_BYTES).contains(&len) {
            return Err(SdkError::invalid_argument(format!(
                "inspect_mem length must be in 1..={MAX_PREVIEW_BYTES}"
            )));
        }
        self.spec.inspect_mem.push((reg.id(), len));
        Ok(self)
    }

    /// Override the IR step limit (`1..=MAX_STEPS`).
    pub fn max_steps(mut self, steps: usize) -> Result<Self> {
        if !(1..=MAX_STEPS).contains(&steps) {
            return Err(SdkError::invalid_argument(format!(
                "max_steps must be in 1..={MAX_STEPS}"
            )));
        }
        self.spec.max_steps = steps;
        Ok(self)
    }

    /// Map initial writable ELF/PE data or read-only N64 boot payload.
    pub fn include_initial_data(mut self) -> Self {
        self.spec.include_initial_data = true;
        self
    }

    /// Stop before executing the instruction boundary at `pc`.
    pub fn stop_at(mut self, pc: Address) -> Self {
        self.spec.stop_at = Some(pc);
        self
    }

    /// Attach a private bump allocator model for `alloc` and optional `free` entries.
    pub fn allocator(mut self, alloc: Address, free: Option<Address>) -> Self {
        self.spec.allocator = Some((vec![alloc], free.into_iter().collect()));
        self
    }

    /// Ask SMT whether the final value of `reg` is unique under the supplied inputs.
    pub fn smt_concretize(mut self, reg: T::Reg) -> Self {
        self.spec.smt_concretize = Some(reg.id());
        self
    }

    /// Attach a captured runtime snapshot to replay instead of a synthetic stack.
    pub fn snapshot(mut self, capture: ir_index::trace::Snapshot) -> Self {
        self.snapshot = Some(capture);
        self
    }

    /// Execute the configured request via the non-generic [`execute_eval`] engine.
    pub fn run(self) -> Result<EvalResult> {
        let image = self.func.code().image();
        execute_eval(image, self.spec, self.snapshot.as_ref())
    }

    /// Execute through both the interpreter and `ir-cranelift` native JIT code
    /// and compare their final states honestly.
    #[cfg(feature = "cranelift")]
    pub fn run_with_cranelift_parity(self) -> Result<CraneliftParityReport> {
        let image = self.func.code().image();
        if self.snapshot.is_some() {
            return Err(SdkError::invalid_argument(
                "cranelift parity does not yet accept captured snapshot replays",
            ));
        }
        eval_with_cranelift_parity(image, self.spec)
    }
}

impl<'a, T: X86Target, K: CodeState> EvalRequest<'a, T, K> {
    /// Set all modeled x86 status flags. Reserved bits and IF must match
    /// long-mode entry state. Per-flag overrides conflict in either order.
    pub fn rflags(mut self, flags: u64) -> Result<Self> {
        if flags & !0x0cd5 != 0x0202 {
            return Err(SdkError::invalid_argument(format!(
                "unsupported RFLAGS value {flags:#x}: only CF/PF/AF/ZF/SF/DF/OF may vary; reserved bit 1 and IF must be set"
            )));
        }
        for (reg, bit) in arch_common::registers::x86::FLAGS {
            if self
                .spec
                .registers
                .insert(
                    reg,
                    Bits::from_u64(ir_core::ast::Width::B1, (flags >> bit) & 1),
                )
                .is_some()
            {
                return Err(SdkError::invalid_argument(format!(
                    "duplicate initial value for flag {reg:?}"
                )));
            }
        }
        Ok(self)
    }

    /// Supply default x86 MXCSR controls (`0x1f80`) unless explicitly set.
    pub fn assume_default_mxcsr(mut self) -> Self {
        self.spec.assume_default_mxcsr = true;
        self
    }

    /// Set a full 256-bit `ymm` register by splitting it into `xmm` and `ymmNh`.
    pub fn ymm(mut self, index: u8, value: Bits) -> Result<Self> {
        if index >= 16 {
            return Err(SdkError::invalid_argument(format!(
                "invalid ymm index {index}; expected 0..=15"
            )));
        }
        if value.width().bits() != 256 {
            return Err(SdkError::invalid_argument(format!(
                "ymm{index} expects 256-bit value, got {}",
                value.width()
            )));
        }
        let bytes = value.to_le_bytes();
        let half = Width::new(128).ok_or_else(|| SdkError::analysis("invalid 128-bit width"))?;
        let lo_id = RegId(32 + u16::from(index));
        let hi_id = RegId(48 + u16::from(index));
        if self.spec.registers.contains_key(&lo_id) || self.spec.registers.contains_key(&hi_id) {
            return Err(SdkError::invalid_argument(format!(
                "duplicate initial value for ymm{index}"
            )));
        }
        self.spec
            .registers
            .insert(lo_id, Bits::from_le_bytes(half, &bytes[..16]));
        self.spec
            .registers
            .insert(hi_id, Bits::from_le_bytes(half, &bytes[16..32]));
        Ok(self)
    }
}

/// Non-generic entry point for concrete guest evaluation over an [`AdmittedImage`].
pub fn execute_eval(
    image: &AdmittedImage,
    spec: GuestEvalSpec,
    captured: Option<&ir_index::trace::Snapshot>,
) -> Result<EvalResult> {
    guest::execute_guest_eval(image, spec, captured, None, None)
}

/// Evaluate one indexed entry. An index can further restrict analyst writes
/// (including N64 boot code and immutable data), never authorize a new mapping.
pub fn evaluate_indexed_entry(
    image: &ir_image::AdmittedImage,
    index: &mut ir_index::WorkspaceSession,
    spec: GuestEvalSpec,
) -> Result<EvalResult> {
    crate::index::check_index_binding(image, index.header())?;
    guest::execute_guest_eval(image, spec, None, None, Some(index))
}

/// Internal helper building an [`EvalContract`] from a configured sandbox run.
pub(crate) fn build_contract(
    abi: &str,
    config: &SandboxConfig,
    image: Option<&AdmittedImage>,
    include_initial_data: bool,
    captured: bool,
    inline_ir: bool,
) -> EvalContract {
    let is_x86 =
        image.is_some_and(|img| matches!(img.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_)));
    let relro_assumed = image
        .is_some_and(|img| matches!(img.bytes(), ImageBytes::Elf(e) if e.eval_relro.is_some()));
    let allocator = config.allocator.as_ref().map(|a| EvalAllocatorSummary {
        heap_base: a.heap_base,
        heap_size: a.heap_size,
        alloc_entries: a.alloc_entries.clone(),
        free_entries: a.free_entries.clone(),
    });
    let no_guest_stack = config.captured_return.is_some() || image.is_none();
    EvalContract {
        abi: abi.to_owned(),
        addr_bits: config.addr_bits,
        max_steps: config.max_steps,
        include_initial_data,
        relro_assumed,
        assume_default_mxcsr: config.assume_default_mxcsr,
        initial_code_mapped: include_initial_data && config.has_delay_slots,
        stack_bytes: if no_guest_stack { 0 } else { config.stack_size },
        register_home_bytes: if no_guest_stack {
            0
        } else {
            config.stack_home_size
        },
        max_call_depth: config.max_call_depth,
        undefined_status_is_not_observed: is_x86,
        max_lifted_functions: MAX_FUNCTIONS,
        stop_at: config.stop_at,
        allocator,
        external_callees: image.is_some(),
        captured,
        inline_ir,
    }
}

pub(crate) fn build_buffer_specs(config: &SandboxConfig) -> Vec<EvalBufferSpec> {
    config
        .buffers
        .iter()
        .map(|&(reg, ref spec)| EvalBufferSpec {
            reg,
            name: spec.name.clone(),
            initial_bytes: spec.initial_bytes.clone(),
            size: spec.size,
            uninitialized: spec.uninitialized,
        })
        .collect()
}

/// Context metadata passed when projecting a borrowed `SandboxResult` into [`EvalResult`].
pub(crate) struct ProjectContext<'a> {
    pub image: Option<&'a AdmittedImage>,
    pub abi: &'a str,
    pub entry: Option<Address>,
    pub inspections: &'a [(RegId, String, usize)],
    pub include_initial_data: bool,
    pub include_memory: bool,
    pub captured: bool,
    pub inline_ir: bool,
    pub smt_concretization: Option<SmtConcretizeReport>,
    pub supplied_memory: Vec<MemoryRegion>,
}

pub(crate) fn project_sandbox_result(
    run: &ir_eval::sandbox::SandboxResult<'_>,
    config: &SandboxConfig,
    ctx: ProjectContext<'_>,
) -> EvalResult {
    let ProjectContext {
        image,
        abi,
        entry,
        inspections,
        include_initial_data,
        include_memory,
        captured,
        inline_ir,
        smt_concretization,
        supplied_memory,
    } = ctx;
    let mut buffers = BTreeMap::new();
    for (&name, buf) in &run.state.buffers {
        if config.stack_buffer == Some(FRAME_BACKING) && name == FRAME_BACKING_NAME {
            continue;
        }
        let Some(bytes) = run
            .state
            .memory
            .read_memory(buf.addr, buf.size.min(MAX_PREVIEW_BYTES + 1))
        else {
            continue;
        };
        let truncated = bytes.len() > MAX_PREVIEW_BYTES;
        let kept = &bytes[..bytes.len().min(MAX_PREVIEW_BYTES)];
        buffers.insert(
            name.to_owned(),
            OwnedScratchBuffer {
                name: name.to_owned(),
                addr: buf.addr,
                size: buf.size,
                bytes: kept.to_vec(),
                truncated,
                stopped_at_uninitialized_byte: !truncated && bytes.len() < buf.size,
            },
        );
    }

    let inspected_memory = inspections
        .iter()
        .map(|(reg, name, len)| inspect_memory_snapshot(run, *reg, name, *len, config.addr_bits))
        .collect();

    let memory_spans: Vec<(u64, Vec<u8>)> = if include_memory {
        run.state
            .memory
            .regions()
            .map(|(start, bytes)| (start, bytes.to_vec()))
            .collect()
    } else {
        Vec::new()
    };

    let stop = EvalStop::from(&run.verdict);
    let stop_pc = if stop == EvalStop::StoppedAtPc {
        config.stop_at
    } else {
        None
    };

    EvalResult {
        stop,
        registers: run.state.registers.clone(),
        memory: OwnedMemorySnapshot::from_spans(memory_spans),
        contract: build_contract(
            abi,
            config,
            image,
            include_initial_data,
            captured,
            inline_ir,
        ),
        steps: run.steps,
        return_values: run.return_values.clone(),
        buffers,
        inspected_memory,
        observations: run.state.observations.clone(),
        entry,
        stop_pc,
        image_sha1: image.map(|img| img.digest().to_owned()),
        machine_target: image.map(AdmittedImage::target),
        smt_concretization,
        initial_regs: config.initial_regs.clone(),
        initial_buffers: build_buffer_specs(config),
        initial_inputs: config.inputs.clone(),
        supplied_memory,
    }
}

fn inspect_memory_snapshot(
    run: &ir_eval::sandbox::SandboxResult<'_>,
    reg: RegId,
    name: &str,
    len: usize,
    addr_bits: u16,
) -> InspectedMemory {
    let Some(address) = run
        .state
        .registers
        .get(&reg)
        .filter(|bits| bits.width().bits() == addr_bits)
        .map(Bits::low_u64)
    else {
        return InspectedMemory {
            reg,
            register: name.to_owned(),
            address: None,
            requested_length: len,
            bytes: Vec::new(),
            truncated: false,
            stopped_at_uninitialized_byte: false,
            error: Some("register has no known pointer-width value".to_owned()),
        };
    };
    let Some(first) = run.state.memory.read_memory(address, len) else {
        return InspectedMemory {
            reg,
            register: name.to_owned(),
            address: Some(address),
            requested_length: len,
            bytes: Vec::new(),
            truncated: false,
            stopped_at_uninitialized_byte: false,
            error: Some("unmapped guest address".to_owned()),
        };
    };
    let mut additional = Vec::new();
    let mut read = first.len();
    let mut stopped_at_uninitialized_byte = first.is_empty();
    while read < len && !stopped_at_uninitialized_byte {
        let Some(next) = address
            .checked_add(read as u64)
            .and_then(|at| run.state.memory.read_memory(at, len - read))
        else {
            break;
        };
        if next.is_empty() {
            stopped_at_uninitialized_byte = true;
            break;
        }
        if additional.is_empty() {
            additional.extend_from_slice(first);
        }
        additional.extend_from_slice(next);
        read += next.len();
    }
    let bytes = if additional.is_empty() {
        first.to_vec()
    } else {
        additional
    };
    let truncated = bytes.len() < len;
    InspectedMemory {
        reg,
        register: name.to_owned(),
        address: Some(address),
        requested_length: len,
        bytes,
        truncated,
        stopped_at_uninitialized_byte,
        error: None,
    }
}
