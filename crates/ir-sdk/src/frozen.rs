//! Sibling type-safe API for dynamically materialized and detached frozen code.
//!
//! [`FrozenCode<T>`] is intentionally a sibling type — **not** a
//! [`CodeState`] — enforcing a compile-time
//! authority firewall against static image and proof APIs:
//! - Zero `.image()` / `.as_admitted_image()` / `Into<Program<T>>`
//! - Zero `Into<ProvedOnMachine>` / `Into<ClosedEquivalence>`
//! - Zero `Deserialize` on origin, premise, decision, or equivalence tokens
//!   (`SnapshotOrigin` is re-exported here; its
//!   `from_trusted_sandbox_evaluation` constructor is a documented
//!   trusted-materializer boundary constructor bound to `output_key`)
//! - Target-scoped registers (`T::Reg`) enforced on builders and comparisons
//!
//! Every [`FrozenCode<T>`] binds an explicitly empty immutable-data view so
//! data loads targeting generated code bytes are never silently folded as
//! immutable constants.

use std::{
    collections::{BTreeMap, BTreeSet},
    marker::PhantomData,
    sync::Arc,
};

use arch_common::{Isa, MachineTarget, target::ExecutionPc};
use ir_analysis::discover::{Discovery, Limits};
use ir_analysis::snapshot::SnapshotRegion;
use ir_core::{
    ast::{Bits, ContextId, Function, RegId},
    provenance::{Address, ExitRole, Provenance},
};
use ir_eval::sandbox::{self, CalleeResolver, MemoryRegion, ScratchBufferSpec};
use ir_report::{
    dossier::{Image as DossierImage, ReadonlyContract},
    pseudo::{DecompFunc, DecompRequest},
};
use ir_sat::{
    compare::Observe,
    equiv::{PrivateStack, RamLimits},
    path::{Limits as PathLimits, SolverBudget},
};
use ir_workbench::claim::{
    self,
    snapshot::preservation::{BoundSnapshot, EntryDomain, check_transfer},
};

use crate::{
    compare::CompareObserve,
    error::{Result, SdkError},
    eval::{
        ANALYST_MEM, Guest, MAX_BUFFER, MAX_BUFFERS, MAX_MAPPED_BYTES, MAX_MEMORY_BYTES,
        MAX_MEMORY_REGIONS, MAX_REGS, MAX_STEPS, Resolver, cartridge_elf,
    },
    inspect::{CfgBlockSummary, CfgSummary, DisasmInst, DisasmListing, IrListing, PseudoInput, PseudoListing},
    options::{ByteLen, GuestSpan, PseudoStyle, StackLayout},
    program::{Code, CodeState},
    target::{Elf64, Gba, N64, Register, Target, X86Reg, X86Target},
    view::FuncRef,
};

pub use ir_analysis::snapshot::{
    CodeSnapshot, FetchExtent, PlacementBinding, SNAPSHOT_LIFT_POLICY_VERSION, SnapshotDiscovery,
    SnapshotError, SnapshotKey, SnapshotLiftPolicy,
};
pub use ir_eval::sandbox::{IncompleteInitialization, Verdict};
pub use ir_protocol::{CodeSpanKind, Mapping, MappingPermissions, SharingEvidence};
pub use ir_sat::spec::{Byte, ExactLimits, Region, RegionKind, WordInit};
pub use ir_workbench::claim::snapshot::preservation::{
    BindingError, FirstBadStep, FramePreservation, Incomplete, Outcome as PreservationOutcome,
    PreservationEvidence, Publication, Report as PreservationReport, TemporalExclusion, Violation,
};
pub use ir_workbench::claim::snapshot::{
    AssumesFrozenFetchWindow, CaptureProvenance, FrozenCheckResult, FrozenCompareVerdict, FrozenConditionalClaim,
    FrozenConditionalEquivalence, FrozenDecision, FrozenDivergence, FrozenInconclusive,
    FrozenLocalProof, FrozenStatement, FrozenSubject, FrozenSubjectOptions, FrozenWitnessClaim,
    SnapshotOrigin, SnapshotOriginView, trusted_lifter_for,
};

fn check_fixed_output_overlap(
    image: &ir_image::AdmittedImage,
    entry: Address,
    start: u64,
    len: usize,
) -> std::result::Result<(), String> {
    if len == 0 {
        return Err("output_span must not be empty".into());
    }
    let out_last = start
        .checked_add((len - 1) as u64)
        .ok_or("output_span overflows address space")?;
    let overlap_at = |r_start: u64, r_len: u64| -> Option<u64> {
        if r_len == 0 {
            return None;
        }
        let r_last = r_start.checked_add(r_len - 1)?;
        (start <= r_last && out_last >= r_start).then_some(start.max(r_start))
    };
    match image.bytes() {
        ir_image::ImageBytes::Elf(elf) => {
            for (pc, bytes) in elf.executable_bytes() {
                if let Some(at) = overlap_at(pc, bytes.len() as u64) {
                    return Err(format!("output_span overlaps executable code at {at:#x}"));
                }
            }
        }
        ir_image::ImageBytes::Pe(pe) => {
            for (pc, bytes) in pe.executable_bytes() {
                if let Some(at) = overlap_at(pc, bytes.len() as u64) {
                    return Err(format!("output_span overlaps executable code at {at:#x}"));
                }
            }
        }
        ir_image::ImageBytes::Gba { rom, .. } => {
            if let Some(at) = overlap_at(gba_image::ROM, rom.len() as u64) {
                return Err(format!("output_span overlaps executable code at {at:#x}"));
            }
        }
        ir_image::ImageBytes::N64(n64) => {
            let payload = n64.kernel_range();
            let payload_len = payload.end.saturating_sub(payload.start);
            if overlap_at(payload.start, payload_len).is_none() {
                return Ok(());
            }
            let mut pending = vec![n64.entry, entry];
            let mut visited = vec![false; (payload_len as usize).div_ceil(4)];
            while let Some(at) = pending.pop() {
                if at.context != n64.entry.context
                    || !payload.contains(&at.pc)
                    || !at.pc.is_multiple_of(4)
                {
                    continue;
                }
                if std::mem::replace(&mut visited[((at.pc - payload.start) / 4) as usize], true) {
                    continue;
                }
                let unit = n64
                    .decode(at, None)
                    .map_err(|e| format!("cannot verify output_span against N64 code: {e}"))?
                    .ok_or_else(|| {
                        format!("cannot verify output_span: missing N64 instruction at {:#x}", at.pc)
                    })?;
                if let Some(pc) = overlap_at(at.pc, unit.len as u64) {
                    return Err(format!(
                        "output_span overlaps N64 executable code at {pc:#x}"
                    ));
                }
                if let Some(call) = unit.exits.direct_call() {
                    pending.push(call.target);
                }
                if let Some((_, resume)) = unit.exits.call_site() {
                    pending.push(resume);
                }
                let (_, exits) = ir_passes::cfg::window_exits(at, &unit)?;
                pending.extend(exits.into_iter().map(|(_, target)| target));
            }
        }
    }
    Ok(())
}

/// Output placement mode selected on [`MaterializeBuilder`].
#[derive(Clone, Copy, Debug)]
enum OutputTarget {
    /// Fixed guest virtual span `[span.start, span.start + span.len)` mapped
    /// with every byte starting uninitialized.
    FixedSpan(GuestSpan),
    /// Sandbox-managed uninitialized scratch buffer bound to ABI argument register `reg`.
    ScratchBuffer { reg: RegId, size: ByteLen },
}

/// Builder executing a producer function inside the bounded `ir-eval` sandbox
/// and extracting a completely initialized [`FrozenCode<T>`] snapshot.
pub struct MaterializeBuilder<'a, T: Target, K: CodeState> {
    code: &'a Code<T, K>,
    producer: FuncRef<'a, T, K>,
    output: Option<OutputTarget>,
    output_context: ContextId,
    policy: SnapshotLiftPolicy,
    registers: BTreeMap<RegId, Bits>,
    memory: Vec<(u64, Vec<u8>)>,
    input_buffers: Vec<(RegId, Vec<u8>)>,
    include_initial_data: bool,
    assume_default_mxcsr: bool,
    max_steps: usize,
}

/// Start materializing dynamically generated code by running `producer` inside
/// `code` using the bounded `ir-eval` sandbox.
///
/// Fails if `producer` does not belong to `code`.
pub fn materialize<'a, T: Target, K: CodeState>(
    code: &'a Code<T, K>,
    producer: FuncRef<'a, T, K>,
) -> Result<MaterializeBuilder<'a, T, K>> {
    if !std::ptr::eq(code.image(), producer.code().image()) {
        return Err(SdkError::invalid_argument(
            "producer FuncRef belongs to a different Code image",
        ));
    }
    let output_context = match T::MACHINE.profile().isa() {
        Isa::X86_64 | Isa::MipsO32 => ContextId(0),
        Isa::Gba => producer.address().context,
    };
    Ok(MaterializeBuilder {
        code,
        producer,
        output: None,
        output_context,
        policy: SnapshotLiftPolicy::default_for(T::MACHINE),
        registers: BTreeMap::new(),
        memory: Vec::new(),
        input_buffers: Vec::new(),
        include_initial_data: false,
        assume_default_mxcsr: false,
        max_steps: 100_000,
    })
}

impl<'a, T: Target, K: CodeState> MaterializeBuilder<'a, T, K> {
    /// Map a fixed writable guest VA span `[span.start, span.start + span.len)`
    /// with every byte starting uninitialized.
    ///
    /// Mutually exclusive with [`Self::output_buffer`].
    pub fn output_span(mut self, span: GuestSpan) -> Self {
        self.output = Some(OutputTarget::FixedSpan(span));
        self
    }

    /// Allocate a writable uninitialized scratch buffer bound to ABI argument
    /// register `reg` and materialize the snapshot at its concrete sandbox address.
    ///
    /// Mutually exclusive with [`Self::output_span`].
    pub fn output_buffer(mut self, reg: T::Reg, size: ByteLen) -> Result<Self> {
        if !(1..=MAX_BUFFER).contains(&size.get()) {
            return Err(SdkError::invalid_argument(format!(
                "output buffer size must be in 1..={MAX_BUFFER}"
            )));
        }
        self.output = Some(OutputTarget::ScratchBuffer {
            reg: reg.id(),
            size,
        });
        Ok(self)
    }

    /// Seed an architectural register `reg` with an exact bit pattern.
    pub fn reg(mut self, reg: T::Reg, value: Bits) -> Result<Self> {
        let width = reg
            .width()
            .ok_or_else(|| SdkError::target(format!("register {reg:?} has unknown width")))?;
        if value.width() != width {
            return Err(SdkError::invalid_argument(format!(
                "register {reg:?} expects width {width}, got {}",
                value.width()
            )));
        }
        if self.registers.insert(reg.id(), value).is_some() {
            return Err(SdkError::invalid_argument(format!(
                "duplicate initial value for register {reg:?}"
            )));
        }
        Ok(self)
    }

    /// Seed an architectural integer register from a `u64`.
    pub fn reg_u64(self, reg: T::Reg, value: u64) -> Result<Self> {
        let width = reg
            .width()
            .ok_or_else(|| SdkError::target(format!("register {reg:?} has unknown width")))?;
        if width.bits() < 64 && (value >> width.bits()) != 0 {
            return Err(SdkError::invalid_argument(format!(
                "value {value:#x} does not fit register {reg:?} ({width})"
            )));
        }
        self.reg(reg, Bits::from_u64(width, value))
    }

    /// Map a writable initialized input memory span (for example ciphertext or fixup data).
    pub fn memory(mut self, addr: u64, bytes: impl Into<Vec<u8>>) -> Self {
        self.memory.push((addr, bytes.into()));
        self
    }

    /// Bind an initialized writable input scratch buffer to ABI argument register `reg`.
    pub fn buffer_bytes(mut self, reg: T::Reg, bytes: impl Into<Vec<u8>>) -> Result<Self> {
        let bytes = bytes.into();
        if !(1..=MAX_BUFFER).contains(&bytes.len()) {
            return Err(SdkError::invalid_argument(format!(
                "input buffer size must be in 1..={MAX_BUFFER}"
            )));
        }
        self.input_buffers.push((reg.id(), bytes));
        Ok(self)
    }

    /// Map initial writable ELF/PE data or read-only N64 boot payload while running the producer.
    pub fn include_initial_data(mut self) -> Self {
        self.include_initial_data = true;
        self
    }

    /// Override the IR step budget (`1..=MAX_STEPS`).
    pub fn max_steps(mut self, steps: usize) -> Result<Self> {
        if !(1..=MAX_STEPS).contains(&steps) {
            return Err(SdkError::invalid_argument(format!(
                "max_steps must be in 1..={MAX_STEPS}"
            )));
        }
        self.max_steps = steps;
        Ok(self)
    }

    /// Override the snapshot lifting/observation policy bound into the resulting [`SnapshotKey`].
    pub fn policy(mut self, policy: SnapshotLiftPolicy) -> Self {
        self.policy = policy;
        self
    }

    /// Run the producer inside the bounded sandbox, require normal return and
    /// complete byte-by-byte initialization of the output span, and return an
    /// immutable [`FrozenCode<T>`] bound to [`SnapshotOriginView::SandboxEvaluated`].
    pub fn run(self) -> Result<FrozenCode<T>> {
        self.evaluate(false, |out| {
            if out.run.verdict != Verdict::Returned {
                return Err(SdkError::analysis(format!(
                    "materialization producer did not return cleanly: {:?}",
                    out.run.verdict
                )));
            }
            out.freeze("returned").map_err(|e| SdkError::analysis(e.to_string()))
        })?
    }

    // Both stop policies use the same validated inputs, resolver and output
    // mappings. Consume the final state while the sandbox's borrows are live.
    fn evaluate<R>(
        self,
        track_transfer_roles: bool,
        finish: impl FnOnce(Materialization<'_>) -> R,
    ) -> Result<R> {
        let output = self.output.ok_or_else(|| {
            SdkError::invalid_argument(
                "MaterializeBuilder requires output_span(...) or output_buffer(...)",
            )
        })?;
        self.policy
            .validate(T::MACHINE)
            .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
        if self.registers.len() > MAX_REGS {
            return Err(SdkError::invalid_argument(format!(
                "at most {MAX_REGS} initial registers are allowed"
            )));
        }
        if self.memory.len() > MAX_MEMORY_REGIONS {
            return Err(SdkError::invalid_argument(format!(
                "at most {MAX_MEMORY_REGIONS} memory regions are allowed"
            )));
        }
        let buffer_count =
            self.input_buffers.len() + usize::from(matches!(output, OutputTarget::ScratchBuffer { .. }));
        if buffer_count > MAX_BUFFERS {
            return Err(SdkError::invalid_argument(format!(
                "at most {MAX_BUFFERS} scratch buffers (inputs + output_buffer) are allowed"
            )));
        }
        let image = self.code.image();
        let elf = cartridge_elf(image).map_err(SdkError::analysis)?;
        let guest = Guest::new(image, elf.as_ref()).map_err(SdkError::analysis)?;
        let mut cfg = guest
            .config(
                self.max_steps,
                crate::eval::GuestMappings {
                    assume_default_mxcsr: self.assume_default_mxcsr,
                    include_initial_data: self.include_initial_data,
                },
            )
            .map_err(SdkError::invalid_argument)?;

        let supplied_start = cfg.regions.len();
        let mut remaining_mem = MAX_MEMORY_BYTES;
        for (addr, bytes) in self.memory {
            if bytes.is_empty() {
                return Err(SdkError::invalid_argument(
                    "memory region bytes cannot be empty",
                ));
            }
            remaining_mem = remaining_mem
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
        let supplied = &mut cfg.regions[supplied_start..];
        supplied.sort_unstable_by_key(|r| r.start);
        if supplied
            .windows(2)
            .any(|w| w[0].start + w[0].bytes.len() as u64 > w[1].start)
        {
            return Err(SdkError::invalid_argument(
                "overlapping input memory regions",
            ));
        }
        if cfg.regions.iter().map(|r| r.bytes.len()).sum::<usize>() > MAX_MAPPED_BYTES {
            return Err(SdkError::invalid_argument(
                "memory regions and image exceed the 128 MiB eval cap",
            ));
        }
        if supplied_start < cfg.regions.len() {
            crate::eval::check_image_code(guest.image, &cfg.regions[supplied_start..])
                .map_err(SdkError::invalid_argument)?;
            if let ir_image::ImageBytes::N64(n64) = guest.image.bytes() {
                crate::eval::check_boot_code(
                    n64,
                    self.producer.address(),
                    None,
                    &cfg.regions[supplied_start..],
                )
                .map_err(SdkError::invalid_argument)?;
            }
        }

        let mut used = BTreeSet::new();
        for (reg_id, value) in self.registers {
            let reg = guest
                .lifter
                .register(reg_id)
                .ok_or_else(|| SdkError::target(format!("unknown register {}", reg_id.0)))?;
            if reg.id == cfg.sp_reg
                || Some(reg.id) == cfg.link_reg
                || Some(reg.id) == cfg.pc_reg
                || !used.insert(reg.id)
            {
                return Err(SdkError::invalid_argument(format!(
                    "conflicting or reserved input register {}",
                    reg.name
                )));
            }
            if value.width() != reg.width {
                return Err(SdkError::invalid_argument(format!(
                    "register {} expects width {}, got {}",
                    reg.name,
                    reg.width,
                    value.width()
                )));
            }
            cfg.initial_regs.insert(reg.id, value);
        }

        for (reg_id, bytes) in self.input_buffers {
            let reg = guest
                .lifter
                .register(reg_id)
                .ok_or_else(|| SdkError::target(format!("unknown register {}", reg_id.0)))?;
            if !guest.abi.args.contains(&reg.id) || !used.insert(reg.id) {
                return Err(SdkError::invalid_argument(format!(
                    "{} is not an unused ABI integer argument register",
                    reg.name
                )));
            }
            let size = bytes.len();
            cfg.buffers.push((
                reg.id,
                ScratchBufferSpec {
                    name: reg.name.to_owned(),
                    initial_bytes: bytes,
                    size,
                    uninitialized: false,
                },
            ));
        }

        let (out_name, uninit_spans, expected_len, fixed_output) = match output {
            OutputTarget::FixedSpan(span) => {
                if span.len.is_empty() {
                    return Err(SdkError::invalid_argument("output_span must not be empty"));
                }
                if span.len.get() > sandbox::MAX_PRIVATE {
                    return Err(SdkError::invalid_argument(format!(
                        "output_span length {} must be in 1..={}",
                        span.len.get(),
                        sandbox::MAX_PRIVATE
                    )));
                }
                // Pre-validate concrete placement (alignment, context, canonicality)
                // and code-overlap using inclusive-end arithmetic without allocating.
                PlacementBinding::new(span.start, span.len.get(), self.output_context, T::MACHINE)
                    .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
                check_fixed_output_overlap(
                    guest.image,
                    self.producer.address(),
                    span.start,
                    span.len.get(),
                )
                .map_err(SdkError::invalid_argument)?;
                (
                    None,
                    vec![(span.start, span.len.get())],
                    span.len.get(),
                    Some((span.start, span.len.get())),
                )
            }
            OutputTarget::ScratchBuffer { reg: reg_id, size } => {
                let reg = guest
                    .lifter
                    .register(reg_id)
                    .ok_or_else(|| SdkError::target(format!("unknown register {}", reg_id.0)))?;
                if !guest.abi.args.contains(&reg.id) || !used.insert(reg.id) {
                    return Err(SdkError::invalid_argument(format!(
                        "{} is not an unused ABI integer argument register",
                        reg.name
                    )));
                }
                cfg.buffers.push((
                    reg.id,
                    ScratchBufferSpec {
                        name: "__materialize_output".to_owned(),
                        initial_bytes: Vec::new(),
                        size: size.get(),
                        uninitialized: true,
                    },
                ));
                (Some("__materialize_output"), Vec::new(), size.get(), None)
            }
        };
        cfg.buffers.sort_unstable_by_key(|(reg, _)| *reg);

        let entry = self.producer.address();
        let supplied_memory = &cfg.regions[supplied_start..];
        if let Some((out_start, out_len)) = fixed_output {
            let out_last = out_start + (out_len as u64 - 1);
            if supplied_memory.iter().any(|r| {
                r.bytes
                    .len()
                    .checked_sub(1)
                    .and_then(|last| r.start.checked_add(last as u64))
                    .is_some_and(|r_last| r.start <= out_last && r_last >= out_start)
            }) {
                return Err(SdkError::invalid_argument(
                    "output_span overlaps input memory region",
                ));
            }
        }
        let mut resolver = Resolver::new_with_fixed_output(&guest, supplied_memory, fixed_output);
        resolver.track_transfer_roles = track_transfer_roles;
        let body = resolver
            .resolve(entry)
            .map_err(SdkError::analysis)?
            .ok_or_else(|| SdkError::target(format!("no executable body at {:#x}", entry.pc)))?;
        let run = sandbox::evaluate_with_uninitialized_spans(
            &body.function,
            &body.provenance,
            entry,
            &cfg,
            &mut resolver,
            &uninit_spans,
        )
        .map_err(SdkError::analysis)?;
        if let Some(error) = resolver.mapping_error.take() {
            return Err(SdkError::invalid_argument(error));
        }
        let out_addr = match out_name {
            Some(name) => {
                run.state
                    .buffers
                    .get(name)
                    .ok_or_else(|| SdkError::analysis("missing materialization output buffer"))?
                    .addr
            }
            None => uninit_spans[0].0,
        };
        let placement = PlacementBinding::new(out_addr, expected_len, self.output_context, T::MACHINE)
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        Ok(finish(Materialization {
            image,
            producer: entry,
            placement,
            policy: self.policy,
            run,
        }))
    }
}

struct Materialization<'a> {
    image: &'a ir_image::AdmittedImage,
    producer: Address,
    placement: PlacementBinding,
    policy: SnapshotLiftPolicy,
    run: sandbox::SandboxResult<'a>,
}

impl Materialization<'_> {
    fn freeze<T: Target>(&self, stop: &str) -> Result<FrozenCode<T>, TransferError> {
        let bytes = self.run.state
            .read_fully_initialized_span(self.placement.base(), self.placement.len())
            .map_err(TransferError::IncompleteOutput)?;
        let snapshot = CodeSnapshot::new(self.placement, bytes, self.policy)
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let origin = SnapshotOrigin::from_trusted_sandbox_evaluation(
            &snapshot, self.image.digest(), self.producer, stop,
        )
        .map_err(SdkError::analysis)?;
        Ok(FrozenCode::single(snapshot, origin))
    }
}

/// A normal return, a limit and an unresolved call outside the output are
/// different failed handoffs. Retain the sandbox verdict, including its PC.
#[derive(Debug)]
pub enum TransferError {
    Setup(SdkError),
    UnexpectedStop(Verdict),
    IncompleteOutput(IncompleteInitialization),
    OpaqueStackPointer,
    InvalidReturnSlot(IncompleteInitialization),
    ReadOnlyReturnSlot { address: u64 },
}

impl From<SdkError> for TransferError {
    fn from(error: SdkError) -> Self {
        Self::Setup(error)
    }
}

impl std::fmt::Display for TransferError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Setup(e) => e.fmt(f),
            Self::UnexpectedStop(stop) => write!(f, "no transfer into the output: {stop:?}"),
            Self::IncompleteOutput(e) => write!(f, "incomplete materialized output: {e}"),
            Self::OpaqueStackPointer => f.write_str("transfer has no concrete stack pointer"),
            Self::InvalidReturnSlot(e) => write!(f, "unavailable transfer return slot: {e}"),
            Self::ReadOnlyReturnSlot { address } => write!(f, "read-only transfer return slot at {address:#x}"),
        }
    }
}

impl std::error::Error for TransferError {}

impl<K: CodeState> MaterializeBuilder<'_, Elf64, K> {
    /// Stop on the producer's actual jump or call into the output, **before**
    /// executing any emitted instruction. Unlike [`Self::run`], a return is
    /// not a handoff. The output must be fully initialized at that very exit.
    pub fn run_to_transfer(self) -> Result<MaterializedTransfer, TransferError> {
        let scratch = matches!(self.output, Some(OutputTarget::ScratchBuffer { .. }));
        self.evaluate(true, |out| {
            // The sandbox resolves external transfers before fetching at the
            // destination. Only an attributed native jump/call into our own
            // non-image window is a boundary; never accept an arbitrary
            // unmodeled callee, a corrupted RET or a synthetic fallthrough.
            let Verdict::UnmodeledCall { target, pc: Some(site) } = out.run.verdict else {
                return Err(TransferError::UnexpectedStop(out.run.verdict));
            };
            if target.context != out.placement.arch_context()
                || !out.placement.extent().contains_range(target.pc, 1)
                || !matches!(out.run.unmodeled_exit_role, Some(ExitRole::Taken | ExitRole::Call))
            {
                return Err(TransferError::UnexpectedStop(out.run.verdict));
            }
            // Fixed spans were checked before execution. Scratch addresses
            // are known only after the sandbox has laid out its buffers.
            if scratch {
                check_fixed_output_overlap(
                    out.image, out.producer, out.placement.base(), out.placement.len(),
                )
                .map_err(SdkError::invalid_argument)?;
            }
            let code = out.freeze("transfer")?;
            let state = out.run.state;
            let sp = state.registers.get(&X86Reg::RSP.id())
                .ok_or(TransferError::OpaqueStackPointer)?.low_u64();
            let slot = state.read_fully_initialized_span(sp, 8)
                .map_err(TransferError::InvalidReturnSlot)?;
            if state.memory.writable_span(sp, 8) != Some(true) {
                return Err(TransferError::ReadOnlyReturnSlot { address: sp });
            }
            // An invalidated flag can still have an old carrier in the
            // sandbox register bank. Never pin that stale value at entry.
            let registers = state.registers.into_iter()
                .filter(|(id, _)| {
                    X86Reg::from_id(*id).is_some()
                        && ir_workbench::eval_status::X86_LAYOUT.slot(*id)
                            .is_none_or(|slot| state.observations.valid(slot))
                })
                .map(|(id, value)| (id, WordInit::Fixed(value)))
                .collect();
            let slot = Region::absolute(
                sp, slot.into_iter().map(Byte::fixed).collect(), RegionKind::Ram,
            )
            .map_err(SdkError::analysis)?;
            Ok(MaterializedTransfer {
                code,
                site,
                entry: Elf64::MACHINE.pc(target.context, target.pc)
                    .map_err(|e| SdkError::target(e.to_string()))?,
                domain: EntryDomain { registers, regions: vec![slot], requires: None },
            })
        })?
    }
}

/// One sandbox handoff. Only the producer prefix was run; this is neither a
/// general theorem about the producer nor evidence of instruction publication.
///
/// ```compile_fail,E0277
/// use ir_sdk::frozen::MaterializedTransfer;
/// fn image(t: MaterializedTransfer) -> ir_image::AdmittedImage { t.into() }
/// ```
/// ```compile_fail,E0277
/// use ir_sdk::frozen::MaterializedTransfer;
/// fn prove(t: MaterializedTransfer) -> ir_workbench::claim::ProvedOnMachine { t.into() }
/// ```
/// ```compile_fail,E0277
/// use ir_sdk::frozen::MaterializedTransfer;
/// let _: MaterializedTransfer = serde_json::from_str("{}").unwrap();
/// ```
#[must_use]
#[derive(Debug)]
pub struct MaterializedTransfer {
    code: FrozenCode<Elf64>,
    site: Address,
    entry: ExecutionPc,
    domain: EntryDomain,
}

impl MaterializedTransfer {
    pub fn site(&self) -> Address {
        self.site
    }

    pub fn entry(&self) -> FrozenFuncRef<'_, Elf64> {
        FrozenFuncRef {
            code: &self.code, entry: self.entry,
            snapshot: self.code.snapshot(), origin: self.code.origin(),
        }
    }

    /// Check a proposed target against the observed destination and all
    /// emitted bytes. Keep the *producer's* origin, concrete registers and
    /// return slot, not the proposed snapshot's provenance. Any additional
    /// memory supplied by the caller remains an explicit input premise.
    pub fn bind(
        &self,
        snapshot: &CodeSnapshot,
        entry: Address,
    ) -> Result<PreservationBuilder<'_>, BindingError> {
        check_transfer(self.code.snapshot(), self.entry.address(), snapshot, entry)?;
        Ok(PreservationBuilder {
            domain: self.domain.clone(),
            ..self.entry().preservation()
        })
    }
}

impl<'a, T: X86Target, K: CodeState> MaterializeBuilder<'a, T, K> {
    /// Supply default x86 MXCSR controls (`0x1f80`) during producer execution.
    pub fn assume_default_mxcsr(mut self) -> Self {
        self.assume_default_mxcsr = true;
        self
    }
}

impl<'a, K: CodeState> MaterializeBuilder<'a, Gba, K> {
    /// Tag the materialized output snapshot as ARM (context 0).
    pub fn output_arm(mut self) -> Self {
        self.output_context = arch_common::registers::gba::ARM;
        self
    }

    /// Tag the materialized output snapshot as Thumb (context 1).
    pub fn output_thumb(mut self) -> Self {
        self.output_context = arch_common::registers::gba::THUMB;
        self
    }
}

impl<'a, K: CodeState> MaterializeBuilder<'a, N64, K> {
    /// Tag the materialized output snapshot as MIPS FR0 (context 0).
    pub fn output_fr0(mut self) -> Self {
        self.output_context = arch_common::registers::mips::MIPS;
        self
    }

    /// Tag the materialized output snapshot as MIPS FR1 (context 1).
    pub fn output_fr1(mut self) -> Self {
        self.output_context = arch_common::registers::mips::MIPS_FR1;
        self
    }
}

/// One detached region. The constructor checks these descriptors together;
/// mapping metadata never confers static-image or constant-folding authority.
#[derive(Clone, Debug)]
pub struct FrozenSpan {
    pub start: u64,
    pub kind: CodeSpanKind,
    pub permissions: MappingPermissions,
    pub bytes: Arc<[u8]>,
    pub mapping: Option<Mapping>,
}

impl FrozenSpan {
    pub fn text(start: u64, context: u32, bytes: impl Into<Arc<[u8]>>) -> Self {
        Self {
            start, kind: CodeSpanKind::Executable { context }, bytes: bytes.into(),
            permissions: MappingPermissions::RX, mapping: None,
        }
    }

    pub fn rodata(start: u64, bytes: impl Into<Arc<[u8]>>) -> Self {
        Self {
            start, kind: CodeSpanKind::ReadOnly, bytes: bytes.into(),
            permissions: MappingPermissions::R, mapping: None,
        }
    }
}

#[derive(Clone, Debug)]
enum FrozenSpans {
    Single(FrozenSpan),
    Sparse(Arc<SparseSnapshot>),
}

#[derive(Debug)]
struct SparseSnapshot {
    spans: Vec<FrozenSpan>,
    // Each additional executable has its own existing single-window proof
    // boundary. A jump across a hole must not silently extend that premise.
    additional: Vec<(CodeSnapshot, SnapshotOrigin)>,
}

/// Immutable sibling handle to a frozen dynamic code snapshot.
///
/// Intentionally does **not** implement [`CodeState`] and exposes no
/// `.image()`, `.as_admitted_image()`, or `Into<Program<T>>` conversion.
///
/// ```compile_fail,E0277
/// use ir_sdk::{Elf64, FrozenCode};
/// fn image(code: FrozenCode<Elf64>) -> ir_image::AdmittedImage { code.into() }
/// ```
/// ```compile_fail,E0277
/// use ir_sdk::{Elf64, FrozenCode};
/// fn proof(code: FrozenCode<Elf64>) -> ir_workbench::claim::ProvedOnMachine { code.into() }
/// ```
#[derive(Clone, Debug)]
pub struct FrozenCode<T: Target> {
    snapshot: CodeSnapshot,
    origin: SnapshotOrigin,
    spans: FrozenSpans,
    key: SnapshotKey,
    _target: PhantomData<T>,
}

impl<T: Target> FrozenCode<T> {
    fn single(snapshot: CodeSnapshot, origin: SnapshotOrigin) -> Self {
        let place = snapshot.placement();
        let span = FrozenSpan::text(place.base(), place.arch_context().0, snapshot.shared_bytes());
        Self {
            key: snapshot.key(), snapshot, origin, spans: FrozenSpans::Single(span), _target: PhantomData,
        }
    }

    /// Check sorted runtime ranges together. All executable regions use
    /// `T::MACHINE` and its lossless policy. Data is retained for inspection,
    /// never introduced into the trusted immutable-data view. The first
    /// executable is the default entry; `function_at` selects any executable.
    pub fn from_spans(spans: Vec<FrozenSpan>) -> Result<Self> {
        Self::checked_spans(spans, None)
    }

    #[cfg(feature = "live")]
    pub(crate) fn from_capture(
        capture: ir_protocol::CodeSnapshotCapture,
        cursor: ir_runtime::journal::Cursor,
    ) -> Result<Self> {
        let spans = capture.spans.into_iter().map(|span| FrozenSpan {
            start: span.mapping.span.start,
            kind: span.kind,
            permissions: span.mapping.permissions,
            mapping: Some(span.mapping),
            bytes: span.bytes.into(),
        }).collect();
        Self::checked_spans(spans, Some((cursor, capture.epoch, capture.coverage)))
    }

    fn checked_spans(
        spans: Vec<FrozenSpan>,
        observation: Option<(ir_runtime::journal::Cursor, ir_protocol::Epoch, ir_protocol::CoverageKind)>,
    ) -> Result<Self> {
        if spans.len() > ir_protocol::MAX_CODE_SPANS {
            return Err(SdkError::invalid_argument("too many frozen spans"));
        }
        let mut physical = Vec::new();
        let mut windows = Vec::new();
        let mut remaining = ir_protocol::MAX_SNAPSHOT_BYTES;
        for span in &spans {
            let len = span.bytes.len() as u64;
            remaining = remaining.checked_sub(len)
                .ok_or_else(|| SdkError::invalid_argument("frozen spans exceed capture byte limit"))?;
            if !span.kind.accepts(span.permissions) {
                return Err(SdkError::invalid_argument("wrong permissions for frozen span"));
            }
            if let Some(mapping) = span.mapping {
                if mapping.validate(T::MACHINE).is_err() || mapping.span.start != span.start
                    || mapping.span.len != len || mapping.permissions != span.permissions
                {
                    return Err(SdkError::invalid_argument("inconsistent frozen backing or permissions"));
                }
                physical.push((mapping.backing_incarnation_id, mapping.backing_offset, mapping.backing_offset + len));
            }
            if let CodeSpanKind::Executable { context } = span.kind {
                let placement = PlacementBinding::new(span.start, span.bytes.len(), ContextId(context), T::MACHINE)
                    .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
                let snapshot = CodeSnapshot::new(
                    placement, Arc::clone(&span.bytes), SnapshotLiftPolicy::default_for(T::MACHINE),
                ).map_err(|e| SdkError::invalid_argument(e.to_string()))?;
                windows.push((snapshot, span.mapping));
            }
        }
        physical.sort_unstable();
        if physical.windows(2).any(|p| p[0].0 == p[1].0 && p[0].2 > p[1].1) {
            return Err(SdkError::invalid_argument("frozen spans alias the same physical bytes"));
        }
        let mut text = windows.iter();
        let key = SnapshotKey::for_regions(T::MACHINE, spans.iter().map(|span| match span.kind {
            CodeSpanKind::Executable { .. } => SnapshotRegion::Executable(&text.next().expect("one window per executable").0),
            CodeSpanKind::ReadOnly => SnapshotRegion::ReadOnly { start: span.start, bytes: &span.bytes },
        })).map_err(|e| SdkError::invalid_argument(e.to_string()))?;
        let mut windows = windows.into_iter().map(|(snapshot, mapping)| {
            let origin = if let Some((cursor, epoch, coverage)) = observation {
                SnapshotOrigin::from_observation(&snapshot, CaptureProvenance {
                    cursor, epoch, coverage, bundle_key: key, window_key: snapshot.key(),
                    mapping: mapping.ok_or_else(|| SdkError::analysis("capture missing physical provenance"))?,
                }).map_err(SdkError::analysis)?
            } else {
                SnapshotOrigin::detached_bytes(&snapshot)
            };
            Ok((snapshot, origin))
        });
        let (snapshot, origin) = windows.next().expect("checked executable region")?;
        let additional = windows.collect::<Result<Vec<_>>>()?;
        Ok(Self {
            snapshot, origin, key, _target: PhantomData,
            spans: FrozenSpans::Sparse(Arc::new(SparseSnapshot { spans, additional })),
        })
    }

    /// Every retained region, including read-only bytes and backing metadata.
    pub fn spans(&self) -> &[FrozenSpan] {
        match &self.spans {
            FrozenSpans::Single(span) => std::slice::from_ref(span),
            FrozenSpans::Sparse(bundle) => &bundle.spans,
        }
    }

    /// Wrap caller-supplied detached bytes placed at `base` using the target's
    /// default execution context and lossless lift policy.
    ///
    /// Always records [`SnapshotOriginView::DetachedBytes`], never
    /// [`SnapshotOriginView::SandboxEvaluated`].
    pub fn from_bytes(base: u64, bytes: impl Into<Vec<u8>>) -> Result<Self> {
        Self::from_bytes_in_context(
            base,
            ContextId(0),
            bytes,
            SnapshotLiftPolicy::default_for(T::MACHINE),
        )
    }

    /// Wrap caller-supplied detached bytes with an explicit [`SnapshotLiftPolicy`].
    pub fn from_bytes_with_policy(
        base: u64,
        bytes: impl Into<Vec<u8>>,
        policy: SnapshotLiftPolicy,
    ) -> Result<Self> {
        Self::from_bytes_in_context(base, ContextId(0), bytes, policy)
    }

    fn from_bytes_in_context(
        base: u64,
        context: ContextId,
        bytes: impl Into<Vec<u8>>,
        policy: SnapshotLiftPolicy,
    ) -> Result<Self> {
        let bytes = bytes.into();
        let placement = PlacementBinding::new(base, bytes.len(), context, T::MACHINE)
            .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
        let snapshot = CodeSnapshot::new(placement, bytes, policy)
            .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
        let origin = SnapshotOrigin::detached_bytes(&snapshot);
        Ok(Self::single(snapshot, origin))
    }

    /// Borrow the first executable [`CodeSnapshot`].
    pub const fn snapshot(&self) -> &CodeSnapshot {
        &self.snapshot
    }

    /// Content key for the complete bundle, without session-local counters.
    /// Each selected fetch window retains its own original `snapshot().key()`.
    pub const fn key(&self) -> SnapshotKey {
        self.key
    }

    /// Concrete virtual placement binding.
    pub const fn placement(&self) -> PlacementBinding {
        self.snapshot.placement()
    }

    /// Exact frozen code bytes.
    pub fn bytes(&self) -> &[u8] {
        self.snapshot.bytes()
    }

    /// Sealed origin provenance (`SandboxEvaluated` or `DetachedBytes`).
    pub const fn origin(&self) -> &SnapshotOrigin {
        &self.origin
    }

    /// Bind and validate an [`ExecutionPc`] inside this frozen snapshot.
    pub fn function_at(&self, entry: ExecutionPc) -> Result<FrozenFuncRef<'_, T>> {
        let addr = entry.address();
        let checked = T::MACHINE
            .pc(addr.context, addr.pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        let (snapshot, origin) = match &self.spans {
            FrozenSpans::Sparse(bundle) if addr.pc > self.placement().extent().last_inclusive() => {
                let index = bundle.additional.partition_point(|(s, _)| s.placement().base() <= addr.pc);
                let Some((snapshot, origin)) = index.checked_sub(1).and_then(|i| bundle.additional.get(i)) else {
                    return Err(SdkError::target("entry outside executable spans"));
                };
                (snapshot, origin)
            }
            FrozenSpans::Single(_) | FrozenSpans::Sparse(_) => (&self.snapshot, &self.origin),
        };
        let placement = snapshot.placement();
        if checked.address().context != placement.arch_context() {
            return Err(SdkError::target(format!(
                "context {} does not match snapshot context {}",
                checked.address().context.0,
                placement.arch_context().0
            )));
        }
        if !placement.extent().contains_range(checked.address().pc, 1) {
            return Err(SdkError::target(format!(
                "entry {:#x} lies outside frozen snapshot [{:#x}, {:#x}]",
                checked.address().pc,
                placement.base(),
                placement.extent().last_inclusive()
            )));
        }
        Ok(FrozenFuncRef {
            code: self,
            snapshot,
            origin,
            entry: checked,
        })
    }

    /// Convenience handle at the snapshot's starting concrete address and context.
    pub fn entry_function(&self) -> Result<FrozenFuncRef<'_, T>> {
        let start = self.snapshot.placement().start_address();
        let pc = T::MACHINE
            .pc(start.context, start.pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        self.function_at(pc)
    }
}

impl<T: X86Target> FrozenCode<T> {
    /// Bind a canonical x86-64 virtual address inside this frozen snapshot.
    pub fn function(&self, pc: u64) -> Result<FrozenFuncRef<'_, T>> {
        let entry = T::MACHINE
            .pc(arch_common::registers::x86::LONG, pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        self.function_at(entry)
    }
}

impl FrozenCode<Gba> {
    /// Construct a detached ARM (context 0) GBA RAM snapshot.
    pub fn from_arm_bytes(base: u64, bytes: impl Into<Vec<u8>>) -> Result<Self> {
        Self::from_arm_bytes_with_policy(
            base,
            bytes,
            SnapshotLiftPolicy::default_for(Gba::MACHINE),
        )
    }

    /// Construct a detached ARM (context 0) GBA RAM snapshot with an explicit policy.
    pub fn from_arm_bytes_with_policy(
        base: u64,
        bytes: impl Into<Vec<u8>>,
        policy: SnapshotLiftPolicy,
    ) -> Result<Self> {
        Self::from_bytes_in_context(base, arch_common::registers::gba::ARM, bytes, policy)
    }

    /// Construct a detached Thumb (context 1) GBA RAM snapshot.
    pub fn from_thumb_bytes(base: u64, bytes: impl Into<Vec<u8>>) -> Result<Self> {
        Self::from_thumb_bytes_with_policy(
            base,
            bytes,
            SnapshotLiftPolicy::default_for(Gba::MACHINE),
        )
    }

    /// Construct a detached Thumb (context 1) GBA RAM snapshot with an explicit policy.
    pub fn from_thumb_bytes_with_policy(
        base: u64,
        bytes: impl Into<Vec<u8>>,
        policy: SnapshotLiftPolicy,
    ) -> Result<Self> {
        Self::from_bytes_in_context(base, arch_common::registers::gba::THUMB, bytes, policy)
    }

    /// Bind an ARM (context 0) entry inside this snapshot.
    pub fn arm_function(&self, pc: u64) -> Result<FrozenFuncRef<'_, Gba>> {
        let entry = MachineTarget::GBA
            .pc(arch_common::registers::gba::ARM, pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        self.function_at(entry)
    }

    /// Bind a Thumb (context 1) entry inside this snapshot.
    pub fn thumb_function(&self, pc: u64) -> Result<FrozenFuncRef<'_, Gba>> {
        let entry = MachineTarget::GBA
            .pc(arch_common::registers::gba::THUMB, pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        self.function_at(entry)
    }
}

impl FrozenCode<N64> {
    /// Construct a detached FR0 (context 0) N64 RDRAM snapshot.
    pub fn from_fr0_bytes(base: u64, bytes: impl Into<Vec<u8>>) -> Result<Self> {
        Self::from_fr0_bytes_with_policy(
            base,
            bytes,
            SnapshotLiftPolicy::default_for(N64::MACHINE),
        )
    }

    /// Construct a detached FR0 (context 0) N64 RDRAM snapshot with an explicit policy.
    pub fn from_fr0_bytes_with_policy(
        base: u64,
        bytes: impl Into<Vec<u8>>,
        policy: SnapshotLiftPolicy,
    ) -> Result<Self> {
        Self::from_bytes_in_context(base, arch_common::registers::mips::MIPS, bytes, policy)
    }

    /// Construct a detached FR1 (context 1) N64 RDRAM snapshot.
    pub fn from_fr1_bytes(base: u64, bytes: impl Into<Vec<u8>>) -> Result<Self> {
        Self::from_fr1_bytes_with_policy(
            base,
            bytes,
            SnapshotLiftPolicy::default_for(N64::MACHINE),
        )
    }

    /// Construct a detached FR1 (context 1) N64 RDRAM snapshot with an explicit policy.
    pub fn from_fr1_bytes_with_policy(
        base: u64,
        bytes: impl Into<Vec<u8>>,
        policy: SnapshotLiftPolicy,
    ) -> Result<Self> {
        Self::from_bytes_in_context(
            base,
            arch_common::registers::mips::MIPS_FR1,
            bytes,
            policy,
        )
    }

    /// Bind an FR0 (context 0) entry inside this snapshot.
    pub fn fr0_function(&self, pc: u64) -> Result<FrozenFuncRef<'_, N64>> {
        let entry = MachineTarget::MIPS_O32
            .pc(arch_common::registers::mips::MIPS, pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        self.function_at(entry)
    }

    /// Bind an FR1 (context 1) entry inside this snapshot.
    pub fn fr1_function(&self, pc: u64) -> Result<FrozenFuncRef<'_, N64>> {
        let entry = MachineTarget::MIPS_O32
            .pc(arch_common::registers::mips::MIPS_FR1, pc)
            .map_err(|e| SdkError::target(e.to_string()))?;
        self.function_at(entry)
    }
}

/// Borrowed handle to a function entry within a [`FrozenCode<T>`].
pub struct FrozenFuncRef<'a, T: Target> {
    code: &'a FrozenCode<T>,
    snapshot: &'a CodeSnapshot,
    origin: &'a SnapshotOrigin,
    entry: ExecutionPc,
}

impl<T: Target> Clone for FrozenFuncRef<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T: Target> Copy for FrozenFuncRef<'_, T> {}

impl<T: Target> std::fmt::Debug for FrozenFuncRef<'_, T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FrozenFuncRef")
            .field("target", &T::MACHINE.identity())
            .field("key", &self.snapshot.key())
            .field("entry", &self.entry.address())
            .finish()
    }
}

/// Bounded preservation of a mutable fetch window. No cache invalidation,
/// caller invariant or static machine authority is inferred.
///
/// ```compile_fail,E0277
/// use ir_sdk::frozen::PreservationEvidence;
/// fn promote(e: PreservationEvidence) -> ir_workbench::claim::ProvedOnMachine { e.into() }
/// ```
/// ```compile_fail,E0277
/// use ir_sdk::frozen::PreservationEvidence;
/// fn promote(e: PreservationEvidence) -> ir_image::AdmittedImage { e.into() }
/// ```
/// ```compile_fail,E0599
/// use ir_sdk::{FrozenFuncRef, N64};
/// fn stale_icache(f: FrozenFuncRef<'_, N64>) { let _ = f.preservation(); }
/// ```
#[must_use]
pub struct PreservationBuilder<'a> {
    func: FrozenFuncRef<'a, Elf64>,
    publication: Publication,
    domain: EntryDomain,
    limits: ExactLimits,
}

impl<'a> FrozenFuncRef<'a, Elf64> {
    /// Check a frozen entry independently of any producer. For a particular
    /// observed handoff use [`MaterializedTransfer::bind`] instead.
    pub fn preservation(&self) -> PreservationBuilder<'a> {
        PreservationBuilder {
            func: *self,
            publication: Publication::Undeclared,
            domain: EntryDomain::default(),
            limits: ExactLimits::default(),
        }
    }
}

impl PreservationBuilder<'_> {
    /// Assume serialized publication, coherent instruction fetch, flat
    /// identity-mapped data aliases and no concurrent writers.
    pub fn assume_coherent_fetch(mut self) -> Self {
        self.publication = Publication::CoherentIdentity;
        self
    }

    /// Fixed or symbolic input in the SysV architectural register bank.
    pub fn register(mut self, reg: X86Reg, init: WordInit) -> Result<Self, BindingError> {
        init.validate().map_err(BindingError::InvalidInput)?;
        if reg.width() != Some(init.width()) || self.domain.registers.contains_key(&reg.id()) {
            return Err(BindingError::InvalidInput(format!("wrong width or duplicate {reg:?}")));
        }
        self.domain.registers.insert(reg.id(), init);
        Ok(self)
    }

    /// Map an absolute physical region at a guest VA. Compatible writable
    /// aliases share the original RAM array, including aliases into code.
    /// Non-identity translations and device effects are not modeled.
    pub fn mapping(mut self, guest: u64, backing: Region) -> Result<Self, BindingError> {
        if backing.kind == RegionKind::MmioWrite {
            return Err(BindingError::PartialEffect);
        }
        if backing.absolute_base() != Ok(guest) {
            return Err(BindingError::AmbiguousAlias);
        }
        let fetch = self.func.snapshot.placement().extent();
        if backing.kind == RegionKind::ReadOnly
            && guest <= fetch.last_inclusive()
            && guest + (backing.span.len.get() - 1) >= fetch.start()
        {
            return Err(BindingError::AmbiguousAlias);
        }
        self.domain.regions.push(backing);
        Ok(self)
    }

    pub fn limits(mut self, limits: ExactLimits) -> Self {
        self.limits = limits;
        self
    }

    pub fn run(self) -> Result<PreservationEvidence, BindingError> {
        let subject = BoundSnapshot::from_snapshot(
            self.func.snapshot, self.func.address(), self.func.origin.clone(), self.publication,
        )?;
        Ok(subject.check(self.domain, self.limits))
    }
}

impl<'a, T: Target> FrozenFuncRef<'a, T> {
    /// Owning frozen code snapshot.
    pub const fn code(&self) -> &'a FrozenCode<T> {
        self.code
    }

    /// The selected fetch window and its provenance, not necessarily the
    /// bundle's first executable.
    pub const fn snapshot(&self) -> &'a CodeSnapshot { self.snapshot }
    pub const fn origin(&self) -> &'a SnapshotOrigin { self.origin }

    /// Validated execution PC including architectural context.
    pub const fn entry(&self) -> ExecutionPc {
        self.entry
    }

    /// Raw provenance address (`ContextId`, `pc`).
    pub const fn address(&self) -> Address {
        self.entry.address()
    }

    /// Raw virtual address without context metadata.
    pub const fn pc(&self) -> u64 {
        self.entry.address().pc
    }

    /// Disassemble forward from this entry strictly within the frozen span.
    ///
    /// Never zero-pads past the span end and fails closed on truncated
    /// instructions.
    pub fn disasm(&self) -> Result<DisasmListing> {
        let snap = self.snapshot;
        let placement = snap.placement();
        let extent = placement.extent();
        let lifter = trusted_lifter_for(snap);
        let isa = T::MACHINE.profile().isa();
        let mut cursor = self.address();
        let mut instructions = Vec::new();
        while extent.contains_range(cursor.pc, 1) {
            let unit = snap
                .decode_at(cursor, lifter.as_ref())
                .map_err(|e| SdkError::analysis(e.to_string()))?;
            let off = extent
                .offset_of(cursor.pc)
                .ok_or_else(|| SdkError::analysis("disassembly cursor left frozen extent"))?;
            let window = arch_common::Window {
                address: cursor,
                bytes: &snap.bytes()[off..off + unit.len],
            };
            let text = lifter
                .format_instruction(window)
                .map_or_else(|| format!("inst ({} bytes)", unit.len), |(_, t)| t);
            instructions.push(DisasmInst {
                pc: format!("{:#x}", cursor.pc),
                context: cursor.context.0,
                len: unit.len,
                bytes_hex: arch_common::hex_bytes(window.bytes),
                text,
                target: cursor == self.address(),
                delay_slot: isa == Isa::MipsO32 && unit.len == 8,
                l0_ops: None,
            });
            let Some(next_pc) = cursor.pc.checked_add(unit.len as u64) else {
                break;
            };
            if !extent.contains_range(next_pc, 1) {
                break;
            }
            cursor.pc = next_pc;
        }
        Ok(DisasmListing {
            revision_id: snap.key().to_hex(),
            patched: false,
            isa: isa.as_str().to_owned(),
            address: format!("{:#x}", self.pc()),
            context: self.address().context.0,
            sync: "frozen_snapshot",
            anchor: None,
            warning: None,
            truncated: false,
            unavailable_bytes: 0,
            instructions,
        })
    }

    /// Lift this frozen function with default discovery limits into a [`FrozenLift`].
    pub fn lift(&self) -> Result<FrozenLift> {
        self.lift_with_limits(Limits::default())
    }

    /// Lift this frozen function with explicit discovery limits.
    pub fn lift_with_limits(&self, limits: Limits) -> Result<FrozenLift> {
        let snap = self.snapshot;
        let lifter = trusted_lifter_for(snap);
        let discovered =
            ir_analysis::snapshot::discover_snapshot(snap, self.address(), limits, lifter.as_ref())
                .map_err(|e| SdkError::analysis(e.to_string()))?;
        Ok(FrozenLift {
            discovered,
            limits,
            origin: self.origin.clone(),
        })
    }

    /// Start building conditional property checks over this frozen function.
    pub fn check(&self) -> FrozenCheckBuilder<'a, T> {
        let policy = self.snapshot.policy();
        FrozenCheckBuilder {
            func: *self,
            queries: Vec::new(),
            ordinary_ram: false,
            private_stack: false,
            aligned_loads: policy.aligned_loads,
            default_mxcsr: policy.default_mxcsr,
            require_reachable: false,
            synthesize: false,
            limits: PathLimits::default(),
            replay_steps: None,
        }
    }

    /// Start building a conditional equivalence comparison against another
    /// frozen function of the same target `T`.
    pub fn compare<'b>(&self, other: FrozenFuncRef<'b, T>) -> FrozenCompareBuilder<'a, 'b, T> {
        FrozenCompareBuilder {
            left: *self,
            right: other,
            observe: CompareObserve::Return,
            registers: BTreeSet::new(),
            zero_extend: BTreeMap::new(),
            private_stack: None,
            max_blocks: None,
            limits: RamLimits::default(),
        }
    }

    /// Start building a conditional equivalence comparison against a static
    /// reference function from a [`Code<T, K>`].
    pub fn compare_against_program<'b, K: CodeState>(
        &self,
        other: FuncRef<'b, T, K>,
    ) -> FrozenProgramCompareBuilder<'a, 'b, T, K> {
        FrozenProgramCompareBuilder {
            left: *self,
            right: other,
            observe: CompareObserve::Return,
            registers: BTreeSet::new(),
            zero_extend: BTreeMap::new(),
            private_stack: None,
            max_blocks: None,
            limits: RamLimits::default(),
        }
    }
}

/// Lifted representation of a function inside a frozen code snapshot.
///
/// Unresolved indirect transfers (`DiagnosticKind::ResidualIndirect`) may still
/// be present in the discovery graph until [`FrozenFuncRef::check`] evaluates
/// control closure.
pub struct FrozenLift {
    discovered: SnapshotDiscovery,
    limits: Limits,
    origin: SnapshotOrigin,
}

impl FrozenLift {
    /// Underlying [`SnapshotDiscovery`].
    pub const fn discovery_result(&self) -> &SnapshotDiscovery {
        &self.discovered
    }

    /// Snapshot-local [`Discovery`] graph.
    pub const fn discovery(&self) -> &Discovery {
        self.discovered.discovery()
    }

    /// Underlying [`CodeSnapshot`].
    pub const fn snapshot(&self) -> &CodeSnapshot {
        self.discovered.snapshot()
    }

    /// Deterministic [`SnapshotKey`].
    pub const fn key(&self) -> SnapshotKey {
        self.discovered.snapshot().key()
    }

    /// Sealed [`SnapshotOrigin`].
    pub const fn origin(&self) -> &SnapshotOrigin {
        &self.origin
    }

    /// Decoded entry address.
    pub const fn entry(&self) -> Address {
        self.discovered.entry()
    }

    /// Decoded L1 [`Function`].
    pub fn function(&self) -> &Function {
        self.discovered.body().function()
    }

    /// Source byte provenance table.
    pub fn provenance(&self) -> &Provenance {
        self.discovered.body().provenance()
    }

    /// Build a structured [`IrListing`] for this lifted frozen function.
    pub fn ir_listing(&self) -> IrListing {
        let f = self.function();
        let entry = self.entry();
        let inst_count = f.blocks.iter().map(|b| b.insts.len()).sum();
        IrListing {
            name: format!("frozen_{:#x}", entry.pc),
            entry: format!("{:#x}/ctx{}", entry.pc, entry.context.0),
            discipline: "FrozenSnapshot".to_owned(),
            text: f.to_string(),
            block_count: f.blocks.len(),
            inst_count,
        }
    }

    /// Build a [`CfgSummary`] for this lifted frozen function.
    pub fn cfg_summary(&self) -> CfgSummary {
        let f = self.function();
        let mut blocks = Vec::with_capacity(f.blocks.len());
        let mut edge_count = 0usize;
        for (idx, bb) in f.blocks.iter().enumerate() {
            let successors: Vec<u32> = bb.term.edges().map(|edge| edge.block.0).collect();
            edge_count += successors.len();
            blocks.push(CfgBlockSummary {
                id: idx as u32,
                inst_count: bb.insts.len(),
                terminator: bb.term.to_string(),
                successors,
            });
        }
        CfgSummary {
            name: format!("frozen_{:#x}", self.entry().pc),
            entry_block: 0,
            block_count: blocks.len(),
            edge_count,
            blocks,
        }
    }

    fn pseudo_input(&self) -> PseudoInput<'_> {
        PseudoInput {
            request: DecompRequest::Frozen(self.discovery_result()),
            name: format!("frozen_{:#x}", self.entry().pc),
            discovery: self.discovery(),
            limits: self.limits,
            image: DossierImage {
                origin: "ir-sdk-frozen",
                digest: None,
                mappings: &[],
                readonly: self.snapshot().readonly_spans(),
                readonly_contract: ReadonlyContract::Supplied,
                placement: ir_index::ImagePlacement::Unmapped,
            },
        }
    }

    /// Render pseudo-C using the snapshot's explicitly empty immutable-data view.
    pub fn pseudo_listing(&self, style: PseudoStyle) -> Result<PseudoListing> {
        self.pseudo_input().listing(style)
    }

    /// Return a verified AST bound to this snapshot key, never a static image or index.
    pub fn decompile(&self, style: PseudoStyle) -> Result<DecompFunc> {
        self.pseudo_input().decompile(style)
    }
}

#[derive(Clone, Debug)]
enum FrozenQuerySpec {
    Reach {
        block: String,
    },
    Bounds {
        block: String,
        operand: String,
    },
    Assert {
        block: String,
        formula: String,
    },
    DependsOn {
        block: String,
        operand: String,
        input: String,
    },
    Sink {
        selector: String,
    },
}

/// Report returned by [`FrozenCheckBuilder::run`].
pub struct FrozenCheckReport {
    outcome: claim::Outcome,
    results: Vec<FrozenCheckResult>,
    solver_calls: usize,
    solver_ticks: u64,
}

impl FrozenCheckReport {
    pub const fn outcome(&self) -> claim::Outcome {
        self.outcome
    }

    pub fn results(&self) -> &[FrozenCheckResult] {
        &self.results
    }

    pub fn into_results(self) -> Vec<FrozenCheckResult> {
        self.results
    }

    pub const fn solver_calls(&self) -> usize {
        self.solver_calls
    }

    pub const fn solver_ticks(&self) -> u64 {
        self.solver_ticks
    }
}

/// Conditional property check builder over a [`FrozenFuncRef<'a, T>`].
///
/// Intentionally exposes no `.with_receipts(...)` method and always produces
/// [`FrozenDecision`] (never `ProvedOnMachine`).
pub struct FrozenCheckBuilder<'a, T: Target> {
    func: FrozenFuncRef<'a, T>,
    queries: Vec<FrozenQuerySpec>,
    ordinary_ram: bool,
    private_stack: bool,
    aligned_loads: bool,
    default_mxcsr: bool,
    require_reachable: bool,
    synthesize: bool,
    limits: PathLimits,
    replay_steps: Option<usize>,
}

impl<'a, T: Target> FrozenCheckBuilder<'a, T> {
    /// Queue a block or `return` reachability query.
    pub fn reach(mut self, block: impl Into<String>) -> Self {
        self.queries.push(FrozenQuerySpec::Reach {
            block: block.into(),
        });
        self
    }

    /// Queue a bounds query using an explicit operand string (`%N` or `regN`).
    pub fn bounds(mut self, block: impl Into<String>, operand: impl Into<String>) -> Self {
        self.queries.push(FrozenQuerySpec::Bounds {
            block: block.into(),
            operand: operand.into(),
        });
        self
    }

    /// Queue a bounds query for a target-scoped architectural register `reg`.
    pub fn bounds_reg(mut self, block: impl Into<String>, reg: T::Reg) -> Self {
        self.queries.push(FrozenQuerySpec::Bounds {
            block: block.into(),
            operand: format!("reg{}", reg.id().0),
        });
        self
    }

    /// Queue an assertion formula at `block`.
    pub fn assert(mut self, block: impl Into<String>, formula: impl Into<String>) -> Self {
        self.queries.push(FrozenQuerySpec::Assert {
            block: block.into(),
            formula: formula.into(),
        });
        self
    }

    /// Queue a dependence query for `operand` with respect to `input`.
    pub fn depends_on(
        mut self,
        block: impl Into<String>,
        operand: impl Into<String>,
        input: impl Into<String>,
    ) -> Self {
        self.queries.push(FrozenQuerySpec::DependsOn {
            block: block.into(),
            operand: operand.into(),
            input: input.into(),
        });
        self
    }

    /// Queue a dependence query for target-scoped architectural register `reg`.
    pub fn depends_on_reg(
        mut self,
        block: impl Into<String>,
        reg: T::Reg,
        input: impl Into<String>,
    ) -> Self {
        self.queries.push(FrozenQuerySpec::DependsOn {
            block: block.into(),
            operand: format!("reg{}", reg.id().0),
            input: input.into(),
        });
        self
    }

    /// Queue a sink inventory query (`trap`, `device`, `indirect`, or `block:bbN`).
    pub fn sink(mut self, selector: impl Into<String>) -> Self {
        self.queries.push(FrozenQuerySpec::Sink {
            selector: selector.into(),
        });
        self
    }

    /// Model ordinary flat byte RAM for dynamic loads and stores.
    pub fn ordinary_ram(mut self) -> Self {
        self.ordinary_ram = true;
        self
    }

    /// Assume private ABI stack locals (`AbiPrivateLocals`).
    pub fn private_stack(mut self) -> Self {
        self.private_stack = true;
        self
    }

    /// Require a concretely replayed witness reaching the queried site.
    pub fn require_reachable(mut self) -> Self {
        self.require_reachable = true;
        self
    }

    /// Enable checked recurrence invariant synthesis on residual loops.
    pub fn synthesize(mut self) -> Self {
        self.synthesize = true;
        self
    }

    /// Override solver and projection resource limits.
    pub fn limits(mut self, limits: PathLimits) -> Self {
        self.limits = limits;
        self
    }

    /// Override the concrete replay step limit.
    pub fn replay_steps(mut self, steps: usize) -> Self {
        self.replay_steps = Some(steps);
        self
    }

    /// Execute all queued queries against this frozen snapshot.
    pub fn run(self) -> Result<FrozenCheckReport> {
        if self.queries.is_empty() {
            return Err(SdkError::invalid_argument(
                "FrozenCheckBuilder requires at least one query",
            ));
        }
        let parsed: Vec<claim::CheckQuery<'_>> = self
            .queries
            .iter()
            .map(|spec| match spec {
                FrozenQuerySpec::Reach { block } => claim::CheckKind::Reach.parse(None, block),
                FrozenQuerySpec::Bounds { block, operand } => {
                    claim::CheckKind::Bounds.parse(Some(block), operand)
                }
                FrozenQuerySpec::Assert { block, formula } => {
                    claim::CheckKind::Assert.parse(Some(block), formula)
                }
                FrozenQuerySpec::DependsOn {
                    block,
                    operand,
                    input,
                } => {
                    if block.contains(':') {
                        return Err("expected a single block selector".to_owned());
                    }
                    Ok(claim::CheckQuery::DependsOn {
                        block,
                        operand,
                        input,
                    })
                }
                FrozenQuerySpec::Sink { selector } => claim::CheckKind::Sink.parse(None, selector),
            })
            .collect::<std::result::Result<Vec<_>, String>>()
            .map_err(SdkError::invalid_argument)?;

        let base_snap = self.func.snapshot;
        let opts = FrozenSubjectOptions {
            ordinary_ram: self.ordinary_ram,
            private_stack: self.private_stack,
            aligned_loads: self.aligned_loads,
            default_mxcsr: self.default_mxcsr,
        };
        let subject = if parsed.iter().any(claim::CheckQuery::observes_registers)
            && base_snap.policy().commits == ir_core::observation::CommitPoint::Exit
        {
            let term_policy = base_snap
                .policy()
                .with_commits(ir_core::observation::CommitPoint::Terminator);
            let term_snap =
                CodeSnapshot::new(base_snap.placement(), base_snap.shared_bytes(), term_policy)
                    .map_err(|e| SdkError::analysis(e.to_string()))?;
            let origin = self.func.origin
                .for_policy_re_lift(base_snap, &term_snap)
                .map_err(SdkError::analysis)?;
            FrozenSubject::from_snapshot(&term_snap, self.func.address(), origin, opts)
                .map_err(SdkError::analysis)?
        } else {
            FrozenSubject::from_snapshot(
                base_snap,
                self.func.address(),
                self.func.origin.clone(),
                opts,
            )
            .map_err(SdkError::analysis)?
        };
        let budget = SolverBudget::new(self.limits.max_calls, self.limits.max_ticks);
        let qlimits = claim::QueryLimits {
            limits: self.limits,
            budget: Some(&budget),
            replay_steps: self.replay_steps,
            require_reachable: self.require_reachable,
            synthesize: self.synthesize,
            smt_witness_only: false,
            ranges: &[],
        };
        let mut outcome = claim::Outcome::Holds;
        let mut results = Vec::with_capacity(parsed.len());
        for query in &parsed {
            let res = claim::snapshot::check_snapshot(&subject, query, qlimits)
                .map_err(SdkError::analysis)?;
            outcome = outcome.max(res.outcome());
            results.push(res);
        }
        let (solver_calls, solver_ticks) = budget.work();
        Ok(FrozenCheckReport {
            outcome,
            results,
            solver_calls,
            solver_ticks,
        })
    }

    /// Execute exactly one queued query and return its sealed [`FrozenCheckResult`].
    pub fn run_one(self) -> Result<FrozenCheckResult> {
        if self.queries.len() != 1 {
            return Err(SdkError::invalid_argument(format!(
                "run_one expects exactly 1 query, got {}",
                self.queries.len()
            )));
        }
        let mut results = self.run()?.into_results();
        results
            .pop()
            .ok_or_else(|| SdkError::analysis("frozen check returned no result"))
    }
}

fn observe_mode(mode: CompareObserve) -> Observe {
    match mode {
        CompareObserve::Return => Observe::Return,
        CompareObserve::Events => Observe::Events,
        CompareObserve::Ram => Observe::Ram,
    }
}

/// Conditional equivalence builder comparing two [`FrozenFuncRef`]s of target `T`.
pub struct FrozenCompareBuilder<'a, 'b, T: Target> {
    left: FrozenFuncRef<'a, T>,
    right: FrozenFuncRef<'b, T>,
    observe: CompareObserve,
    registers: BTreeSet<RegId>,
    zero_extend: BTreeMap<RegId, u16>,
    private_stack: Option<(RegId, StackLayout)>,
    max_blocks: Option<usize>,
    limits: RamLimits,
}

impl<'a, 'b, T: Target> FrozenCompareBuilder<'a, 'b, T> {
    pub fn observe_ram(mut self) -> Self {
        self.observe = CompareObserve::Ram;
        self
    }

    pub fn observe_events(mut self) -> Self {
        self.observe = CompareObserve::Events;
        self
    }

    pub fn register(mut self, reg: T::Reg) -> Self {
        self.registers.insert(reg.id());
        self
    }

    pub fn zero_extend(mut self, reg: T::Reg, bits: u16) -> Self {
        self.zero_extend.insert(reg.id(), bits);
        self
    }

    pub fn private_stack(mut self, sp: T::Reg, layout: StackLayout) -> Self {
        self.private_stack = Some((sp.id(), layout));
        self
    }

    pub fn max_blocks(mut self, max_blocks: usize) -> Self {
        self.max_blocks = Some(max_blocks);
        self
    }

    pub fn limits(mut self, limits: RamLimits) -> Self {
        self.limits = limits;
        self
    }

    pub fn run(self) -> Result<FrozenCompareVerdict> {
        let max_blocks = self.max_blocks.unwrap_or(self.limits.max_blocks);
        if !(1..=256).contains(&max_blocks) {
            return Err(SdkError::invalid_argument(
                "max_blocks must be in 1..=256 for a relational comparison",
            ));
        }
        let limits = RamLimits {
            max_blocks,
            ..self.limits
        };
        let left_opts = FrozenSubjectOptions {
            ordinary_ram: true,
            private_stack: self.private_stack.is_some(),
            aligned_loads: self.left.snapshot.policy().aligned_loads,
            default_mxcsr: self.left.snapshot.policy().default_mxcsr,
        };
        let right_opts = FrozenSubjectOptions {
            ordinary_ram: true,
            private_stack: self.private_stack.is_some(),
            aligned_loads: self.right.snapshot.policy().aligned_loads,
            default_mxcsr: self.right.snapshot.policy().default_mxcsr,
        };
        let left_subj = FrozenSubject::from_snapshot(
            self.left.snapshot,
            self.left.address(),
            self.left.origin.clone(),
            left_opts,
        )
        .map_err(SdkError::analysis)?;
        let right_subj = FrozenSubject::from_snapshot(
            self.right.snapshot,
            self.right.address(),
            self.right.origin.clone(),
            right_opts,
        )
        .map_err(SdkError::analysis)?;
        let ps = self.private_stack.map(|(sp, layout)| PrivateStack {
            sp,
            frame: layout.frame_bytes,
            alignment: layout.alignment,
        });
        let residue = self
            .private_stack
            .map_or(0, |(_, layout)| layout.entry_residue);
        let (verdict, _) = claim::snapshot::compare_snapshot(
            &left_subj,
            claim::snapshot::SnapshotCompareTarget::Snapshot(&right_subj),
            claim::snapshot::SnapshotCompareOptions {
                registers: self.registers,
                observe: observe_mode(self.observe),
                private_stack: ps,
                entry_stack_residue: residue,
                zero_extend: self.zero_extend,
                limits,
            },
        )
        .map_err(SdkError::analysis)?;
        Ok(verdict)
    }
}

/// Conditional equivalence builder comparing a [`FrozenFuncRef`] against a
/// static reference [`FuncRef`] from a [`Code<T, K>`].
pub struct FrozenProgramCompareBuilder<'a, 'b, T: Target, K: CodeState> {
    left: FrozenFuncRef<'a, T>,
    right: FuncRef<'b, T, K>,
    observe: CompareObserve,
    registers: BTreeSet<RegId>,
    zero_extend: BTreeMap<RegId, u16>,
    private_stack: Option<(RegId, StackLayout)>,
    max_blocks: Option<usize>,
    limits: RamLimits,
}

impl<'a, 'b, T: Target, K: CodeState> FrozenProgramCompareBuilder<'a, 'b, T, K> {
    pub fn observe_ram(mut self) -> Self {
        self.observe = CompareObserve::Ram;
        self
    }

    pub fn observe_events(mut self) -> Self {
        self.observe = CompareObserve::Events;
        self
    }

    pub fn register(mut self, reg: T::Reg) -> Self {
        self.registers.insert(reg.id());
        self
    }

    pub fn zero_extend(mut self, reg: T::Reg, bits: u16) -> Self {
        self.zero_extend.insert(reg.id(), bits);
        self
    }

    pub fn private_stack(mut self, sp: T::Reg, layout: StackLayout) -> Self {
        self.private_stack = Some((sp.id(), layout));
        self
    }

    pub fn max_blocks(mut self, max_blocks: usize) -> Self {
        self.max_blocks = Some(max_blocks);
        self
    }

    pub fn limits(mut self, limits: RamLimits) -> Self {
        self.limits = limits;
        self
    }

    pub fn run(self) -> Result<FrozenCompareVerdict> {
        let max_blocks = self.max_blocks.unwrap_or(self.limits.max_blocks);
        if !(1..=256).contains(&max_blocks) {
            return Err(SdkError::invalid_argument(
                "max_blocks must be in 1..=256 for a relational comparison",
            ));
        }
        let limits = RamLimits {
            max_blocks,
            ..self.limits
        };
        let left_policy = self.left.snapshot.policy();
        let left_subj = FrozenSubject::from_snapshot(
            self.left.snapshot,
            self.left.address(),
            self.left.origin.clone(),
            FrozenSubjectOptions {
                ordinary_ram: true,
                private_stack: self.private_stack.is_some(),
                aligned_loads: left_policy.aligned_loads,
                default_mxcsr: left_policy.default_mxcsr,
            },
        )
        .map_err(SdkError::analysis)?;
        let right_img = self.right.code().image();
        let right_mem = claim::MachineMemory::new(right_img, None).map_err(SdkError::workspace)?;
        let mut req = claim::MachinePreparation::new(&right_mem, self.right.address());
        req.ordinary_ram = true;
        req.private_stack = self.private_stack.is_some();
        req.include_exceptions = left_policy.include_exceptions;
        req.mxcsr = left_policy.default_mxcsr;
        req.aligned = left_policy.aligned_loads;
        let right_subj = claim::prepare_machine(right_img, req)
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let ps = self.private_stack.map(|(sp, layout)| PrivateStack {
            sp,
            frame: layout.frame_bytes,
            alignment: layout.alignment,
        });
        let residue = self
            .private_stack
            .map_or(0, |(_, layout)| layout.entry_residue);
        let (verdict, _) = claim::snapshot::compare_snapshot(
            &left_subj,
            claim::snapshot::SnapshotCompareTarget::Machine(&right_subj),
            claim::snapshot::SnapshotCompareOptions {
                registers: self.registers,
                observe: observe_mode(self.observe),
                private_stack: ps,
                entry_stack_residue: residue,
                zero_extend: self.zero_extend,
                limits,
            },
        )
        .map_err(SdkError::analysis)?;
        Ok(verdict)
    }
}
