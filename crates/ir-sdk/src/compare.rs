//! Sealed relational equivalence comparison and pinned-RAM verification over [`FuncRef`].
//!
//! Ordinary behavioral comparisons delegate to [`ir_workbench::claim::compare_sealed`].
//! Pinned-RAM (`ram` / `init_reg`) and call-site-axiom comparisons delegate to
//! [`ir_workbench::claim::compare_pinned_sealed`], keeping `RegionKind::Ram` for
//! final-RAM equivalence and `RegionKind::ObservedRam` for axiom-backed traces.
//!
//! Receipt-backed comparisons are restricted at compile time to unmodified
//! [`Base`] programs (never patched [`Revision`](crate::program::Revision) values),
//! and `canonical_inputs` combined with receipts is restricted to SysV [`Elf64`].

use std::{
    collections::{BTreeMap, BTreeSet},
    marker::PhantomData,
};

use arch_common::target::MachineTarget;
use ir_core::{ast::RegId, observation::CommitPoint};
use ir_image::{AdmissionPolicy, ImageSource, Placement, PlacementRequest, admit};
use ir_index::GuestDataAddr;
use ir_sat::{
    compare::{self, Contract, Side, Table},
    equiv::{PrivateStack, RamLimits},
    receipt::RamHost,
    spec::SiteAxiomPlan,
};
use serde_json::Value;

use crate::{
    error::{Result, SdkError},
    options::{ByteLen, GuestSpan, StackLayout},
    program::{Base, CodeState},
    target::{Elf64, Register, Target, X86Reg, X86Target},
    view::FuncRef,
};

pub use ir_sat::compare::{CompareStats, Observe, ProjectionCounts, ProjectionTelemetry};
/// Agreement on independently checked properties is not relational equivalence.
pub use ir_workbench::claim::{Comparison, PropertySummary, compare_properties};
pub use ir_workbench::claim::{
    AxiomSubject, ClosedEquivalence, CompareBlocker, CompareExpectationError,
    ComparisonContract, ComparisonPremise, ConditionalEquivalence, EquivalenceRef,
    PinnedComparisonMetadata, PinnedComparisonOptions, PinnedComparisonResult, PinnedStackSpec,
    PreparedPinnedComparison, RelationalProofKind, RelationalVerdict as CompareVerdict,
    ReplayedDifference, SubjectScope, build_pinned_comparison, callee_saved_gprs,
    compare_pinned_sealed, compare_prepared_pinned, compare_sealed, compare_spec_sealed,
    compare_spec_sealed_with_diagnostics, contract_for_prepared_pinned, expected_pinned_contract,
    prepare_pinned_comparison,
};

/// Which side of a comparison an option targets.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompareSide {
    /// Left-hand function handle (the receiver of `FuncRef::compare`).
    Left,
    /// Right-hand function handle (the argument to `FuncRef::compare`).
    Right,
}

/// Output observation mode for behavioral relational comparisons.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CompareObserve {
    /// Compare exit kind, trap reason, target, return values, and selected registers.
    #[default]
    Return,
    /// Also compare ordered host events and snapshots (ordinary mode only).
    Events,
    /// Also compare final public RAM bytes (or all pinned `ram` spans in pinned mode).
    Ram,
}

/// Result of running a [`CompareRequest`], pairing the sealed verdict with
/// non-authoritative projection telemetry and diagnostics.
#[derive(Debug)]
pub struct CompareOutcome {
    verdict: CompareVerdict,
    stats: CompareStats,
    axiom_descriptions: Vec<Value>,
    pinned_metadata: Option<PinnedComparisonMetadata>,
}

impl CompareOutcome {
    /// Borrow the sealed relational verdict.
    pub fn verdict(&self) -> &CompareVerdict { &self.verdict }

    /// Consume the outcome and return its sealed relational verdict.
    pub fn into_verdict(self) -> CompareVerdict { self.verdict }

    /// Non-authoritative receipt-projection telemetry collected during comparison.
    pub fn telemetry(&self) -> &ProjectionTelemetry { &self.stats.projection_telemetry }

    /// Raw engine statistics (whole reads, affine rewrites, gate count, telemetry).
    pub fn stats(&self) -> &CompareStats { &self.stats }

    /// Descriptive metadata for bound call-site axioms, when present.
    pub fn axiom_descriptions(&self) -> &[Value] { &self.axiom_descriptions }

    /// Contract summary metadata produced in pinned-RAM or axiom-backed mode.
    pub fn pinned_metadata(&self) -> Option<&PinnedComparisonMetadata> { self.pinned_metadata.as_ref() }
}

/// Typed ordinary relational comparison builder connecting two [`FuncRef`]s of the same target `T`.
pub struct CompareRequest<'a, 'b, 'w, T: Target, K: CodeState, R: CodeState> {
    left: FuncRef<'a, T, K>,
    right: FuncRef<'b, T, R>,
    observe: CompareObserve,
    registers: BTreeSet<RegId>,
    observe_callee_saved_gprs: bool,
    zero_extend: BTreeMap<RegId, u16>,
    private_stack: Option<(RegId, StackLayout)>,
    left_table: Option<GuestSpan>,
    right_table: Option<GuestSpan>,
    canonical_inputs: bool,
    assume_default_mxcsr: bool,
    force_original: bool,
    limits: RamLimits,
    max_blocks_override: Option<usize>,
    left_receipts: Option<&'w ir_workbench::claim::receipts::Session<'w>>,
    right_receipts: Option<&'w ir_workbench::claim::receipts::Session<'w>>,
    _state: PhantomData<&'w ()>,
}

/// Typed pinned-RAM / call-site-axiom comparison builder for two unmodified
/// x86-64 SysV [`Elf64`] [`Base`] functions.
///
/// Pinned RAM observation ([`Self::observe_mapped_ram`]) compares only the
/// explicitly mapped [`.ram(...)`](Self::ram) spans and does **not** implicitly
/// include `rax`. Pass `.register(X86Reg::RAX)` explicitly to compare return
/// values alongside mapped RAM.
pub struct PinnedCompareRequest<'a, 'b> {
    left: FuncRef<'a, Elf64, Base>,
    right: FuncRef<'b, Elf64, Base>,
    observe_mapped_ram: bool,
    registers: BTreeSet<RegId>,
    private_stack: Option<(RegId, StackLayout)>,
    assume_default_mxcsr: bool,
    max_blocks: Option<usize>,
    max_bytes: Option<ByteLen>,
    init_regs: Vec<(RegId, u64)>,
    ram_spans: Vec<GuestSpan>,
    left_axioms: Option<std::sync::Arc<SiteAxiomPlan>>,
    right_axioms: Option<std::sync::Arc<SiteAxiomPlan>>,
}

/// Authenticated, pre-built pinned comparison ready to inspect its expected
/// [`ComparisonContract`] before executing the solver.
pub struct PreparedPinned {
    left: AxiomSubject,
    right: AxiomSubject,
    prepared: PreparedPinnedComparison,
    r_plan: Option<std::sync::Arc<SiteAxiomPlan>>,
    expected: ComparisonContract,
}

impl PreparedPinned {
    /// Borrow the exact [`ComparisonContract`] derived from authenticated inputs
    /// before solving.
    pub fn expected_contract(&self) -> &ComparisonContract {
        &self.expected
    }

    /// Borrow the non-authoritative pinned comparison metadata built during preparation.
    pub fn metadata(&self) -> &PinnedComparisonMetadata {
        &self.prepared.metadata
    }

    /// Execute the prepared comparison without re-admitting, cloning either image,
    /// or re-authenticating unchanged site axiom plans.
    pub fn run(self) -> Result<CompareOutcome> {
        let (verdict, axiom_descriptions, _) = compare_prepared_pinned(
            &self.left,
            &self.right,
            &self.prepared,
            self.r_plan,
        )
        .map_err(SdkError::analysis)?;
        Ok(CompareOutcome {
            verdict,
            stats: CompareStats::default(),
            axiom_descriptions,
            pinned_metadata: Some(self.prepared.metadata),
        })
    }
}

impl<'a, T: Target, K: CodeState> FuncRef<'a, T, K> {
    /// Start building a sealed relational equivalence comparison against `other`.
    pub fn compare<'b, R: CodeState>(&self, other: FuncRef<'b, T, R>) -> CompareRequest<'a, 'b, 'a, T, K, R> {
        CompareRequest {
            left: *self,
            right: other,
            observe: CompareObserve::Return,
            registers: BTreeSet::new(),
            observe_callee_saved_gprs: false,
            zero_extend: BTreeMap::new(),
            private_stack: None,
            left_table: None,
            right_table: None,
            canonical_inputs: false,
            assume_default_mxcsr: false,
            force_original: false,
            limits: RamLimits::default(),
            max_blocks_override: None,
            left_receipts: None,
            right_receipts: None,
            _state: PhantomData,
        }
    }
}

impl<'a> FuncRef<'a, Elf64, Base> {
    /// Start building a pinned-RAM or call-site-axiom comparison against another
    /// unmodified x86-64 SysV [`Elf64`] [`Base`] function.
    ///
    /// Note: [`PinnedCompareRequest::observe_mapped_ram`] observes only the
    /// mapped RAM spans and does **not** implicitly include `rax`. Add
    /// `.register(X86Reg::RAX)` explicitly to compare return values as well.
    pub fn compare_pinned<'b>(
        self,
        right: FuncRef<'b, Elf64, Base>,
    ) -> PinnedCompareRequest<'a, 'b> {
        PinnedCompareRequest {
            left: self,
            right,
            observe_mapped_ram: false,
            registers: BTreeSet::new(),
            private_stack: None,
            assume_default_mxcsr: false,
            max_blocks: None,
            max_bytes: None,
            init_regs: Vec::new(),
            ram_spans: Vec::new(),
            left_axioms: None,
            right_axioms: None,
        }
    }
}

impl<'a, 'b> PinnedCompareRequest<'a, 'b> {
    /// Compare final bytes of every explicitly mapped `.ram(...)` span.
    ///
    /// Does **not** implicitly observe `rax`; pass `.register(X86Reg::RAX)`
    /// explicitly when return-value equivalence is also desired.
    pub fn observe_mapped_ram(mut self) -> Self {
        self.observe_mapped_ram = true;
        self
    }

    /// Add an explicit output register to compare on exit (usable alongside
    /// [`Self::observe_mapped_ram`]).
    pub fn register(mut self, reg: X86Reg) -> Self {
        self.registers.insert(reg.id());
        self
    }

    /// Configure the private ABI stack geometry (must use [`X86Reg::RSP`]).
    pub fn private_stack(mut self, sp: X86Reg, layout: StackLayout) -> Self {
        self.private_stack = Some((sp.id(), layout));
        self
    }

    /// Pin a shared entry register to `value`.
    pub fn init_reg(mut self, reg: X86Reg, value: u64) -> Self {
        self.init_regs.push((reg.id(), value));
        self
    }

    /// Map a shared writable RAM span.
    ///
    /// Uses `RegionKind::Ram` for final-RAM equivalence without axioms and
    /// `RegionKind::ObservedRam` when call-site axioms are attached.
    pub fn ram(mut self, span: GuestSpan) -> Self {
        self.ram_spans.push(span);
        self
    }

    /// Attach non-empty authenticated call-site axioms on the left side.
    pub fn left_axioms(mut self, plan: std::sync::Arc<SiteAxiomPlan>) -> Self {
        self.left_axioms = Some(plan);
        self
    }

    /// Attach non-empty authenticated call-site axioms on the right side.
    pub fn right_axioms(mut self, plan: std::sync::Arc<SiteAxiomPlan>) -> Self {
        self.right_axioms = Some(plan);
        self
    }

    /// Assume default MXCSR controls (`MXCSR & !0x603f == 0x1f80`) at modeled FP sites.
    pub fn assume_default_mxcsr(mut self) -> Self {
        self.assume_default_mxcsr = true;
        self
    }

    /// Override the maximum block entries per path.
    pub fn max_blocks(mut self, max_blocks: usize) -> Self {
        self.max_blocks = Some(max_blocks);
        self
    }

    /// Override the maximum mapped byte budget (capped at 64 KiB).
    pub fn max_bytes(mut self, max_bytes: ByteLen) -> Self {
        self.max_bytes = Some(max_bytes);
        self
    }

    /// Authenticate both subjects, validate the pinned contract (including
    /// rejecting empty `SiteAxiomPlan`s), and derive the expected
    /// [`ComparisonContract`] before running the solver.
    pub fn prepare(self) -> Result<PreparedPinned> {
        for (side, plan) in [
            ("left", self.left_axioms.as_deref()),
            ("right", self.right_axioms.as_deref()),
        ] {
            if let Some(plan) = plan
                && plan.sites.is_empty()
            {
                return Err(SdkError::invalid_argument(format!(
                    "{side} SiteAxiomPlan must bind at least one call site"
                )));
            }
        }
        let left_img = self.left.code().image();
        let right_img = self.right.code().image();
        if left_img.is_patched() || right_img.is_patched() {
            return Err(SdkError::invalid_argument(
                "pinned RAM, init_reg, and axioms require two unpatched ELF64 images",
            ));
        }
        let left_raw = self
            .left
            .code()
            .base
            .source()
            .map(|s| s.to_vec())
            .ok_or_else(|| SdkError::invalid_argument("left ELF64 source bytes unavailable"))?;
        let right_raw = self
            .right
            .code()
            .base
            .source()
            .map(|s| s.to_vec())
            .ok_or_else(|| SdkError::invalid_argument("right ELF64 source bytes unavailable"))?;
        let left_admitted = admit_elf_for_axiom(left_img, &left_raw)?;
        let right_admitted = admit_elf_for_axiom(right_img, &right_raw)?;
        let left = AxiomSubject::elf_with_mxcsr(
            left_admitted,
            left_raw,
            self.left.address(),
            self.assume_default_mxcsr,
        )
        .map_err(SdkError::analysis)?;
        let right = AxiomSubject::elf_with_mxcsr(
            right_admitted,
            right_raw,
            self.right.address(),
            self.assume_default_mxcsr,
        )
        .map_err(SdkError::analysis)?;
        let private_stack = match self.private_stack {
            Some((sp, layout)) => {
                if sp != arch_common::registers::x86::RSP {
                    return Err(SdkError::invalid_argument(
                        "pinned RAM/axioms require rsp for private_stack",
                    ));
                }
                let frame_bytes = usize::try_from(layout.frame_bytes).map_err(|_| {
                    SdkError::invalid_argument("private_stack frame_bytes overflows usize")
                })?;
                Some(PinnedStackSpec {
                    frame_bytes,
                    alignment: layout.alignment,
                    residue: layout.entry_residue,
                })
            }
            None => None,
        };
        let opts = PinnedComparisonOptions {
            observe_ram: self.observe_mapped_ram,
            observed_registers: self.registers,
            init_regs: self.init_regs,
            ram_spans: self
                .ram_spans
                .into_iter()
                .map(|span| (span.start, span.len.get()))
                .collect(),
            private_stack,
            assume_default_mxcsr: self.assume_default_mxcsr,
            max_blocks: self.max_blocks,
            max_bytes: self.max_bytes.map(ByteLen::get),
        };
        let prepared = prepare_pinned_comparison(
            &left,
            &right,
            self.left_axioms,
            self.right_axioms.clone(),
            &opts,
        )
        .map_err(SdkError::analysis)?;
        let expected = contract_for_prepared_pinned(
            &left,
            &right,
            &prepared,
            self.right_axioms.as_deref(),
        );
        Ok(PreparedPinned {
            left,
            right,
            prepared,
            r_plan: self.right_axioms,
            expected,
        })
    }

    /// Prepare and execute this pinned comparison in one step.
    pub fn run(self) -> Result<CompareOutcome> {
        self.prepare()?.run()
    }
}

impl<'a, 'b, 'w, T: Target, K: CodeState, R: CodeState> CompareRequest<'a, 'b, 'w, T, K, R> {
    /// Compare final public RAM bytes.
    pub fn observe_ram(mut self) -> Self {
        self.observe = CompareObserve::Ram;
        self
    }

    /// Compare ordered host events and snapshots in ordinary behavioral mode.
    pub fn observe_events(mut self) -> Self {
        self.observe = CompareObserve::Events;
        self
    }

    /// Add an explicit output register to compare on exit.
    pub fn register(mut self, reg: T::Reg) -> Self {
        self.registers.insert(reg.id());
        self
    }

    /// Compare callee-saved GPR outputs across base vs. patch (plus the first
    /// ABI result and any explicit registers).
    ///
    /// This does **not** prove entry-register preservation against an unmodified
    /// caller contract; it checks that both compared versions produce identical
    /// exit values in those callee-saved GPRs.
    pub fn observe_callee_saved_gprs(mut self) -> Self {
        self.observe_callee_saved_gprs = true;
        self
    }

    /// Assume entry bits above `bits` are zero for `reg` in ordinary mode.
    pub fn zero_extend(mut self, reg: T::Reg, bits: u16) -> Self {
        self.zero_extend.insert(reg.id(), bits);
        self
    }

    /// Hide `[sp - layout.frame_bytes, sp)` from public RAM under `layout`.
    pub fn private_stack(mut self, sp: T::Reg, layout: StackLayout) -> Self {
        self.private_stack = Some((sp.id(), layout));
        self
    }

    /// Overlay a read-only span on `side` in ordinary mode.
    pub fn table(mut self, side: CompareSide, span: GuestSpan) -> Self {
        match side {
            CompareSide::Left => self.left_table = Some(span),
            CompareSide::Right => self.right_table = Some(span),
        }
        self
    }

    /// Override the maximum block entries per path or induction segment.
    pub fn max_blocks(mut self, max_blocks: usize) -> Self {
        self.max_blocks_override = Some(max_blocks);
        self
    }

    /// Override relational solver and state limits (ordinary behavioral mode only).
    pub fn limits(mut self, limits: RamLimits) -> Self {
        self.limits = limits;
        self
    }

    /// Execute bound receipt callees verbatim without projecting their effects.
    pub fn force_original(mut self) -> Self {
        self.force_original = true;
        self
    }

    /// Execute the comparison and return a sealed [`CompareOutcome`].
    pub fn run(self) -> Result<CompareOutcome> {
        let has_receipts = self.left_receipts.is_some() || self.right_receipts.is_some();

        if has_receipts && self.canonical_inputs && T::MACHINE != MachineTarget::X86_SYSV {
            return Err(SdkError::invalid_argument(
                "only SysV ELF receipt packages support canonical_inputs",
            ));
        }
        if self.force_original && !has_receipts {
            return Err(SdkError::invalid_argument(
                "force_original requires a behavioral comparison with receipts",
            ));
        }
        execute_behavioral(BehavioralParams {
            machine: T::MACHINE,
            has_receipts,
            left_img: self.left.code().image(),
            left_addr: self.left.address(),
            right_img: self.right.code().image(),
            right_addr: self.right.address(),
            observe: self.observe,
            registers: self.registers,
            observe_callee_saved_gprs: self.observe_callee_saved_gprs,
            zero_extend: self.zero_extend,
            private_stack: self.private_stack,
            left_table: self.left_table,
            right_table: self.right_table,
            canonical_inputs: self.canonical_inputs,
            assume_default_mxcsr: self.assume_default_mxcsr,
            force_original: self.force_original,
            limits: self.limits,
            max_blocks_override: self.max_blocks_override,
            left_receipts: self.left_receipts,
            right_receipts: self.right_receipts,
        })
    }
}

/// Type-erased inputs for ordinary behavioral and receipt-projected comparisons.
struct BehavioralParams<'a, 'b, 'w> {
    machine: MachineTarget,
    has_receipts: bool,
    left_img: &'a ir_image::AdmittedImage,
    left_addr: ir_core::provenance::Address,
    right_img: &'b ir_image::AdmittedImage,
    right_addr: ir_core::provenance::Address,
    observe: CompareObserve,
    registers: BTreeSet<RegId>,
    observe_callee_saved_gprs: bool,
    zero_extend: BTreeMap<RegId, u16>,
    private_stack: Option<(RegId, StackLayout)>,
    left_table: Option<GuestSpan>,
    right_table: Option<GuestSpan>,
    canonical_inputs: bool,
    assume_default_mxcsr: bool,
    force_original: bool,
    limits: RamLimits,
    max_blocks_override: Option<usize>,
    left_receipts: Option<&'w ir_workbench::claim::receipts::Session<'w>>,
    right_receipts: Option<&'w ir_workbench::claim::receipts::Session<'w>>,
}

fn execute_behavioral(p: BehavioralParams<'_, '_, '_>) -> Result<CompareOutcome> {
    let abi = p.left_img.abi();
    if abi.name != p.right_img.abi().name {
        return Err(SdkError::invalid_argument("compared functions must share the same ABI"));
    }
    let arch: &dyn arch_common::Lifter = match p.machine.profile().isa() {
        arch_common::Isa::Gba => &arch_gba::Gba,
        arch_common::Isa::X86_64 => &arch_x86::X86,
        arch_common::Isa::MipsO32 => &arch_mips::Vr4300,
    };
    if p.registers.len() > 64 {
        return Err(SdkError::invalid_argument("at most 64 observed registers"));
    }
    let mut registers = p.registers;
    if registers.is_empty() || p.observe_callee_saved_gprs {
        registers.extend(abi.results.first().copied());
    }
    if p.observe_callee_saved_gprs {
        registers.extend(callee_saved_gprs(abi).map_err(SdkError::invalid_argument)?);
    }
    if p.zero_extend.len() > 64 {
        return Err(SdkError::invalid_argument("at most 64 zero-extension premises"));
    }
    let private_stack = p.private_stack.map(|(sp, layout)| PrivateStack {
        sp,
        frame: layout.frame_bytes,
        alignment: layout.alignment,
    });
    let entry_stack_residue = p.private_stack.map_or(0, |(_, layout)| layout.entry_residue);
    let entry_widths: BTreeMap<RegId, ir_core::ast::Width> = registers
        .iter()
        .chain(p.zero_extend.keys())
        .copied()
        .chain(private_stack.map(|ps| ps.sp))
        .filter_map(|id| arch.register(id).map(|desc| (id, desc.width)))
        .collect();
    let observe = match p.observe {
        CompareObserve::Return => Observe::Return,
        CompareObserve::Events => Observe::Events,
        CompareObserve::Ram => Observe::Ram,
    };
    let max_blocks = p.max_blocks_override.unwrap_or(p.limits.max_blocks);
    if !(1..=256).contains(&max_blocks) {
        return Err(SdkError::invalid_argument(
            "max_blocks must be in 1..=256 for a relational comparison",
        ));
    }
    let limits = RamLimits { max_blocks, ..p.limits };
    let include_exceptions = p.has_receipts || !p.canonical_inputs;
    let left_mem = ir_workbench::claim::MachineMemory::new(
        p.left_img,
        p.left_receipts.and_then(ir_workbench::claim::receipts::Session::project),
    )
    .map_err(SdkError::workspace)?;
    let right_mem = ir_workbench::claim::MachineMemory::new(
        p.right_img,
        p.right_receipts.and_then(ir_workbench::claim::receipts::Session::project),
    )
    .map_err(SdkError::workspace)?;
    let mut left_req = ir_workbench::claim::MachinePreparation::new(&left_mem, p.left_addr);
    left_req.ordinary_ram = true;
    left_req.mxcsr = p.assume_default_mxcsr;
    left_req.include_exceptions = include_exceptions;
    left_req.observe = CommitPoint::Exit;
    let mut right_req = ir_workbench::claim::MachinePreparation::new(&right_mem, p.right_addr);
    right_req.ordinary_ram = true;
    right_req.mxcsr = p.assume_default_mxcsr;
    right_req.include_exceptions = include_exceptions;
    right_req.observe = CommitPoint::Exit;
    let left_subj = ir_workbench::claim::prepare_machine(p.left_img, left_req)?;
    let right_subj = ir_workbench::claim::prepare_machine(p.right_img, right_req)?;
    let left_ro = left_subj.prepared.readonly();
    let right_ro = right_subj.prepared.readonly();
    let left_side = Side {
        table: build_table(p.left_table, abi, left_ro)?,
        image: left_ro.into(),
    };
    let right_side = Side {
        table: build_table(p.right_table, abi, right_ro)?,
        image: right_ro.into(),
    };
    let mut contract = Contract {
        registers,
        observe,
        private_stack,
        entry_stack_residue,
        entry_widths,
        zero_extend: p.zero_extend,
        canonical_48: p.canonical_inputs,
        canonical_stack: p.machine != MachineTarget::GBA,
        force_original: p.force_original,
        ..Contract::default()
    };
    let left_calls = match p.left_receipts {
        Some(session) => {
            if session.assumes_default_mxcsr() != p.assume_default_mxcsr {
                return Err(SdkError::invalid_argument(
                    "left receipt session MXCSR policy does not match compare assume_default_mxcsr setting",
                ));
            }
            Some(
                session
                    .ram(p.left_img, p.left_addr, RamHost::Comparison(&contract, &left_side))
                    .map_err(|e| SdkError::analysis(e.to_string()))?,
            )
        }
        None => None,
    };
    let right_calls = match p.right_receipts {
        Some(session) => {
            if session.assumes_default_mxcsr() != p.assume_default_mxcsr {
                return Err(SdkError::invalid_argument(
                    "right receipt session MXCSR policy does not match compare assume_default_mxcsr setting",
                ));
            }
            Some(
                session
                    .ram(p.right_img, p.right_addr, RamHost::Comparison(&contract, &right_side))
                    .map_err(|e| SdkError::analysis(e.to_string()))?,
            )
        }
        None => None,
    };
    let left_body = match left_calls.as_ref() {
        Some(calls) => ir_workbench::claim::ComparisonBody::Originals(calls),
        None => ir_workbench::claim::ComparisonBody::Machine(&left_subj),
    };
    let right_body = match right_calls.as_ref() {
        Some(calls) => ir_workbench::claim::ComparisonBody::Originals(calls),
        None => ir_workbench::claim::ComparisonBody::Machine(&right_subj),
    };
    contract.sides = [left_side, right_side];
    let (verdict, stats) = compare_sealed(left_body, right_body, &mut contract, limits)
        .map_err(SdkError::analysis)?;
    Ok(CompareOutcome {
        verdict,
        stats,
        axiom_descriptions: Vec::new(),
        pinned_metadata: None,
    })
}

/// Compare two verified `ir_core` functions through the sealed relational engine.
///
/// Optional read-only memory spans are bound per side via `ReadOnlyImage`, so
/// lookup-table affine proofs and negative controls run with full contract sealing.
pub fn compare_ir(
    left: &ir_core::ast::Function,
    right: &ir_core::ast::Function,
    registers: BTreeSet<RegId>,
    left_ro: &[(u64, &[u8])],
    right_ro: &[(u64, &[u8])],
    limits: RamLimits,
) -> Result<CompareOutcome> {
    let left_img = ir_passes::ReadOnlyImage::new(left_ro).map_err(SdkError::analysis)?;
    let right_img = ir_passes::ReadOnlyImage::new(right_ro).map_err(SdkError::analysis)?;
    let mut contract = Contract {
        registers,
        sides: [
            Side {
                image: (&left_img).into(),
                table: None,
            },
            Side {
                image: (&right_img).into(),
                table: None,
            },
        ],
        ..Contract::default()
    };
    let (verdict, stats) = compare_sealed(
        ir_workbench::claim::ComparisonBody::Ir(left),
        ir_workbench::claim::ComparisonBody::Ir(right),
        &mut contract,
        limits,
    )
    .map_err(SdkError::analysis)?;
    Ok(CompareOutcome {
        verdict,
        stats,
        axiom_descriptions: Vec::new(),
        pinned_metadata: None,
    })
}

impl<'a, 'b, 'w, T: X86Target, K: CodeState, R: CodeState> CompareRequest<'a, 'b, 'w, T, K, R> {
    /// Assume 48-bit canonical x86-64 memory accesses and near targets.
    ///
    /// Available on both [`Elf64`] and [`Pe64`](crate::target::Pe64)
    /// in ordinary mode; combining with receipt projection is restricted to SysV `Elf64`.
    pub fn canonical_inputs(mut self) -> Self {
        self.canonical_inputs = true;
        self
    }

    /// Assume default MXCSR controls (`MXCSR & !0x603f == 0x1f80`) at modeled FP sites.
    pub fn assume_default_mxcsr(mut self) -> Self {
        self.assume_default_mxcsr = true;
        self
    }
}

impl<'a, 'b, 'w, T: Target, R: CodeState> CompareRequest<'a, 'b, 'w, T, Base, R> {
    /// Attach a re-verified v5 receipt session to the unmodified left [`Base`] program.
    ///
    /// Accepts `&ir_workbench::claim::receipts::Session<'_>` directly (such as
    /// [`Workspace::receipts`](crate::workspace::Workspace::receipts)) as well as
    /// `&ReceiptSession<'_>` via `Deref`. Excluded at compile time for patched
    /// [`Revision`](crate::program::Revision) handles.
    pub fn with_left_receipts<'nw>(
        self,
        receipts: &'nw ir_workbench::claim::receipts::Session<'_>,
    ) -> CompareRequest<'a, 'b, 'nw, T, Base, R>
    where
        'w: 'nw,
    {
        CompareRequest {
            left: self.left,
            right: self.right,
            observe: self.observe,
            registers: self.registers,
            observe_callee_saved_gprs: self.observe_callee_saved_gprs,
            zero_extend: self.zero_extend,
            private_stack: self.private_stack,
            left_table: self.left_table,
            right_table: self.right_table,
            canonical_inputs: self.canonical_inputs,
            assume_default_mxcsr: self.assume_default_mxcsr,
            force_original: self.force_original,
            limits: self.limits,
            max_blocks_override: self.max_blocks_override,
            left_receipts: Some(receipts),
            right_receipts: self.right_receipts,
            _state: PhantomData,
        }
    }
}

impl<'a, 'b, 'w, T: Target, K: CodeState> CompareRequest<'a, 'b, 'w, T, K, Base> {
    /// Attach a re-verified v5 receipt session to the unmodified right [`Base`] program.
    ///
    /// Accepts `&ir_workbench::claim::receipts::Session<'_>` directly (such as
    /// [`Workspace::receipts`](crate::workspace::Workspace::receipts)) as well as
    /// `&ReceiptSession<'_>` via `Deref`. Excluded at compile time for patched
    /// [`Revision`](crate::program::Revision) handles.
    pub fn with_right_receipts<'nw>(
        self,
        receipts: &'nw ir_workbench::claim::receipts::Session<'_>,
    ) -> CompareRequest<'a, 'b, 'nw, T, K, Base>
    where
        'w: 'nw,
    {
        CompareRequest {
            left: self.left,
            right: self.right,
            observe: self.observe,
            registers: self.registers,
            observe_callee_saved_gprs: self.observe_callee_saved_gprs,
            zero_extend: self.zero_extend,
            private_stack: self.private_stack,
            left_table: self.left_table,
            right_table: self.right_table,
            canonical_inputs: self.canonical_inputs,
            assume_default_mxcsr: self.assume_default_mxcsr,
            force_original: self.force_original,
            limits: self.limits,
            max_blocks_override: self.max_blocks_override,
            left_receipts: self.left_receipts,
            right_receipts: Some(receipts),
            _state: PhantomData,
        }
    }
}

impl<'a, 'b, 'w, T: Target> CompareRequest<'a, 'b, 'w, T, Base, Base> {
    /// Attach optional re-verified v5 receipt sessions to both unmodified [`Base`] programs.
    ///
    /// Accepts `Option<&ir_workbench::claim::receipts::Session<'_>>` directly
    /// (such as [`Workspace::receipts`](crate::workspace::Workspace::receipts)).
    /// Excluded at compile time whenever either side is a patched
    /// [`Revision`](crate::program::Revision).
    pub fn with_receipts<'nw>(
        self,
        left: Option<&'nw ir_workbench::claim::receipts::Session<'_>>,
        right: Option<&'nw ir_workbench::claim::receipts::Session<'_>>,
    ) -> CompareRequest<'a, 'b, 'nw, T, Base, Base> {
        CompareRequest {
            left: self.left,
            right: self.right,
            observe: self.observe,
            registers: self.registers,
            observe_callee_saved_gprs: self.observe_callee_saved_gprs,
            zero_extend: self.zero_extend,
            private_stack: self.private_stack,
            left_table: self.left_table,
            right_table: self.right_table,
            canonical_inputs: self.canonical_inputs,
            assume_default_mxcsr: self.assume_default_mxcsr,
            force_original: self.force_original,
            limits: self.limits,
            max_blocks_override: self.max_blocks_override,
            left_receipts: left,
            right_receipts: right,
            _state: PhantomData,
        }
    }
}

fn admit_elf_for_axiom(
    image: &ir_image::AdmittedImage,
    raw: &[u8],
) -> Result<ir_image::AdmittedImage> {
    let base = match image.mapping().placement() {
        Placement::Elf { load_base, pie: true, .. } => Some(load_base),
        Placement::Elf { pie: false, .. } => None,
        Placement::Pe { .. } | Placement::Cartridge { .. } | Placement::MappedBoot { .. } => {
            return Err(SdkError::invalid_argument(
                "pinned RAM, init_reg, and call-site axioms require x86-64 ELF64 images",
            ));
        }
    };
    admit(
        ImageSource::Elf(raw),
        PlacementRequest::bound(base, false, None),
        AdmissionPolicy::AllowRawCartridge,
    )
    .map_err(SdkError::from)
}

fn build_table(
    spec: Option<GuestSpan>,
    abi: &arch_common::Abi<'_>,
    image: &ir_passes::ReadOnlyImage<'_>,
) -> Result<Option<Table>> {
    let Some(span) = spec else {
        return Ok(None);
    };
    let base = span.start;
    let len = span.len.get();
    if !(1..=compare::SEGMENT_WORK).contains(&len) {
        return Err(SdkError::invalid_argument(format!(
            "table length must be 1..={} bytes, got {len}",
            compare::SEGMENT_WORK
        )));
    }
    let aligned_base = GuestDataAddr::span(abi, base, len as u64)
        .map_err(SdkError::invalid_argument)?
        .get();
    let bytes = image
        .ranges()
        .iter()
        .find_map(|&(at, data)| {
            let start = usize::try_from(aligned_base.checked_sub(at)?).ok()?;
            data.get(start..)?.get(..len)
        })
        .ok_or_else(|| SdkError::invalid_argument("table is not wholly in a loader read-only span"))?
        .to_vec();
    Ok(Some(Table {
        base: aligned_base,
        bytes,
    }))
}
