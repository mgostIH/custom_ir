//! Property checking and sealed ISA-feature dispatch safety over [`FuncRef`].
//!
//! This module wraps `ir_workbench::claim` with typed builders for reachability,
//! value bounds, assertions, input dependence, sink inventories, and bounded
//! x86-64 CPUID/XGETBV ISA-feature dispatch safety.
//!
//! Sealed proof tokens ([`ProvedOnMachine`], [`ConditionalClaim`],
//! [`ProvedOnLiftedCfg`], [`NonVacuousDispatch`], [`IsaModel`]) cannot be
//! constructed outside `ir_workbench::claim` or deserialized from JSON.

use std::marker::PhantomData;

use arch_common::target::MachineTarget;
use ir_analysis::project::Project;
use ir_core::observation::CommitPoint;
use ir_core::provenance::Address;
use ir_image::AdmittedImage;
use ir_sat::path::{Limits, SolverBudget};

use crate::{
    error::{Result, SdkError},
    program::{Base, CodeState},
    target::{Target, X86Target},
    view::FuncRef,
};

pub use ir_workbench::claim::{
    CheckKind, CheckQuery, CheckResult, CheckedConclusion, ConclusionScope, ConclusionStatus,
    ConditionalClaim, Decision as CheckVerdict, Inconclusive, IsaCheckOptions, IsaModel,
    IsaRefusal, IsaSafetyReport, IsaSafetyVerdict, IsaVerdict, IsaWitnesses, NonVacuousDispatch,
    Outcome, ProvedOnLiftedCfg, ProvedOnMachine, QueryBatch, QueryLimits, WitnessClaim,
    check_isa_safety_sealed,
};

/// One queued property query built via [`CheckBuilder`].
#[derive(Clone, Debug)]
enum QuerySpec {
    Reach { block: String },
    Bounds { block: String, operand: String },
    Assert { block: String, formula: String },
    DependsOn { block: String, operand: String, input: String },
    Sink { selector: String },
}

/// Results and solver work returned by [`CheckBuilder::run`].
pub struct CheckReport {
    outcome: Outcome,
    results: Vec<CheckResult>,
    solver_calls: usize,
    solver_ticks: u64,
}

impl CheckReport {
    /// Combined worst-case outcome across all executed queries.
    pub fn outcome(&self) -> Outcome { self.outcome }

    /// Individual sealed [`CheckResult`] values in query order.
    pub fn results(&self) -> &[CheckResult] { &self.results }

    /// Consume the report and return individual [`CheckResult`] values.
    pub fn into_results(self) -> Vec<CheckResult> { self.results }

    /// Total solver calls charged across preparation and queries.
    pub fn solver_calls(&self) -> usize { self.solver_calls }

    /// Total deterministic solver ticks charged across preparation and queries.
    pub fn solver_ticks(&self) -> u64 { self.solver_ticks }
}

/// Typed builder for property checks against one [`FuncRef`].
///
/// Binding checked v5 receipts via [`Self::with_receipts`] is restricted at
/// compile time to unmodified [`Base`] programs (never patched revisions).
pub struct CheckBuilder<'a, 'w, T: Target, K: CodeState> {
    func: FuncRef<'a, T, K>,
    queries: Vec<QuerySpec>,
    ordinary_ram: bool,
    private_stack: bool,
    assume_default_mxcsr: bool,
    assume_aligned_loads: bool,
    include_exceptions: bool,
    require_reachable: bool,
    synthesize: bool,
    inline_depth: usize,
    limits: Limits,
    replay_steps: Option<usize>,
    project: Option<&'w Project>,
    receipts: Option<&'w ir_workbench::claim::receipts::Session<'w>>,
    _state: PhantomData<&'w ()>,
}

impl<'a, T: Target, K: CodeState> FuncRef<'a, T, K> {
    /// Begin building property checks against this function handle.
    pub fn check(&self) -> CheckBuilder<'a, 'a, T, K> {
        CheckBuilder {
            func: *self,
            queries: Vec::new(),
            ordinary_ram: false,
            private_stack: false,
            assume_default_mxcsr: false,
            assume_aligned_loads: false,
            include_exceptions: false,
            require_reachable: false,
            synthesize: false,
            inline_depth: 0,
            limits: Limits::default(),
            replay_steps: None,
            project: None,
            receipts: None,
            _state: PhantomData,
        }
    }
}

impl<'a, T: X86Target, K: CodeState> FuncRef<'a, T, K> {
    /// Check one closed, acyclic x86-64 function for CPUID/XGETBV ISA-feature
    /// dispatch safety, returning a sealed [`IsaSafetyVerdict`] that separates
    /// non-vacuous [`NonVacuousDispatch`] from [`IsaSafetyVerdict::NoGuardedSites`].
    pub fn isa_safety(&self, opts: IsaCheckOptions) -> Result<IsaSafetyVerdict> {
        check_isa_safety_image(self.code().image(), self.address(), opts, false)
    }
}

impl<'a, 'w, T: Target, K: CodeState> CheckBuilder<'a, 'w, T, K> {
    /// Queue a block or PC reachability query (`bbN`, `0xPC`, or `return`).
    pub fn reach(mut self, block: impl Into<String>) -> Self {
        self.queries.push(QuerySpec::Reach { block: block.into() });
        self
    }

    /// Queue a value-bounds query for `operand` at `block`.
    pub fn bounds(mut self, block: impl Into<String>, operand: impl Into<String>) -> Self {
        self.queries.push(QuerySpec::Bounds {
            block: block.into(),
            operand: operand.into(),
        });
        self
    }

    /// Queue a safety assertion formula evaluated at `block`.
    pub fn assert(mut self, block: impl Into<String>, formula: impl Into<String>) -> Self {
        self.queries.push(QuerySpec::Assert {
            block: block.into(),
            formula: formula.into(),
        });
        self
    }

    /// Queue an input-dependence query for `operand` at `block` with respect to `input`.
    pub fn depends_on(
        mut self,
        block: impl Into<String>,
        operand: impl Into<String>,
        input: impl Into<String>,
    ) -> Self {
        self.queries.push(QuerySpec::DependsOn {
            block: block.into(),
            operand: operand.into(),
            input: input.into(),
        });
        self
    }

    /// Queue a local sink inventory query (`trap`, `device`, `indirect`, or `block:bbN`).
    pub fn sink(mut self, selector: impl Into<String>) -> Self {
        self.queries.push(QuerySpec::Sink { selector: selector.into() });
        self
    }

    /// Model ordinary flat byte RAM for loads and stores.
    pub fn ordinary_ram(mut self, enable: bool) -> Self {
        self.ordinary_ram = enable;
        self
    }

    /// Assume private ABI stack locals (`AbiPrivateLocals`).
    pub fn private_stack(mut self, enable: bool) -> Self {
        self.private_stack = enable;
        self
    }

    /// Retain architectural canonical-address exception guards during lifting.
    pub fn include_exceptions(mut self, enable: bool) -> Self {
        self.include_exceptions = enable;
        self
    }

    /// Require a concretely replayed witness reaching the queried site.
    pub fn require_reachable(mut self, enable: bool) -> Self {
        self.require_reachable = enable;
        self
    }

    /// Enable checked recurrence invariant synthesis on residual loops.
    pub fn synthesize(mut self, enable: bool) -> Self {
        self.synthesize = enable;
        self
    }

    /// Set the direct-call inlining depth (matched GBA cartridges without receipts/project only).
    pub fn inline_depth(mut self, depth: usize) -> Self {
        self.inline_depth = depth;
        self
    }

    /// Override solver and projection resource limits.
    pub fn limits(mut self, limits: Limits) -> Self {
        self.limits = limits;
        self
    }

    /// Override the concrete replay step limit.
    pub fn replay_steps(mut self, steps: usize) -> Self {
        self.replay_steps = Some(steps);
        self
    }

    /// Attach a matching project manifest to restrict code or immutable memory views.
    pub fn project<'nw>(self, project: &'nw Project) -> CheckBuilder<'a, 'nw, T, K>
    where
        'w: 'nw,
    {
        CheckBuilder {
            func: self.func,
            queries: self.queries,
            ordinary_ram: self.ordinary_ram,
            private_stack: self.private_stack,
            assume_default_mxcsr: self.assume_default_mxcsr,
            assume_aligned_loads: self.assume_aligned_loads,
            include_exceptions: self.include_exceptions,
            require_reachable: self.require_reachable,
            synthesize: self.synthesize,
            inline_depth: self.inline_depth,
            limits: self.limits,
            replay_steps: self.replay_steps,
            project: Some(project),
            receipts: self.receipts,
            _state: PhantomData,
        }
    }

    /// Assume natural alignment for dynamic loads on N64 MIPS O32 targets.
    pub fn assume_aligned_loads(mut self) -> Result<Self> {
        if T::MACHINE != MachineTarget::MIPS_O32 {
            return Err(SdkError::invalid_argument(
                "assume_aligned_loads requires an N64 image",
            ));
        }
        self.assume_aligned_loads = true;
        Ok(self)
    }

    /// Execute all queued queries against the bound machine function.
    pub fn run(self) -> Result<CheckReport> {
        if self.queries.is_empty() {
            return Err(SdkError::invalid_argument(
                "CheckBuilder requires at least one query (reach, bounds, assert, depends_on, or sink)",
            ));
        }
        let image = self.func.code().image();
        if self.assume_default_mxcsr
            && !matches!(T::MACHINE, MachineTarget::X86_SYSV | MachineTarget::X86_WIN64)
        {
            return Err(SdkError::invalid_argument(
                "assume_default_mxcsr requires an ELF or PE image",
            ));
        }
        if self.assume_aligned_loads && T::MACHINE != MachineTarget::MIPS_O32 {
            return Err(SdkError::invalid_argument(
                "assume_aligned_loads requires an N64 image",
            ));
        }
        if self.synthesize
            && self
                .queries
                .iter()
                .any(|q| !matches!(q, QuerySpec::Reach { .. } | QuerySpec::Bounds { .. } | QuerySpec::Assert { .. }))
        {
            return Err(SdkError::invalid_argument(
                "synthesize supports only reach, bounds, and assert queries",
            ));
        }
        let parsed: Vec<CheckQuery<'_>> = self
            .queries
            .iter()
            .map(|spec| match spec {
                QuerySpec::Reach { block } => CheckKind::Reach.parse(None, block),
                QuerySpec::Bounds { block, operand } => CheckKind::Bounds.parse(Some(block), operand),
                QuerySpec::Assert { block, formula } => CheckKind::Assert.parse(Some(block), formula),
                QuerySpec::DependsOn { block, operand, input } => {
                    if block.contains(':') {
                        return Err("expected a single block selector".to_owned());
                    }
                    Ok(CheckQuery::DependsOn { block, operand, input })
                }
                QuerySpec::Sink { selector } => CheckKind::Sink.parse(None, selector),
            })
            .collect::<std::result::Result<Vec<_>, String>>()
            .map_err(SdkError::invalid_argument)?;
        let project = self
            .project
            .or_else(|| self.receipts.and_then(ir_workbench::claim::receipts::Session::project));
        let memory = ir_workbench::claim::MachineMemory::new(image, project)
            .map_err(SdkError::workspace)?;
        let budget = SolverBudget::new(self.limits.max_calls, self.limits.max_ticks);
        let observe = if parsed.iter().any(CheckQuery::observes_registers) {
            CommitPoint::Terminator
        } else {
            CommitPoint::Exit
        };
        let mut req = ir_workbench::claim::MachinePreparation::new(&memory, self.func.address());
        let has_receipts = self.receipts.is_some();
        req.private_stack = self.private_stack || has_receipts;
        req.ordinary_ram = self.ordinary_ram || has_receipts;
        req.aligned = self.assume_aligned_loads;
        req.mxcsr = self.assume_default_mxcsr;
        req.include_exceptions = self.include_exceptions;
        req.inline_depth = self.inline_depth;
        req.observe = observe;
        req.trampolines = parsed
            .iter()
            .any(|q| matches!(q, CheckQuery::Sink { selector: "indirect" }));
        req.solver = Some((self.limits, &budget));
        req.receipts = self.receipts;
        let subject = ir_workbench::claim::prepare_machine(image, req)?;
        let query_limits = QueryLimits {
            limits: self.limits,
            budget: Some(&budget),
            replay_steps: self.replay_steps,
            require_reachable: self.require_reachable,
            synthesize: self.synthesize,
            smt_witness_only: false,
            ranges: &[],
        };
        let mut batch = QueryBatch::new(
            ir_workbench::claim::Subject::Machine(&subject),
            query_limits,
            parsed.len(),
        );
        let mut results = Vec::with_capacity(parsed.len());
        for query in &parsed {
            results.push(batch.check(query).map_err(SdkError::analysis)?);
        }
        let (calls, ticks) = budget.work();
        let (extra_calls, extra_ticks) = batch.extra_work();
        Ok(CheckReport {
            outcome: batch.outcome(),
            results,
            solver_calls: calls.saturating_add(extra_calls),
            solver_ticks: ticks.saturating_add(extra_ticks),
        })
    }

    /// Execute exactly one queued query and return its sealed [`CheckResult`].
    pub fn run_one(self) -> Result<CheckResult> {
        if self.queries.len() != 1 {
            return Err(SdkError::invalid_argument(format!(
                "run_one expects exactly 1 query, got {}",
                self.queries.len()
            )));
        }
        let mut results = self.run()?.into_results();
        results
            .pop()
            .ok_or_else(|| SdkError::analysis("check returned no result"))
    }
}

impl<'a, 'w, T: X86Target, K: CodeState> CheckBuilder<'a, 'w, T, K> {
    /// Assume default MXCSR controls (`MXCSR & !0x603f == 0x1f80`) at modeled FP sites.
    pub fn assume_default_mxcsr(mut self) -> Self {
        self.assume_default_mxcsr = true;
        self
    }
}

impl<'a, 'w, T: Target> CheckBuilder<'a, 'w, T, Base> {
    /// Bind a re-verified v5 receipt session onto this unmodified base program.
    ///
    /// Accepts `&ir_workbench::claim::receipts::Session<'_>` directly (such as
    /// [`Workspace::receipts`](crate::workspace::Workspace::receipts)) as well as
    /// `&ReceiptSession<'_>` via `Deref`. Excluded at compile time for patched
    /// [`Revision<T>`](crate::program::Revision) handles so base receipts can
    /// never bind to modified code.
    pub fn with_receipts<'nw>(
        self,
        receipts: &'nw ir_workbench::claim::receipts::Session<'_>,
    ) -> CheckBuilder<'a, 'nw, T, Base>
    where
        'w: 'nw,
    {
        CheckBuilder {
            func: self.func,
            queries: self.queries,
            ordinary_ram: true,
            private_stack: true,
            assume_default_mxcsr: self.assume_default_mxcsr,
            assume_aligned_loads: self.assume_aligned_loads,
            include_exceptions: self.include_exceptions,
            require_reachable: self.require_reachable,
            synthesize: self.synthesize,
            inline_depth: self.inline_depth,
            limits: self.limits,
            replay_steps: self.replay_steps,
            project: self.project,
            receipts: Some(receipts),
            _state: PhantomData,
        }
    }
}

/// Run sealed CPUID/XGETBV ISA-feature dispatch safety directly on an admitted
/// x86-64 image and entry address.
pub fn check_isa_safety_image(
    image: &AdmittedImage,
    entry: Address,
    opts: IsaCheckOptions,
    emit_ir: bool,
) -> Result<IsaSafetyVerdict> {
    check_isa_safety_sealed(image, entry, opts, emit_ir).map_err(SdkError::analysis)
}
