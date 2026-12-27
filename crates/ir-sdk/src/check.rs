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
    options::IsaEmitPolicy,
    program::{Base, CodeState},
    target::{N64, Target, X86Target},
    view::FuncRef,
};

pub use ir_workbench::claim::{
    AddressGuardPolicy, CheckKind, CheckQuery, CheckResult, CheckedConclusion, ConclusionScope,
    ConclusionStatus, ConditionalClaim, Decision as CheckVerdict, Inconclusive, IsaCheckOptions,
    IsaModel, IsaRefusal, IsaSafetyReport, IsaSafetyVerdict, IsaVerdict, IsaWitnesses,
    NonVacuousDispatch, Outcome, ProvedOnLiftedCfg, ProvedOnMachine, QueryBatch, QueryLimits,
    WitnessClaim, check_isa_safety_sealed,
};

/// Automatic entries may be numeric addresses. Explicit symbols always select
/// labels, including labels that happen to spell an aligned boot address.
pub enum N64Selector<'a> {
    Auto(&'a str),
    Symbol(&'a str),
}

impl N64Selector<'_> {
    pub fn resolve(&self, project: Option<&Project>) -> Result<ir_index::GuestCodePc> {
        use arch_common::abi::O32;
        use ir_index::{GuestCodePc, GuestDataAddr, overlay::PcSelector};
        let (Self::Auto(text) | Self::Symbol(text)) = *self;
        let qualified = || -> std::result::Result<Option<GuestCodePc>, String> {
            let Some((name, _)) = text.rsplit_once('@') else {
                return Ok(None);
            };
            let Some(pc) = PcSelector::function(text)? else {
                return Ok(None);
            };
            let code = GuestCodePc::resolve(&O32, pc)?;
            if project
                .and_then(|p| p.entries.get(&code.address()))
                .map(String::as_str)
                != Some(name)
            {
                return Err(format!("no matching project entry at {text:?}"));
            }
            Ok(Some(code))
        };
        let mut matches = project
            .into_iter()
            .flat_map(|p| p.entries.iter())
            .filter_map(|(&address, name)| (name == text).then_some(address));
        let root = matches.next();
        if matches!(self, Self::Auto(_)) {
            if let Some(site) = qualified().map_err(SdkError::target)? {
                return Ok(site);
            }
            if let Some(pc) = PcSelector::function(text)
                .map_err(SdkError::target)?
                .or_else(|| PcSelector::parse(text))
            {
                if pc.context.is_some() || pc.pc.is_multiple_of(4) || root.is_none() {
                    return GuestCodePc::resolve(&O32, pc).map_err(SdkError::target);
                }
                GuestDataAddr::resolve(&O32, pc.pc).map_err(SdkError::target)?;
            }
        }
        if let Some(root) = root {
            if matches.next().is_some() {
                return Err(SdkError::target(format!(
                    "ambiguous project entry {text:?}"
                )));
            }
            return GuestCodePc::resolve(
                &O32,
                PcSelector {
                    pc: root.pc,
                    context: Some(root.context.0),
                },
            )
            .map_err(SdkError::target);
        }
        qualified()
            .map_err(SdkError::target)?
            .ok_or_else(|| SdkError::target(format!("no N64 project entry named {text:?}")))
    }
}

/// Evaluate queries on named L1 IR, without any implicit architecture or image.
pub fn check_ir(
    source: &str,
    queries: &[CheckQuery<'_>],
    options: IrOptions,
) -> Result<CheckReport> {
    use ir_workbench::claim::{IrSubject, Subject};
    if queries.is_empty() {
        return Err(SdkError::invalid_argument("at least one query required"));
    }
    let (function, names) = crate::standalone::parse(source).map_err(SdkError::analysis)?;
    let memory = ir_passes::ReadOnlyImage::new(&[]).map_err(SdkError::analysis)?;
    let subject = IrSubject::new(function, Some(names), &memory, options.ordinary_ram)
        .map_err(SdkError::analysis)?;
    let budget = SolverBudget::new(options.limits.max_calls, options.limits.max_ticks);
    let limits = QueryLimits {
        limits: options.limits,
        budget: Some(&budget),
        require_reachable: options.require_reachable,
        replay_steps: options.replay_steps,
        synthesize: options.synthesize,
        ..Default::default()
    };
    run_queries(Subject::Ir(&subject), queries, limits, &budget)
}

#[derive(Default)]
pub struct IrOptions {
    pub limits: Limits,
    pub ordinary_ram: bool,
    pub require_reachable: bool,
    pub replay_steps: Option<usize>,
    pub synthesize: bool,
}

fn run_queries(
    subject: ir_workbench::claim::Subject<'_, '_>,
    queries: &[CheckQuery<'_>],
    limits: QueryLimits<'_>,
    budget: &SolverBudget,
) -> Result<CheckReport> {
    let mut batch = QueryBatch::new(subject, limits, queries.len());
    let mut results = Vec::with_capacity(queries.len());
    for query in queries {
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

/// One queued property query built via [`CheckBuilder`].
#[derive(Clone, Debug)]
enum QuerySpec {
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

/// Results and solver work returned by [`CheckBuilder::run`].
pub struct CheckReport {
    outcome: Outcome,
    results: Vec<CheckResult>,
    solver_calls: usize,
    solver_ticks: u64,
}

impl CheckReport {
    /// Combined worst-case outcome across all executed queries.
    pub fn outcome(&self) -> Outcome {
        self.outcome
    }

    /// Individual sealed [`CheckResult`] values in query order.
    pub fn results(&self) -> &[CheckResult] {
        &self.results
    }

    /// Consume the report and return individual [`CheckResult`] values.
    pub fn into_results(self) -> Vec<CheckResult> {
        self.results
    }

    /// Total solver calls charged across preparation and queries.
    pub fn solver_calls(&self) -> usize {
        self.solver_calls
    }

    /// Total deterministic solver ticks charged across preparation and queries.
    pub fn solver_ticks(&self) -> u64 {
        self.solver_ticks
    }
}

/// Typed builder for property checks against one [`FuncRef`].
///
/// Binding checked v5 receipts via [`Self::with_receipts`] is restricted at
/// compile time to unmodified [`Base`] programs (never patched revisions).
pub struct CheckBuilder<'a, 'w, T: Target, K: CodeState> {
    func: FuncRef<'a, T, K>,
    queries: Vec<QuerySpec>,
    ordinary_ram: Option<bool>,
    private_stack: Option<bool>,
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
            ordinary_ram: None,
            private_stack: None,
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
        check_isa_safety_image(
            self.code().image(),
            self.address(),
            opts,
            IsaEmitPolicy::OmitIr,
        )
    }
}

impl<'a, 'w, T: Target, K: CodeState> CheckBuilder<'a, 'w, T, K> {
    /// Queue a block or PC reachability query (`bbN`, `0xPC`, or `return`).
    pub fn reach(mut self, block: impl Into<String>) -> Self {
        self.queries.push(QuerySpec::Reach {
            block: block.into(),
        });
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
        self.queries.push(QuerySpec::Sink {
            selector: selector.into(),
        });
        self
    }

    /// Model ordinary flat byte RAM for loads and stores.
    pub fn ordinary_ram(mut self) -> Self {
        self.ordinary_ram = Some(true);
        self
    }

    /// Explicitly disable ordinary flat byte RAM modeling.
    ///
    /// Conflicts with [`CheckBuilder::with_receipts`] regardless of call order.
    pub fn without_ordinary_ram(mut self) -> Self {
        self.ordinary_ram = Some(false);
        self
    }

    /// Assume private ABI stack locals (`AbiPrivateLocals`).
    pub fn private_stack(mut self) -> Self {
        self.private_stack = Some(true);
        self
    }

    /// Explicitly disable private ABI stack modeling.
    ///
    /// Conflicts with [`CheckBuilder::with_receipts`] regardless of call order.
    pub fn without_private_stack(mut self) -> Self {
        self.private_stack = Some(false);
        self
    }

    /// Retain architectural canonical-address exception guards during lifting.
    pub fn include_exceptions(mut self) -> Self {
        self.include_exceptions = true;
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

    /// Execute all queued queries against the bound machine function.
    pub fn run(self) -> Result<CheckReport> {
        self.run_with_subject(|_, _| Ok(()))
            .map(|(report, ())| report)
    }

    /// Inspect the admitted original-coordinate subject after executing the queries.
    /// Additional diagnostics share the query budget but are not part of the check report.
    pub fn run_with_subject<R>(
        self,
        inspect: impl FnOnce(
            &ir_workbench::claim::MachineSubject<'_>,
            QueryLimits<'_>,
        ) -> std::result::Result<R, String>,
    ) -> Result<(CheckReport, R)> {
        self.execute(false, None, |subject, limits, _| inspect(subject, limits))
    }

    /// Check one reachability query, then reconstruct and independently replay
    /// the seed on this exact image. A projection or a partial witness is not a seed.
    pub fn reach_seed(self) -> Result<crate::concolic::VerifiedSeed> {
        use crate::concolic::{
            SEED_PROVENANCE, SeedBinding, SeedBindingKind, SeedInputEntry, VerifiedSeed,
        };
        use ir_workbench::claim::hex;
        let [QuerySpec::Reach { block }] = self.queries.as_slice() else {
            return Err(SdkError::invalid_argument(
                "seed requires exactly one reach query",
            ));
        };
        if self.receipts.is_some() || self.project.is_some() || self.include_exceptions {
            return Err(SdkError::invalid_argument(
                "seed v1 cannot bind receipt, project or exception premises",
            ));
        }
        let code = self.func.code();
        let image = code.image();
        let result = self
            .execute(true, None, |_, _, _| Ok(()))?
            .0
            .into_results()
            .pop()
            .expect("single query");
        let CheckVerdict::Witnessed(claim) = result.decision() else {
            return Err(SdkError::analysis("reach query has no replayed witness"));
        };
        let [w] = claim.witnesses() else {
            return Err(SdkError::analysis("expected one reach witness"));
        };
        if !w.params.is_empty() {
            return Err(SdkError::analysis("seed cannot represent SSA parameters"));
        }
        let elf = crate::eval::cartridge_elf(image).map_err(SdkError::analysis)?;
        let guest = crate::eval::Guest::new(image, elf.as_ref()).map_err(SdkError::analysis)?;
        let isa = crate::concolic::isa_name(image);
        let mut registers = std::collections::BTreeMap::new();
        for (&id, value) in &w.registers {
            let reg = guest
                .lifter
                .register(id)
                .ok_or_else(|| SdkError::target(format!("unknown seed register {}", id.0)))?;
            if reg.width != value.width()
                || registers.insert(reg.name.to_owned(), hex(value)).is_some()
            {
                return Err(SdkError::target("incompatible seed register"));
            }
        }
        let inputs = w
            .inputs
            .iter()
            .map(|r| SeedInputEntry {
                block: r.site.0.0,
                inst: r.site.1,
                source: r.source,
                width: r.value.width(),
                value: hex(&r.value),
            })
            .collect();
        let entry = self.func.address();
        let pc = entry.pc
            | u64::from(isa == "gba" && entry.context == arch_common::registers::gba::THUMB);
        let image_base = if isa == "gba" { 0 } else { image.load_base() };
        let mut seed = VerifiedSeed {
            seed_version: 1,
            provenance: SEED_PROVENANCE.to_owned(),
            replayed: true,
            entry: format!("{pc:#x}"),
            image_sha1: image.digest().to_owned(),
            image_base: format!("{image_base:#x}"),
            isa: isa.to_owned(),
            abi: guest.abi.name.to_owned(),
            target: block.clone(),
            registers,
            memory: w.memory.clone(),
            inputs,
            private_stack: self.private_stack.unwrap_or(false),
            ram: self.ordinary_ram.unwrap_or(false),
            aligned: self.assume_aligned_loads,
            mxcsr: self.assume_default_mxcsr,
            inline_depth: self.inline_depth,
            binding: SeedBinding {
                kind: if image.is_patched() {
                    SeedBindingKind::Revision
                } else {
                    SeedBindingKind::Base
                },
                active_digest: image.digest().to_owned(),
                image_base,
                base_digest: image
                    .is_patched()
                    .then(|| code.base.admitted().digest().to_owned()),
            },
        };
        if block == "return" {
            seed.target = result.into_record()["return_block"]
                .as_str()
                .ok_or_else(|| SdkError::analysis("missing return witness site"))?
                .to_owned();
        }
        seed.verify_on(code, self.replay_steps.unwrap_or(8192))?;
        Ok(seed)
    }

    fn execute<'i, R>(
        &self,
        seed: bool,
        callers: Option<&'i mut ir_index::WorkspaceSession>,
        inspect: impl FnOnce(
            &ir_workbench::claim::MachineSubject<'_>,
            QueryLimits<'_>,
            Option<CallerPremise<'i>>,
        ) -> std::result::Result<R, String>,
    ) -> Result<(CheckReport, R)> {
        if self.queries.is_empty() {
            return Err(SdkError::invalid_argument(
                "CheckBuilder requires at least one query (reach, bounds, assert, depends_on, or sink)",
            ));
        }
        let image = self.func.code().image();
        if self.assume_default_mxcsr
            && !matches!(
                T::MACHINE,
                MachineTarget::X86_SYSV | MachineTarget::X86_WIN64
            )
        {
            return Err(SdkError::invalid_argument(
                "assume_default_mxcsr requires an ELF or PE image",
            ));
        }
        let has_receipts = self.receipts.is_some();
        if has_receipts {
            if self.ordinary_ram == Some(false) {
                return Err(SdkError::invalid_argument(
                    "cannot combine without_ordinary_ram() with with_receipts()",
                ));
            }
            if self.private_stack == Some(false) {
                return Err(SdkError::invalid_argument(
                    "cannot combine without_private_stack() with with_receipts()",
                ));
            }
        }
        if self.synthesize
            && self.queries.iter().any(|q| {
                !matches!(
                    q,
                    QuerySpec::Reach { .. } | QuerySpec::Bounds { .. } | QuerySpec::Assert { .. }
                )
            })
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
                QuerySpec::Bounds { block, operand } => {
                    CheckKind::Bounds.parse(Some(block), operand)
                }
                QuerySpec::Assert { block, formula } => {
                    CheckKind::Assert.parse(Some(block), formula)
                }
                QuerySpec::DependsOn {
                    block,
                    operand,
                    input,
                } => {
                    if block.contains(':') {
                        return Err("expected a single block selector".to_owned());
                    }
                    Ok(CheckQuery::DependsOn {
                        block,
                        operand,
                        input,
                    })
                }
                QuerySpec::Sink { selector } => CheckKind::Sink.parse(None, selector),
            })
            .collect::<std::result::Result<Vec<_>, String>>()
            .map_err(SdkError::invalid_argument)?;
        let project = self.project.or_else(|| {
            self.receipts
                .and_then(ir_workbench::claim::receipts::Session::project)
        });
        let memory =
            ir_workbench::claim::MachineMemory::new(image, project).map_err(SdkError::workspace)?;
        let budget = SolverBudget::new(self.limits.max_calls, self.limits.max_ticks);
        let observe = if parsed.iter().any(CheckQuery::observes_registers) {
            CommitPoint::Terminator
        } else {
            CommitPoint::Exit
        };
        let mut req = ir_workbench::claim::MachinePreparation::new(&memory, self.func.address());
        req.private_stack = self.private_stack.unwrap_or(has_receipts);
        req.ordinary_ram = self.ordinary_ram.unwrap_or(has_receipts);
        req.aligned = self.assume_aligned_loads;
        req.mxcsr = self.assume_default_mxcsr;
        req.include_exceptions = self.include_exceptions;
        req.inline_depth = self.inline_depth;
        req.observe = observe;
        req.trampolines = parsed.iter().any(|q| {
            matches!(
                q,
                CheckQuery::Sink {
                    selector: "indirect"
                }
            )
        });
        req.solver = Some((self.limits, &budget));
        req.caller_ranges = callers.is_some();
        req.receipts = self.receipts;
        let subject = ir_workbench::claim::prepare_machine(image, req)?;
        let premise = callers
            .map(|session| ir_workbench::claim::caller::caller_premise(session, &subject))
            .transpose()
            .map_err(SdkError::workspace)?;
        let domains = ir_workbench::claim::entry_domains(premise.as_ref().map(|p| p.ranges))
            .map_err(SdkError::analysis)?;
        let query_limits = QueryLimits {
            limits: self.limits,
            budget: Some(&budget),
            replay_steps: self.replay_steps,
            require_reachable: self.require_reachable,
            synthesize: self.synthesize,
            smt_witness_only: seed,
            ranges: &domains,
        };
        let report = run_queries(
            ir_workbench::claim::Subject::Machine(&subject),
            &parsed,
            query_limits,
            &budget,
        )?;
        let details = inspect(&subject, query_limits, premise).map_err(SdkError::analysis)?;
        Ok((report, details))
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

impl<'a, 'w, K: CodeState> CheckBuilder<'a, 'w, N64, K> {
    /// Assume natural alignment for dynamic loads on N64 MIPS O32 targets.
    pub fn assume_aligned_loads(mut self) -> Self {
        self.assume_aligned_loads = true;
        self
    }
}

impl<'a, 'w, T: X86Target, K: CodeState> CheckBuilder<'a, 'w, T, K> {
    /// Assume default MXCSR controls (`MXCSR & !0x603f == 0x1f80`) at modeled FP sites.
    pub fn assume_default_mxcsr(mut self) -> Self {
        self.assume_default_mxcsr = true;
        self
    }
}

pub use ir_workbench::claim::caller::CallerPremise;

/// A check restricted to indexed incoming domains is never an unrestricted report.
pub struct CallerReport<'i> {
    pub premise: CallerPremise<'i>,
    report: CheckReport,
}

impl CallerReport<'_> {
    pub fn results(&self) -> &[CheckResult] {
        self.report.results()
    }
    pub fn outcome(&self) -> Outcome {
        self.report.outcome()
    }
}

impl<'a, 'w, T: Target> CheckBuilder<'a, 'w, T, Base> {
    /// Apply only matching numeric caller envelopes to reachability or bounds.
    pub fn run_with_caller_ranges<'i>(
        self,
        index: &'i mut ir_index::WorkspaceSession,
    ) -> Result<CallerReport<'i>> {
        if self
            .queries
            .iter()
            .any(|q| !matches!(q, QuerySpec::Reach { .. } | QuerySpec::Bounds { .. }))
        {
            return Err(SdkError::invalid_argument(
                "caller ranges require reachability or bounds queries",
            ));
        }
        let (report, premise) = self.execute(false, Some(index), |_, _, p| {
            Ok(p.expect("caller session supplied"))
        })?;
        Ok(CallerReport { report, premise })
    }

    /// Bind a re-verified v5 receipt session onto this unmodified base program.
    ///
    /// Accepts `&ir_workbench::claim::receipts::Session<'_>` directly (such as
    /// [`Workspace::receipts`](crate::workspace::Workspace::receipts)) as well as
    /// `&ReceiptSession<'_>` via `Deref`. Excluded at compile time for patched
    /// [`Revision<T>`](crate::program::Revision) handles so base receipts can
    /// never bind to modified code.
    ///
    /// Explicitly calling [`CheckBuilder::without_ordinary_ram`] or
    /// [`CheckBuilder::without_private_stack`] either before or after this
    /// call fails during [`CheckBuilder::run`].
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
    emit_policy: IsaEmitPolicy,
) -> Result<IsaSafetyVerdict> {
    check_isa_safety_sealed(image, entry, opts, emit_policy == IsaEmitPolicy::EmitIr)
        .map_err(SdkError::analysis)
}
