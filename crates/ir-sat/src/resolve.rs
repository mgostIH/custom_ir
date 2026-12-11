//! Optional path-sensitive recovery of indirect machine transfers.

use arch_common::Abi;
use ir_analysis::{
    discover::{IndirectRequest, IndirectResolver, IndirectTargets, ResolverProofKind, ResolverStop},
    frame, value,
};
use ir_core::{ast::ContextId, provenance::Address};
use ir_passes::ReadOnlyImage;

use crate::check::{Imprecision, imprecision};
use crate::path::{
    self, Encode, Limits, Projection,
    query::{Answer, Queries},
};

/// Outcome of an indirect-target query. Incomplete queries publish no candidates.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Resolution {
    /// All context/PC pairs in the supported path projection, in address order.
    Complete(Vec<Address>),
    /// The slice needs semantics outside the current path or memory contract.
    Unsupported,
    /// Encoding or solving reached a resource limit before proving completeness.
    BudgetExhausted,
    /// More distinct context/PC pairs exist than the requested cap permits.
    TargetLimit,
}

/// Enumerates context and PC together over a bounded entry-to-exit path slice.
/// By default, mutable host reads (including stack accesses) are not modeled as RAM.
pub struct PathSatResolver<'abi> {
    limits: Limits,
    plain_stack: Option<Abi<'abi>>,
    discovery: bool,
    budget: Option<&'abi path::SolverBudget>,
}

/// SAT work per resolution by default. Discovery resolves every indirect branch, so it
/// keeps a smaller budget than a single `check` query (`Limits::default`).
pub const RESOLVER_TICKS: u64 = 50_000_000;

impl Default for PathSatResolver<'_> {
    fn default() -> Self {
        Self::new(Limits { max_ticks: RESOLVER_TICKS, ..Limits::default() })
    }
}

impl<'abi> PathSatResolver<'abi> {
    pub fn new(limits: Limits) -> Self {
        Self {
            limits,
            plain_stack: None,
            discovery: false,
            budget: None,
        }
    }

    /// Permit overapproximation of ordinary successful reads with unknown
    /// contents, and prove bounded ROM windows when value facts are too wide.
    /// Complete results then contain all projected targets, not necessarily
    /// concrete witnesses for each one.
    pub fn with_discovery_projection(mut self) -> Self {
        self.discovery = true;
        self
    }

    /// Charge all indirect-site projections to the caller's request allowance.
    pub fn with_solver_budget(mut self, budget: &'abi path::SolverBudget) -> Self {
        self.budget = Some(budget);
        self
    }

    /// Opt in to ordinary byte-addressed stack RAM and ABI-private locals. The
    /// caller must uphold [`frame::FrameContract::AbiPrivateLocals`], and stack
    /// callbacks must not provide MMIO, translation, or other non-RAM semantics.
    /// The frame is recovered from the exact analysis view in each request.
    pub fn with_plain_stack(mut self, abi: Abi<'abi>) -> Self {
        self.plain_stack = Some(abi);
        self
    }

    /// Return the reason for an unresolved transfer as well as complete results.
    /// Like discovery, `request.readonly` must contain genuinely immutable bytes.
    pub fn resolve_with_status(&self, request: IndirectRequest<'_>) -> Result<Resolution, String> {
        if self.limits.max_calls == 0 || self.limits.max_ticks == 0
            || self.budget.is_some_and(|budget| { let (calls, ticks) = budget.remaining(); calls == 0 || ticks == 0 })
        {
            return Ok(Resolution::BudgetExhausted);
        }
        let facts = value::analyze(request.function)?;
        let image = ReadOnlyImage::new(request.readonly)?;
        let frame = self
            .plain_stack
            .as_ref()
            .map(|abi| frame::recover(request.function, abi))
            .transpose()?;
        let mut options = if self.discovery {
            path::EncodeOptions::discovery(self.limits)
        } else {
            self.limits.into()
        };
        options.budget = self.budget;
        let Projection { solver, query_budget, guard, outputs, exact, imprecise, capped, uncapped, .. } = match path::encode(
            request.function,
            &facts,
            request.block,
            &[request.context, request.target],
            &image,
            frame.as_ref(),
            options,
        )? {
            Encode::Projected(projection) => *projection,
            Encode::Unsupported | Encode::Loop => return Ok(Resolution::Unsupported),
            Encode::Limit(_) => return Ok(Resolution::BudgetExhausted),
        };
        let &[context, pc] = outputs.as_slice() else {
            return Err("indirect path projection did not return context and PC".into());
        };
        let pc_width = solver.width(pc);
        if solver.width(context) != 32 || pc_width > 64 {
            return Ok(Resolution::Unsupported);
        }

        let mut queries = Queries::from_budget(solver, query_budget);
        if !exact {
            // A hole outside every represented path does not compromise exactness.
            // Charge proving that to the same budget as target enumeration.
            match queries.solve(&[imprecise])? {
                // Holes that every model reaches through tables over the byte budget: a
                // larger budget may model them.
                Answer::Sat(model) => {
                    return Ok(match imprecision(&mut queries, &model, &[imprecise], capped, uncapped, &[])? {
                        Imprecision::Independent(_) => Resolution::Unsupported,
                        Imprecision::Capped | Imprecision::Unknown(_) => Resolution::BudgetExhausted,
                    });
                }
                Answer::Unsat => {}
                Answer::Unknown(_) => return Ok(Resolution::BudgetExhausted),
            }
        }
        let mut targets = Vec::new();
        loop {
            match queries.solve(&[guard])? {
                Answer::Sat(model) => {
                    if targets.len() == request.max_targets {
                        return Ok(Resolution::TargetLimit);
                    }
                    let (mode, value) = (queries.value(&model, context), queries.value(&model, pc));
                    targets.push(Address {
                        context: ContextId(mode as u32),
                        pc: value,
                    });
                    // Exclude this context/PC pair from later models.
                    let t = queries.terms();
                    let (mode, value) = (t.bv_u64(mode, 32), t.bv_u64(value, pc_width));
                    let same_mode = t.eq(context, mode);
                    let same_pc = t.eq(pc, value);
                    let same = t.and2(same_mode, same_pc);
                    let other = t.not(same);
                    queries.assert(other);
                }
                Answer::Unsat => {
                    targets.sort_unstable();
                    return Ok(Resolution::Complete(targets));
                }
                Answer::Unknown(_) => return Ok(Resolution::BudgetExhausted),
            }
        }
    }
}

impl IndirectResolver for PathSatResolver<'_> {
    fn proof_kind(&self) -> ResolverProofKind {
        ResolverProofKind::SatProjection
    }

    fn resolve(&mut self, request: IndirectRequest<'_>) -> Result<IndirectTargets, String> {
        let stopped = match self.resolve_with_status(request)? {
            Resolution::Complete(targets) => return Ok(IndirectTargets {
                targets,
                exhaustive: true,
                stopped: None,
            }),
            Resolution::Unsupported => ResolverStop::Unsupported,
            Resolution::BudgetExhausted => ResolverStop::BudgetExhausted,
            Resolution::TargetLimit => ResolverStop::TargetLimit,
        };
        Ok(IndirectTargets { stopped: Some(stopped), ..IndirectTargets::default() })
    }
}
