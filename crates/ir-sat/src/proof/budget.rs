//! Whole-attempt accounting. Reservations are made before construction;
//! solver batches are charged even when the query fails or overshoots.

use sat_smt::{Reason, SolveResult, Solver};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

macro_rules! counters {
    ($($field:ident : $weight:literal),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
        pub struct Work { $(pub $field: u64),+ }

        impl Work {
            pub const UNLIMITED: Self = Self { $($field: u64::MAX),+ };

            pub fn score(self) -> u64 {
                0u64$(.saturating_add(self.$field.saturating_mul($weight)))+
            }

            pub fn delta_since(self, prior: Self) -> Self {
                Self { $($field: self.$field.saturating_sub(prior.$field)),+ }
            }

            fn add(self, batch: Self) -> Self {
                Self { $($field: self.$field.saturating_add(batch.$field)),+ }
            }

            fn min_with(self, cap: Self) -> Self {
                Self { $($field: self.$field.min(cap.$field)),+ }
            }

            fn check(self, limit: Self) -> Result<(), Exhaustion> {
                $(if self.$field > limit.$field {
                    return Err(Exhaustion::BudgetExceeded(stringify!($field)));
                })+
                Ok(())
            }
        }
    };
}

// gf2_packed_work is a diagnostic subset of linear_work, not extra ticks.
counters! {
    ir_steps: 1, cfg_edges: 1, merge_cells: 1, expression_nodes: 1,
    normalized_bits: 1, packed_words: 1, algebra_work: 1,
    sat_gates: 4, cdcl_ticks: 1, exhaustive_points: 1, linear_work: 1, gf2_packed_work: 0,
    experiments: 1, replay_steps: 1, certificate_bytes: 1, checker_work: 1,
}

impl Work {
    pub fn solver(s: &Solver) -> Self {
        let stats = s.stats();
        Self {
            cdcl_ticks: stats.cdcl_ticks,
            linear_work: stats.linear_work,
            gf2_packed_work: stats.gf2_packed_work,
            sat_gates: stats.gates,
            exhaustive_points: u64::try_from(stats.exhaustive_points).unwrap_or(u64::MAX),
            ..Self::default()
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Peaks {
    pub live_nodes: u64,
    pub retained_bytes: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Exhaustion {
    BudgetExceeded(&'static str),
    Cancelled,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofProductionFailure {
    Exhausted(Exhaustion),
    UnsupportedRule,
    MissingOrigin,
    InvalidEvidence,
}

#[derive(Debug)]
pub struct AttemptBudget {
    limits: Work,
    score_limit: u64,
    peak_limits: Peaks,
    spent: Work,
    peaks: Peaks,
    retained: u64,
    cancelled: Arc<AtomicBool>,
}

// sat-smt refreshes the arena limit from Config only when a check starts.
pub(super) fn terms_over_limit(s: &Solver) -> bool {
    s.over_limit() || s.len() as u64 > s.config().term_limit
}

struct QueryLimits<'a> {
    solver: &'a mut Solver,
    ticks: Option<u64>,
    points: u128,
}

impl Drop for QueryLimits<'_> {
    fn drop(&mut self) {
        self.solver.set_tick_limit(self.ticks);
        self.solver.set_exhaustive_limit(self.points);
    }
}

/// Per-query allowances may tighten, but never replace, the caller's limits.
/// Drop restores both settings even when the solver unwinds.
pub(super) fn check_limited(
    s: &mut Solver,
    roots: &[sat_smt::Term],
    ticks: u64,
    points: u64,
) -> SolveResult {
    let saved = QueryLimits {
        ticks: s.config().tick_limit,
        points: s.config().exhaustive_limit,
        solver: s,
    };
    saved
        .solver
        .set_tick_limit(Some(ticks.min(saved.ticks.unwrap_or(u64::MAX))));
    saved
        .solver
        .set_exhaustive_limit(saved.points.min(points.into()));
    saved.solver.check_sat_assuming(roots)
}

/// Solver nodes survive unwinding, including a panic in a telemetry sink.
/// Account the batch exactly once without changing the mid-batch allowance.
struct NodeBatch<'a> {
    solver: &'a mut Solver,
    attempt: &'a mut AttemptBudget,
    start: usize,
}

impl Drop for NodeBatch<'_> {
    fn drop(&mut self) {
        let spent = &mut self.attempt.spent.expression_nodes;
        *spent = spent.saturating_add(self.solver.len().saturating_sub(self.start) as u64);
    }
}

struct Retained<'a> {
    budget: &'a mut AttemptBudget,
    prior: u64,
}

impl Drop for Retained<'_> {
    fn drop(&mut self) {
        self.budget.retained = self.prior;
    }
}

impl AttemptBudget {
    pub fn new(limits: Work, score_limit: u64) -> Self {
        Self {
            limits,
            score_limit,
            peak_limits: Peaks {
                live_nodes: u64::MAX,
                retained_bytes: u64::MAX,
            },
            spent: Work::default(),
            peaks: Peaks::default(),
            retained: 0,
            cancelled: Arc::default(),
        }
    }

    pub fn with_peaks(mut self, limits: Peaks) -> Self {
        self.peak_limits = limits;
        self
    }
    pub fn spent(&self) -> Work {
        self.spent
    }
    pub fn peaks(&self) -> Peaks {
        self.peaks
    }
    pub fn cancellation(&self) -> Arc<AtomicBool> {
        Arc::clone(&self.cancelled)
    }

    pub(crate) fn remaining_score(&self) -> u64 {
        self.score_limit.saturating_sub(self.spent.score())
    }

    /// Runs `f` under a child budget whose remaining work/score allowance is
    /// intersected with `work_cap` and `score_cap`, sharing the caller's
    /// cancellation token and preserving prior `spent`, `limits`, `score_limit`,
    /// and `peak_limits`. Merges delta `spent` and max `peaks` back on return.
    pub(crate) fn run_capped<T>(
        &mut self,
        work_cap: Work,
        score_cap: u64,
        f: impl FnOnce(&mut Self) -> T,
    ) -> Result<(T, Work), Exhaustion> {
        self.check(self.spent)?;
        let caller_rem = self.limits.delta_since(self.spent);
        let caller_score_rem = self.remaining_score();
        let child_limit = caller_rem.min_with(work_cap);
        let child_score = caller_score_rem.min(score_cap);
        let child_peaks = Peaks {
            live_nodes: self.peak_limits.live_nodes,
            retained_bytes: self
                .peak_limits
                .retained_bytes
                .saturating_sub(self.retained),
        };
        let child = Self {
            limits: child_limit,
            score_limit: child_score,
            peak_limits: child_peaks,
            spent: Work::default(),
            peaks: Peaks::default(),
            retained: 0,
            cancelled: Arc::clone(&self.cancelled),
        };
        struct MergeChild<'a> {
            parent: &'a mut AttemptBudget,
            child: AttemptBudget,
        }
        impl Drop for MergeChild<'_> {
            fn drop(&mut self) {
                let delta = self.child.spent;
                self.parent.spent = self.parent.spent.add(delta);
                self.parent.peaks.live_nodes = self
                    .parent
                    .peaks
                    .live_nodes
                    .max(self.child.peaks.live_nodes);
                self.parent.peaks.retained_bytes = self.parent.peaks.retained_bytes.max(
                    self.parent
                        .retained
                        .saturating_add(self.child.peaks.retained_bytes),
                );
            }
        }
        let mut guard = MergeChild {
            parent: self,
            child,
        };
        let out = f(&mut guard.child);
        let delta = guard.child.spent;
        drop(guard);
        Ok((out, delta))
    }

    fn check(&self, work: Work) -> Result<(), Exhaustion> {
        if self.cancelled.load(Ordering::Relaxed) {
            return Err(Exhaustion::Cancelled);
        }
        work.check(self.limits)?;
        if work.score() > self.score_limit {
            return Err(Exhaustion::BudgetExceeded("score"));
        }
        Ok(())
    }

    pub(super) fn preflight(&self, work: Work) -> Result<(), Exhaustion> {
        self.check(self.spent.add(work))
    }

    pub(super) fn fits_live(&self, live_nodes: u64) -> bool {
        live_nodes <= self.peak_limits.live_nodes
    }

    /// Nested results coexist: the lowering, summary and proof plan must
    /// fit together, not just individually. Release the prefix on error too.
    pub(super) fn with_retained<T>(
        &mut self,
        bytes: usize,
        build: impl FnOnce(&mut Self) -> Result<T, super::Error>,
    ) -> Result<T, super::Error> {
        self.reserve(
            Work::default(),
            Peaks {
                retained_bytes: bytes as u64,
                ..Peaks::default()
            },
        )?;
        let guard = Retained {
            prior: self.retained,
            budget: self,
        };
        guard.budget.retained = guard.prior.saturating_add(bytes as u64);
        build(guard.budget)
    }

    pub fn reserve(&mut self, work: Work, live: Peaks) -> Result<(), Exhaustion> {
        let total = self.spent.add(work);
        self.check(total)?;
        if live.live_nodes > self.peak_limits.live_nodes {
            return Err(Exhaustion::BudgetExceeded("live_nodes"));
        }
        let retained = self.retained.saturating_add(live.retained_bytes);
        if retained > self.peak_limits.retained_bytes {
            return Err(Exhaustion::BudgetExceeded("retained_bytes"));
        }
        self.spent = total;
        self.peaks.live_nodes = self.peaks.live_nodes.max(live.live_nodes);
        self.peaks.retained_bytes = self.peaks.retained_bytes.max(retained);
        Ok(())
    }

    pub fn charge_batch(&mut self, work: Work) -> Result<(), Exhaustion> {
        self.spent = self.spent.add(work);
        self.check(self.spent)
    }

    pub(super) fn with_node_batch<T>(
        &mut self,
        s: &mut Solver,
        run: impl FnOnce(&mut Solver, &mut Self) -> T,
    ) -> Result<T, Exhaustion> {
        let batch = NodeBatch {
            start: s.len(),
            solver: s,
            attempt: self,
        };
        let result = run(batch.solver, batch.attempt);
        drop(batch);
        self.check(self.spent)?;
        Ok(result)
    }

    pub(super) fn reserve_nodes(&mut self, live: usize, count: usize) -> Result<(), Exhaustion> {
        self.reserve(
            Work {
                expression_nodes: count as u64,
                ..Work::default()
            },
            Peaks {
                live_nodes: live as u64,
                ..Peaks::default()
            },
        )
    }

    pub(super) fn query(
        &mut self,
        s: &mut Solver,
        roots: &[sat_smt::Term],
    ) -> Result<SolveResult, Exhaustion> {
        super::telemetry::observe(s, roots.len(), |s| self.query_inner(s, roots))
    }

    fn query_inner(
        &mut self,
        s: &mut Solver,
        roots: &[sat_smt::Term],
    ) -> Result<SolveResult, Exhaustion> {
        self.reserve(
            Work {
                checker_work: 1,
                ..Work::default()
            },
            Peaks {
                live_nodes: s.len() as u64,
                ..Peaks::default()
            },
        )?;
        if terms_over_limit(s) {
            return Ok(SolveResult::Unknown(Reason::TermLimit));
        }
        let remaining = self.limits.delta_since(self.spent);
        let score = self.score_limit.saturating_sub(self.spent.score());
        // `tick_limit` covers linear work, gates and CDCL together. Only
        // the score is a shared allowance; charge each dimension from its
        // measured delta, including queries that never enter CDCL.
        // Zero in the solver configuration disables enumeration. Do not
        // silently change backend when an enabled dimension runs out.
        if remaining.exhaustive_points == 0 && s.config().exhaustive_limit != 0 {
            return Err(Exhaustion::BudgetExceeded("exhaustive_points"));
        }
        let before = Work::solver(s);
        let result = check_limited(s, roots, score, remaining.exhaustive_points.min(score));
        self.charge_batch(Work::solver(s).delta_since(before))?;
        // Theory lemmas (notably extensionality witnesses) can grow Terms.
        self.reserve_nodes(s.len(), 0)?;
        if matches!(result, SolveResult::Unknown(Reason::TickLimit))
            && s.config().tick_limit.is_none_or(|limit| score <= limit)
        {
            return Err(Exhaustion::BudgetExceeded("score"));
        }
        Ok(result)
    }
}
