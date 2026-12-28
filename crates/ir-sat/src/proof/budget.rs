//! Whole-attempt accounting. Reservations are made before construction;
//! solver batches are charged even when the query fails or overshoots.

use sat_smt::{SolveResult, Solver};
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
    cancelled: Arc<AtomicBool>,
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

    pub fn reserve(&mut self, work: Work, live: Peaks) -> Result<(), Exhaustion> {
        let total = self.spent.add(work);
        self.check(total)?;
        if live.live_nodes > self.peak_limits.live_nodes {
            return Err(Exhaustion::BudgetExceeded("live_nodes"));
        }
        if live.retained_bytes > self.peak_limits.retained_bytes {
            return Err(Exhaustion::BudgetExceeded("retained_bytes"));
        }
        self.spent = total;
        self.peaks.live_nodes = self.peaks.live_nodes.max(live.live_nodes);
        self.peaks.retained_bytes = self.peaks.retained_bytes.max(live.retained_bytes);
        Ok(())
    }

    pub fn charge_batch(&mut self, work: Work) -> Result<(), Exhaustion> {
        self.spent = self.spent.add(work);
        self.check(self.spent)
    }

    pub(super) fn query(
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
        let before = Work::solver(s);
        let ticks = s.config().tick_limit;
        let points = s.config().exhaustive_limit;
        let remaining = self.score_limit.saturating_sub(self.spent.score());
        s.set_tick_limit(Some(remaining.min(ticks.unwrap_or(u64::MAX))));
        s.set_exhaustive_limit(points.min(remaining.into()));
        let result = s.check_sat_assuming(roots);
        s.set_tick_limit(ticks);
        s.set_exhaustive_limit(points);
        self.charge_batch(Work::solver(s).delta_since(before))?;
        Ok(result)
    }
}
