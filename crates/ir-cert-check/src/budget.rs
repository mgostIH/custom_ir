use crate::error::{ErrorLocation, Result};

/// Operational limits, never part of the mathematical statement.
#[derive(Clone, Copy, Debug)]
pub struct CheckerLimits {
    pub max_certificate_bytes: usize,
    pub max_declarations: usize,
    pub max_expressions: usize,
    pub max_contexts: usize,
    pub max_proofs: usize,
    pub max_width: u16,
    pub max_work: usize,
    pub max_allocated_bytes: usize,
    pub max_cnf_clauses: usize,
    pub max_circuit_vars: u32,
    pub max_lrat_vars: u32,
    pub max_lrat_steps: usize,
    pub max_lrat_hints: usize,
    pub max_rat_occurrences: usize,
}

impl Default for CheckerLimits {
    fn default() -> Self {
        Self {
            max_certificate_bytes: 16 << 20,
            max_declarations: 65_536,
            max_expressions: 1_000_000,
            max_contexts: 100_000,
            max_proofs: 500_000,
            max_width: u16::MAX,
            max_work: 64 << 20,
            max_allocated_bytes: 128 << 20,
            max_cnf_clauses: 2_000_000,
            max_circuit_vars: 1_000_000,
            max_lrat_vars: 1_000_000,
            max_lrat_steps: 2_000_000,
            max_lrat_hints: 16_000_000,
            max_rat_occurrences: 8_000_000,
        }
    }
}

/// Monotone reservations include scratch arrays, even when reused memory would
/// fit. This bounds both peak space and allocation churn across proof steps.
#[derive(Debug)]
pub struct CheckerBudget {
    pub(crate) limits: CheckerLimits,
    work: usize,
    allocated: usize,
}

impl CheckerBudget {
    pub fn new(limits: CheckerLimits) -> Self {
        Self {
            limits,
            work: 0,
            allocated: 0,
        }
    }

    pub fn work(&self) -> usize {
        self.work
    }

    pub fn allocated_bytes(&self) -> usize {
        self.allocated
    }

    pub(crate) fn charge(&mut self, units: usize, at: ErrorLocation) -> Result<()> {
        if units > self.limits.max_work - self.work {
            return Err(at.exceeded("work limit"));
        }
        self.work += units;
        Ok(())
    }

    fn account<T>(&mut self, count: usize, at: ErrorLocation) -> Result<()> {
        let bytes = count
            .checked_mul(size_of::<T>())
            .ok_or_else(|| at.exceeded("allocation size"))?;
        if bytes > self.limits.max_allocated_bytes - self.allocated {
            return Err(at.exceeded("allocation limit"));
        }
        self.charge(count, at)?;
        self.allocated += bytes;
        Ok(())
    }

    pub(crate) fn account_bytes(&mut self, bytes: usize, at: ErrorLocation) -> Result<()> {
        if bytes > self.limits.max_allocated_bytes - self.allocated {
            return Err(at.exceeded("allocation limit"));
        }
        self.charge(bytes, at)?;
        self.allocated += bytes;
        Ok(())
    }

    pub(crate) fn reserve<T>(&mut self, count: usize, at: ErrorLocation) -> Result<Vec<T>> {
        self.account::<T>(count, at)?;
        let mut vec = Vec::new();
        vec.try_reserve_exact(count)
            .map_err(|_| at.exceeded("allocation failed"))?;
        Ok(vec)
    }

    /// Only for scratch whose final size is not known before traversal.
    pub(crate) fn push<T>(&mut self, vec: &mut Vec<T>, value: T, at: ErrorLocation) -> Result<()> {
        if vec.len() == vec.capacity() {
            let extra = vec.len().max(4);
            self.account::<T>(extra, at)?;
            vec.try_reserve_exact(extra)
                .map_err(|_| at.exceeded("scratch allocation failed"))?;
        }
        vec.push(value);
        Ok(())
    }

    pub(crate) fn filled<T: Copy>(
        &mut self,
        count: usize,
        value: T,
        at: ErrorLocation,
    ) -> Result<Vec<T>> {
        let mut vec = self.reserve(count, at)?;
        vec.resize(count, value);
        Ok(vec)
    }
}
