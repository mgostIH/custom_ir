use super::{AttemptBudget, CheckError, CheckedRefinement, ProofPlan, RawExprArena, Solver};
pub use ir_sat::proof::{
    Consume, ConsumeProof, ObservationPolicy, StreamDomain, StreamInput, StreamMonitor,
    StreamPoint, StreamSpec,
};

impl ProofPlan<'_> {
    /// Consume the plan so no script can change monitor updates before the
    /// original-IR check. This yields live refinement evidence, not a receipt.
    pub fn check_refinement(
        self,
        s: &mut Solver,
        raw: &RawExprArena,
        monitor: StreamMonitor,
        edge_budget: usize,
    ) -> Result<CheckedRefinement, CheckError> {
        monitor
            .check(raw, s.checker()?, self.procedure, edge_budget)
            .map_err(CheckError::Kernel)
    }

    pub fn check_refinement_with_budget(
        self,
        s: &mut Solver,
        raw: &RawExprArena,
        monitor: StreamMonitor,
        edge_budget: usize,
        attempt: &mut AttemptBudget,
    ) -> Result<CheckedRefinement, CheckError> {
        monitor
            .check_with_budget(raw, s.checker()?, self.procedure, edge_budget, attempt)
            .map_err(CheckError::Kernel)
    }
}
