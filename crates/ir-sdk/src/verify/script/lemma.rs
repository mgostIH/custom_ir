//! Open equations use the pre-rewrite arena so simplifying a template cannot
//! hide a declaration or an escaping binder from the checker.

use super::{BlockId, CheckError, ProofPlan, Solver, label_ok};
pub use ir_sat::proof::{
    ArrayIndexWidth, AttemptBudget, CheckedTermLemma, DeclId, Direction, Exhaustion, ExprId,
    GuardedEquality, LemmaApplication, LemmaStatement, MachineBindings, MachineSlot, Peaks,
    RawExprArena, RawOp, RawSort, TheoremId, TypedParameter, Work,
};

impl Solver {
    pub fn prove_lemma(
        &mut self,
        raw: &RawExprArena,
        statement: LemmaStatement,
        dependencies: &[LemmaApplication],
    ) -> Result<CheckedTermLemma, CheckError> {
        statement
            .prove(raw, self.checker()?, dependencies)
            .map_err(CheckError::Kernel)
    }

    pub fn prove_lemma_with_budget(
        &mut self,
        raw: &RawExprArena,
        statement: LemmaStatement,
        dependencies: &[LemmaApplication],
        attempt: &mut AttemptBudget,
    ) -> Result<CheckedTermLemma, CheckError> {
        statement
            .prove_with_budget(raw, self.checker()?, dependencies, attempt)
            .map_err(CheckError::Kernel)
    }

    pub fn instantiate_lemma(
        &mut self,
        raw: &mut RawExprArena,
        lemma: &CheckedTermLemma,
        pairs: &[(DeclId, ExprId)],
        context: &[ExprId],
        direction: Direction,
    ) -> Result<LemmaApplication, CheckError> {
        lemma
            .use_lemma(raw, self.checker()?, pairs, context, direction)
            .map_err(CheckError::Kernel)
    }

    pub fn instantiate_lemma_with_budget(
        &mut self,
        raw: &mut RawExprArena,
        lemma: &CheckedTermLemma,
        pairs: &[(DeclId, ExprId)],
        context: &[ExprId],
        direction: Direction,
        attempt: &mut AttemptBudget,
    ) -> Result<LemmaApplication, CheckError> {
        lemma
            .use_lemma_with_budget(raw, self.checker()?, pairs, context, direction, attempt)
            .map_err(CheckError::Kernel)
    }
}

impl ProofPlan<'_> {
    /// Prove the local guard at block entry and reuse the checked equality.
    pub fn use_lemma(
        &mut self,
        s: &mut Solver,
        raw: &RawExprArena,
        block: BlockId,
        label: impl Into<String>,
        application: &LemmaApplication,
        bindings: &MachineBindings,
    ) -> Result<GuardedEquality, CheckError> {
        let label = label.into();
        label_ok(&label).map_err(CheckError::Kernel)?;
        self.procedure
            .use_lemma(s.checker()?, raw, block, label, application, bindings)
            .map_err(CheckError::Kernel)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn use_lemma_with_budget(
        &mut self,
        s: &mut Solver,
        raw: &RawExprArena,
        block: BlockId,
        label: impl Into<String>,
        application: &LemmaApplication,
        bindings: &MachineBindings,
        attempt: &mut AttemptBudget,
    ) -> Result<GuardedEquality, CheckError> {
        let label = label.into();
        label_ok(&label).map_err(CheckError::Kernel)?;
        self.procedure
            .use_lemma_with_budget(
                s.checker()?,
                raw,
                block,
                label,
                application,
                bindings,
                attempt,
            )
            .map_err(CheckError::Kernel)
    }
}
