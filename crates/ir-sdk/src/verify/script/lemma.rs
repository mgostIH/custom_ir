//! Open equations use the pre-rewrite arena so simplifying a template cannot
//! hide a declaration or an escaping binder from the checker.

use super::{BlockId, CheckError, ProofPlan, Solver, label_ok};
pub use ir_sat::proof::{
    ArrayIndexWidth, CheckedTermLemma, DeclId, Direction, ExprId, LemmaApplication, LemmaStatement,
    MachineBindings, MachineSlot, RawExprArena, RawOp, RawSort, TheoremId, TypedParameter,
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
}

impl ProofPlan<'_> {
    /// Require both the context and the instantiated equality at block entry.
    pub fn use_lemma(
        &mut self,
        s: &mut Solver,
        raw: &RawExprArena,
        block: BlockId,
        label: impl Into<String>,
        application: &LemmaApplication,
        bindings: &MachineBindings,
    ) -> Result<&mut Self, CheckError> {
        let label = label.into();
        label_ok(&label).map_err(CheckError::Kernel)?;
        self.procedure
            .use_lemma(s.checker()?, raw, block, label, application, bindings)
            .map_err(CheckError::Kernel)?;
        Ok(self)
    }
}
