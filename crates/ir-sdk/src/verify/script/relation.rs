use super::Body;
pub use ir_sat::proof::{
    CheckedEquivalence, CheckedRefinement, CompositionError, EquivalenceProblem, SubjectKey,
    TerminationRequirement, compose_refinements,
};

impl Body {
    /// Pin either side of an equivalence request to the selected original.
    pub fn subject_key(&self) -> SubjectKey {
        SubjectKey::new(&self.program)
    }
}
