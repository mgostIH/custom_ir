//! Attempt to refute a register observation without treating it as a premise.
use crate::{
    error::{Result, SdkError},
    program::CodeState,
    target::Target,
    view::FuncRef,
};
pub use ir_workbench::evidence::challenge::{
    Evidence, Observation, Options, Report, Request, challenge,
};

impl<T: Target, K: CodeState> FuncRef<'_, T, K> {
    /// Bind image, entry, ISA and phase to this exact revision before checking an observation.
    pub fn challenge(
        self,
        request: &Request,
        evidence: Evidence<'_>,
        options: Options<'_>,
    ) -> Result<Report> {
        challenge(
            self.code().image(),
            self.address(),
            request,
            evidence,
            options,
        )
        .map_err(SdkError::analysis)
    }
}
