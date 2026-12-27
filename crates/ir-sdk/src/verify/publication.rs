//! Image-bound verification. A stored package proposes evidence; it never supplies
//! the subject, specification, requested domain, policy or expected method.
use crate::{Base, CalleePolicy, FuncRef, MxcsrPolicy, Target};
use ir_core::ast::Function;
use ir_sat::{
    receipt::{ExactMethod, Refusal},
    spec::{Contract, ExactLimits},
};
use ir_workbench::claim::publication::{self, Operation};
use std::path::Path;

/// Inputs to a reproducible v5 interface check on an unmodified program.
/// The default is checked MXCSR, SMT for straight-line code and induction
/// for annotated loops. Supply the same options when reopening a receipt.
pub struct Verification<'a, T: Target> {
    function: FuncRef<'a, T, Base>,
    specification: Function,
    contract: Contract,
    method: ExactMethod,
    mxcsr: MxcsrPolicy,
    callees: CalleePolicy,
    dependencies: Option<&'a Path>,
}

impl<'a, T: Target> FuncRef<'a, T, Base> {
    /// Select a specification and unbound contract. The original guest is
    /// reacquired on each operation, including re-admission.
    pub fn verification(&self, specification: Function, contract: Contract) -> Verification<'a, T> {
        let method = if contract.loops.is_empty() {
            ExactMethod::ExactSmtUnsat
        } else {
            ExactMethod::ExactInductive
        };
        Verification {
            function: *self,
            specification,
            contract,
            method,
            mxcsr: MxcsrPolicy::Checked,
            callees: CalleePolicy::ProjectVerified,
            dependencies: None,
        }
    }
}

impl<'a, T: Target> Verification<'a, T> {
    /// Set the exact proof method expected in the checked manifest.
    pub fn method(mut self, method: ExactMethod) -> Self {
        self.method = method;
        self
    }
    /// Select the operation-site MXCSR premise explicitly.
    pub fn mxcsr(mut self, policy: MxcsrPolicy) -> Self {
        self.mxcsr = policy;
        self
    }
    /// Reacquire and check the callees in this package before binding them.
    pub fn dependencies(mut self, dir: &'a Path) -> Self {
        self.dependencies = Some(dir);
        self
    }
    /// Select how the rechecker handles callee applications.
    pub fn callees(mut self, policy: CalleePolicy) -> Self {
        self.callees = policy;
        self
    }

    fn prepare(&self) -> Result<publication::Prepared, Refusal> {
        let code = self.function.code();
        publication::reacquire(
            code.image(),
            code.base.source().map(std::sync::Arc::as_ref),
            self.function.address(),
            self.mxcsr,
            self.dependencies,
        )
    }

    /// Check fixed SP/link behavior without widening the entry domain or
    /// issuing a proof. A successful diagnostic does not discharge premises.
    pub fn check_frame(&self, limits: ExactLimits) -> Result<String, Refusal> {
        let prepared = self.prepare()?;
        let mut contract = self.contract.clone();
        prepared.bind(&mut contract, limits.max_bytes)?;
        ir_sat::spec::parametric::check_frame(prepared.program(), &contract, limits)
            .map_err(Refusal::Invalid)
    }

    /// Verify, publish, and recheck the persisted package. Inspect the returned
    /// scope: partial correctness or conditional evidence is not closed totality.
    pub fn publish(self, dir: &Path) -> Result<publication::CheckedReceipt, Refusal> {
        self.check(Operation::Publish, dir)
    }
    /// Re-open and re-verify against this exact image, entry, policy and claim.
    pub fn admit(self, dir: &Path) -> Result<publication::CheckedReceipt, Refusal> {
        self.check(Operation::Admit, dir)
    }
    fn check(
        self,
        operation: Operation,
        dir: &Path,
    ) -> Result<publication::CheckedReceipt, Refusal> {
        self.prepare()?.check(
            operation,
            dir,
            self.specification,
            self.contract,
            self.method,
            super::callee_policy(self.callees),
        )
    }
}
