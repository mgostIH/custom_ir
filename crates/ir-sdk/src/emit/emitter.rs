//! Bounded checks of a concrete output of a code emitter.

use crate::frozen::{BindingError, PreservationEvidence, PreservationOutcome};
pub use arch_common::MachineTarget;
use ir_analysis::snapshot::{CodeSnapshot, PlacementBinding, SnapshotLiftPolicy};
use ir_core::ast::Function;
use ir_sat::spec::Observations;
pub use ir_workbench::claim::snapshot::{
    AssumesFrozenFetchWindow,
    emitter::{
        EmitterCheck, EmitterEvidence, EmitterOutcome, MAX_EMITTED_BYTES, MAX_EMITTER_CASES,
    },
};
use ir_workbench::claim::snapshot::{SnapshotOrigin, emitter::BoundLeaf};

/// One frozen x86-64 SysV integer leaf. The first byte is the entry. The
/// specification is a pure, acyclic IR function taking at most six `bv64`
/// arguments in SysV order (RDI, RSI, RDX, RCX, R8, R9) and returning a single
/// `bv64` in RAX. Only the return instruction may access memory. No emitted
/// instruction runs on the host.
///
/// ```
/// use ir_sdk::emit::{EmittedLeaf, EmitterOutcome, MachineTarget};
/// let leaf = EmittedLeaf::new(0x500000, &[0x48, 0x89, 0xf8, 0xc3], MachineTarget::X86_SYSV)?;
/// let (spec, _) = ir_sdk::standalone::parse("fn @identity(%x: bv64) -> bv64 { entry: ret %x }")?;
/// let evidence = leaf.exact(&spec)?;
/// assert!(matches!(evidence.outcome(), EmitterOutcome::Conditional { .. }));
/// assert_eq!(evidence.premise().base(), 0x500000);
/// # Ok::<(), String>(())
/// ```
///
/// A frozen fetch premise is not a static machine proof:
/// ```compile_fail,E0308
/// use ir_sdk::emit::AssumesFrozenFetchWindow;
/// use ir_workbench::claim::ProvedOnMachine;
/// fn static_proof(_: ProvedOnMachine) {}
/// fn promote(window: AssumesFrozenFetchWindow) { static_proof(window); }
/// ```
/// Even the exact outcome cannot be promoted to closed equivalence:
/// ```compile_fail,E0308
/// use ir_sdk::emit::EmitterEvidence;
/// use ir_workbench::claim::ClosedEquivalence;
/// fn closed(_: ClosedEquivalence) {}
/// fn promote(evidence: EmitterEvidence) { closed(evidence); }
/// ```
/// ```compile_fail,E0277
/// use ir_sdk::emit::EmitterEvidence;
/// use ir_workbench::claim::ProvedOnMachine;
/// fn promote(evidence: EmitterEvidence) -> ProvedOnMachine { evidence.into() }
/// ```
pub struct EmittedLeaf(BoundLeaf);

impl EmittedLeaf {
    /// Freeze detached bytes at their actual virtual address. The caller's
    /// explicit target is checked; the same bytes under Win64 are not SysV.
    pub fn new(base: u64, bytes: &[u8], target: MachineTarget) -> Result<Self, String> {
        if bytes.len() > MAX_EMITTED_BYTES {
            return Err(format!(
                "emitted fetch window exceeds {MAX_EMITTED_BYTES} bytes"
            ));
        }
        let placement =
            PlacementBinding::new(base, bytes.len(), arch_common::registers::x86::LONG, target)
                .map_err(|e| e.to_string())?;
        let snapshot = CodeSnapshot::new(placement, bytes, SnapshotLiftPolicy::default_for(target))
            .map_err(|e| e.to_string())?;
        Self::from_snapshot(&snapshot, SnapshotOrigin::detached_bytes(&snapshot))
    }

    /// Keep a materializer's original provenance. A sandbox origin cannot be
    /// transplanted onto different bytes, placements or lifting policies.
    pub fn from_snapshot(snapshot: &CodeSnapshot, origin: SnapshotOrigin) -> Result<Self, String> {
        BoundLeaf::from_snapshot(snapshot, origin).map(Self)
    }

    /// Verify the same bytes and origin after preservation, without silently
    /// moving an interior handoff to byte zero. The leaf check has its own
    /// universal ABI domain and remains conditional on instruction fetch.
    pub fn from_preserved(evidence: &PreservationEvidence) -> Result<Self, BindingError> {
        if evidence.outcome() != PreservationOutcome::Preserved {
            return Err(BindingError::NotPreserved);
        }
        let snapshot = evidence.snapshot();
        if evidence.entry() != snapshot.placement().start_address() {
            return Err(BindingError::EntryMismatch);
        }
        Self::from_snapshot(snapshot, evidence.origin().clone()).map_err(BindingError::Lift)
    }

    /// Check all valid ABI entries under the frozen fetch premise. Unsupported
    /// execution and budget exhaustion are errors, never affirmative evidence.
    pub fn exact(&self, spec: &Function) -> Result<EmitterEvidence, String> {
        self.0.check(spec, EmitterCheck::Exact)
    }

    /// Check `1..=MAX_EMITTER_CASES` deterministic concrete cases. A passing
    /// sample is not an equivalence proof, even for a constant function.
    pub fn differential(&self, spec: &Function, cases: usize) -> Result<EmitterEvidence, String> {
        self.0.check(spec, EmitterCheck::Differential { cases })
    }

    /// Reproduce a counterexample on the original leaf and spec, in that order.
    pub fn replay(
        &self,
        spec: &Function,
        evidence: &EmitterEvidence,
    ) -> Result<(Observations, Observations), String> {
        self.0.replay(spec, evidence)
    }
}
