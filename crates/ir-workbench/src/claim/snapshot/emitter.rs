//! Fetch-conditioned evidence for one bounded dynamically emitted leaf.
//! No image index, receipt resolver or standalone-IR proof can supply the body.

use super::{AssumesFrozenFetchWindow, CodeSnapshot, SnapshotOrigin};
use crate::claim::receipts;
use arch_common::MachineTarget;
use ir_analysis::snapshot::SnapshotLiftPolicy;
use ir_core::{ast::Function, provenance::Address};
pub use ir_sat::spec::emitter::{
    EmitterCheck, EmitterOutcome, MAX_EMITTED_BYTES, MAX_EMITTER_CASES,
};
use ir_sat::{
    receipt::{IrTag, Key, MachineKind, Program, ir_key},
    spec::{Observations, emitter::Leaf},
};

/// The exact bytes, placement and policy, together with the authority that
/// supplied them. Cloning the snapshot shares the immutable fetch buffer.
#[derive(Clone, Debug)]
pub(super) struct Binding {
    pub(super) snapshot: CodeSnapshot,
    pub(super) origin: SnapshotOrigin,
    pub(super) premise: AssumesFrozenFetchWindow,
}

/// A frozen entry at the beginning of a SysV x86-64 window. Only the trusted
/// snapshot lifter selects reachable machine windows. The ephemeral solver
/// subject is intentionally private: it must never become static authority.
pub struct BoundLeaf {
    binding: Binding,
    leaf: Leaf,
}

impl Binding {
    /// Both checks must use the same trusted lossless decoder. A preservation
    /// query may inspect effects up to an unresolved call; a leaf may not call.
    pub(super) fn link(
        snapshot: &CodeSnapshot,
        entry: Address,
        origin: SnapshotOrigin,
        leaf: bool,
    ) -> Result<(Self, Program), String> {
        let placement = snapshot.placement();
        let target = placement.target();
        if target != MachineTarget::X86_SYSV {
            return Err("emitted leaf requires the x86-64 SysV ABI".into());
        }
        if snapshot.bytes().len() > MAX_EMITTED_BYTES {
            return Err(format!(
                "emitted fetch window exceeds {MAX_EMITTED_BYTES} bytes"
            ));
        }
        if snapshot.policy() != SnapshotLiftPolicy::default_for(target) {
            return Err("emitted leaf requires the lossless default snapshot policy".into());
        }
        if entry.context != placement.arch_context() || !placement.extent().contains_range(entry.pc, 1) {
            return Err("emitted entry outside the snapshot placement".into());
        }
        origin.verify_against(snapshot)?;
        // A decoded byte span can contain several instruction starts. Walk the
        // original instruction edges, using the snapshot's checked fetch for
        // every start, then relift the same windows to authenticate RET sites.
        let lifter = arch_x86::AnalysisView::LOSSLESS;
        let windows =
            receipts::windows(entry, MAX_EMITTED_BYTES, target.abi().pointer_width, |at| {
                let unit = snapshot.decode_at(at, &lifter).map_err(|e| e.to_string())?;
                if leaf && unit.exits.call_site().is_some() {
                    return Err("emitted leaf cannot call another routine".into());
                }
                Ok(Some(unit))
            })?;
        let program = Program::linked(
            MachineKind::X86SysVElf64,
            target.abi(),
            &lifter,
            placement.base(),
            snapshot.bytes(),
            entry,
            &windows,
        )?;
        let binding = Self {
            snapshot: snapshot.clone(),
            origin,
            premise: AssumesFrozenFetchWindow::from_snapshot(snapshot),
        };
        Ok((binding, program))
    }
}

impl BoundLeaf {
    pub fn from_snapshot(snapshot: &CodeSnapshot, origin: SnapshotOrigin) -> Result<Self, String> {
        let (binding, program) = Binding::link(snapshot, snapshot.placement().start_address(), origin, true)?;
        Ok(Self { binding, leaf: Leaf::new(program)? })
    }

    pub fn check(&self, spec: &Function, check: EmitterCheck) -> Result<EmitterEvidence, String> {
        let outcome = self.leaf.check(spec, check)?;
        Ok(EmitterEvidence {
            binding: self.binding.clone(),
            spec: ir_key(spec),
            arguments: spec.params.len(),
            check,
            outcome,
        })
    }

    /// Replay only witnesses for this exact snapshot, provenance and spec.
    pub fn replay(
        &self,
        spec: &Function,
        evidence: &EmitterEvidence,
    ) -> Result<(Observations, Observations), String> {
        if evidence.binding.premise != self.binding.premise
            || evidence.binding.origin != self.binding.origin
        {
            return Err("emitted witness belongs to another frozen subject".into());
        }
        if evidence.spec != ir_key(spec) {
            return Err("emitted witness belongs to another specification".into());
        }
        let EmitterOutcome::Counterexample(witness) = &evidence.outcome else {
            return Err("emitted evidence has no counterexample to replay".into());
        };
        self.leaf.replay(spec, witness)
    }
}

/// Sealed evidence, including on a differential pass or counterexample. An
/// exact match remains conditional on the captured fetch window; it does not
/// establish a producer invariant or a claim about a static machine image.
#[must_use]
#[derive(Debug)]
pub struct EmitterEvidence {
    binding: Binding,
    spec: Key<IrTag>,
    arguments: usize,
    check: EmitterCheck,
    outcome: EmitterOutcome,
}

impl EmitterEvidence {
    pub fn snapshot(&self) -> &CodeSnapshot {
        &self.binding.snapshot
    }
    pub fn origin(&self) -> &SnapshotOrigin {
        &self.binding.origin
    }
    pub fn premise(&self) -> &AssumesFrozenFetchWindow {
        &self.binding.premise
    }
    pub fn spec_digest(&self) -> &[u8; 32] {
        self.spec.bytes()
    }
    pub fn argument_count(&self) -> usize {
        self.arguments
    }
    pub fn check(&self) -> EmitterCheck {
        self.check
    }
    pub fn outcome(&self) -> &EmitterOutcome {
        &self.outcome
    }
}
