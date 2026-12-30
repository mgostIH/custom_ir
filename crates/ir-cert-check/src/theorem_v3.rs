//! Symbolic theorem profile. The independently supplied statement fixes the
//! original DAG, executable namespaces, observations and permitted LRAT rules.
//! Proof declarations occupy only the suffix, never the statement's ID space.
use crate::error::{ErrorLocation, Result};
use crate::machine::{FaultProof, MachineContract};
use crate::slr1::LratProfile;
use crate::{
    CheckerBudget, CheckerLimits, ContextNode, Declaration, Ownership, Section, theorem_v2,
};
pub use theorem_v2::{Evidence, Goal, Grade, Problem, Verified};

/// Revision 2 adds statement-bound machine contracts and proof-only safety
/// obligations. The original v3 packet had neither table.
pub const PROFILE: &str = "custom-ir-symbolic-theorem-cert-v3r2";

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Artifact {
    pub theorem: theorem_v2::Artifact,
    /// One caller-selected namespace per original subject, in subject order.
    pub image_namespaces: Vec<u32>,
    /// Independently supplied layout and host stream, one per subject.
    pub machines: Vec<MachineContract>,
    /// Proof-only, in subject order. Each nonliteral layout has one entry
    /// proof followed by the transfers in phase/instruction order.
    pub faults: Vec<FaultProof>,
    pub lrat_profile: LratProfile,
    /// Auxiliary definitions are root-scoped. Locals and Skolem witnesses
    /// require exactly one Introduce or OpenWitness in the lexical tree.
    pub proof_declarations: Vec<Declaration>,
}

pub(crate) struct Profile<'a> {
    pub namespaces: &'a [u32],
    pub machines: &'a [MachineContract],
    pub faults: &'a [FaultProof],
    pub lrat: LratProfile,
}

pub fn verify(expected: &[u8], bytes: &[u8], limits: CheckerLimits) -> Result<Verified> {
    let mut budget = CheckerBudget::new(limits);
    let Artifact {
        mut theorem,
        image_namespaces,
        machines,
        faults,
        lrat_profile,
        proof_declarations,
    } = crate::wire::theorem_v3::packet(Some(expected), bytes, &mut budget)?;
    let at = ErrorLocation::new(Section::Declarations);
    let original = &mut theorem.problem.declarations;
    let prefix = original.len();
    if original
        .iter()
        .any(|d| !matches!(d.ownership, Ownership::ImmutableFormal | Ownership::Mutable))
    {
        return Err(at.invalid("proof ownership in expected declarations"));
    }
    let mut introduced = budget.filled(proof_declarations.len(), false, at)?;
    for node in &theorem.contexts {
        if let ContextNode::Introduce { declaration, .. }
        | ContextNode::OpenWitness { declaration, .. } = node
        {
            let index = (declaration.0 as usize)
                .checked_sub(prefix)
                .ok_or_else(|| at.invalid("rebinding an expected declaration"))?;
            introduced[index] = true;
        }
    }
    for (d, bound) in proof_declarations.iter().zip(introduced) {
        match d.ownership {
            Ownership::Auxiliary if !bound => (),
            Ownership::Local | Ownership::Witness if bound => (),
            Ownership::ImmutableFormal
            | Ownership::Mutable
            | Ownership::Auxiliary
            | Ownership::Local
            | Ownership::Witness => return Err(at.invalid("invalid proof declaration scope")),
        }
    }
    if !proof_declarations.is_empty() {
        let count = prefix + proof_declarations.len();
        let mut names = budget.reserve(count, at)?;
        let factor = (count.ilog2() + 1) as usize;
        for (i, d) in original.iter().chain(&proof_declarations).enumerate() {
            budget.charge((d.name.len() + 1).saturating_mul(factor), at)?;
            names.push((d.name.as_str(), i >= prefix));
        }
        names.sort_unstable();
        if names.windows(2).any(|p| p[0].0 == p[1].0 && p[1].1) {
            return Err(at.invalid("proof declaration shadows an existing name"));
        }
        let mut declarations = budget.reserve(count, at)?;
        declarations.append(original);
        declarations.extend(proof_declarations);
        *original = declarations;
    }
    theorem_v2::check(
        theorem,
        Some(Profile {
            namespaces: &image_namespaces,
            machines: &machines,
            faults: &faults,
            lrat: lrat_profile,
        }),
        expected.len(),
        budget,
    )
}
