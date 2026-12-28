//! Checked original-IR theorems. This is not a v5 invocation receipt or
//! authority to replace a machine call. JSON is only a comparison record.
//!
//! ```compile_fail
//! use ir_workbench::claim::script::SealedTheorem;
//! let _ = serde_json::from_str::<SealedTheorem>("{}");
//! ```
//! ```compile_fail
//! use ir_workbench::claim::script::{Certificate, SealedTheorem};
//! fn forge(dto: Certificate) -> SealedTheorem { dto.into() }
//! ```
//! ```compile_fail
//! use ir_workbench::claim::script::{Certificate, SealedTheorem};
//! fn replace(theorem: SealedTheorem, certificate: Certificate) -> SealedTheorem {
//!     SealedTheorem { certificate, ..theorem }
//! }
//! ```

use arch_common::hex_bytes;
use ir_sat::{
    proof::{self, CheckedSummary, EvidenceKind, Procedure, Slice, Solver, State, Term, Terms},
    receipt::{Origin, ir_key},
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

pub const THEOREM_CERT_PROFILE: &str = "custom-ir-theorem-cert-v1";
pub const THEOREM_CERT_VERSION: u32 = 1;

/// Canonically ordered QF_ABV DAG. Ordinals are record-local, never arena
/// handles. Distinct declarations remain distinct even if their names agree.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Expression {
    pub sort: String,
    pub operation: String,
    pub arguments: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Obligation {
    pub from: String,
    pub to: usize,
    pub goal: String,
    pub label: String,
    pub evidence: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Subject {
    pub original_ir: String,
    pub body: String,
    pub image: Option<String>,
    pub mapping: Option<String>,
    pub machine: String,
    pub abi: String,
    pub abi_digest: String,
    pub entry: u64,
    pub context: u32,
    pub fetch: String,
    pub environment: BTreeSet<String>,
    pub scope: String,
    pub termination: String,
    /// Roots include the entire entry bank, parameters, initial RAM and
    /// ghosts, requested and proposed domains, layout, and exit relation.
    pub roots: BTreeMap<String, usize>,
    pub terms: Vec<Expression>,
    pub obligations: Vec<Obligation>,
}

/// Untrusted, portable projection. Deserialization grants no capability.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub profile: String,
    pub version: u32,
    pub root: String,
    pub subjects: BTreeMap<String, Subject>,
    pub dependencies: BTreeMap<String, BTreeSet<String>>,
}

impl Certificate {
    pub fn canonical_json(&self) -> Result<Vec<u8>, Error> {
        serde_json::to_vec(self).map_err(|e| Error::Encoding(e.to_string()))
    }
}

#[derive(Debug)]
pub struct SealedTheorem {
    certificate: Certificate,
    summary: CheckedSummary,
}

impl SealedTheorem {
    pub fn certificate(&self) -> &Certificate {
        &self.certificate
    }
    pub fn summary(&self) -> &CheckedSummary {
        &self.summary
    }
    pub fn canonical_json(&self) -> Result<Vec<u8>, Error> {
        self.certificate.canonical_json()
    }
}

#[derive(Debug, Eq, PartialEq)]
pub enum Error {
    Kernel(proof::Error),
    Encoding(String),
    Profile,
    Mismatch,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Kernel(err) => err.fmt(f),
            Self::Encoding(detail) => write!(f, "theorem certificate JSON: {detail}"),
            Self::Profile => f.write_str("unsupported theorem certificate profile"),
            Self::Mismatch => f.write_str("certificate differs from rechecked canonical theorem"),
        }
    }
}
impl std::error::Error for Error {}

fn state_roots(roots: &mut BTreeMap<String, Term>, prefix: &str, state: &State) {
    roots.insert(format!("{prefix}.ram"), state.ram());
    for (&id, &t) in state.registers() {
        roots.insert(format!("{prefix}.reg.{}", id.0), t);
    }
    for (&id, &t) in state.values() {
        roots.insert(format!("{prefix}.arg.{}", id.0), t);
    }
    for (name, &t) in state.ghosts().slots() {
        roots.insert(format!("{prefix}.ghost.{name}"), t);
    }
    for (i, &t) in state.returns().iter().enumerate() {
        roots.insert(format!("{prefix}.return.{i}"), t);
    }
    if let Some((context, target)) = state.transfer() {
        roots.insert(format!("{prefix}.context"), context);
        roots.insert(format!("{prefix}.target"), target);
    }
}

fn statement(s: &Terms, summary: &CheckedSummary) -> (BTreeMap<String, usize>, Vec<Expression>) {
    let mut roots = BTreeMap::new();
    roots.insert("requested".into(), summary.requires());
    roots.insert("proved".into(), summary.proposed());
    state_roots(&mut roots, "entry", summary.entry());
    state_roots(&mut roots, "exit", summary.exit());
    let mut span = |prefix: String, slice: Slice| {
        roots.insert(format!("{prefix}.base"), slice.base());
        roots.insert(format!("{prefix}.length"), slice.length());
    };
    for (i, &r) in summary.layout().reads.iter().enumerate() {
        span(format!("reads.{i}"), r);
    }
    for (i, &r) in summary.layout().modifies.iter().enumerate() {
        span(format!("modifies.{i}"), r);
    }
    for (i, &(a, b)) in summary.layout().disjoint.iter().enumerate() {
        span(format!("disjoint.{i}.left"), a);
        span(format!("disjoint.{i}.right"), b);
    }
    for (name, t) in summary.ensures().assertions() {
        roots.insert(format!("ensures.{name}"), *t);
    }
    for fact in summary.ensures().universals() {
        let (lo, hi) = fact.bounds();
        let prefix = format!("forall.{}", fact.label());
        roots.insert(format!("{prefix}.lo"), lo);
        if let Some(hi) = hi {
            roots.insert(format!("{prefix}.hi"), hi);
        }
        roots.insert(format!("{prefix}.binder"), fact.binder());
        roots.insert(format!("{prefix}.predicate"), fact.body());
        if let Some(base) = fact.read_base() {
            roots.insert(format!("{prefix}.read_base"), base);
        }
    }
    let mut ids = BTreeMap::new();
    let mut terms = Vec::new();
    for term in s.topological(&roots.values().copied().collect::<Vec<_>>()) {
        let operation = if let Some(name) = s.var_name(term) {
            format!("var:{name}")
        } else if let Some(value) = s.bv_value(term) {
            format!("bits_le:{}", hex_bytes(&value.to_le_bytes()))
        } else {
            format!("{:?}", s.kind(term))
        };
        let arguments = s.args(term).iter().map(|t| ids[t]).collect();
        ids.insert(term, terms.len());
        terms.push(Expression {
            sort: format!("{:?}", s.sort(term)),
            operation,
            arguments,
        });
    }
    (
        roots
            .into_iter()
            .map(|(name, term)| (name, ids[&term]))
            .collect(),
        terms,
    )
}

fn project(s: &Terms, summary: &CheckedSummary) -> Subject {
    let program = summary.program();
    let target = summary.target();
    let (body, image, mapping, fetch) = match program.origin() {
        Origin::SuppliedIr { source, .. } => (
            hex_bytes(source.bytes()),
            None,
            None,
            "supplied verified IR",
        ),
        Origin::Machine(m) => (
            hex_bytes(m.bytes.bytes()),
            Some(hex_bytes(m.image.bytes())),
            Some(hex_bytes(m.mapping.bytes())),
            "fixed decoded instruction fetch",
        ),
    };
    let (roots, terms) = statement(s, summary);
    let obligations = summary
        .proof()
        .obligations()
        .iter()
        .map(|o| Obligation {
            from: format!("{:?}", o.from),
            to: o.to,
            goal: format!("{:?}", o.goal),
            label: o.label.clone(),
            evidence: match o.evidence {
                EvidenceKind::Direct => "direct",
                EvidenceKind::Solver => "solver_unsat",
                EvidenceKind::Satisfiable => "solver_sat",
            }
            .into(),
        })
        .collect();
    Subject {
        original_ir: hex_bytes(ir_key(program.original().function()).bytes()),
        body,
        image,
        mapping,
        machine: format!("{}/{}", target.profile().isa(), target.profile().format()),
        abi: target.abi_id().to_string(),
        abi_digest: hex_bytes(program.abi().bytes()),
        entry: summary.address().pc,
        context: summary.address().context.0,
        fetch: fetch.into(),
        environment: summary.assumptions().clone(),
        scope: format!("{:?}", summary.scope()),
        termination: format!("{:?}", summary.termination()),
        roots,
        terms,
        obligations,
    }
}

/// Seal only after checking the original program, an independently requested
/// satisfiable domain, and coverage of *that entire domain* by the script.
pub fn check(
    s: &mut Solver,
    requested: Term,
    plan: &Procedure<'_>,
    edge_budget: usize,
) -> Result<SealedTheorem, Error> {
    let summary = plan
        .check_requested(s, requested, edge_budget)
        .map_err(Error::Kernel)?;
    let mut subjects = BTreeMap::new();
    let mut pending = vec![&summary];
    while let Some(node) = pending.pop() {
        if subjects.contains_key(node.name()) {
            continue;
        }
        subjects.insert(node.name().to_owned(), project(s, node));
        pending.extend(node.children());
    }
    let certificate = Certificate {
        profile: THEOREM_CERT_PROFILE.into(),
        version: THEOREM_CERT_VERSION,
        root: summary.name().into(),
        subjects,
        dependencies: summary.dependencies().edges().clone(),
    };
    Ok(SealedTheorem {
        certificate,
        summary,
    })
}

/// The only import path. Neither a matching digest nor a decoded DTO can
/// bypass checking the live plan. Reject even noncanonical JSON spellings.
pub fn recheck(
    bytes: &[u8],
    s: &mut Solver,
    requested: Term,
    plan: &Procedure<'_>,
    edge_budget: usize,
) -> Result<SealedTheorem, Error> {
    let dto: Certificate =
        serde_json::from_slice(bytes).map_err(|e| Error::Encoding(e.to_string()))?;
    if dto.profile != THEOREM_CERT_PROFILE || dto.version != THEOREM_CERT_VERSION {
        return Err(Error::Profile);
    }
    let live = check(s, requested, plan, edge_budget)?;
    if dto != live.certificate || bytes != live.canonical_json()? {
        return Err(Error::Mismatch);
    }
    Ok(live)
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::MachineTarget;
    use ir_core::{
        ast::{ContextId, ValueId},
        provenance::Address,
    };
    use ir_sat::receipt::{MachineKind, Program};

    fn identity() -> Result<Program, String> {
        Program::supplied(
            Address {
                context: ContextId(0),
                pc: 1024,
            },
            MachineKind::X86SysVElf64,
            MachineTarget::X86_SYSV.abi(),
            ir_core::text::parse("fn @id(%1:bv8) -> bv8 { entry: ret %1 }")?,
        )
    }

    #[test]
    fn machine_call_needs_a_checked_return_to_the_linked_continuation()
    -> Result<(), Box<dyn std::error::Error>> {
        use arch_common::registers::x86::{LONG, RSP};

        let at = |pc| Address { context: LONG, pc };
        // call 0x1006; ret; ret
        let image = [0xe8, 1, 0, 0, 0, 0xc3, 0xc3];
        let lifter = arch_x86::assume_canonical_memory_and_control_targets();
        let lift = |windows: &[Address]| {
            Program::linked(
                MachineKind::X86SysVElf64,
                MachineTarget::X86_SYSV.abi(),
                &lifter,
                0x1000,
                &image,
                windows[0],
                windows,
            )
        };
        let caller = lift(&[at(0x1000), at(0x1005)])?;
        let callee = lift(&[at(0x1006)])?;
        let site = *caller
            .machine_body()
            .and_then(|b| b.calls.keys().next())
            .ok_or("no linked call")?;
        let mut s = Solver::new();
        let top = s.bv_u64(0x1010, 64);
        let slot = s.bv_u64(0x1008, 64);
        let eight = s.bv_u64(8, 64);
        let mut sub = Procedure::new(&mut s, &callee)?;
        sub.requested = s.eq(sub.entry().reg(RSP)?, slot);
        sub.layout.reads.push(proof::Slice::new(
            &mut s,
            sub.target(),
            sub.entry().ram(),
            slot,
            eight,
        )?);
        let weak = sub.check(&mut s, 32)?;
        sub.ensure_stack_return(&mut s)?;
        let strong = sub.check(&mut s, 32)?;
        let mut compose = |lemma| -> Result<_, proof::Error> {
            let mut parent = Procedure::new(&mut s, &caller)?;
            parent.call(site, lemma)?;
            parent.requested = s.eq(parent.entry().reg(RSP)?, top);
            let pushed =
                proof::Slice::new(&mut s, parent.target(), parent.entry().ram(), slot, eight)?;
            let popped =
                proof::Slice::new(&mut s, parent.target(), parent.entry().ram(), top, eight)?;
            parent.layout.reads.extend([pushed, popped]);
            parent.layout.modifies.push(pushed);
            parent.ensure_stack_return(&mut s)?;
            Ok(check(&mut s, parent.requested, &parent, 32))
        };
        let Err(Error::Kernel(proof::Error::Diagnostic(d))) = compose(&weak)? else {
            panic!("a bare transfer must not justify resuming the caller");
        };
        assert_eq!(d.clause, "callee proves stack return");
        let proof = compose(&strong)??;
        assert_eq!(proof.certificate().subjects.len(), 2);
        assert!(
            proof
                .summary()
                .assumptions()
                .iter()
                .any(|a| a.contains("fetch"))
        );
        Ok(())
    }

    #[test]
    fn domain_is_independent_and_nonempty() -> Result<(), Box<dyn std::error::Error>> {
        let program = identity()?;
        let mut s = Solver::new();
        let mut plan = Procedure::new(&mut s, &program)?;
        let x = plan.entry().value(ValueId(1))?;
        let zero = s.bv_zero(8);
        let ten = s.bv_u64(10, 8);
        let requested = s.bvult(x, ten);
        let narrow = s.eq(x, zero);
        let empty = s.ff();
        assert_eq!(
            check(&mut s, empty, &plan, 1).expect_err("empty"),
            Error::Kernel(proof::Error::EmptyDomain(proof::Origin::Entry))
        );
        plan.requested = narrow;
        assert_eq!(
            check(&mut s, requested, &plan, 1).expect_err("x=0 misses 1..9"),
            Error::Kernel(proof::Error::NarrowedDomain)
        );
        plan.requested = s.tt();
        plan.requires = narrow;
        assert_eq!(
            check(&mut s, requested, &plan, 1).expect_err("hidden narrowing"),
            Error::Kernel(proof::Error::NarrowedDomain)
        );
        plan.requires = requested;
        check(&mut s, narrow, &plan, 1)?;
        s.push();
        s.assert(narrow);
        assert_eq!(
            check(&mut s, requested, &plan, 1).expect_err("ambient narrowing"),
            Error::Kernel(proof::Error::AmbientAssertions)
        );
        s.pop(1);
        Ok(())
    }

    #[test]
    fn json_is_a_comparison_record_not_a_proof() -> Result<(), Box<dyn std::error::Error>> {
        let program = identity()?;
        let mut s = Solver::new();
        let mut plan = Procedure::new(&mut s, &program)?;
        let x = plan.entry().value(ValueId(1))?;
        let ten = s.bv_u64(10, 8);
        let requested = s.bvult(x, ten);
        let same = s.eq(x, plan.exit().returns()[0]);
        plan.ensures.assert("identity", same);
        plan.ensures.assert("domain", requested);
        let live = check(&mut s, requested, &plan, 1)?;
        let bytes = live.canonical_json()?;
        let mut dto: Certificate = serde_json::from_slice(&bytes)?;
        assert_eq!(dto, *live.certificate());
        assert_eq!(dto.profile, "custom-ir-theorem-cert-v1");
        let root = &dto.subjects[&dto.root];
        assert_eq!(root.abi, "sysv");
        assert!(
            root.obligations
                .iter()
                .any(|o| o.label == "identity" && o.evidence == "direct")
        );
        assert!(
            root.obligations
                .iter()
                .any(|o| o.label == "domain" && o.evidence == "solver_unsat")
        );
        let checked = recheck(&bytes, &mut s, requested, &plan, 1)?;
        assert_eq!(checked.canonical_json()?, bytes);
        dto.subjects.get_mut(&dto.root).expect("subject").entry += 1;
        assert_eq!(
            recheck(&dto.canonical_json()?, &mut s, requested, &plan, 1).expect_err("tampered"),
            Error::Mismatch
        );
        dto.version = 5;
        assert_eq!(
            recheck(&dto.canonical_json()?, &mut s, requested, &plan, 1)
                .expect_err("wrong profile"),
            Error::Profile
        );
        plan.ensures.assert("lie", s.ff());
        assert!(matches!(
            recheck(&bytes, &mut s, requested, &plan, 1),
            Err(Error::Kernel(proof::Error::Diagnostic(_)))
        ));
        assert_eq!(ir_sat::receipt::VERSION.receipt, 5);
        Ok(())
    }
}
