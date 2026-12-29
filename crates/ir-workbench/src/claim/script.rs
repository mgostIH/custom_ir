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

fn statement(s: &Terms, summary: &CheckedSummary) -> Result<(BTreeMap<String, usize>, Vec<Expression>), Error> {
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
    let mut insert_universal = |scope: &str, fact: &proof::Universal| {
        let (lo, hi) = fact.bounds();
        let prefix = format!("{scope}.forall.{}", fact.label());
        roots.insert(format!("{prefix}.lo"), lo);
        if let Some(hi) = hi {
            roots.insert(format!("{prefix}.hi"), hi);
        }
        roots.insert(format!("{prefix}.binder"), fact.binder());
        roots.insert(format!("{prefix}.predicate"), fact.body());
        if let Some(base) = fact.read_base() {
            roots.insert(format!("{prefix}.read_base"), base);
        }
    };
    for fact in summary.requested_contract().universals() {
        insert_universal("requested", fact);
    }
    for fact in summary.required_contract().universals() {
        insert_universal("proved", fact);
    }
    if let Some(inh) = summary.inhabitation() {
        let pred = inh.seed().predicate(s).map_err(Error::Kernel)?;
        roots.insert("inhabitation.seed".into(), pred);
    }
    for name in summary.witnesses().imports().keys() {
        if let Some(&t) = summary.entry().ghosts().slots().get(name) {
            roots.insert(format!("witness.import.{name}"), t);
        }
    }
    for (name, sig) in summary.witnesses().exports() {
        if let Some(&t) = summary.exit().ghosts().slots().get(&sig.source) {
            roots.insert(format!("witness.export.{name}"), t);
        }
    }
    let anchor = summary.requires();
    for (&block, inv) in summary.invocations() {
        let callee_summary = inv.callee();
        let callee = callee_summary.name();
        let mut structured = !callee_summary.requested_contract().universals().is_empty()
            || !callee_summary.required_contract().universals().is_empty()
            || callee_summary.inhabitation().is_some()
            || !callee_summary.witnesses().imports().is_empty()
            || !callee_summary.witnesses().exports().is_empty();
        for (name, actual) in inv.imports() {
            structured = true;
            match actual {
                proof::ImportActual::Slot(slot) => {
                    roots.insert(
                        format!(
                            "call.bb{}.callee.{}:{callee}.import_slot.{}:{name}={}:{slot}",
                            block.0,
                            callee.len(),
                            name.len(),
                            slot.len()
                        ),
                        anchor,
                    );
                }
                proof::ImportActual::Expression(expr) => {
                    let term = expr.term(s).map_err(Error::Kernel)?;
                    roots.insert(
                        format!(
                            "call.bb{}.callee.{}:{callee}.import_expr.{}:{name}",
                            block.0,
                            callee.len(),
                            name.len()
                        ),
                        term,
                    );
                }
            }
        }
        for (name, target) in inv.targets() {
            structured = true;
            roots.insert(
                format!(
                    "call.bb{}.callee.{}:{callee}.export_target.{}:{name}={}:{target}",
                    block.0,
                    callee.len(),
                    name.len(),
                    target.len()
                ),
                anchor,
            );
        }
        if structured {
            roots.insert(
                format!("call.bb{}.callee.{}:{callee}", block.0, callee.len()),
                anchor,
            );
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
    Ok((
        roots
            .into_iter()
            .map(|(name, term)| (name, ids[&term]))
            .collect(),
        terms,
    ))
}

fn project(s: &Terms, summary: &CheckedSummary) -> Result<Subject, Error> {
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
    let (roots, terms) = statement(s, summary)?;
    let map_obligation = |o: &proof::Obligation| Obligation {
        from: format!("{:?}", o.from),
        to: o.to,
        goal: format!("{:?}", o.goal),
        label: o.label.clone(),
        evidence: match o.evidence {
            EvidenceKind::Direct => "direct",
            EvidenceKind::Solver => "solver_unsat",
            EvidenceKind::Satisfiable => "solver_sat",
            EvidenceKind::SampledWitness => "sampled_cut_witness",
        }
        .into(),
    };
    let mut obligations: Vec<_> = summary
        .proof()
        .obligations()
        .iter()
        .map(map_obligation)
        .collect();
    if let Some(inh) = summary.inhabitation() {
        obligations.extend(inh.plan().obligations().iter().map(map_obligation));
    }
    Ok(Subject {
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
    })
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
    seal(s, summary)
}

/// Like [`check`], but also try to reproduce a refuted VC from the original
/// entry. `replay_steps` counts instructions and exits; exhaustion is
/// inconclusive. Replay is diagnostic only and never authorizes sealing.
pub fn check_with_replay(
    s: &mut Solver,
    requested: Term,
    plan: &Procedure<'_>,
    edge_budget: usize,
    replay_steps: usize,
) -> Result<SealedTheorem, Error> {
    let summary = plan
        .check_requested_with_replay(s, requested, edge_budget, replay_steps)
        .map_err(Error::Kernel)?;
    seal(s, summary)
}

fn seal(s: &Terms, summary: CheckedSummary) -> Result<SealedTheorem, Error> {
    let mut subjects = BTreeMap::new();
    let mut pending = vec![&summary];
    while let Some(node) = pending.pop() {
        if subjects.contains_key(node.name()) {
            continue;
        }
        subjects.insert(node.name().to_owned(), project(s, node)?);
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
        ast::{BlockId, ContextId, TrapReason, ValueId},
        provenance::Address,
    };
    use ir_sat::receipt::{MachineKind, Program};

    fn supplied(source: &str) -> Result<Program, String> {
        Program::supplied(
            Address {
                context: ContextId(0),
                pc: 1024,
            },
            MachineKind::X86SysVElf64,
            MachineTarget::X86_SYSV.abi(),
            ir_core::text::parse(source)?,
        )
    }

    fn identity() -> Result<Program, String> {
        supplied("fn @id(%1:bv8) -> bv8 { entry: ret %1 }")
    }

    #[test]
    fn substituting_a_cut_parameter_cannot_capture_the_postcondition_binder()
    -> Result<(), Box<dyn std::error::Error>> {
        let program = supplied(
            "fn @one() -> bv8 {
            entry: jump cut(1:bv8)
            cut(%0:bv8): ret %0
        }",
        )?;
        let mut s = Solver::new();
        let mut plan = Procedure::new(&mut s, &program)?;
        let returned = plan.exit().returns()[0];
        let zero = s.bv_zero(8);
        let one = s.bv_u64(1, 8);
        // Legal fresh allocation, but this variable will also be the
        // replacement for `returned` when the cut-to-exit VC is built.
        let post = proof::Universal::with_index(
            &mut s,
            "returns zero",
            zero,
            one,
            |s, _| {
                let cut = plan.cut(s, BlockId(1)).expect("cut");
                let parameter = cut.state().value(ValueId(0)).expect("cut parameter");
                cut.clauses.assert("received one", s.eq(parameter, one));
                parameter
            },
            |s, j| Ok(s.eq(returned, j)),
        )?;
        plan.ensures.for_all(post);
        let all = s.tt();
        let Err(Error::Kernel(proof::Error::Diagnostic(d))) = check(&mut s, all, &plan, 2) else {
            panic!("a procedure returning 1 cannot be certified as returning 0");
        };
        assert_eq!(d.from, proof::Origin::Cut(1));
        assert_eq!(d.clause, "returns zero");
        assert_eq!(d.index.as_deref(), Some("0x0"));
        Ok(())
    }

    #[test]
    fn sampled_cut_evidence_is_not_full_satisfiability() -> Result<(), Box<dyn std::error::Error>> {
        let program = supplied(
            "fn @branch(%0:bv1) -> () {
            entry: br_if %0, dead, done
            dead: ret
            done: ret
        }",
        )?;
        let mut s = Solver::new();
        let mut plan = Procedure::new(&mut s, &program)?;
        let off = s.bv_zero(1);
        let requested = s.eq(plan.entry().value(ValueId(0))?, off);
        let zero = s.bv_zero(8);
        let two = s.bv_u64(2, 8);
        let impossible =
            proof::Universal::new(&mut s, "only zero", zero, two, |s, j| Ok(s.eq(j, zero)))?;
        plan.cut(&mut s, BlockId(1))?.clauses.for_all(impossible);
        let live = check(&mut s, requested, &plan, 4)?;
        let root = &live.certificate().subjects[&live.certificate().root];
        assert!(
            root.obligations
                .iter()
                .any(|o| o.from == "Entry" && o.evidence == "solver_sat")
        );
        assert!(
            root.obligations
                .iter()
                .any(|o| o.from == "Cut(1)" && o.evidence == "sampled_cut_witness")
        );
        assert!(
            !root
                .obligations
                .iter()
                .any(|o| o.from == "Cut(1)" && o.evidence == "solver_sat")
        );
        Ok(())
    }

    #[test]
    fn entry_replay_keeps_the_symbolic_failure_and_its_own_index_separate()
    -> Result<(), Box<dyn std::error::Error>> {
        let program = identity()?;
        let mut s = Solver::new();
        let mut plan = Procedure::new(&mut s, &program)?;
        let x = plan.entry().value(ValueId(1))?;
        let zero = s.bv_zero(8);
        let one = s.bv_u64(1, 8);
        let two = s.bv_u64(2, 8);
        let requested = s.eq(x, two);
        let cut_fact = proof::Universal::new(&mut s, "bad cut", zero, one, |s, j| Ok(s.eq(x, j)))?;
        plan.cut(&mut s, BlockId(0))?.clauses.for_all(cut_fact);
        let returned = plan.exit().returns()[0];
        let post =
            proof::Universal::new(&mut s, "bad exit", one, two, |s, j| Ok(s.eq(returned, j)))?;
        plan.ensures.for_all(post);
        let Err(Error::Kernel(proof::Error::Diagnostic(d))) =
            check_with_replay(&mut s, requested, &plan, 1, 1)
        else {
            panic!("expected an entry-replayed postcondition violation");
        };
        assert_eq!(
            d.classification,
            proof::Classification::EntryReplayedCounterexample
        );
        assert_eq!(d.goal, proof::Goal::Invariant(0));
        assert_eq!(d.clause, "bad cut");
        assert_eq!(d.index.as_deref(), Some("0x0"));
        assert!(d.reason.is_none());
        let replay = d.replay.as_ref().expect("concrete replay");
        assert_eq!(replay.clause, "bad exit");
        assert_eq!(replay.index.as_deref(), Some("0x1"));
        assert!(replay.values.contains(&("input.%1".into(), "0x2".into())));
        assert!(replay.values.contains(&("return.0".into(), "0x2".into())));
        assert!(d.to_string().contains("replay j=0x1"));
        Ok(())
    }

    #[test]
    fn reproduced_trap_exit_is_an_entry_counterexample() -> Result<(), Box<dyn std::error::Error>> {
        let program = supplied(
            "fn @traps(%0:bv1) -> () {
            entry: br_if %0, trap, done
            trap: trap_exit[42]
            done: ret
        }",
        )?;
        let mut s = Solver::new();
        let mut plan = Procedure::new(&mut s, &program)?;
        let x = plan.entry().value(ValueId(0))?;
        let one = s.bv_u64(1, 1);
        let trap = s.eq(x, one);
        let safe = s.not(trap);
        let sealed = check_with_replay(&mut s, safe, &plan, 4, 0)?;
        assert_eq!(sealed.summary().requires(), safe);
        let Err(Error::Kernel(proof::Error::Diagnostic(d))) =
            check_with_replay(&mut s, trap, &plan, 4, 2)
        else {
            panic!("expected original trap");
        };
        assert_eq!(
            d.classification,
            proof::Classification::EntryReplayedCounterexample
        );
        let replay = d.replay.expect("concrete trap");
        assert_eq!(replay.block, BlockId(1));
        assert_eq!(replay.trap, Some(TrapReason::Arch(42)));
        assert_eq!(replay.clause, "trap exit unreachable");
        plan.requested = safe;
        assert_eq!(
            check_with_replay(&mut s, trap, &plan, 4, 2).expect_err("wrong domain"),
            Error::Kernel(proof::Error::NarrowedDomain)
        );
        let empty = s.ff();
        assert_eq!(
            check_with_replay(&mut s, empty, &plan, 4, 2).expect_err("empty domain"),
            Error::Kernel(proof::Error::EmptyDomain(proof::Origin::Entry))
        );
        Ok(())
    }

    #[test]
    fn lifted_ud2_replays_the_notification_and_its_paired_exit()
    -> Result<(), Box<dyn std::error::Error>> {
        let entry = Address {
            context: arch_common::registers::x86::LONG,
            pc: 0x1000,
        };
        let program = Program::lift(
            MachineKind::X86SysVElf64,
            MachineTarget::X86_SYSV.abi(),
            &arch_x86::X86,
            entry.pc,
            &[0x0f, 0x0b],
            entry,
        )?;
        let mut s = Solver::new();
        let plan = Procedure::new(&mut s, &program)?;
        let all = s.tt();
        for (steps, clause) in [(1, "trap unreachable"), (2, "trap exit unreachable")] {
            let Err(Error::Kernel(proof::Error::Diagnostic(d))) =
                check_with_replay(&mut s, all, &plan, 1, steps)
            else {
                panic!("expected a replayed invalid-opcode exception");
            };
            assert_eq!(
                d.classification,
                proof::Classification::EntryReplayedCounterexample
            );
            let replay = d.replay.expect("concrete UD2 trap");
            assert_eq!(replay.block, BlockId(0));
            assert_eq!(replay.trap, Some(arch_x86::UD));
            assert_eq!(replay.clause, clause);
        }
        Ok(())
    }

    #[test]
    fn trap_notification_alone_refutes_the_no_trap_obligation()
    -> Result<(), Box<dyn std::error::Error>> {
        for successor in ["ret", "jump entry"] {
            let program = supplied(&format!(
                "fn @notify() -> () {{ entry: trap[37]\n{successor}\n}}"
            ))?;
            let mut s = Solver::new();
            let mut plan = Procedure::new(&mut s, &program)?;
            plan.termination = proof::TerminationStatus::Partial;
            plan.cut(&mut s, BlockId(0))?;
            let all = s.tt();
            let Err(Error::Kernel(proof::Error::Diagnostic(d))) =
                check_with_replay(&mut s, all, &plan, 1, 4)
            else {
                panic!("expected a concrete no-trap violation before {successor}");
            };
            assert_eq!(
                d.classification,
                proof::Classification::EntryReplayedCounterexample
            );
            let replay = d.replay.expect("concrete notification");
            assert_eq!(replay.trap, Some(TrapReason::Arch(37)));
            assert_eq!(replay.clause, "trap unreachable");
        }
        Ok(())
    }

    #[test]
    fn machine_call_needs_a_checked_return_to_the_linked_continuation()
    -> Result<(), Box<dyn std::error::Error>> {
        for kind in [MachineKind::X86SysVElf64, MachineKind::X86Win64Pe32Plus] {
            check_machine_call(kind)?;
        }
        Ok(())
    }

    fn check_machine_call(kind: MachineKind) -> Result<(), Box<dyn std::error::Error>> {
        use arch_common::registers::x86::{LONG, RSP};

        let at = |pc| Address { context: LONG, pc };
        // call 0x1006; ret; ret
        let image = [0xe8, 1, 0, 0, 0, 0xc3, 0xc3];
        let lifter = arch_x86::assume_canonical_memory_and_control_targets();
        let lift = |windows: &[Address]| {
            Program::linked(
                kind,
                kind.target().abi(),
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
        let clipped = caller.clone().restrict_code([(at(0x1000), 0x1006)])?;
        let mut denied = Procedure::new(&mut s, &clipped)?;
        assert_eq!(denied.call(site, &strong), Err(proof::Error::AbiMismatch));

        // Equivalent permissions are compared after sorting and merging,
        // not via the per-entry mapping digest.
        let restricted = callee.clone().restrict_code([(at(0x1000), 0x1007)])?;
        let mut child = Procedure::new(&mut s, &restricted)?;
        child.requested = s.eq(child.entry().reg(RSP)?, slot);
        child.layout.reads.push(Slice::new(
            &mut s,
            child.target(),
            child.entry().ram(),
            slot,
            eight,
        )?);
        child.ensure_stack_return(&mut s)?;
        let restricted = child.check(&mut s, 32)?;
        let still_clipped = clipped.restrict_code([(at(0x1000), 0x1007)])?;
        let mut denied = Procedure::new(&mut s, &still_clipped)?;
        assert_eq!(
            denied.call(site, &restricted),
            Err(proof::Error::AbiMismatch)
        );
        let permitted = caller
            .clone()
            .restrict_code([(at(0x1006), 0x1007), (at(0x1000), 0x1006)])?;

        let mut compose = |program: &Program, lemma| -> Result<_, proof::Error> {
            let mut parent = Procedure::new(&mut s, program)?;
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
        let Err(Error::Kernel(proof::Error::Diagnostic(d))) = compose(&caller, &weak)? else {
            panic!("a bare transfer must not justify resuming the caller");
        };
        assert_eq!(d.clause, "callee proves stack return");
        compose(&permitted, &restricted)??;
        let proof = compose(&caller, &strong)??;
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
    fn standalone_stack_returns_need_representable_post_sp_and_win64_home()
    -> Result<(), Box<dyn std::error::Error>> {
        use arch_common::registers::x86::{LONG, RSP};
        let at = Address {
            context: LONG,
            pc: 0x1000,
        };
        let lifter = arch_x86::assume_canonical_memory_and_control_targets();
        for (kind, sp, valid) in [
            (MachineKind::X86SysVElf64, u64::MAX - 7, false),
            (MachineKind::X86SysVElf64, u64::MAX - 23, true),
            (MachineKind::X86Win64Pe32Plus, u64::MAX - 23, false),
            (MachineKind::X86Win64Pe32Plus, u64::MAX - 39, true),
        ] {
            let program = Program::lift(kind, kind.target().abi(), &lifter, at.pc, &[0xc3], at)?;
            let mut s = Solver::new();
            let mut plan = Procedure::new(&mut s, &program)?;
            let slot = s.bv_u64(sp, 64);
            let eight = s.bv_u64(8, 64);
            plan.requested = s.eq(plan.entry().reg(RSP)?, slot);
            plan.layout.reads.push(Slice::new(
                &mut s,
                plan.target(),
                plan.entry().ram(),
                slot,
                eight,
            )?);
            plan.ensure_stack_return(&mut s)?;
            let result = plan.check(&mut s, 32);
            if valid {
                result?;
            } else {
                assert!(
                    matches!(result, Err(proof::Error::Diagnostic(d)) if d.clause == "stack return")
                );
            }
        }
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
        assert_eq!(live.summary().scope(), proof::Scope::Conditional);
        assert_eq!(root.scope, "Conditional");
        assert!(
            root.environment
                .iter()
                .any(|a| a.contains("flat data RAM") && a.contains("unaliased"))
        );
        assert_eq!(
            live.summary()
                .require(proof::TerminationStatus::Total, proof::Scope::Closed),
            Err(proof::Error::ConditionalDependency)
        );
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
        let text = std::str::from_utf8(&bytes)?;
        let (first, rest) = text[1..].split_once(',').ok_or("profile")?;
        let (second, tail) = rest.split_once(',').ok_or("version")?;
        for noncanonical in [format!("{text}\n"), format!("{{{second},{first},{tail}")] {
            assert_eq!(serde_json::from_str::<Certificate>(&noncanonical)?, dto);
            assert_eq!(
                recheck(noncanonical.as_bytes(), &mut s, requested, &plan, 1)
                    .expect_err("noncanonical encoding"),
                Error::Mismatch
            );
        }
        let mutations: [fn(&mut Subject); 4] = [
            |record| record.entry += 1,
            |record| record.terms[0].operation = "other".into(),
            |record| record.environment.clear(),
            |record| record.obligations[0].evidence = "unverified".into(),
        ];
        for mutate in mutations {
            let mut tampered = dto.clone();
            mutate(tampered.subjects.get_mut(&dto.root).expect("subject"));
            assert_eq!(
                recheck(&tampered.canonical_json()?, &mut s, requested, &plan, 1)
                    .expect_err("tampered"),
                Error::Mismatch
            );
        }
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

    #[test]
    fn theorem_certificate_distinguishes_quantified_child_domains_and_import_actuals()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut s = Solver::new();
        let child_prog = supplied(
            "fn @child() -> () { entry: ret }",
        )?;
        let caller_prog = ir_sat::receipt::Program::supplied(
            Address {
                context: ContextId(0),
                pc: 2048,
            },
            MachineKind::X86SysVElf64,
            MachineTarget::X86_SYSV.abi(),
            ir_core::text::parse(
                "fn @caller() -> () {
                    entry:
                        write_reg[0, bv64] 0:bv64
                        call 0:bv32, 1024:bv64, done
                    done:
                        ret
                }",
            )?,
        )?;
        // Quantified child domain distinction: identical scalar `true` and same-label
        // universal [0, 1), differing only in RAX == 0 vs RAX <= 1.
        let build_caller = |s: &mut Solver, exact_zero: bool| -> Result<SealedTheorem, Box<dyn std::error::Error>> {
            let child = Procedure::new(s, &child_prog)?;
            let rax = child.entry().reg(ir_core::ast::RegId(0))?;
            let zero = s.bv_u64(0, 64);
            let one = s.bv_u64(1, 64);
            let u = proof::Universal::new(s, "dom", zero, one, |s, _| {
                Ok(if exact_zero {
                    s.eq(rax, zero)
                } else {
                    s.bvule(rax, one)
                })
            })?;
            let tt = proof::LiveExpr::boolean(s, true);
            let req = proof::EntryContract::new(s, tt)?.for_all(u);
            let reqd = proof::EntryContract::new(s, tt)?;
            let seed_expr = {
                let mut raw = proof::RawExprArena::new();
                let r = raw.declare("rax", proof::RawSort::bv(64)?);
                let z = raw.bv(proof::BvVal::from_u64(0, 64));
                let eq = raw.apply(proof::RawOp::Eq, &[r.expr(), z])?;
                let live_rax = child.entry().live_reg(s, ir_core::ast::RegId(0))?;
                proof::LiveExpr::from_raw(s, &raw, eq, &[(r, live_rax)])?
            };
            let seed = proof::InhabitationSeed::new(s, seed_expr)?;
            let contract = proof::ContractPlan::new(req, reqd, seed);
            let child_summary = child.check_contract(s, &contract, 2)?;

            let mut parent = Procedure::new(s, &caller_prog)?;
            parent.call(BlockId(0), &child_summary)?;
            let tt = s.tt();
            let summary = parent.check_requested(s, tt, 4)?;
            Ok(seal(s, summary)?)
        };
        let cert_a = build_caller(&mut s, true)?.canonical_json()?;
        let cert_b = build_caller(&mut s, false)?.canonical_json()?;
        assert_ne!(
            cert_a, cert_b,
            "certificates must distinguish child requested universal domains"
        );

        // Import actuals distinction on a witness-bearing call edge.
        let mut wc = Procedure::new(&mut s, &child_prog)?;
        wc.import(&mut s, "tag", proof::RawSort::bv(8)?)?;
        let tag = wc.entry().ghost("tag")?;
        let zero8 = s.bv_u64(0, 8);
        let req = s.eq(tag, zero8);
        let wc_summary = wc.check_requested(&mut s, req, 2)?;
        let build_import_caller = |s: &mut Solver, slot: &str| -> Result<SealedTheorem, Box<dyn std::error::Error>> {
            let mut parent = Procedure::new(s, &caller_prog)?;
            parent.import(s, "slot_a", proof::RawSort::bv(8)?)?;
            parent.import(s, "slot_b", proof::RawSort::bv(8)?)?;
            let a = parent.entry().ghost("slot_a")?;
            let b = parent.entry().ghost("slot_b")?;
            let zero8 = s.bv_u64(0, 8);
            let req_a = s.eq(a, zero8);
            let req_b = s.eq(b, zero8);
            let req = s.and2(req_a, req_b);
            parent.call_with(
                s,
                BlockId(0),
                &wc_summary,
                proof::CallBinding::new().import("tag", slot),
            )?;
            let summary = parent.check_requested(s, req, 4)?;
            Ok(seal(s, summary)?)
        };
        let imp_a = build_import_caller(&mut s, "slot_a")?.canonical_json()?;
        let imp_b = build_import_caller(&mut s, "slot_b")?.canonical_json()?;
        assert_ne!(
            imp_a, imp_b,
            "certificates must distinguish call import slot bindings"
        );
        // Exercise `recheck` against mismatched per-site witness calls on a
        // constant-false CFG arm (identical unordered child sets and labels).
        let false_branch = ir_sat::receipt::Program::supplied(
            Address {
                context: ContextId(0),
                pc: 4096,
            },
            MachineKind::X86SysVElf64,
            MachineTarget::X86_SYSV.abi(),
            ir_core::text::parse(
                "fn @false_branch() -> () {
                    entry:
                        br_if 0:bv1, left, right
                    left:
                        call 0:bv32, 1024:bv64, left_done
                    left_done:
                        ret
                    right:
                        call 0:bv32, 1025:bv64, right_done
                    right_done:
                        ret
                }",
            )?,
        )?;
        let child_b_prog = ir_sat::receipt::Program::supplied(
            Address {
                context: ContextId(0),
                pc: 1025,
            },
            MachineKind::X86SysVElf64,
            MachineTarget::X86_SYSV.abi(),
            ir_core::text::parse("fn @child_b() -> () { entry: ret }")?,
        )?;
        let mut cb = Procedure::new(&mut s, &child_b_prog)?;
        cb.import(&mut s, "tag", proof::RawSort::bv(8)?)?;
        let cb_tag = cb.entry().ghost("tag")?;
        let one8 = s.bv_u64(1, 8);
        let cb_req = s.eq(cb_tag, one8);
        let cb_summary = cb.check_requested(&mut s, cb_req, 2)?;
        let mut wc2 = Procedure::new(&mut s, &child_prog)?;
        wc2.import(&mut s, "tag", proof::RawSort::bv(8)?)?;
        let wc2_tag = wc2.entry().ghost("tag")?;
        let wc2_req = s.eq(wc2_tag, one8);
        let wc2_summary = wc2.check_requested(&mut s, wc2_req, 2)?;
        let mut cb2 = Procedure::new(&mut s, &child_b_prog)?;
        cb2.import(&mut s, "tag", proof::RawSort::bv(8)?)?;
        let cb2_tag = cb2.entry().ghost("tag")?;
        let cb2_req = s.eq(cb2_tag, zero8);
        let cb2_summary = cb2.check_requested(&mut s, cb2_req, 2)?;
        let make_false_branch = |s: &mut Solver, swap: bool| -> Result<(Procedure<'_>, Term), Box<dyn std::error::Error>> {
            let mut p = Procedure::new(s, &false_branch)?;
            p.import(s, "slot_a", proof::RawSort::bv(8)?)?;
            p.import(s, "slot_b", proof::RawSort::bv(8)?)?;
            let a = p.entry().ghost("slot_a")?;
            let b = p.entry().ghost("slot_b")?;
            let z = s.bv_u64(0, 8);
            let o = s.bv_u64(1, 8);
            let ra = s.eq(a, z);
            let rb = s.eq(b, o);
            let req = s.and2(ra, rb);
            if !swap {
                p.call_with(s, BlockId(1), &wc_summary, proof::CallBinding::new().import("tag", "slot_a"))?;
                p.call_with(s, BlockId(3), &cb_summary, proof::CallBinding::new().import("tag", "slot_b"))?;
            } else {
                p.call_with(s, BlockId(1), &wc2_summary, proof::CallBinding::new().import("tag", "slot_b"))?;
                p.call_with(s, BlockId(3), &cb2_summary, proof::CallBinding::new().import("tag", "slot_a"))?;
            }
            Ok((p, req))
        };
        let (p1, req1) = make_false_branch(&mut s, false)?;
        let cert1 = check(&mut s, req1, &p1, 8)?;
        assert!(
            cert1.certificate().subjects[cert1.certificate().root.as_str()]
                .roots
                .keys()
                .any(|k| k.starts_with("call.bb1.callee.")),
            "site-pinned callee key must be emitted for bb1"
        );
        assert!(
            cert1.certificate().subjects[cert1.certificate().root.as_str()]
                .roots
                .keys()
                .any(|k| k.starts_with("call.bb3.callee.")),
            "site-pinned callee key must be emitted for bb3"
        );
        let cert1_json = cert1.canonical_json()?;
        let (p2, req2) = make_false_branch(&mut s, true)?;
        let err = recheck(&cert1_json, &mut s, req2, &p2, 8)
            .expect_err("swapped callee must fail recheck");
        assert_eq!(err, Error::Mismatch);

        // Quantified callee with zero witness bindings must still get per-site key.
        let qc = Procedure::new(&mut s, &child_prog)?;
        let qrax = qc.entry().reg(ir_core::ast::RegId(0))?;
        let qz = s.bv_u64(0, 64);
        let qo = s.bv_u64(1, 64);
        let qu = proof::Universal::new(
            &mut s,
            "qdom",
            qz,
            qo,
            |s, _| Ok(s.eq(qrax, qz)),
        )?;
        let qtt = proof::LiveExpr::boolean(&mut s, true);
        let qreq = proof::EntryContract::new(&s, qtt)?.for_all(qu);
        let qreqd = proof::EntryContract::new(&s, qtt)?;
        let qseed = {
            let mut raw = proof::RawExprArena::new();
            let r = raw.declare("rax", proof::RawSort::bv(64)?);
            let z = raw.bv(proof::BvVal::from_u64(0, 64));
            let eq = raw.apply(proof::RawOp::Eq, &[r.expr(), z])?;
            let live_rax = qc.entry().live_reg(&s, ir_core::ast::RegId(0))?;
            proof::LiveExpr::from_raw(&mut s, &raw, eq, &[(r, live_rax)])?
        };
        let qseed_obj = proof::InhabitationSeed::new(&s, qseed)?;
        let qplan = proof::ContractPlan::new(qreq, qreqd, qseed_obj);
        let qsummary = qc.check_contract(&mut s, &qplan, 2)?;
        let mut qp = Procedure::new(&mut s, &caller_prog)?;
        qp.call(BlockId(0), &qsummary)?;
        let qtt2 = s.tt();
        let qsealed = check(&mut s, qtt2, &qp, 4)?;
        assert!(
            qsealed.certificate().subjects[qsealed.certificate().root.as_str()]
                .roots
                .keys()
                .any(|k| k.starts_with("call.bb0.callee.")),
            "quantified witness-free callee must still be pinned per call site"
        );
        Ok(())
    }
}
