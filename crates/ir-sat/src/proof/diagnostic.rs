//! Countermodels are not replays. Only the original interpreter can turn a
//! failed symbolic obligation into a replayed entry counterexample.

use super::{Error, Goal, Origin, Universal, logic::Candidate};
use ir_core::ast::{BlockId, TrapReason};
use sat_smt::{Model, Term, Terms};
use std::fmt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Classification {
    RefutedCutObligation,
    OneStepCutWitness,
    EntryReplayedCounterexample,
    InconclusiveReplay,
}

/// Concrete violation observed by the interpreter from the requested entry.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReplayWitness {
    pub block: BlockId,
    pub clause: String,
    pub index: Option<String>,
    pub trap: Option<TrapReason>,
    pub values: Vec<(String, String)>,
}

/// The symbolic edge, clause, model and Skolem index always describe the
/// original failed VC. A replay may refute a different postcondition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Diagnostic {
    pub classification: Classification,
    pub from: Origin,
    pub to: usize,
    pub goal: Goal,
    pub clause: String,
    pub values: Vec<(String, String)>,
    pub index: Option<String>,
    pub universals: Vec<String>,
    pub hints: Vec<String>,
    pub reason: Option<String>,
    pub replay: Option<ReplayWitness>,
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{:?}: {:?} -> {}: {} ({:?})",
            self.classification, self.from, self.to, self.clause, self.goal
        )?;
        if let Some(reason) = &self.reason {
            write!(f, ": {reason}")?;
        }
        if let Some(j) = &self.index {
            write!(f, "; j={j}")?;
        }
        for (name, value) in &self.values {
            write!(f, "; {name}={value}")?;
        }
        if !self.universals.is_empty() {
            write!(f, "; in scope: {}", self.universals.join(", "))?;
        }
        for hint in &self.hints {
            write!(f, "; {hint}")?;
        }
        if let Some(replay) = &self.replay {
            write!(f, "; entry replay bb{}: {}", replay.block.0, replay.clause)?;
            if let Some(reason) = replay.trap {
                write!(f, " (trap {reason})")?;
            }
            if let Some(j) = &replay.index {
                write!(f, "; replay j={j}")?;
            }
            for (name, value) in &replay.values {
                write!(f, "; {name}={value}")?;
            }
        }
        Ok(())
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Diagnostic(diagnostic) => diagnostic.fmt(f),
            Self::EmptyDomain(from) => write!(f, "vacuous precondition: {from:?} domain is empty"),
            Self::NarrowedDomain => f.write_str(
                "script narrows requested entry domain: requested does not imply proved",
            ),
            Self::IndexCapture => {
                f.write_str("bounded index must be fresh and independent of prior witnesses")
            }
            Self::OutOfBounds(name) => write!(f, "{name}: cannot establish lo <= index < hi"),
            Self::UnboundVariable(name) => write!(f, "unbound symbol {name} in proof state"),
            Self::Unsupported(reason) => f.write_str(reason),
            Self::Solver(reason) => reason.fmt(f),
            Self::AmbientAssertions => {
                f.write_str("ambient solver assertions would narrow the proof domain")
            }
            Self::Footprint(reason) => write!(f, "footprint: {reason}"),
            Self::AbiMismatch
            | Self::InvalidTerm
            | Self::InvalidContext
            | Self::InvalidTransition
            | Self::Resource(_)
            | Self::InvalidCut(_)
            | Self::InvalidTarget { .. }
            | Self::InvalidBoundary(_)
            | Self::UnreachablePhase(_)
            | Self::UncutCycle(_)
            | Self::MovingStutter { .. }
            | Self::MissingEdge { .. }
            | Self::UnexpectedEdge { .. }
            | Self::PathBudget { .. }
            | Self::MissingRank { .. }
            | Self::RankArity
            | Self::RankWidth
            | Self::Refuted { .. }
            | Self::EmptyGraph
            | Self::UnknownUniversal(_)
            | Self::DuplicateLabel(_)
            | Self::InvalidGhost(_)
            | Self::DependencyCycle(_)
            | Self::PartialDependency
            | Self::ConditionalDependency
            | Self::MissingDependency(_) => write!(f, "{self:?}"),
        }
    }
}
impl std::error::Error for Error {}

pub(super) struct Failure {
    pub from: Origin,
    pub to: usize,
    pub goal: Goal,
    pub clause: String,
    pub index: Option<Term>,
}

pub(super) fn value(s: &Terms, model: &Model, term: Term) -> Option<String> {
    if s.sort(term).is_bool() {
        return model.eval_bool(s, term).map(|v| v.to_string());
    }
    if !s.sort(term).is_bv() {
        return None;
    }
    let bits = model.eval_bv(s, term)?;
    if bits.width() <= 64 {
        return Some(format!("{:#x}", bits.low_u64()));
    }
    let mut bytes = bits.to_le_bytes();
    bytes.reverse();
    Some(format!("0x{}", ir_eval::bytes::encode_hex(&bytes)))
}

impl Failure {
    pub fn new(from: Origin, to: usize, goal: Goal, clause: String, index: Option<Term>) -> Self {
        Self {
            from,
            to,
            goal,
            clause,
            index,
        }
    }

    pub fn report(
        &self,
        s: &Terms,
        model: &Model,
        roots: &[Term],
        observed: &[(String, Term)],
        universals: &[Universal],
        candidates: &[Candidate],
    ) -> Error {
        let classification = if matches!(self.from, Origin::Cut(_))
            && matches!(
                self.goal,
                Goal::Assertion | Goal::Descent { .. } | Goal::Frame | Goal::Exclusion
            ) {
            Classification::OneStepCutWitness
        } else {
            Classification::RefutedCutObligation
        };
        let mut values = Vec::new();
        for term in s.topological(roots) {
            if Some(term) == self.index {
                continue;
            }
            let name = if let Some(name) = s.var_name(term) {
                name.to_owned()
            } else if matches!(s.kind(term), sat_smt::Kind::Select) {
                let array = s.arg(term, 0);
                let Some(name) = s.var_name(array) else {
                    continue;
                };
                let Some(index) = value(s, model, s.arg(term, 1)) else {
                    continue;
                };
                format!("{name}[{index}]")
            } else {
                continue;
            };
            if let Some(v) = value(s, model, term) {
                values.push((name, v));
            }
        }
        for (name, term) in observed {
            if let Some(v) = value(s, model, *term)
                && !values.iter().any(|(n, _)| n == name)
            {
                values.push((name.clone(), v));
            }
        }
        let mut hints = Vec::new();
        for candidate in candidates {
            let kind = match candidate {
                Candidate::ReadMem(_) => "ReadMem",
                Candidate::ReadMap(_) => "ReadMap",
                Candidate::Cursor(_) => "cursor",
                Candidate::Explicit(name, _) => name,
            };
            if let Some(v) = value(s, model, candidate.key_term(s)) {
                hints.push(format!("check lo <= {kind}({v}) < hi"));
            }
        }
        if hints.is_empty() && !universals.is_empty() {
            hints.push("supply a ground index and prove both bounds".into());
        }
        Error::Diagnostic(Box::new(Diagnostic {
            classification,
            from: self.from,
            to: self.to,
            goal: self.goal,
            clause: self.clause.clone(),
            values,
            index: self.index.and_then(|j| value(s, model, j)),
            universals: universals.iter().map(|u| u.label().to_owned()).collect(),
            hints,
            reason: None,
            replay: None,
        }))
    }
}
