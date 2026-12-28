use std::fmt;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Section {
    Header,
    Declarations,
    Expressions,
    Contexts,
    Proofs,
    Statement,
}

/// Record and byte indices are zero-based. Logical checks need not have a byte offset.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ErrorLocation {
    pub section: Section,
    pub node: Option<usize>,
    pub step: Option<usize>,
    pub byte_offset: Option<usize>,
}

impl ErrorLocation {
    pub(crate) fn new(section: Section) -> Self {
        Self {
            section,
            node: None,
            step: None,
            byte_offset: None,
        }
    }

    pub(crate) fn record(section: Section, index: usize) -> Self {
        let mut at = Self::new(section);
        if section == Section::Proofs {
            at.step = Some(index);
        } else {
            at.node = Some(index);
        }
        at
    }

    pub(crate) fn error(self, kind: ErrorKind, reason: &'static str) -> CheckError {
        CheckError {
            kind,
            location: self,
            reason,
        }
    }

    pub(crate) fn malformed(self, reason: &'static str) -> CheckError {
        self.error(ErrorKind::Malformed, reason)
    }

    pub(crate) fn invalid(self, reason: &'static str) -> CheckError {
        self.error(ErrorKind::InvalidRule, reason)
    }

    pub(crate) fn exceeded(self, reason: &'static str) -> CheckError {
        self.error(ErrorKind::BudgetExceeded, reason)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ErrorKind {
    Malformed,
    ExpectedMismatch,
    InvalidRule,
    /// A closed counterexample, not just failure to establish the conclusion.
    MathematicallyFalse,
    BudgetExceeded,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckError {
    pub kind: ErrorKind,
    pub location: ErrorLocation,
    pub reason: &'static str,
}

impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?} at {:?}: {}", self.kind, self.location, self.reason)
    }
}

impl std::error::Error for CheckError {}

pub(crate) type Result<T, E = CheckError> = std::result::Result<T, E>;
