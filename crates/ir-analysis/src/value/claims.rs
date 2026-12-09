use ir_core::ast::{BlockId, ValueId, Width};
use serde::{Deserialize, Serialize};
use std::sync::Arc;

/// The claim `exit(register) <u entry(divisor)` for equal-width registers.
/// Entry and exit are the callee's architectural states under the analysis ABI
/// and memory model, not the caller's post-call register bindings.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RemainderClaim {
    pub register: u16,
    pub divisor: u16,
    pub scoped: ScopedRemainder,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScopedRemainder {
    pub bits: u16,
    pub scope: RemainderScope,
    pub basis: RemainderBasis,
    pub obligations: RemainderObligations,
}

impl ScopedRemainder {
    pub(super) fn new(width: Width, link_mode: Option<bool>, basis: RemainderBasis) -> Self {
        Self {
            bits: width.bits(),
            scope: RemainderScope { exits: RemainderExit::NormalReturn, link_mode },
            basis,
            obligations: RemainderObligations::NonzeroEntryDivisor,
        }
    }

    pub fn width(&self) -> Option<Width> {
        Width::try_from(self.bits).ok().filter(|width| width.bits() <= 64)
    }
}

impl ScopedRemainder {
    /// Validate the scope without inferring proof evidence from its transport.
    pub fn valid(&self) -> bool {
        let Some(width) = self.width() else { return false };
        match (self.basis.trust, self.basis.evidence, self.obligations) {
            (RemainderTrust::DerivedFromBody | RemainderTrust::DeclaredContract,
                RemainderEvidence::AbstractInterpretation, RemainderObligations::NonzeroEntryDivisor) => true,
            (RemainderTrust::ProvedReceipt, RemainderEvidence::Drat | RemainderEvidence::Exact,
                RemainderObligations::EntryDivisorAtLeast { min }) => {
                self.basis.transport == RemainderTransport::Local && !self.basis.depends_on_declarations
                    && min != 0 && min <= u64::MAX >> (64 - width.bits())
            }
            _ => false,
        }
    }
}

impl std::fmt::Display for ScopedRemainder {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "bv{}; normal return only; {}", self.bits, self.obligations)?;
        if let Some(bit) = self.scope.link_mode {
            write!(out, "; requires link mode {}", u8::from(bit))?;
        }
        let trust = match self.basis.trust {
            RemainderTrust::DerivedFromBody => "derived-from-body",
            RemainderTrust::DeclaredContract => "declared-contract",
            RemainderTrust::ProvedReceipt => "proved-receipt",
        };
        if self.basis.depends_on_declarations && self.basis.trust == RemainderTrust::DerivedFromBody {
            out.write_str("; assumes declared callees")?;
        }
        write!(out, "; {trust}, {}, ", match self.basis.evidence {
            RemainderEvidence::AbstractInterpretation => "abstract interpretation",
            RemainderEvidence::Drat => "DRAT",
            RemainderEvidence::Exact => "exact SAT proof",
        })?;
        match &self.basis.transport {
            RemainderTransport::Local => out.write_str("local"),
            RemainderTransport::Linked { image_sha1 } => write!(out, "linked SHA-1 {image_sha1}"),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RemainderScope {
    pub exits: RemainderExit,
    /// A fixed link mode must be established at the call site.
    pub link_mode: Option<bool>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RemainderExit {
    NormalReturn,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RemainderBasis {
    pub trust: RemainderTrust,
    pub evidence: RemainderEvidence,
    pub transport: RemainderTransport,
    /// The analysis may rely on a declared body, including in its callees.
    #[serde(default)]
    pub depends_on_declarations: bool,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RemainderTrust {
    DerivedFromBody,
    DeclaredContract,
    ProvedReceipt,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RemainderEvidence {
    AbstractInterpretation,
    Drat,
    Exact,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RemainderTransport {
    Local,
    Linked { image_sha1: Arc<str> },
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RemainderObligations {
    NonzeroEntryDivisor,
    /// Valid only when the caller proves `entry(divisor) >= min`.
    EntryDivisorAtLeast { min: u64 },
}

impl std::fmt::Display for RemainderObligations {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match *self {
            Self::NonzeroEntryDivisor => out.write_str("entry divisor must be nonzero"),
            Self::EntryDivisorAtLeast { min } => write!(out, "entry divisor must be at least {min}"),
        }
    }
}

/// A call established the claim's obligations. The signedness and width belong
/// to the claim; `divisor_value` names the caller's pre-call SSA operand, when
/// one exists. A use with no SSA binding only provides a scalar bound.
#[derive(Clone, Debug)]
pub struct RemainderUse {
    pub block: BlockId,
    pub divisor_value: Option<ValueId>,
    pub claim: RemainderClaim,
}
