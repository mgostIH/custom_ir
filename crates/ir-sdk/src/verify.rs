//! Receipt admission, proof-package management, lemma checking, frame crossing,
//! and audit/challenge helpers.
//!
//! All verification delegates directly to `ir_workbench::claim`,
//! `ir_workbench::frames`, `ir_sat::receipt`, and `ir_sat::theorem`. No helper
//! parses rendered JSON or invokes the CLI binary.

use std::collections::BTreeMap;
use std::path::Path;

use ir_core::provenance::{Address, Site};
use ir_image::AdmittedImage;
use ir_index::WorkspaceSession;
use ir_sat::{
    check::RegisterAtom,
    receipt::{self, Plan, RamHost, Refusal, Request},
    spec::{Certificate, EliminationTelemetry},
    theorem::{self, Lemma, ProvedLemma, TheoremFailure},
};
use ir_workbench::{
    claim::{self, CheckResult, MachineSubject, Originals, QueryLimits, arithmetic},
    frames::FrameResolution,
};

use crate::{
    error::{Result, SdkError},
    options::{CalleePolicy, MxcsrPolicy},
    program::Program,
    target::Target,
};

use ir_workbench::claim::publication as publishing;
pub use ir_workbench::claim::receipts::DEFAULT_LIFT_BUDGET;
pub mod contract;
mod demo;
pub mod evidence;
mod load;
mod publication;
pub mod scaffold;
mod subject;
#[cfg(test)]
mod tests;
pub use demo::{SamplePlan, Style};
pub use ir_sat::spec::{EntryScope, ProofScope};
pub use ir_workbench::evidence::proof;
pub use load::{ElfEntry, FIXTURE_ENTRY};
pub use publication::Verification;
pub use publishing::CheckedReceipt;
pub use subject::{EntryRange, Guest, Input, LoadOptions, Proof, Replay, StackEntry, Subject};

fn callee_policy(policy: CalleePolicy) -> publishing::Callees {
    match policy {
        CalleePolicy::ProjectVerified => publishing::Callees::Verified,
        CalleePolicy::ForceOriginal => publishing::Callees::Original,
    }
}

/// Publish and immediately re-admit the persisted v5 package against the same requests.
pub fn publish_checked(
    dir: &Path,
    requests: &[Request],
    policy: CalleePolicy,
) -> std::result::Result<(Plan, EliminationTelemetry), Refusal> {
    publishing::publish_checked(dir, requests, callee_policy(policy))
}

/// Re-verified v5 receipt session bound to one unmodified admitted image.
pub struct ReceiptSession<'a> {
    inner: claim::receipts::Session<'a>,
}

impl<'a> ReceiptSession<'a> {
    /// Wrap an already admitted workbench receipt session.
    pub fn from_workbench(inner: claim::receipts::Session<'a>) -> Self {
        Self { inner }
    }

    /// Load and re-verify a v5 receipt package against an unmodified [`Program<T>`].
    pub fn load_program<T: Target>(
        dir: &Path,
        program: &'a Program<T>,
        policy: MxcsrPolicy,
    ) -> std::result::Result<Self, Refusal> {
        let mxcsr = matches!(policy, MxcsrPolicy::DefaultControlsAtOpSites);
        claim::receipts::Session::load(
            dir,
            program.image(),
            program.base.source().map(std::sync::Arc::as_ref),
            None,
            mxcsr,
        )
        .map(Self::from_workbench)
    }

    /// Whether this session was admitted under the default-MXCSR premise.
    pub fn assumes_default_mxcsr(&self) -> bool {
        self.inner.assumes_default_mxcsr()
    }

    /// Borrow the admitted receipt [`Plan`].
    pub fn plan(&self) -> &Plan {
        self.inner.plan()
    }

    /// Borrow the underlying `ir_workbench::claim::receipts::Session`.
    pub fn as_session(&self) -> &claim::receipts::Session<'a> {
        &self.inner
    }

    /// Borrow the underlying `ir_workbench::claim::receipts::Session`.
    pub fn inner(&self) -> &claim::receipts::Session<'a> {
        &self.inner
    }

    /// Unwrap into the underlying `ir_workbench::claim::receipts::Session`.
    pub fn into_inner(self) -> claim::receipts::Session<'a> {
        self.inner
    }

    /// Prepare original callee bodies for a RAM-level comparison against `host`.
    pub fn ram(
        &self,
        image: &AdmittedImage,
        entry: Address,
        host: RamHost<'_>,
    ) -> std::result::Result<Originals, Refusal> {
        self.inner.ram(image, entry, host)
    }
}

impl<'a> std::ops::Deref for ReceiptSession<'a> {
    type Target = claim::receipts::Session<'a>;

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

/// Publish a v5 receipt package into `dir` using `ir_sat::receipt`.
pub fn publish_package(
    dir: &Path,
    requests: &[Request],
    policy: CalleePolicy,
) -> std::result::Result<EliminationTelemetry, Refusal> {
    publishing::publish(dir, requests, callee_policy(policy))
}

/// Re-open and verify a v5 receipt package in `dir` against `requests`.
pub fn admit_package(
    dir: &Path,
    requests: &[Request],
    policy: CalleePolicy,
) -> std::result::Result<(Plan, EliminationTelemetry), Refusal> {
    publishing::admit(dir, requests, callee_policy(policy))
}

fn directory_key(dir: &Path) -> std::io::Result<std::path::PathBuf> {
    if dir.try_exists()? {
        dir.canonicalize()
    } else {
        std::path::absolute(dir)
    }
}

/// Reject input/output directory aliases before invalidating stale receipt packages.
pub fn retire_package_dirs(input: Option<&Path>, outputs: [Option<&Path>; 2]) -> Result<()> {
    let input = input
        .map(directory_key)
        .transpose()
        .map_err(|e| SdkError::analysis(e.to_string()))?;
    let mut seen = std::collections::BTreeSet::new();
    let mut failure = None;
    for dir in outputs.into_iter().flatten() {
        let result = (|| -> Result<()> {
            let key = directory_key(dir).map_err(|e| SdkError::analysis(e.to_string()))?;
            if input.as_ref() == Some(&key) {
                return Err(SdkError::invalid_argument(
                    "--callee-summary is an input; choose a different directory for --proof-dir or --export-summary",
                ));
            }
            if seen.insert(key) {
                receipt::invalidate(dir).map_err(|e| SdkError::analysis(e.to_string()))?;
            }
            Ok(())
        })();
        if let Err(err) = result {
            failure.get_or_insert(err);
        }
    }
    failure.map_or(Ok(()), Err)
}

/// Format a human-readable summary of a proof [`Certificate`].
pub fn describe_certificate(certificate: &Certificate) -> String {
    match certificate {
        Certificate::Drat(_) => "DRAT refutation".into(),
        Certificate::SmtUnsat => "sat-smt UNSAT".into(),
        Certificate::Exhaustive { domain_size } => {
            format!("exhaustive evaluation of {domain_size} inputs")
        }
        Certificate::Inductive(proof) => {
            let cuts: Vec<String> = proof.cuts.iter().map(|b| format!("bb{b}")).collect();
            let mut kinds = BTreeMap::<String, usize>::new();
            for query in &proof.queries {
                *kinds
                    .entry(describe_certificate(&query.certificate))
                    .or_default() += 1;
            }
            let kinds: Vec<_> = kinds
                .into_iter()
                .map(|(kind, n)| format!("{n} {kind}"))
                .collect();
            format!(
                "inductive at cut points {} ({} obligation queries: {}; termination {})",
                cuts.join(", "),
                proof.queries.len(),
                kinds.join(", "),
                if proof.termination {
                    "proved"
                } else {
                    "not proved"
                }
            )
        }
    }
}

/// Check a universal equation lemma against declared environmental axioms.
pub fn prove_lemma(lemma: &Lemma) -> std::result::Result<ProvedLemma, TheoremFailure> {
    theorem::prove_lemma(lemma)
}

/// Resolve transient `ByteFrame`-protected indirect call sites on an x86-64 SysV ELF64 image.
pub fn resolve_elf_frames(
    file: &[u8],
    base: Option<u64>,
    frames: &ir_sat::receipt::frame::CheckedFrames,
) -> Result<Vec<FrameResolution>> {
    ir_workbench::frames::resolve_elf_frames(file, base, frames).map_err(SdkError::analysis)
}

/// Resolve transient `ByteFrame`-protected indirect call sites on a Win64 PE32+ image.
pub fn resolve_pe_frames(
    file: &[u8],
    frames: &ir_sat::receipt::frame::CheckedFrames,
) -> Result<Vec<FrameResolution>> {
    ir_workbench::frames::resolve_pe_frames(file, frames).map_err(SdkError::analysis)
}

/// Challenge observed register claims at `site` without treating observations as premises.
pub fn challenge_registers(
    subject: &MachineSubject<'_>,
    site: Site,
    atoms: &[RegisterAtom],
    limits: QueryLimits<'_>,
) -> Result<CheckResult> {
    claim::check_registers(subject, site, atoms, limits).map_err(SdkError::analysis)
}

/// Run bounded SAT arithmetic/branch anomaly auditing over an indexed machine image.
pub fn audit_arithmetic(
    session: &mut WorkspaceSession,
    image: &AdmittedImage,
    request: &arithmetic::AuditRequest<'_>,
    limit: usize,
) -> Result<arithmetic::BranchReport> {
    arithmetic::branches(session, image, request, limit).map_err(SdkError::analysis)
}
