//! Shared unit wrappers and policy enums used across `ir-sdk` APIs.
//!
//! These types eliminate positional booleans and ambiguous `(u64, usize)` or
//! multi-integer argument lists across inspection, verification, comparison,
//! evaluation, concolic, Lean export, and live session APIs.

use serde::{Deserialize, Serialize};

pub use ir_index::MxcsrAssumption as MxcsrPolicy;

/// Explicit raw byte length unit wrapper.
///
/// Individual operations retain their own cap and checked-arithmetic bounds.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ByteLen(pub usize);

impl ByteLen {
    /// Construct a byte length from `bytes`.
    pub const fn new(bytes: usize) -> Self { Self(bytes) }

    /// Return the underlying length in bytes.
    pub const fn get(self) -> usize { self.0 }

    /// Return `true` when this length is zero bytes.
    pub const fn is_empty(self) -> bool { self.0 == 0 }
}

impl std::fmt::Display for ByteLen {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} bytes", self.0)
    }
}

/// Guest address start paired with an explicit [`ByteLen`].
///
/// Replaces raw `(u64, usize)` address/length pairs while leaving half-open
/// `[start, end)` ranges as `Range<u64>`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct GuestSpan {
    /// Starting guest address.
    pub start: u64,
    /// Span length in bytes.
    pub len: ByteLen,
}

impl GuestSpan {
    /// Construct a span starting at `start` covering `len` bytes.
    pub const fn new(start: u64, len: ByteLen) -> Self { Self { start, len } }

    /// Checked exclusive end address (`start + len`).
    pub fn end(self) -> Option<u64> {
        let len = u64::try_from(self.len.0).ok()?;
        self.start.checked_add(len)
    }
}

/// Private ABI stack geometry for comparison requests.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct StackLayout {
    /// Private stack frame size in bytes.
    pub frame_bytes: u64,
    /// Required stack alignment in bytes.
    pub alignment: u64,
    /// Entry stack pointer residue modulo `alignment` (for example `8` on SysV x86-64 call entry).
    pub entry_residue: u64,
}

impl StackLayout {
    /// Construct an explicit stack geometry descriptor.
    pub const fn new(frame_bytes: u64, alignment: u64, entry_residue: u64) -> Self {
        Self {
            frame_bytes,
            alignment,
            entry_residue,
        }
    }
}

/// Callee-handling policy for receipt and proof-package operations.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum CalleePolicy {
    /// Use project-verified receipts when present and permitted.
    #[default]
    ProjectVerified,
    /// Force original callee bodies rather than substituting verified receipts.
    ForceOriginal,
}

/// Case-matching policy for image text searches.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum CaseSensitivity {
    /// Exact byte/code-unit matching.
    #[default]
    Sensitive,
    /// ASCII case-insensitive matching.
    AsciiInsensitive,
}

/// Pseudo-C rendering mode for lifted functions.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum PseudoStyle {
    /// Render readable pseudo-C using best-effort structuring.
    #[default]
    BestEffort,
    /// Fail when structuring cannot preserve strict fidelity.
    Strict,
}

/// Output format for human-readable or structured inspection reports.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum ReportFormat {
    /// Plain text report.
    #[default]
    Text,
    /// Structured JSON report.
    Json,
}

/// Identity-matching policy when loading presentation-only overlays.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum OverlayIdentityPolicy {
    /// Reject overlay sidecars whose image SHA-1 does not match.
    #[default]
    RequireMatch,
    /// Accept mismatched overlay sidecars for display-only metadata.
    AllowMismatchForDisplay,
}

/// Honest replay-verification status for concolic exploration results.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ReplayStatus {
    /// Winner replay verification was not requested.
    #[default]
    NotRequested,
    /// Replaying the winning concrete witness verified the requested target.
    TargetVerified,
    /// Replay verification ran and failed to confirm the requested target.
    Failed,
}

/// Whether ISA-feature dispatch safety reports include lifted IR dumps.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum IsaEmitPolicy {
    /// Omit lifted IR bodies from the report.
    #[default]
    OmitIr,
    /// Include lifted IR bodies in the report.
    EmitIr,
}

/// Whether emitted Lean 4 modules include executable `CustomIR.runFunction` semantics.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum LeanModuleFormat {
    /// Emit only `namespace CustomIR` definitions and prelude.
    #[default]
    DefinitionsOnly,
    /// Also append `ir_lean::SEMANTICS`.
    WithSemantics,
}

/// Whether an exported Lean 4 module includes functions from a patched revision.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum LeanModuleOrigin {
    /// All exported definitions come from unmodified base images.
    #[default]
    Base,
    /// At least one exported definition comes from a patched revision.
    Patched,
}
