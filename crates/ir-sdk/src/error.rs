//! Error type shared across `ir-sdk` operations.

use std::fmt;

use ir_image::{AdmissionError, PatchError};
use ir_workbench::claim::PreparationError;

/// Convenience result alias for `ir-sdk`.
pub type Result<T, E = SdkError> = std::result::Result<T, E>;

/// Typed failure returned by `ir-sdk` entry points.
#[derive(Debug)]
pub enum SdkError {
    /// Failed to read or write a host file.
    Io {
        path: Option<String>,
        source: std::io::Error,
    },
    /// Guest image failed admission or loader checks.
    Admission(AdmissionError),
    /// Patch set failed validation or could not be applied to a base image.
    Patch(PatchError),
    /// Workspace opening, binding, or transaction failed.
    Workspace(String),
    /// Invalid PC, address-space selector, or register for the target.
    Target(String),
    /// Invalid caller-supplied argument or incompatible option combination.
    InvalidArgument(String),
    /// Lower-layer analysis, query, or runtime failure.
    Analysis(String),
}

impl SdkError {
    pub fn io(path: impl Into<String>, source: std::io::Error) -> Self {
        Self::Io { path: Some(path.into()), source }
    }

    pub fn workspace(msg: impl Into<String>) -> Self {
        Self::Workspace(msg.into())
    }

    pub fn target(msg: impl Into<String>) -> Self {
        Self::Target(msg.into())
    }

    pub fn invalid_argument(msg: impl Into<String>) -> Self {
        Self::InvalidArgument(msg.into())
    }

    pub fn analysis(msg: impl Into<String>) -> Self {
        Self::Analysis(msg.into())
    }
}

impl fmt::Display for SdkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io { path: Some(path), source } => write!(f, "{path}: {source}"),
            Self::Io { path: None, source } => source.fmt(f),
            Self::Admission(err) => err.fmt(f),
            Self::Patch(err) => err.fmt(f),
            Self::Workspace(msg)
            | Self::Target(msg)
            | Self::InvalidArgument(msg)
            | Self::Analysis(msg) => f.write_str(msg),
        }
    }
}

impl std::error::Error for SdkError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io { source, .. } => Some(source),
            Self::Admission(err) => Some(err),
            Self::Patch(err) => Some(err),
            Self::Workspace(_) | Self::Target(_) | Self::InvalidArgument(_) | Self::Analysis(_) => None,
        }
    }
}

impl From<AdmissionError> for SdkError {
    fn from(err: AdmissionError) -> Self {
        Self::Admission(err)
    }
}

impl From<PatchError> for SdkError {
    fn from(err: PatchError) -> Self {
        Self::Patch(err)
    }
}

impl From<PreparationError> for SdkError {
    fn from(err: PreparationError) -> Self {
        Self::Workspace(err.to_string())
    }
}

impl From<String> for SdkError {
    fn from(msg: String) -> Self {
        Self::Analysis(msg)
    }
}

impl From<&str> for SdkError {
    fn from(msg: &str) -> Self {
        Self::Analysis(msg.to_owned())
    }
}
