//! Strict schema, task validation, and atomic certificate storage for blind evaluation.

use std::{
    collections::BTreeSet,
    fmt,
    fs::{self, OpenOptions},
    io::{self, Read},
    path::{Path, PathBuf},
    str::FromStr,
    time::{Duration, Instant},
};

use arch_common::{hex_bytes, sha256};
use ir_core::io::WritePolicy;
use ir_sat::compare::DisjointIoDomain;
use serde::{Deserialize, Serialize};

pub const PUBLIC_TASK_SCHEMA: &str = "w7_public_task_v2";
pub const SUBMISSION_SCHEMA: &str = "w7_submission_v2";
pub const SUPPORTED_ABI: &str = DisjointIoDomain::POLICY;
pub const DEFAULT_CONTRACT_VERSION: &str = "w7_disjoint_io_v2";
pub const DEFAULT_TARGET_ARCH: &str = "x86_64";
pub const DEFAULT_OBSERVATION_NAME: &str = "RAX,out[0..64];initial_out=shared_arbitrary:v2";
pub const DEFAULT_SPEC_NAME: &str = "total_disjoint_io_equiv";
pub const DEFAULT_ENV_POLICY: &str = DisjointIoDomain::POLICY;
pub const DEFAULT_INSTRUCTION_POLICY: &str = "x86_64_fixed_fetch_v1";
pub const DEFAULT_MEMORY_MODEL: &str = "flat_byte_ram_disjoint_io_v1";
pub const DEFAULT_ADDRESS_GUARD_POLICY: &str = "canonical48_no_overread_v1";
pub const DEFAULT_LIFTING_POLICY: &str = "x86_64_fixed_fetch_v1";
pub const DEFAULT_SUPPORTED_FRAGMENT: &str = "x86_64_sse_ssse3_scalar_v1";
pub const CERTIFICATE_FILENAME: &str = "certificate.bin";

pub const MAX_PUBLIC_TASK_BYTES: usize = 16 << 20;
pub const MAX_IMAGE_FILE_BYTES: usize = 256 << 20;
pub const MAX_CERTIFICATE_BYTES: usize = 64 << 20;

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
const LINUX_O_NOFOLLOW_NONBLOCK_CLOEXEC: i32 = 0o400000 | 0o4000 | 0o2000000;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const LINUX_O_NOFOLLOW_NONBLOCK_CLOEXEC: i32 = 0o100000 | 0o4000 | 0o2000000;
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
const LINUX_O_DIR_NOFOLLOW_CLOEXEC: i32 = 0o200000 | 0o400000 | 0o2000000;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const LINUX_O_DIR_NOFOLLOW_CLOEXEC: i32 = 0o40000 | 0o100000 | 0o2000000;
#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
))]
const LINUX_O_PATH: i32 = 0o10000000;
const MAX_SYMLINK_HOPS: usize = 40;

/// Validation or I/O error raised when reading or validating a blind task spec.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlindSpecError(pub String);

impl BlindSpecError {
    pub fn new(msg: impl Into<String>) -> Self {
        Self(msg.into())
    }
}

impl fmt::Display for BlindSpecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for BlindSpecError {}

/// Exact 10 experimental arms matching `tools/blind_harness/schema.py::Arm`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum BlindArm {
    A,
    B,
    C,
    D,
    E,
    F,
    E0,
    E1,
    F0,
    F1,
}

impl BlindArm {
    pub const ALL: [Self; 10] = [
        Self::A,
        Self::B,
        Self::C,
        Self::D,
        Self::E,
        Self::F,
        Self::E0,
        Self::E1,
        Self::F0,
        Self::F1,
    ];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::A => "A",
            Self::B => "B",
            Self::C => "C",
            Self::D => "D",
            Self::E => "E",
            Self::F => "F",
            Self::E0 => "E0",
            Self::E1 => "E1",
            Self::F0 => "F0",
            Self::F1 => "F1",
        }
    }
}

impl fmt::Display for BlindArm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for BlindArm {
    type Err = BlindSpecError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "A" => Ok(Self::A),
            "B" => Ok(Self::B),
            "C" => Ok(Self::C),
            "D" => Ok(Self::D),
            "E" => Ok(Self::E),
            "F" => Ok(Self::F),
            "E0" => Ok(Self::E0),
            "E1" => Ok(Self::E1),
            "F0" => Ok(Self::F0),
            "F1" => Ok(Self::F1),
            other => Err(BlindSpecError::new(format!("unknown blind arm: {other:?}"))),
        }
    }
}

/// Evaluation track matching `tools/blind_harness/schema.py::Track`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum BlindTrack {
    #[serde(rename = "track_1_supplied_entry")]
    SuppliedEntry,
    #[serde(rename = "track_2_recovered_entry")]
    RecoveredEntry,
}

/// Outcome kind matching `tools/blind_harness/schema.py::OutcomeKind`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BlindOutcome {
    PortableTheorem,
    LiveTheoremOnly,
    ReplayedDifference,
    Incomplete,
    Rejected,
}

/// Theorem scope matching `tools/blind_harness/schema.py::TheoremScope`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TheoremScope {
    PortableMachine,
    PortableOriginalIr,
    Conditional,
    PartialCorrectness,
    CheckedArithLemma,
    RefutedVc,
}

/// Incomplete reason matching `tools/blind_harness/schema.py::IncompleteReason`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IncompleteReason {
    UnsupportedInstruction,
    UnsupportedEnvironment,
    IncompleteControl,
    TransitionRecovery,
    DriverFailed,
    CoordinateBudget,
    NoApplicableTheory,
    IncorrectCandidate,
    InsufficientVocabulary,
    IncompleteReachability,
    InsufficientGrounding,
    AlgebraBudget,
    SolverBudget,
    ReplayBudget,
    ReplayInconclusive,
    CertificateBudget,
    CheckerUnsupported,
    Timeout,
}

/// One subject binary in an equivalence task pair.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlindSubject {
    pub role: String,
    pub path: PathBuf,
    pub image_filename: String,
    pub image_sha256: String,
    pub entry_pc: Option<u64>,
    pub abi: String,
    pub instruction_policy: String,
    pub memory_model: String,
    pub address_guard_policy: String,
}

/// Direct CLI constructor arguments for [`BlindTaskSpec::from_cli`].
#[derive(Clone, Debug)]
pub struct BlindCliArgs {
    pub ref_path: PathBuf,
    pub ref_entry: Option<u64>,
    pub cand_path: PathBuf,
    pub cand_entry: Option<u64>,
    pub min_len: u64,
    pub max_len: Option<u64>,
    pub abi: String,
    pub max_wall_s: f64,
    pub max_work_units: u64,
    pub cache_dir: Option<PathBuf>,
}

/// Validated blind binary-equivalence task specification.
#[derive(Clone, Debug, PartialEq)]
pub struct BlindTaskSpec {
    pub task_id: String,
    pub contract_version: String,
    pub track: BlindTrack,
    pub subjects: [BlindSubject; 2],
    pub target_arch: String,
    pub min_len: u64,
    pub max_len: Option<u64>,
    pub abi: String,
    pub observation_name: String,
    pub observation_digest: String,
    pub spec_name: String,
    pub spec_digest: String,
    pub requires_total: bool,
    pub environment_policy: String,
    pub address_guard_policy: String,
    pub lifting_policy: String,
    pub supported_fragment: String,
    pub max_wall_s: f64,
    pub max_work_units: u64,
    pub cache_dir: Option<PathBuf>,
}

/// Concrete witness payload matching `tools/blind_harness/schema.py::PrivateWitness`.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct BlindWitness {
    pub input_bytes_hex: String,
    pub environment_choices: Vec<(String, String)>,
    pub expected_disagreement: String,
}

/// Per-milestone timing and work accounting matching `schema.py::Milestone`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct BlindMilestone {
    pub name: String,
    pub wall_seconds: f64,
    pub work_units: u64,
}

/// Aggregate resource accounting matching `schema.py::ResourceMetrics`.
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct BlindMetrics {
    pub wall_seconds: f64,
    pub work_units: u64,
    pub membership_queries: u64,
    pub sat_gates: u64,
    pub cdcl_ticks: u64,
    pub certificate_bytes: u64,
    pub checker_work: u64,
    pub checker_max_memory_bytes: u64,
    pub inconclusive_replays: u64,
    pub unsupported_replays: u64,
    pub budget_exhausted_replays: u64,
    pub out_of_domain_models: u64,
}

/// Serialized submission matching `tools/blind_harness/schema.py::SubmittedResult`.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct BlindSubmission {
    pub schema: String,
    pub task_id: String,
    pub contract_version: String,
    pub arm: BlindArm,
    pub claimed_outcome: BlindOutcome,
    pub subject_sha256s: Vec<String>,
    pub entry_pcs: Vec<u64>,
    pub domain_min_len: u64,
    pub domain_max_len: Option<u64>,
    pub observation_name: String,
    pub observation_digest: String,
    pub spec_name: String,
    pub spec_digest: String,
    pub is_total: bool,
    pub environment_policy: String,
    pub address_guard_policy: String,
    pub lifting_policy: String,
    pub cache_arm_owner: BlindArm,
    pub cache_task_id: String,
    pub proof_origin: String,
    pub certificate_path: Option<String>,
    pub theorem_scope: Option<TheoremScope>,
    pub witness: Option<BlindWitness>,
    pub incomplete_reason: Option<IncompleteReason>,
    pub first_failed_milestone: Option<String>,
    pub milestones: Vec<BlindMilestone>,
    pub metrics: BlindMetrics,
    pub notes: String,
}

impl BlindSubmission {
    /// Construct a base submission copying every immutable binding field from `spec`.
    pub fn base(spec: &BlindTaskSpec, arm: BlindArm) -> Self {
        let entry_pcs = match (spec.subjects[0].entry_pc, spec.subjects[1].entry_pc) {
            (Some(a), Some(b)) => vec![a, b],
            _ => Vec::new(),
        };
        Self {
            schema: SUBMISSION_SCHEMA.to_owned(),
            task_id: spec.task_id.clone(),
            contract_version: spec.contract_version.clone(),
            arm,
            claimed_outcome: BlindOutcome::Incomplete,
            subject_sha256s: vec![
                spec.subjects[0].image_sha256.clone(),
                spec.subjects[1].image_sha256.clone(),
            ],
            entry_pcs,
            domain_min_len: spec.min_len,
            domain_max_len: spec.max_len,
            observation_name: spec.observation_name.clone(),
            observation_digest: spec.observation_digest.clone(),
            spec_name: spec.spec_name.clone(),
            spec_digest: spec.spec_digest.clone(),
            is_total: spec.requires_total,
            environment_policy: spec.environment_policy.clone(),
            address_guard_policy: spec.address_guard_policy.clone(),
            lifting_policy: spec.lifting_policy.clone(),
            cache_arm_owner: arm,
            cache_task_id: spec.task_id.clone(),
            proof_origin: "none".to_owned(),
            certificate_path: None,
            theorem_scope: None,
            witness: None,
            incomplete_reason: None,
            first_failed_milestone: None,
            milestones: Vec::new(),
            metrics: BlindMetrics::default(),
            notes: String::new(),
        }
    }

    /// Encode this submission as pretty JSON with finite-number discipline.
    pub fn to_json_pretty(&self) -> Result<String, BlindSpecError> {
        if !self.metrics.wall_seconds.is_finite() || self.metrics.wall_seconds < 0.0 {
            return Err(BlindSpecError::new("metrics.wall_seconds must be finite and >= 0"));
        }
        serde_json::to_string_pretty(self)
            .map_err(|e| BlindSpecError::new(format!("failed to serialize submission: {e}")))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawPublicTask {
    schema: String,
    task_id: String,
    track: BlindTrack,
    subjects: Vec<RawSubjectDescriptor>,
    binding: RawEvaluationBinding,
    max_wall_seconds: f64,
    max_work_units: u64,
    #[serde(default)]
    #[allow(dead_code)]
    allowed_hints: Vec<String>,
}

fn deserialize_present_non_null<'de, D, T>(deserializer: D) -> Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(deserializer).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawSubjectDescriptor {
    role: String,
    image_filename: String,
    image_sha256: String,
    #[serde(default, deserialize_with = "deserialize_present_non_null")]
    entry_pc: Option<u64>,
    abi: String,
    instruction_policy: String,
    memory_model: String,
    address_guard_policy: String,
}

fn deserialize_required_option_u64<'de, D>(deserializer: D) -> Result<Option<u64>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    Option::<u64>::deserialize(deserializer)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawEvaluationBinding {
    task_id: String,
    contract_version: String,
    track: BlindTrack,
    subject_sha256s: Vec<String>,
    #[serde(default, deserialize_with = "deserialize_present_non_null")]
    entry_pcs: Option<Vec<u64>>,
    subject_abis: Vec<String>,
    subject_instruction_policies: Vec<String>,
    subject_memory_models: Vec<String>,
    target_arch: String,
    requested_domain_min_len: u64,
    #[serde(deserialize_with = "deserialize_required_option_u64")]
    requested_domain_max_len: Option<u64>,
    observation_digest: String,
    observation_name: String,
    spec_name: String,
    spec_digest: String,
    requires_total: bool,
    environment_policy: String,
    address_guard_policy: String,
    lifting_policy: String,
    supported_fragment: String,
}

fn is_lower_hex(value: &str, expected_len: usize) -> bool {
    value.len() == expected_len
        && value
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn is_opaque_task_id(value: &str) -> bool {
    let Some(rest) = value.strip_prefix("task-") else {
        return false;
    };
    (12..=32).contains(&rest.len())
        && rest
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn validate_image_filename(name: &str) -> Result<(), BlindSpecError> {
    if name.is_empty()
        || matches!(name, "." | ".." | "public_task.json" | "cache")
        || name.contains('/')
        || name.contains('\\')
        || name.contains('\0')
    {
        return Err(BlindSpecError::new(format!("invalid image_filename {name:?}")));
    }
    Ok(())
}

/// Read a regular non-symlink file with a hard byte bound.
pub(crate) fn read_regular_nofollow(path: &Path, max_bytes: usize) -> Result<Vec<u8>, BlindSpecError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        BlindSpecError::new(format!("cannot stat {}: {e}", path.display()))
    })?;
    if meta.file_type().is_symlink() {
        return Err(BlindSpecError::new(format!(
            "refusing symlink path {}",
            path.display()
        )));
    }
    if !meta.file_type().is_file() {
        return Err(BlindSpecError::new(format!(
            "expected regular file at {}",
            path.display()
        )));
    }
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    ))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(LINUX_O_NOFOLLOW_NONBLOCK_CLOEXEC);
    }
    let mut file = opts.open(path).map_err(|e| {
        BlindSpecError::new(format!("cannot open {}: {e}", path.display()))
    })?;
    let opened = file.metadata().map_err(|e| {
        BlindSpecError::new(format!("cannot inspect {}: {e}", path.display()))
    })?;
    if !opened.file_type().is_file() {
        return Err(BlindSpecError::new(format!(
            "opened object is not a regular file: {}",
            path.display()
        )));
    }
    if opened.len() > max_bytes as u64 {
        return Err(BlindSpecError::new(format!(
            "file exceeds {max_bytes}-byte limit: {}",
            path.display()
        )));
    }
    let mut bytes = Vec::with_capacity(opened.len() as usize);
    (&mut file)
        .take(max_bytes as u64)
        .read_to_end(&mut bytes)
        .map_err(|e| BlindSpecError::new(format!("cannot read {}: {e}", path.display())))?;
    if bytes.len() == max_bytes {
        let mut extra = [0u8; 1];
        match file.read_exact(&mut extra) {
            Ok(()) => {
                return Err(BlindSpecError::new(format!(
                    "file exceeds {max_bytes}-byte limit: {}",
                    path.display()
                )));
            }
            Err(err) if err.kind() == io::ErrorKind::UnexpectedEof => {}
            Err(err) => {
                return Err(BlindSpecError::new(format!(
                    "cannot verify end of {}: {err}",
                    path.display()
                )));
            }
        }
    }
    Ok(bytes)
}

fn check_regular_non_symlink(path: &Path, label: &str) -> Result<(), BlindSpecError> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| BlindSpecError::new(format!("missing or unreadable {label} {}: {e}", path.display())))?;
    if meta.file_type().is_symlink() {
        return Err(BlindSpecError::new(format!(
            "refusing symlink {label} {}",
            path.display()
        )));
    }
    if !meta.file_type().is_file() {
        return Err(BlindSpecError::new(format!(
            "{label} must be a regular file: {}",
            path.display()
        )));
    }
    Ok(())
}

fn check_no_ancestor_symlinks(path: &Path, label: &str) -> Result<(), BlindSpecError> {
    if path
        .components()
        .any(|c| matches!(c, std::path::Component::ParentDir))
    {
        return Err(BlindSpecError::new(format!(
            "refusing parent traversal component in {label} {}",
            path.display()
        )));
    }
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| BlindSpecError::new(format!("cannot resolve cwd for {label}: {e}")))?
            .join(path)
    };
    let mut cur = PathBuf::new();
    for comp in abs.components() {
        cur.push(comp);
        if matches!(comp, std::path::Component::RootDir) {
            continue;
        }
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(BlindSpecError::new(format!(
                        "refusing symlink component {} in {label} {}",
                        cur.display(),
                        path.display()
                    )));
                }
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => break,
            Err(err) => {
                return Err(BlindSpecError::new(format!(
                    "cannot stat {} in {label}: {err}",
                    cur.display()
                )));
            }
        }
    }
    Ok(())
}

fn check_cache_dir_safe(dir: &Path) -> Result<(), BlindSpecError> {
    check_no_ancestor_symlinks(dir, "cache_dir")?;
    if let Ok(meta) = fs::symlink_metadata(dir) {
        if meta.file_type().is_symlink() {
            return Err(BlindSpecError::new(format!(
                "refusing symlink cache_dir {}",
                dir.display()
            )));
        }
        if !meta.file_type().is_dir() {
            return Err(BlindSpecError::new(format!(
                "cache_dir is not a directory: {}",
                dir.display()
            )));
        }
    }
    Ok(())
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
))]
struct CreatedDirEntry {
    parent: fs::File,
    seg: std::ffi::OsString,
    dev: u64,
    ino: u64,
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
))]
struct CreatedDirsGuard {
    created: Vec<CreatedDirEntry>,
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
))]
impl CreatedDirsGuard {
    fn new() -> Self {
        Self {
            created: Vec::new(),
        }
    }

    /// Best-effort removal of every directory created during the walk, in reverse
    /// order through each pinned parent descriptor, only when `(dev, ino)` still
    /// matches what this walk created. Never touches pre-existing dirs.
    fn rollback(self) {
        use std::os::{fd::AsRawFd, unix::fs::MetadataExt};
        for entry in self.created.into_iter().rev() {
            let target =
                PathBuf::from(format!("/proc/self/fd/{}", entry.parent.as_raw_fd()))
                    .join(entry.seg);
            if let Ok(meta) = fs::symlink_metadata(&target)
                && meta.file_type().is_dir()
                && meta.dev() == entry.dev
                && meta.ino() == entry.ino
            {
                let _ = fs::remove_dir(target);
            }
        }
    }
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
))]
fn open_or_create_private_dir_pinned(
    dir: &Path,
) -> Result<(fs::File, CreatedDirsGuard), BlindSpecError> {
    open_dir_pinned(dir, true)
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
))]
fn open_dir_pinned(
    dir: &Path,
    allow_create: bool,
) -> Result<(fs::File, CreatedDirsGuard), BlindSpecError> {
    use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};

    if dir.as_os_str().is_empty() {
        return Err(BlindSpecError::new("refusing empty cache_dir"));
    }
    if dir.as_os_str().as_encoded_bytes().contains(&0) {
        return Err(BlindSpecError::new(format!(
            "refusing NUL byte in cache_dir {}",
            dir.display()
        )));
    }
    let mut segments = Vec::new();
    for comp in dir.components() {
        match comp {
            std::path::Component::RootDir | std::path::Component::CurDir => {}
            std::path::Component::Normal(s) => segments.push(s),
            std::path::Component::ParentDir | std::path::Component::Prefix(_) => {
                return Err(BlindSpecError::new(format!(
                    "refusing unsafe component in cache_dir {}",
                    dir.display()
                )));
            }
        }
    }

    let anchor = if dir.is_absolute() { "/" } else { "." };
    let mut step_opts = OpenOptions::new();
    step_opts
        .read(true)
        .custom_flags(LINUX_O_DIR_NOFOLLOW_CLOEXEC | LINUX_O_PATH);
    let mut final_opts = OpenOptions::new();
    final_opts
        .read(true)
        .custom_flags(LINUX_O_DIR_NOFOLLOW_CLOEXEC);

    let mut guard = CreatedDirsGuard::new();
    if segments.is_empty() {
        let cur = final_opts.open(anchor).map_err(|e| {
            BlindSpecError::new(format!("cannot open cache_dir anchor {anchor}: {e}"))
        })?;
        return Ok((cur, guard));
    }

    let mut cur = step_opts.open(anchor).map_err(|e| {
        BlindSpecError::new(format!("cannot open cache_dir anchor {anchor}: {e}"))
    })?;
    let last_idx = segments.len() - 1;
    for (idx, seg) in segments.into_iter().enumerate() {
        let is_last = idx == last_idx;
        let open_opts = if is_last { &final_opts } else { &step_opts };
        let step = {
            use std::os::fd::AsRawFd;
            PathBuf::from(format!("/proc/self/fd/{}", cur.as_raw_fd())).join(seg)
        };
        let next = match open_opts.open(&step) {
            Ok(file) => file,
            Err(err) if allow_create && err.kind() == io::ErrorKind::NotFound => {
                let created_now = match fs::DirBuilder::new().mode(0o700).create(&step) {
                    Ok(()) => true,
                    Err(mk_err) if mk_err.kind() == io::ErrorKind::AlreadyExists => false,
                    Err(mk_err) => {
                        guard.rollback();
                        return Err(BlindSpecError::new(format!(
                            "cannot create cache_dir component {}: {mk_err}",
                            seg.to_string_lossy()
                        )));
                    }
                };
                if created_now {
                    let parent_clone = match cur.try_clone() {
                        Ok(f) => f,
                        Err(cl_err) => {
                            let _ = fs::remove_dir(&step);
                            guard.rollback();
                            return Err(BlindSpecError::new(format!(
                                "cannot clone parent dir fd: {cl_err}"
                            )));
                        }
                    };
                    let file = match open_opts.open(&step) {
                        Ok(file) => file,
                        Err(reopen_err) => {
                            guard.rollback();
                            return Err(BlindSpecError::new(format!(
                                "cannot open created cache_dir component {}: {reopen_err}",
                                seg.to_string_lossy()
                            )));
                        }
                    };
                    let meta = match file.metadata() {
                        Ok(m) => m,
                        Err(meta_err) => {
                            guard.rollback();
                            return Err(BlindSpecError::new(format!(
                                "cannot stat created cache_dir component {}: {meta_err}",
                                seg.to_string_lossy()
                            )));
                        }
                    };
                    guard.created.push(CreatedDirEntry {
                        parent: parent_clone,
                        seg: seg.to_os_string(),
                        dev: meta.dev(),
                        ino: meta.ino(),
                    });
                    file
                } else {
                    match open_opts.open(&step) {
                        Ok(file) => file,
                        Err(reopen_err) => {
                            guard.rollback();
                            return Err(BlindSpecError::new(format!(
                                "cannot open existing cache_dir component {}: {reopen_err}",
                                seg.to_string_lossy()
                            )));
                        }
                    }
                }
            }
            Err(err) => {
                guard.rollback();
                return Err(BlindSpecError::new(format!(
                    "cannot open cache_dir component {} in {}: {err}",
                    seg.to_string_lossy(),
                    dir.display()
                )));
            }
        };
        cur = next;
    }

    Ok((cur, guard))
}

#[cfg(not(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
)))]
fn create_private_dir_all_tracked(dir: &Path) -> Result<Vec<PathBuf>, BlindSpecError> {
    if dir.as_os_str().is_empty() {
        return Err(BlindSpecError::new("refusing empty cache_dir"));
    }
    let mut created = Vec::new();
    let mut cur = PathBuf::new();
    for comp in dir.components() {
        cur.push(comp);
        if matches!(
            comp,
            std::path::Component::RootDir
                | std::path::Component::CurDir
                | std::path::Component::Prefix(_)
        ) {
            continue;
        }
        match fs::symlink_metadata(&cur) {
            Ok(_) => {}
            Err(err) if err.kind() == io::ErrorKind::NotFound => {
                let mut builder = fs::DirBuilder::new();
                #[cfg(unix)]
                {
                    use std::os::unix::fs::DirBuilderExt;
                    builder.mode(0o700);
                }
                match builder.create(&cur) {
                    Ok(()) => created.push(cur.clone()),
                    Err(mk_err) if mk_err.kind() == io::ErrorKind::AlreadyExists => {}
                    Err(mk_err) => {
                        for path in created.into_iter().rev() {
                            let _ = fs::remove_dir(path);
                        }
                        return Err(BlindSpecError::new(format!(
                            "cannot create cache_dir {}: {mk_err}",
                            cur.display()
                        )));
                    }
                }
            }
            Err(err) => {
                for path in created.into_iter().rev() {
                    let _ = fs::remove_dir(path);
                }
                return Err(BlindSpecError::new(format!(
                    "cannot inspect cache_dir {}: {err}",
                    cur.display()
                )));
            }
        }
    }
    Ok(created)
}

/// Resolve existing prefixes canonically so `link/..` follows the symlink target
/// instead of lexically cancelling `link` with `..`. Unresolved suffixes are kept
/// verbatim without folding `..` across an unknown directory.
fn resolve_path_preserving_symlinks(path: &Path) -> Result<PathBuf, BlindSpecError> {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| BlindSpecError::new(format!("cannot resolve cwd: {e}")))?
            .join(path)
    };
    let mut cur = PathBuf::new();
    let mut unresolved = false;
    for comp in abs.components() {
        match comp {
            std::path::Component::Prefix(p) => cur.push(p.as_os_str()),
            std::path::Component::RootDir => cur.push(comp.as_os_str()),
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                if unresolved {
                    cur.push(comp.as_os_str());
                } else {
                    let next = cur.join(comp.as_os_str());
                    match fs::canonicalize(&next) {
                        Ok(canon) => cur = canon,
                        Err(err) if err.kind() == io::ErrorKind::NotFound => {
                            cur.pop();
                        }
                        Err(err) => {
                            return Err(BlindSpecError::new(format!(
                                "cannot resolve {}: {err}",
                                next.display()
                            )));
                        }
                    }
                }
            }
            std::path::Component::Normal(s) => {
                if unresolved {
                    cur.push(s);
                } else {
                    let next = cur.join(s);
                    match fs::canonicalize(&next) {
                        Ok(canon) => cur = canon,
                        Err(err) if err.kind() == io::ErrorKind::NotFound => {
                            cur = next;
                            unresolved = true;
                        }
                        Err(err) => {
                            return Err(BlindSpecError::new(format!(
                                "cannot resolve {}: {err}",
                                next.display()
                            )));
                        }
                    }
                }
            }
        }
    }
    Ok(cur)
}

/// Follow up to `MAX_SYMLINK_HOPS` symlink hops (including dangling targets),
/// returning every intermediate and final resolved target. Fails closed on loops
/// and non-`NotFound` metadata errors (such as `ELOOP` or `EACCES`).
fn symlink_chain_targets(path: &Path) -> Result<Vec<PathBuf>, BlindSpecError> {
    let mut targets = Vec::new();
    let mut cur = path.to_path_buf();
    for hop in 0..=MAX_SYMLINK_HOPS {
        match fs::symlink_metadata(&cur) {
            Ok(meta) if meta.file_type().is_symlink() => {
                if hop == MAX_SYMLINK_HOPS {
                    return Err(BlindSpecError::new(format!(
                        "symlink loop while checking input alias {}",
                        path.display()
                    )));
                }
                let raw = fs::read_link(&cur).map_err(|e| {
                    BlindSpecError::new(format!("cannot read symlink {}: {e}", cur.display()))
                })?;
                let next = if raw.is_absolute() {
                    raw
                } else {
                    cur.parent().unwrap_or(Path::new(".")).join(raw)
                };
                targets.push(next.clone());
                cur = next;
            }
            Ok(_) => break,
            Err(err) if err.kind() == io::ErrorKind::NotFound => break,
            Err(err) => {
                return Err(BlindSpecError::new(format!(
                    "cannot inspect input alias path {}: {err}",
                    cur.display()
                )));
            }
        }
    }
    Ok(targets)
}

fn paths_match_target(a: &Path, b: &Path) -> Result<bool, BlindSpecError> {
    let la = resolve_path_preserving_symlinks(a)?;
    let lb = resolve_path_preserving_symlinks(b)?;
    if la == lb {
        return Ok(true);
    }
    let ia = match ir_core::io::path_identity(a) {
        Ok(id) => Some(id),
        Err(err) if err.kind() == io::ErrorKind::NotFound => None,
        Err(err) => {
            return Err(BlindSpecError::new(format!(
                "cannot resolve path identity for {}: {err}",
                a.display()
            )));
        }
    };
    let ib = match ir_core::io::path_identity(b) {
        Ok(id) => Some(id),
        Err(err) if err.kind() == io::ErrorKind::NotFound => None,
        Err(err) => {
            return Err(BlindSpecError::new(format!(
                "cannot resolve path identity for {}: {err}",
                b.display()
            )));
        }
    };
    if let (Some(ia), Some(ib)) = (ia, ib)
        && ia == ib
    {
        return Ok(true);
    }
    Ok(false)
}

/// Handle to a published `certificate.bin` supporting fd-pinned rollback scoped
/// strictly to the `(dev, ino)` written by this handle.
pub struct PublishedCertificate {
    relative_path: String,
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    ))]
    parent_dir: fs::File,
    #[cfg(unix)]
    published_id: Option<(u64, u64)>,
    #[cfg(not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    )))]
    fallback_path: PathBuf,
}

impl PublishedCertificate {
    pub fn relative_path(&self) -> &str {
        &self.relative_path
    }

    /// Best-effort rollback removing the published file through the pinned parent
    /// descriptor only if its `(dev, ino)` still matches the staged file written
    /// by this call. Assumes exclusive single-writer ownership of the `0o700`
    /// per-task cache dir (as provisioned by `prepare_arm_cache`) across the final
    /// `symlink_metadata` + `remove_file` pair.
    pub fn rollback(self) {
        #[cfg(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        ))]
        {
            use std::os::{fd::AsRawFd, unix::fs::MetadataExt};
            let Some((want_dev, want_ino)) = self.published_id else {
                return;
            };
            let pinned_path =
                PathBuf::from(format!("/proc/self/fd/{}", self.parent_dir.as_raw_fd()))
                    .join(&self.relative_path);
            if let Ok(meta) = fs::symlink_metadata(&pinned_path)
                && meta.file_type().is_file()
                && meta.dev() == want_dev
                && meta.ino() == want_ino
            {
                let _ = fs::remove_file(pinned_path);
            }
        }
        #[cfg(not(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        )))]
        {
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt;
                let Some((want_dev, want_ino)) = self.published_id else {
                    return;
                };
                if let Ok(meta) = fs::symlink_metadata(&self.fallback_path)
                    && meta.file_type().is_file()
                    && meta.dev() == want_dev
                    && meta.ino() == want_ino
                {
                    let _ = fs::remove_file(self.fallback_path);
                }
            }
            #[cfg(not(unix))]
            {
                let _ = fs::remove_file(self.fallback_path);
            }
        }
    }
}

/// Atomically persist certificate or live-kernel evidence bytes as `cache/certificate.bin`.
///
/// On Linux, every component of `cache_dir` is walked/created step-by-step via
/// `/proc/self/fd/<fd>/<seg>` with `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC` and passed
/// directly to `ir_core::io::PinnedOutput::from_dir_fd`, so callers require `/proc/self/fd`
/// to be mounted (matching `pinned_output=True` on Wave 2's `make_blind_equiv_driver` and
/// `custom-ir index elf`).
pub fn write_certificate_atomic(cache_dir: &Path, bytes: &[u8]) -> Result<String, BlindSpecError> {
    write_certificate_atomic_for_inputs(cache_dir, bytes, &[])
}

/// Same as [`write_certificate_atomic`], also rejecting any destination that aliases
/// one of `protected_inputs` (including chained/dangling symlinks).
pub fn write_certificate_atomic_for_inputs(
    cache_dir: &Path,
    bytes: &[u8],
    protected_inputs: &[&Path],
) -> Result<String, BlindSpecError> {
    publish_certificate_atomic_for_inputs(cache_dir, bytes, protected_inputs)
        .map(|published| published.relative_path)
}

fn check_inputs_do_not_alias(
    dest: &Path,
    protected_inputs: &[&Path],
    pinned: Option<&ir_core::io::PinnedOutput>,
) -> Result<(), BlindSpecError> {
    for &input in protected_inputs {
        let targets = symlink_chain_targets(input)?;
        let matches_dest = paths_match_target(dest, input)?
            || targets
                .iter()
                .try_fold(false, |hit, t| Ok::<_, BlindSpecError>(hit || paths_match_target(dest, t)?))?;
        let matches_pinned = pinned.is_some_and(|p| {
            p.aliases_path(input) || targets.iter().any(|t| p.aliases_path(t))
        });
        if matches_dest || matches_pinned {
            return Err(BlindSpecError::new(format!(
                "certificate path {} aliases subject input {}",
                dest.display(),
                input.display()
            )));
        }
    }
    Ok(())
}

/// Fd-pinned variant of [`write_certificate_atomic_for_inputs`] returning a rollback handle.
pub fn publish_certificate_atomic_for_inputs(
    cache_dir: &Path,
    bytes: &[u8],
    protected_inputs: &[&Path],
) -> Result<PublishedCertificate, BlindSpecError> {
    publish_certificate_atomic_for_inputs_checked(cache_dir, bytes, protected_inputs, || Ok(()))
}

pub(crate) fn publish_certificate_atomic_for_inputs_checked(
    cache_dir: &Path,
    bytes: &[u8],
    protected_inputs: &[&Path],
    before_rename: impl FnOnce() -> Result<(), String>,
) -> Result<PublishedCertificate, BlindSpecError> {
    if cache_dir.as_os_str().is_empty() {
        return Err(BlindSpecError::new("refusing empty cache_dir"));
    }
    let dest = cache_dir.join(CERTIFICATE_FILENAME);
    write_output_atomic_for_inputs_checked(
        &dest,
        bytes,
        protected_inputs,
        MAX_CERTIFICATE_BYTES,
        before_rename,
    )
}

/// Atomically publish `bytes` to `dest` using fd-pinned directory traversal
/// and multi-hop alias checks against `protected_inputs`.
pub fn write_output_atomic_for_inputs(
    dest: &Path,
    bytes: &[u8],
    protected_inputs: &[&Path],
    max_bytes: usize,
) -> Result<PublishedCertificate, BlindSpecError> {
    write_output_atomic_for_inputs_checked(dest, bytes, protected_inputs, max_bytes, || Ok(()))
}

/// Read `cache_dir/certificate.bin` through a pinned directory walk (no symlink
/// ancestors, no leaf symlink) and copy it atomically to `dest` without allowing
/// symlink or input/output aliasing.
pub fn copy_certificate_checked(
    cache_dir: &Path,
    rel: &str,
    dest: &Path,
    protected_inputs: &[&Path],
) -> Result<PublishedCertificate, BlindSpecError> {
    if rel != CERTIFICATE_FILENAME {
        return Err(BlindSpecError::new(format!(
            "unexpected certificate relative path {rel:?}"
        )));
    }
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    ))]
    let (bytes, src_for_alias) = {
        use std::os::fd::AsRawFd;
        let (dir_fd, _guard) = open_dir_pinned(cache_dir, false)?;
        let pinned_src =
            PathBuf::from(format!("/proc/self/fd/{}", dir_fd.as_raw_fd())).join(CERTIFICATE_FILENAME);
        let bytes = read_regular_nofollow(&pinned_src, MAX_CERTIFICATE_BYTES)?;
        (bytes, cache_dir.join(CERTIFICATE_FILENAME))
    };
    #[cfg(not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    )))]
    let (bytes, src_for_alias) = {
        check_no_ancestor_symlinks(cache_dir, "cache_dir")?;
        check_cache_dir_safe(cache_dir)?;
        let src = cache_dir.join(CERTIFICATE_FILENAME);
        let bytes = read_regular_nofollow(&src, MAX_CERTIFICATE_BYTES)?;
        (bytes, src)
    };
    let mut protected = Vec::with_capacity(protected_inputs.len() + 1);
    protected.extend_from_slice(protected_inputs);
    protected.push(src_for_alias.as_path());
    write_output_atomic_for_inputs(dest, &bytes, &protected, MAX_CERTIFICATE_BYTES)
}

fn write_output_atomic_for_inputs_checked(
    dest: &Path,
    bytes: &[u8],
    protected_inputs: &[&Path],
    max_bytes: usize,
    before_rename: impl FnOnce() -> Result<(), String>,
) -> Result<PublishedCertificate, BlindSpecError> {
    if dest.as_os_str().is_empty() {
        return Err(BlindSpecError::new("refusing empty output path"));
    }
    let raw_dest = dest.as_os_str().as_encoded_bytes();
    if raw_dest.ends_with(b"/") || raw_dest.ends_with(b"/.") || raw_dest.ends_with(b"/..") {
        return Err(BlindSpecError::new(format!(
            "refusing directory-like output path {}",
            dest.display()
        )));
    }
    let Some(leaf_os) = dest.file_name() else {
        return Err(BlindSpecError::new(format!(
            "output path missing filename: {}",
            dest.display()
        )));
    };
    let leaf = leaf_os.to_owned();
    let cache_dir = match dest.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    if bytes.is_empty() {
        return Err(BlindSpecError::new("refusing to write empty output"));
    }
    if bytes.len() > max_bytes {
        return Err(BlindSpecError::new(format!(
            "output exceeds {max_bytes}-byte limit"
        )));
    }
    let dest = dest.to_path_buf();

    // Preflight input aliasing (including multi-hop dangling symlinks and ELOOP)
    // before creating any directories.
    check_inputs_do_not_alias(&dest, protected_inputs, None)?;

    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    ))]
    let (pinned, rollback_dir, created_guard) = {
        let (dir_fd, created_guard) = open_or_create_private_dir_pinned(cache_dir)?;
        let rollback_dir = match dir_fd.try_clone() {
            Ok(f) => f,
            Err(e) => {
                created_guard.rollback();
                return Err(BlindSpecError::new(format!(
                    "cannot clone output parent fd {}: {e}",
                    cache_dir.display()
                )));
            }
        };
        let pinned = match ir_core::io::PinnedOutput::from_dir_fd(
            dir_fd,
            leaf.clone(),
            dest.clone(),
            WritePolicy::Replace,
        ) {
            Ok(p) => p,
            Err(e) => {
                created_guard.rollback();
                return Err(BlindSpecError::new(format!(
                    "cannot pin {}: {e}",
                    dest.display()
                )));
            }
        };
        (pinned, rollback_dir, created_guard)
    };
    #[cfg(not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    )))]
    let (pinned, created_dirs) = {
        check_no_ancestor_symlinks(cache_dir, "cache_dir")?;
        let created_dirs = create_private_dir_all_tracked(cache_dir)?;
        if let Err(err) = check_cache_dir_safe(cache_dir) {
            for path in created_dirs.into_iter().rev() {
                let _ = fs::remove_dir(path);
            }
            return Err(err);
        }
        let pinned = match ir_core::io::PinnedOutput::prepare(&dest, WritePolicy::Replace) {
            Ok(p) => p,
            Err(e) => {
                for path in created_dirs.into_iter().rev() {
                    let _ = fs::remove_dir(path);
                }
                return Err(BlindSpecError::new(format!(
                    "cannot pin {}: {e}",
                    dest.display()
                )));
            }
        };
        (pinned, created_dirs)
    };

    let rollback_created = || {
        #[cfg(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        ))]
        created_guard.rollback();
        #[cfg(not(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        )))]
        for path in created_dirs.into_iter().rev() {
            let _ = fs::remove_dir(path);
        }
    };

    let pinned_target = pinned.pinned_parent().join(pinned.leaf());
    if let Ok(meta) = fs::symlink_metadata(&pinned_target)
        && (meta.file_type().is_symlink() || meta.file_type().is_dir())
    {
        rollback_created();
        return Err(BlindSpecError::new(format!(
            "refusing unsafe certificate target {}",
            dest.display()
        )));
    }

    // Re-resolve symlink chains and alias checks AFTER pinning `dir_fd` so an
    // input retargeted after preflight cannot be overwritten.
    if let Err(err) = check_inputs_do_not_alias(&dest, protected_inputs, Some(&pinned)) {
        rollback_created();
        return Err(err);
    }

    let staged_id = match pinned.write_atomic_bytes_checked(bytes, before_rename) {
        Ok(id) => id,
        Err(e) => {
            rollback_created();
            return Err(BlindSpecError::new(format!(
                "cannot write {}: {e}",
                dest.display()
            )));
        }
    };

    Ok(PublishedCertificate {
        relative_path: leaf.to_string_lossy().into_owned(),
        #[cfg(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        ))]
        parent_dir: rollback_dir,
        #[cfg(unix)]
        published_id: staged_id,
        #[cfg(not(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        )))]
        fallback_path: dest,
    })
}

/// Validate strict hex witness encoding and length bounds against `spec`.
pub(crate) fn validate_witness_against_spec(
    spec: &BlindTaskSpec,
    witness: &BlindWitness,
) -> Result<(), BlindSpecError> {
    if !witness.input_bytes_hex.len().is_multiple_of(2)
        || !witness
            .input_bytes_hex
            .bytes()
            .all(|b| b.is_ascii_hexdigit())
    {
        return Err(BlindSpecError::new("witness input_bytes_hex is not valid hex"));
    }
    let len = (witness.input_bytes_hex.len() / 2) as u64;
    if len < spec.min_len || spec.max_len.is_some_and(|max| len > max) {
        return Err(BlindSpecError::new("witness length lies outside task domain"));
    }
    let mut env = std::collections::BTreeMap::new();
    for (k, v) in &witness.environment_choices {
        if !matches!(
            k.as_str(),
            "environment_policy" | "address_guard_policy" | "lifting_policy"
        ) {
            return Err(BlindSpecError::new(format!("unknown witness env key: {k:?}")));
        }
        if env.insert(k.as_str(), v.as_str()).is_some() {
            return Err(BlindSpecError::new(format!("duplicate witness env key: {k:?}")));
        }
    }
    if env.get("environment_policy").copied() != Some(spec.environment_policy.as_str()) {
        return Err(BlindSpecError::new("witness environment_policy mismatch"));
    }
    if let Some(guard) = env.get("address_guard_policy").copied()
        && guard != spec.address_guard_policy
    {
        return Err(BlindSpecError::new("witness address_guard_policy mismatch"));
    }
    if let Some(lift) = env.get("lifting_policy").copied()
        && lift != spec.lifting_policy
    {
        return Err(BlindSpecError::new("witness lifting_policy mismatch"));
    }
    Ok(())
}

impl BlindTaskSpec {
    /// Parse and validate a `w7_public_task_v2` manifest from disk without following symlinks.
    pub fn from_public_task(path: &Path, cache_dir: Option<PathBuf>) -> Result<Self, BlindSpecError> {
        let task_dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        if let Ok(meta) = fs::symlink_metadata(task_dir)
            && meta.file_type().is_symlink()
        {
            return Err(BlindSpecError::new(format!(
                "refusing symlink task directory {}",
                task_dir.display()
            )));
        }
        let raw = read_regular_nofollow(path, MAX_PUBLIC_TASK_BYTES)?;
        let parsed: RawPublicTask = serde_json::from_slice(&raw)
            .map_err(|e| BlindSpecError::new(format!("invalid public_task.json: {e}")))?;

        if parsed.schema != PUBLIC_TASK_SCHEMA {
            return Err(BlindSpecError::new(format!(
                "unsupported schema {:?}, expected {PUBLIC_TASK_SCHEMA:?}",
                parsed.schema
            )));
        }
        if parsed.task_id != parsed.binding.task_id || parsed.track != parsed.binding.track {
            return Err(BlindSpecError::new(
                "public task header disagrees with evaluation binding",
            ));
        }
        if parsed.subjects.len() != 2 {
            return Err(BlindSpecError::new(format!(
                "expected 2 subjects for binary equivalence, got {}",
                parsed.subjects.len()
            )));
        }
        let b = &parsed.binding;
        if b.subject_sha256s.len() != 2
            || b.subject_abis.len() != 2
            || b.subject_instruction_policies.len() != 2
            || b.subject_memory_models.len() != 2
        {
            return Err(BlindSpecError::new(
                "evaluation binding subject arrays must have length 2",
            ));
        }

        let binding_pcs: [Option<u64>; 2] = match parsed.track {
            BlindTrack::SuppliedEntry => {
                let Some(pcs) = &b.entry_pcs else {
                    return Err(BlindSpecError::new(
                        "track_1_supplied_entry requires binding.entry_pcs",
                    ));
                };
                if pcs.len() != 2 {
                    return Err(BlindSpecError::new("binding.entry_pcs must have length 2"));
                }
                [Some(pcs[0]), Some(pcs[1])]
            }
            BlindTrack::RecoveredEntry => {
                if b.entry_pcs.is_some() {
                    return Err(BlindSpecError::new(
                        "track_2_recovered_entry must omit binding.entry_pcs",
                    ));
                }
                [None, None]
            }
        };

        let mut seen_names = BTreeSet::new();
        let mut built = Vec::with_capacity(2);
        for (i, desc) in parsed.subjects.into_iter().enumerate() {
            validate_image_filename(&desc.image_filename)?;
            if !seen_names.insert(desc.image_filename.clone()) {
                return Err(BlindSpecError::new(format!(
                    "duplicate image_filename {:?}",
                    desc.image_filename
                )));
            }
            if parsed.track == BlindTrack::SuppliedEntry && desc.entry_pc.is_none() {
                return Err(BlindSpecError::new(format!(
                    "track_1_supplied_entry requires entry_pc on subject {i}"
                )));
            }
            if parsed.track == BlindTrack::RecoveredEntry && desc.entry_pc.is_some() {
                return Err(BlindSpecError::new(format!(
                    "track_2_recovered_entry must omit entry_pc on subject {i}"
                )));
            }
            if desc.entry_pc != binding_pcs[i]
                || desc.image_sha256 != b.subject_sha256s[i]
                || desc.abi != b.subject_abis[i]
                || desc.instruction_policy != b.subject_instruction_policies[i]
                || desc.memory_model != b.subject_memory_models[i]
                || desc.address_guard_policy != b.address_guard_policy
            {
                return Err(BlindSpecError::new(format!(
                    "subject descriptor {i} disagrees with evaluation binding"
                )));
            }
            let subj_path = task_dir.join(&desc.image_filename);
            check_regular_non_symlink(&subj_path, "subject image")?;
            built.push(BlindSubject {
                role: desc.role,
                path: subj_path,
                image_filename: desc.image_filename,
                image_sha256: desc.image_sha256,
                entry_pc: desc.entry_pc,
                abi: desc.abi,
                instruction_policy: desc.instruction_policy,
                memory_model: desc.memory_model,
                address_guard_policy: desc.address_guard_policy,
            });
        }
        let subjects: [BlindSubject; 2] = built
            .try_into()
            .map_err(|_| BlindSpecError::new("expected exactly 2 subjects"))?;

        let spec = Self {
            task_id: parsed.task_id,
            contract_version: parsed.binding.contract_version,
            track: parsed.track,
            subjects,
            target_arch: parsed.binding.target_arch,
            min_len: parsed.binding.requested_domain_min_len,
            max_len: parsed.binding.requested_domain_max_len,
            abi: parsed.binding.subject_abis[0].clone(),
            observation_name: parsed.binding.observation_name,
            observation_digest: parsed.binding.observation_digest,
            spec_name: parsed.binding.spec_name,
            spec_digest: parsed.binding.spec_digest,
            requires_total: parsed.binding.requires_total,
            environment_policy: parsed.binding.environment_policy,
            address_guard_policy: parsed.binding.address_guard_policy,
            lifting_policy: parsed.binding.lifting_policy,
            supported_fragment: parsed.binding.supported_fragment,
            max_wall_s: parsed.max_wall_seconds,
            max_work_units: parsed.max_work_units,
            cache_dir,
        };
        spec.validate()?;
        Ok(spec)
    }

    /// Construct and validate a task specification directly from CLI arguments.
    pub fn from_cli(args: BlindCliArgs) -> Result<Self, BlindSpecError> {
        let ref_bytes = read_regular_nofollow(&args.ref_path, MAX_IMAGE_FILE_BYTES)?;
        let cand_bytes = read_regular_nofollow(&args.cand_path, MAX_IMAGE_FILE_BYTES)?;
        let ref_sha = hex_bytes(&sha256::digest(&ref_bytes));
        let cand_sha = hex_bytes(&sha256::digest(&cand_bytes));
        let mut ref_name = args
            .ref_path
            .file_name()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("ref.bin")
            .to_owned();
        let mut cand_name = args
            .cand_path
            .file_name()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty())
            .unwrap_or("cand.bin")
            .to_owned();
        if ref_name == cand_name {
            ref_name = format!("ref_{ref_name}");
            cand_name = format!("cand_{cand_name}");
        }
        let track = match (args.ref_entry, args.cand_entry) {
            (Some(_), Some(_)) => BlindTrack::SuppliedEntry,
            (None, None) => BlindTrack::RecoveredEntry,
            _ => {
                return Err(BlindSpecError::new(
                    "both ref_entry and cand_entry must be supplied together or both omitted",
                ));
            }
        };
        let obs_digest = hex_bytes(&sha256::digest(DEFAULT_OBSERVATION_NAME.as_bytes()));
        let spec_digest = hex_bytes(&sha256::digest(DEFAULT_SPEC_NAME.as_bytes()));
        let mut id_input = Vec::new();
        id_input.extend_from_slice(ref_sha.as_bytes());
        id_input.push(0);
        id_input.extend_from_slice(cand_sha.as_bytes());
        id_input.push(0);
        id_input.extend_from_slice(&args.min_len.to_le_bytes());
        match args.max_len {
            None => id_input.push(0),
            Some(max) => {
                id_input.push(1);
                id_input.extend_from_slice(&max.to_le_bytes());
            }
        }
        match args.ref_entry {
            None => id_input.push(0),
            Some(pc) => {
                id_input.push(1);
                id_input.extend_from_slice(&pc.to_le_bytes());
            }
        }
        match args.cand_entry {
            None => id_input.push(0),
            Some(pc) => {
                id_input.push(1);
                id_input.extend_from_slice(&pc.to_le_bytes());
            }
        }
        let task_hash = hex_bytes(&sha256::digest(&id_input));
        let task_id = format!("task-{}", &task_hash[..16]);

        let spec = Self {
            task_id,
            contract_version: DEFAULT_CONTRACT_VERSION.to_owned(),
            track,
            subjects: [
                BlindSubject {
                    role: "ref".to_owned(),
                    path: args.ref_path,
                    image_filename: ref_name,
                    image_sha256: ref_sha,
                    entry_pc: args.ref_entry,
                    abi: args.abi.clone(),
                    instruction_policy: DEFAULT_INSTRUCTION_POLICY.to_owned(),
                    memory_model: DEFAULT_MEMORY_MODEL.to_owned(),
                    address_guard_policy: DEFAULT_ADDRESS_GUARD_POLICY.to_owned(),
                },
                BlindSubject {
                    role: "cand".to_owned(),
                    path: args.cand_path,
                    image_filename: cand_name,
                    image_sha256: cand_sha,
                    entry_pc: args.cand_entry,
                    abi: args.abi.clone(),
                    instruction_policy: DEFAULT_INSTRUCTION_POLICY.to_owned(),
                    memory_model: DEFAULT_MEMORY_MODEL.to_owned(),
                    address_guard_policy: DEFAULT_ADDRESS_GUARD_POLICY.to_owned(),
                },
            ],
            target_arch: DEFAULT_TARGET_ARCH.to_owned(),
            min_len: args.min_len,
            max_len: args.max_len,
            abi: args.abi,
            observation_name: DEFAULT_OBSERVATION_NAME.to_owned(),
            observation_digest: obs_digest,
            spec_name: DEFAULT_SPEC_NAME.to_owned(),
            spec_digest,
            requires_total: true,
            environment_policy: DEFAULT_ENV_POLICY.to_owned(),
            address_guard_policy: DEFAULT_ADDRESS_GUARD_POLICY.to_owned(),
            lifting_policy: DEFAULT_LIFTING_POLICY.to_owned(),
            supported_fragment: DEFAULT_SUPPORTED_FRAGMENT.to_owned(),
            max_wall_s: args.max_wall_s,
            max_work_units: args.max_work_units,
            cache_dir: args.cache_dir,
        };
        spec.validate()?;
        Ok(spec)
    }

    /// Enforce strict domain, ABI, budget, digest, and path-safety invariants.
    pub fn validate(&self) -> Result<(), BlindSpecError> {
        if !is_opaque_task_id(&self.task_id) {
            return Err(BlindSpecError::new(format!(
                "task_id must match task-<12..32 lowercase hex>, got {:?}",
                self.task_id
            )));
        }
        if self.contract_version != DEFAULT_CONTRACT_VERSION {
            return Err(BlindSpecError::new(format!(
                "unsupported contract_version {:?}, expected {DEFAULT_CONTRACT_VERSION:?}",
                self.contract_version
            )));
        }
        if self.spec_name.is_empty() {
            return Err(BlindSpecError::new("spec_name must be non-empty"));
        }
        if self.observation_name != DEFAULT_OBSERVATION_NAME {
            return Err(BlindSpecError::new(format!(
                "unsupported observation_name {:?}, expected {DEFAULT_OBSERVATION_NAME:?}",
                self.observation_name
            )));
        }
        let expected_obs_digest = hex_bytes(&sha256::digest(DEFAULT_OBSERVATION_NAME.as_bytes()));
        if self.observation_digest != expected_obs_digest {
            return Err(BlindSpecError::new(format!(
                "observation_digest mismatch: got {:?}, expected {expected_obs_digest:?}",
                self.observation_digest
            )));
        }
        if self.target_arch != DEFAULT_TARGET_ARCH {
            return Err(BlindSpecError::new(format!(
                "unsupported target_arch {:?}, expected {DEFAULT_TARGET_ARCH:?}",
                self.target_arch
            )));
        }
        if self.abi != SUPPORTED_ABI {
            return Err(BlindSpecError::new(format!(
                "unsupported ABI {:?}, expected {SUPPORTED_ABI:?}",
                self.abi
            )));
        }
        if self.environment_policy != SUPPORTED_ABI {
            return Err(BlindSpecError::new(format!(
                "unsupported environment_policy {:?}, expected {SUPPORTED_ABI:?}",
                self.environment_policy
            )));
        }
        if self.address_guard_policy != DEFAULT_ADDRESS_GUARD_POLICY {
            return Err(BlindSpecError::new(format!(
                "unsupported address_guard_policy {:?}, expected {DEFAULT_ADDRESS_GUARD_POLICY:?}",
                self.address_guard_policy
            )));
        }
        if self.lifting_policy != DEFAULT_LIFTING_POLICY {
            return Err(BlindSpecError::new(format!(
                "unsupported lifting_policy {:?}, expected {DEFAULT_LIFTING_POLICY:?}",
                self.lifting_policy
            )));
        }
        if self.supported_fragment != DEFAULT_SUPPORTED_FRAGMENT {
            return Err(BlindSpecError::new(format!(
                "unsupported supported_fragment {:?}, expected {DEFAULT_SUPPORTED_FRAGMENT:?}",
                self.supported_fragment
            )));
        }
        if self.max_len.is_some_and(|max| max < self.min_len) {
            return Err(BlindSpecError::new(format!(
                "max_len {:?} is less than min_len {}",
                self.max_len, self.min_len
            )));
        }
        DisjointIoDomain::new(self.min_len, self.max_len)
            .map_err(|e| BlindSpecError::new(format!("invalid disjoint I/O domain: {e}")))?;
        if !self.max_wall_s.is_finite() || self.max_wall_s <= 0.0 {
            return Err(BlindSpecError::new(
                "max_wall_s must be finite and strictly positive",
            ));
        }
        let timeout = Duration::try_from_secs_f64(self.max_wall_s).map_err(|e| {
            BlindSpecError::new(format!(
                "max_wall_s exceeds supported Duration range: {e}"
            ))
        })?;
        if Instant::now().checked_add(timeout).is_none() {
            return Err(BlindSpecError::new(
                "max_wall_s exceeds supported Instant deadline range",
            ));
        }
        if self.max_work_units == 0 {
            return Err(BlindSpecError::new("max_work_units must be > 0"));
        }
        if !is_lower_hex(&self.spec_digest, 64) {
            return Err(BlindSpecError::new("spec_digest must be 64 lowercase hex chars"));
        }
        let mut seen_names = BTreeSet::new();
        for (i, subj) in self.subjects.iter().enumerate() {
            validate_image_filename(&subj.image_filename)?;
            if !seen_names.insert(subj.image_filename.as_str()) {
                return Err(BlindSpecError::new(format!(
                    "duplicate image_filename {:?}",
                    subj.image_filename
                )));
            }
            if subj.abi != SUPPORTED_ABI {
                return Err(BlindSpecError::new(format!(
                    "subject {i} has unsupported ABI {:?}",
                    subj.abi
                )));
            }
            if subj.instruction_policy != DEFAULT_INSTRUCTION_POLICY {
                return Err(BlindSpecError::new(format!(
                    "subject {i} has unsupported instruction_policy {:?}, expected {DEFAULT_INSTRUCTION_POLICY:?}",
                    subj.instruction_policy
                )));
            }
            if subj.memory_model != DEFAULT_MEMORY_MODEL {
                return Err(BlindSpecError::new(format!(
                    "subject {i} has unsupported memory_model {:?}, expected {DEFAULT_MEMORY_MODEL:?}",
                    subj.memory_model
                )));
            }
            if subj.address_guard_policy != DEFAULT_ADDRESS_GUARD_POLICY {
                return Err(BlindSpecError::new(format!(
                    "subject {i} has unsupported address_guard_policy {:?}, expected {DEFAULT_ADDRESS_GUARD_POLICY:?}",
                    subj.address_guard_policy
                )));
            }
            if !is_lower_hex(&subj.image_sha256, 64) {
                return Err(BlindSpecError::new(format!(
                    "subject {i} image_sha256 must be 64 lowercase hex chars"
                )));
            }
            match (self.track, subj.entry_pc) {
                (BlindTrack::SuppliedEntry, None) => {
                    return Err(BlindSpecError::new(format!(
                        "subject {i} missing entry_pc for track_1_supplied_entry"
                    )));
                }
                (BlindTrack::RecoveredEntry, Some(_)) => {
                    return Err(BlindSpecError::new(format!(
                        "subject {i} must omit entry_pc for track_2_recovered_entry"
                    )));
                }
                _ => {}
            }
        }
        if let Some(dir) = &self.cache_dir {
            check_cache_dir_safe(dir)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    fn temp_dir(label: &str) -> PathBuf {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!(
            "ir-sdk-blind-spec-{label}-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    fn write_public_task_fixture(dir: &Path, recovered: bool) -> (PathBuf, String, String) {
        let ref_bytes = b"ref-image-bytes".to_vec();
        let cand_bytes = b"cand-image-bytes".to_vec();
        let ref_sha = hex_bytes(&sha256::digest(&ref_bytes));
        let cand_sha = hex_bytes(&sha256::digest(&cand_bytes));
        fs::write(dir.join("ref.elf"), &ref_bytes).expect("write ref");
        fs::write(dir.join("cand.elf"), &cand_bytes).expect("write cand");
        let obs_sha = hex_bytes(&sha256::digest(DEFAULT_OBSERVATION_NAME.as_bytes()));
        let spec_sha = hex_bytes(&sha256::digest(DEFAULT_SPEC_NAME.as_bytes()));
        let task_id = format!("task-{}", "a".repeat(16));
        let track = if recovered {
            "track_2_recovered_entry"
        } else {
            "track_1_supplied_entry"
        };
        let mut s0 = serde_json::json!({
            "role": "ref",
            "image_filename": "ref.elf",
            "image_sha256": ref_sha,
            "abi": SUPPORTED_ABI,
            "instruction_policy": DEFAULT_INSTRUCTION_POLICY,
            "memory_model": DEFAULT_MEMORY_MODEL,
            "address_guard_policy": DEFAULT_ADDRESS_GUARD_POLICY,
        });
        let mut s1 = serde_json::json!({
            "role": "cand",
            "image_filename": "cand.elf",
            "image_sha256": cand_sha,
            "abi": SUPPORTED_ABI,
            "instruction_policy": DEFAULT_INSTRUCTION_POLICY,
            "memory_model": DEFAULT_MEMORY_MODEL,
            "address_guard_policy": DEFAULT_ADDRESS_GUARD_POLICY,
        });
        let mut binding = serde_json::json!({
            "task_id": task_id,
            "contract_version": DEFAULT_CONTRACT_VERSION,
            "track": track,
            "subject_sha256s": [ref_sha, cand_sha],
            "subject_abis": [SUPPORTED_ABI, SUPPORTED_ABI],
            "subject_instruction_policies": [DEFAULT_INSTRUCTION_POLICY, DEFAULT_INSTRUCTION_POLICY],
            "subject_memory_models": [DEFAULT_MEMORY_MODEL, DEFAULT_MEMORY_MODEL],
            "target_arch": DEFAULT_TARGET_ARCH,
            "requested_domain_min_len": 0,
            "requested_domain_max_len": null,
            "observation_digest": obs_sha,
            "observation_name": DEFAULT_OBSERVATION_NAME,
            "spec_name": DEFAULT_SPEC_NAME,
            "spec_digest": spec_sha,
            "requires_total": true,
            "environment_policy": DEFAULT_ENV_POLICY,
            "address_guard_policy": DEFAULT_ADDRESS_GUARD_POLICY,
            "lifting_policy": DEFAULT_LIFTING_POLICY,
            "supported_fragment": DEFAULT_SUPPORTED_FRAGMENT,
        });
        if !recovered {
            s0["entry_pc"] = serde_json::json!(4096u64);
            s1["entry_pc"] = serde_json::json!(8192u64);
            binding["entry_pcs"] = serde_json::json!([4096u64, 8192u64]);
        }
        let manifest = serde_json::json!({
            "schema": PUBLIC_TASK_SCHEMA,
            "task_id": task_id,
            "track": track,
            "subjects": [s0, s1],
            "binding": binding,
            "max_wall_seconds": 30.0,
            "max_work_units": 5000,
            "allowed_hints": [],
        });
        let path = dir.join("public_task.json");
        fs::write(&path, serde_json::to_vec_pretty(&manifest).expect("json")).expect("write");
        (path, ref_sha, cand_sha)
    }

    #[test]
    fn public_task_parses_both_tracks_and_rejects_invalid_specs() {
        let dir = temp_dir("valid");
        let (path, ref_sha, cand_sha) = write_public_task_fixture(&dir, false);
        let spec = BlindTaskSpec::from_public_task(&path, None).expect("valid track 1");
        assert_eq!(spec.track, BlindTrack::SuppliedEntry);
        assert_eq!(spec.subjects[0].image_sha256, ref_sha);
        assert_eq!(spec.subjects[1].image_sha256, cand_sha);
        assert_eq!(spec.subjects[0].entry_pc, Some(4096));
        assert_eq!(spec.max_len, None);

        // Bad lengths.
        let mut bad = spec.clone();
        bad.min_len = 5;
        bad.max_len = Some(4);
        assert!(bad.validate().is_err());

        // Bad ABI.
        let mut bad = spec.clone();
        bad.abi = "other_abi".to_owned();
        assert!(bad.validate().is_err());

        // Non-finite, non-positive, Duration-overflow, and Instant-overflow wall budgets.
        for wall in [0.0, -1.0, f64::NAN, f64::INFINITY, 1e19, 1e20, f64::MAX] {
            let mut bad = spec.clone();
            bad.max_wall_s = wall;
            assert!(bad.validate().is_err(), "wall={wall}");
        }

        // Wrong observation_digest, observation_name, and policies.
        let mut bad = spec.clone();
        bad.observation_digest = "0".repeat(64);
        assert!(bad.validate().is_err());
        let mut bad = spec.clone();
        bad.observation_name = "RAX".to_owned();
        assert!(bad.validate().is_err());
        let mut bad = spec.clone();
        bad.lifting_policy = "other".to_owned();
        assert!(bad.validate().is_err());
        let mut bad = spec.clone();
        bad.supported_fragment = "other".to_owned();
        assert!(bad.validate().is_err());
        let mut bad = spec.clone();
        bad.subjects[0].memory_model = "other".to_owned();
        assert!(bad.validate().is_err());

        // Certificate output aliasing an input subject file must be rejected.
        let alias_target = dir.join(CERTIFICATE_FILENAME);
        fs::write(&alias_target, b"original-subject").expect("write alias input");
        assert!(write_certificate_atomic_for_inputs(&dir, b"overwrite", &[&alias_target]).is_err());
        assert_eq!(fs::read(&alias_target).expect("read"), b"original-subject");

        // Parent traversal in cache_dir must be rejected before creating directories.
        let new_sub = dir.join("should_not_exist");
        let traversal = new_sub.join("..").join("other");
        assert!(write_certificate_atomic(&traversal, b"data").is_err());
        assert!(!new_sub.exists());

        // Dangling symlink protected input (1-hop, 2-hop chained, relative, and loop)
        // must be rejected without creating `nonexist_dir`.
        #[cfg(unix)]
        {
            let nonexist_dir = dir.join("dangling_cache");
            let dangling = dir.join("dangling_input");
            std::os::unix::fs::symlink(nonexist_dir.join(CERTIFICATE_FILENAME), &dangling)
                .expect("dangling symlink");
            assert!(
                write_certificate_atomic_for_inputs(&nonexist_dir, b"data", &[&dangling]).is_err()
            );
            assert!(!nonexist_dir.exists());

            let chained_dir = dir.join("chained_cache");
            let hop1 = dir.join("hop1");
            let hop2 = dir.join("hop2");
            std::os::unix::fs::symlink(
                Path::new("chained_cache").join(CERTIFICATE_FILENAME),
                &hop2,
            )
            .expect("relative hop2");
            std::os::unix::fs::symlink(Path::new("hop2"), &hop1).expect("relative hop1");
            assert!(write_certificate_atomic_for_inputs(&chained_dir, b"data", &[&hop1]).is_err());
            assert!(!chained_dir.exists());

            let loop_a = dir.join("loop_a");
            let loop_b = dir.join("loop_b");
            std::os::unix::fs::symlink(&loop_b, &loop_a).expect("loop a");
            std::os::unix::fs::symlink(&loop_a, &loop_b).expect("loop b");
            assert!(write_certificate_atomic_for_inputs(&chained_dir, b"data", &[&loop_a]).is_err());
            assert!(!chained_dir.exists());

            // 1. `link/../cache/certificate.bin` where `link -> other/sub` must NOT
            // falsely alias `cache/certificate.bin`.
            fs::create_dir_all(dir.join("other/sub")).expect("other/sub");
            let link_sub = dir.join("link");
            std::os::unix::fs::symlink(dir.join("other/sub"), &link_sub).expect("link -> other/sub");
            let non_alias_input = link_sub
                .join("..")
                .join("cache_real")
                .join(CERTIFICATE_FILENAME);
            let real_cache = dir.join("cache_real");
            assert!(
                write_certificate_atomic_for_inputs(&real_cache, b"ok", &[&non_alias_input]).is_ok()
            );

            // 2. Intermediate looping directory symlink (`dir_loop/certificate.bin` -> ELOOP)
            // fails closed without creating `cache_dir`.
            let dir_loop = dir.join("dir_loop");
            std::os::unix::fs::symlink(&dir_loop, &dir_loop).expect("self loop dir");
            let eloop_input = dir_loop.join(CERTIFICATE_FILENAME);
            let no_create_cache = dir.join("eloop_cache");
            assert!(
                write_certificate_atomic_for_inputs(&no_create_cache, b"data", &[&eloop_input])
                    .is_err()
            );
            assert!(!no_create_cache.exists());

            // 3. `dir-link/new/cache/certificate.bin` (where `dir-link` points back to `dir`)
            // rejects aliasing and leaves neither `new` nor `cache` behind. Also verify
            // `CreatedDirsGuard::rollback` removes BOTH `cache` and `new` in reverse order.
            let dir_link = dir.join("dir-link");
            std::os::unix::fs::symlink(&dir, &dir_link).expect("dir-link -> dir");
            let nested_cache = dir.join("new").join("cache");
            let via_dir_link = dir_link.join("new").join("cache").join(CERTIFICATE_FILENAME);
            assert!(
                write_certificate_atomic_for_inputs(&nested_cache, b"data", &[&via_dir_link])
                    .is_err()
            );
            assert!(!nested_cache.exists());
            assert!(!dir.join("new").exists());
            #[cfg(all(
                target_os = "linux",
                any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
            ))]
            {
                let (pinned_fd, guard) =
                    open_or_create_private_dir_pinned(&nested_cache).expect("create nested");
                drop(pinned_fd);
                assert!(nested_cache.is_dir());
                assert!(dir.join("new").is_dir());
                guard.rollback();
                assert!(!nested_cache.exists());
                assert!(!dir.join("new").exists());
                assert!(dir.is_dir());
            }

            // 4. Stale `PublishedCertificate::rollback()` leaves a later publication intact,
            // and staged `(dev, ino)` captured prior to rename matches the published file.
            let rb_cache = dir.join("rb_cache");
            let first = publish_certificate_atomic_for_inputs(&rb_cache, b"first", &[])
                .expect("publish first");
            let second = publish_certificate_atomic_for_inputs(&rb_cache, b"second", &[])
                .expect("publish second");
            {
                use std::os::unix::fs::MetadataExt;
                let live_meta =
                    fs::symlink_metadata(rb_cache.join(CERTIFICATE_FILENAME)).expect("live meta");
                assert_eq!(second.published_id, Some((live_meta.dev(), live_meta.ino())));
            }
            first.rollback();
            assert_eq!(
                fs::read(rb_cache.join(CERTIFICATE_FILENAME)).expect("read second"),
                b"second"
            );
            second.rollback();
            assert!(!rb_cache.join(CERTIFICATE_FILENAME).exists());

            // 5. Empty path rejected immediately.
            assert!(write_certificate_atomic(Path::new(""), b"data").is_err());

            // 6. `paths_match_target` propagates `ELOOP` directly (not swallowed to Ok(false)).
            assert!(paths_match_target(&real_cache.join(CERTIFICATE_FILENAME), &eloop_input).is_err());

            // 7. `before_rename` abort leaves no `certificate.bin` (and rolls back newly
            // created cache dir).
            let abort_cache = dir.join("abort_cache");
            assert!(
                publish_certificate_atomic_for_inputs_checked(
                    &abort_cache,
                    b"aborted",
                    &[],
                    || Err("deadline expired before rename".to_owned()),
                )
                .is_err()
            );
            assert!(!abort_cache.join(CERTIFICATE_FILENAME).exists());
            assert!(!abort_cache.exists());

            // 8. Relative multi-level path publish works anchored to `.` (exercising
            // `O_PATH` intermediate traversal without mutating process cwd).
            struct CleanupRelDirs(Vec<PathBuf>);
            impl Drop for CleanupRelDirs {
                fn drop(&mut self) {
                    for p in self.0.iter().rev() {
                        let _ = fs::remove_file(p.join(CERTIFICATE_FILENAME));
                        let _ = fs::remove_dir(p);
                    }
                }
            }
            let rel_root = PathBuf::from(format!(".r106a_rel_cache_test_{}", std::process::id()));
            let rel_path = rel_root.join("sub");
            let _rel_cleanup = CleanupRelDirs(vec![rel_root, rel_path.clone()]);
            let rel_pub = publish_certificate_atomic_for_inputs(&rel_path, b"rel_ok", &[])
                .expect("relative publish");
            assert_eq!(
                fs::read(rel_path.join(CERTIFICATE_FILENAME)).expect("read rel"),
                b"rel_ok"
            );
            rel_pub.rollback();
        }

        // Omitted requested_domain_max_len must be rejected (explicit null stays allowed).
        let raw_t1 = fs::read_to_string(&path).expect("read t1");
        let mut omitted_max: serde_json::Value = serde_json::from_str(&raw_t1).expect("parse t1");
        omitted_max["binding"]
            .as_object_mut()
            .expect("binding obj")
            .remove("requested_domain_max_len");
        let omitted_path = dir.join("omitted_max.json");
        fs::write(
            &omitted_path,
            serde_json::to_vec(&omitted_max).expect("json"),
        )
        .expect("write");
        assert!(BlindTaskSpec::from_public_task(&omitted_path, None).is_err());

        // Bad target_arch, environment_policy, and duplicate image_filename.
        let mut bad = spec.clone();
        bad.target_arch = "arm64".to_owned();
        assert!(bad.validate().is_err());
        let mut bad = spec.clone();
        bad.environment_policy = "other_env".to_owned();
        assert!(bad.validate().is_err());
        let mut bad = spec.clone();
        bad.subjects[1].image_filename = bad.subjects[0].image_filename.clone();
        assert!(bad.validate().is_err());

        // Zero work units.
        let mut bad = spec.clone();
        bad.max_work_units = 0;
        assert!(bad.validate().is_err());

        // Missing entry PC on track 1.
        let mut bad = spec.clone();
        bad.subjects[0].entry_pc = None;
        assert!(bad.validate().is_err());

        // Track 2 omits entry_pc cleanly.
        let dir2 = temp_dir("track2");
        let (path2, _, _) = write_public_task_fixture(&dir2, true);
        let spec2 = BlindTaskSpec::from_public_task(&path2, None).expect("valid track 2");
        assert_eq!(spec2.track, BlindTrack::RecoveredEntry);
        assert_eq!(spec2.subjects[0].entry_pc, None);
        assert_eq!(spec2.subjects[1].entry_pc, None);

        // Missing entry_pc on track 1 manifest must be rejected.
        let raw_t2 = fs::read_to_string(&path2).expect("read");
        let raw_bad_t1 = raw_t2.replace("track_2_recovered_entry", "track_1_supplied_entry");
        let bad_t1_path = dir2.join("bad_t1.json");
        fs::write(&bad_t1_path, raw_bad_t1).expect("write");
        assert!(BlindTaskSpec::from_public_task(&bad_t1_path, None).is_err());

        // Track 2 must reject explicit null entry_pc / entry_pcs.
        let mut null_entry_pc: serde_json::Value =
            serde_json::from_str(&raw_t2).expect("parse t2");
        null_entry_pc["subjects"][0]["entry_pc"] = serde_json::Value::Null;
        let null_pc_path = dir2.join("null_entry_pc.json");
        fs::write(
            &null_pc_path,
            serde_json::to_vec(&null_entry_pc).expect("json"),
        )
        .expect("write");
        assert!(BlindTaskSpec::from_public_task(&null_pc_path, None).is_err());

        let mut null_entry_pcs: serde_json::Value =
            serde_json::from_str(&raw_t2).expect("parse t2");
        null_entry_pcs["binding"]["entry_pcs"] = serde_json::Value::Null;
        let null_pcs_path = dir2.join("null_entry_pcs.json");
        fs::write(
            &null_pcs_path,
            serde_json::to_vec(&null_entry_pcs).expect("json"),
        )
        .expect("write");
        assert!(BlindTaskSpec::from_public_task(&null_pcs_path, None).is_err());

        // from_cli distinguishes max_len: None from Some(u64::MAX) in task_id.
        let base_cli = |max_len| BlindCliArgs {
            ref_path: dir.join("ref.elf"),
            ref_entry: Some(4096),
            cand_path: dir.join("cand.elf"),
            cand_entry: Some(8192),
            min_len: 0,
            max_len,
            abi: SUPPORTED_ABI.to_owned(),
            max_wall_s: 30.0,
            max_work_units: 100,
            cache_dir: None,
        };
        let id_none = BlindTaskSpec::from_cli(base_cli(None))
            .expect("none")
            .task_id;
        let id_max = BlindTaskSpec::from_cli(base_cli(Some(u64::MAX)))
            .expect("max")
            .task_id;
        assert_ne!(id_none, id_max);

        // Symlinked public_task.json must be rejected.
        #[cfg(unix)]
        {
            let link = dir.join("link.json");
            std::os::unix::fs::symlink(&path, &link).expect("symlink");
            assert!(BlindTaskSpec::from_public_task(&link, None).is_err());
        }

        let _ = fs::remove_dir_all(&dir);
        let _ = fs::remove_dir_all(&dir2);
    }

    #[test]
    fn submission_json_schema_round_trips_and_writes_cert_atomically() {
        let dir = temp_dir("roundtrip");
        let (path, _, _) = write_public_task_fixture(&dir, false);
        let cache = dir.join("cache");
        let spec = BlindTaskSpec::from_public_task(&path, Some(cache.clone())).expect("spec");
        let mut sub = BlindSubmission::base(&spec, BlindArm::B);
        sub.claimed_outcome = BlindOutcome::LiveTheoremOnly;
        sub.proof_origin = "live_kernel".to_owned();
        sub.theorem_scope = Some(TheoremScope::PortableMachine);
        sub.certificate_path = Some(write_certificate_atomic(&cache, b"evidence").expect("cert"));
        sub.first_failed_milestone = Some("export".to_owned());
        sub.milestones.push(BlindMilestone {
            name: "admit".to_owned(),
            wall_seconds: 0.01,
            work_units: 2,
        });
        sub.metrics.wall_seconds = 0.02;
        sub.metrics.work_units = 2;
        sub.metrics.certificate_bytes = 8;

        let encoded = sub.to_json_pretty().expect("serialize");
        let value: serde_json::Value = serde_json::from_str(&encoded).expect("value");
        assert_eq!(value["schema"], SUBMISSION_SCHEMA);
        assert_eq!(value["arm"], "B");
        assert_eq!(value["claimed_outcome"], "live_theorem_only");
        assert_eq!(value["certificate_path"], "certificate.bin");
        assert_eq!(value["domain_min_len"], 0);
        assert!(value["domain_max_len"].is_null());
        assert_eq!(value["is_total"], true);

        let decoded: BlindSubmission = serde_json::from_str(&encoded).expect("deserialize");
        assert_eq!(decoded, sub);
        assert_eq!(
            fs::read(cache.join("certificate.bin")).expect("read cert"),
            b"evidence"
        );
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn blind_arm_round_trips_display_and_from_str() {
        for arm in BlindArm::ALL {
            assert_eq!(BlindArm::from_str(arm.as_str()), Ok(arm));
            assert_eq!(arm.to_string(), arm.as_str());
        }
        assert!(BlindArm::from_str("Z").is_err());
    }
}
