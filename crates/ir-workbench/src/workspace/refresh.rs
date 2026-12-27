//! Content-bound workspace build provenance, explainable refresh planning,
//! explicit typed premise accept/revoke, and atomic archive publication.
//!
//! Presentation stores (`Overlay v2`, `hypotheses.jsonl`, `assumptions.jsonl`
//! proposals) are intentionally excluded from `semantic_digest` so presentation
//! edits always classify as [`RefreshAction::PresentationOnly`] with zero
//! static rebuilds and zero SCC misses.
use std::{
    collections::BTreeSet,
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

use arch_common::sha256::Sha256;
use serde::{Deserialize, Serialize};

pub const WORKSPACE_BUILD_VERSION: u32 = 1;
pub const ACCEPTED_PREMISES_VERSION: u32 = 1;
pub const BUILD_PROVENANCE_FILE: &str = "workspace.build.json";
pub const ACCEPTED_PREMISES_FILE: &str = "accepted_premises.json";
pub const BUILD_LOCK_FILE: &str = ".workspace.build.lock";
pub const BUILD_COMMIT_FILE: &str = ".workspace.build.commit.json";
pub(crate) const BUILD_METADATA_FILES: [&str; 4] = [
    BUILD_PROVENANCE_FILE, ACCEPTED_PREMISES_FILE, BUILD_LOCK_FILE, BUILD_COMMIT_FILE,
];
pub const RESERVED_FILES: &[&str] = &[
    BUILD_PROVENANCE_FILE,
    ACCEPTED_PREMISES_FILE,
    BUILD_LOCK_FILE,
    BUILD_COMMIT_FILE,
    ".presentation.lock",
    ".presentation.commit.json",
    ".presentation.journal.jsonl",
    "hypotheses.jsonl",
    "assumptions.jsonl",
];
const MAX_METADATA_BYTES: u64 = 16 << 20;
const LOCK_TIMEOUT: Duration = Duration::from_secs(5);

static STAGE_NONCE: AtomicU64 = AtomicU64::new(1);

/// Strictly typed formal premises eligible for explicit workspace acceptance.
/// Never accepts freeform assumption text or invents premise IDs.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AcceptedPremise {
    DefaultMxcsr,
}

impl AcceptedPremise {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::DefaultMxcsr => "default_mxcsr",
        }
    }

    pub fn parse_supported(statement: &str) -> Result<Self, String> {
        match statement.trim() {
            "default_mxcsr"
            | "default-mxcsr"
            | "assume-default-mxcsr"
            | "Premise::DefaultMxcsr" => Ok(Self::DefaultMxcsr),
            other => Err(format!(
                "unsupported premise statement {other:?}; only explicit typed premises (default_mxcsr) may be accepted"
            )),
        }
    }
}

/// Persisted accepted premise set (`accepted_premises.json` v1).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AcceptedPremisesFile {
    pub format_version: u32,
    pub premises: BTreeSet<AcceptedPremise>,
}

impl Default for AcceptedPremisesFile {
    fn default() -> Self {
        Self {
            format_version: ACCEPTED_PREMISES_VERSION,
            premises: BTreeSet::new(),
        }
    }
}

impl AcceptedPremisesFile {
    pub fn validate(&self) -> Result<(), String> {
        if self.format_version != ACCEPTED_PREMISES_VERSION {
            return Err(format!(
                "unsupported accepted premises format_version {}; expected {ACCEPTED_PREMISES_VERSION}",
                self.format_version
            ));
        }
        Ok(())
    }
}

fn ensure_regular_or_missing(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => {
            Err(format!("{}: refusing symlink path", path.display()))
        }
        Ok(meta) if !meta.file_type().is_file() => {
            Err(format!("{}: refusing non-regular file", path.display()))
        }
        Ok(_) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

struct LockGuard(File);
impl Drop for LockGuard {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

fn lock_build_exclusive(dir: &Path) -> Result<LockGuard, String> {
    fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let lock_path = dir.join(BUILD_LOCK_FILE);
    ensure_regular_or_missing(&lock_path)?;
    let mut opts = OpenOptions::new();
    opts.create(true).read(true).write(true).truncate(false);
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        // Linux x86/x86_64 ABI constants: O_NOFOLLOW = 0o400000, O_NONBLOCK = 0o4000.
        opts.custom_flags(0o400000 | 0o4000);
    }
    let file = opts.open(&lock_path).map_err(|e| format!("{}: {e}", lock_path.display()))?;
    if !file
        .metadata()
        .map_err(|e| format!("{}: {e}", lock_path.display()))?
        .file_type()
        .is_file()
    {
        return Err(format!("{}: expected a regular lock file", lock_path.display()));
    }
    let deadline = Instant::now() + LOCK_TIMEOUT;
    let mut backoff = Duration::from_millis(1);
    loop {
        match file.try_lock() {
            Ok(()) => return Ok(LockGuard(file)),
            Err(std::fs::TryLockError::WouldBlock) if Instant::now() < deadline => {
                std::thread::sleep(backoff);
                backoff = (backoff * 2).min(Duration::from_millis(10));
            }
            Err(e) => return Err(format!("{}: build lock contention or error: {e}", lock_path.display())),
        }
    }
}

pub(super) fn with_build_read_lock<T>(dir: &Path, mut f: impl FnMut() -> Result<T, String>) -> Result<T, String> {
    let lock_path = dir.join(BUILD_LOCK_FILE);
    for _ in 0..8 {
        let file = match ir_index::overlay::stores::open_regular_nofollow(&lock_path) {
            Ok(file) => Some(file),
            Err(e) if e.kind() == io::ErrorKind::NotFound => None,
            Err(e) => return Err(format!("{}: {e}", lock_path.display())),
        };
        if let Some(file) = file {
            let deadline = Instant::now() + LOCK_TIMEOUT;
            let mut backoff = Duration::from_millis(1);
            loop {
                match file.try_lock_shared() {
                    Ok(()) => {
                        let _guard = LockGuard(file);
                        return f();
                    }
                    Err(std::fs::TryLockError::WouldBlock) if Instant::now() < deadline => {
                        std::thread::sleep(backoff);
                        backoff = (backoff * 2).min(Duration::from_millis(10));
                    }
                    Err(e) => {
                        return Err(format!("{}: shared build lock error: {e}", lock_path.display()));
                    }
                }
            }
        }
        // Optimistic read while the persistent lock is absent; retry under a
        // shared lock if a first writer created it during our read.
        let result = f();
        match lock_path.try_exists() {
            Ok(false) => return result,
            Ok(true) => continue,
            Err(e) => return Err(format!("{}: {e}", lock_path.display())),
        }
    }
    Err(format!("{}: build lock kept appearing during read retry", lock_path.display()))
}

fn read_capped_regular_optional(path: &Path, max_bytes: u64) -> Result<Option<Vec<u8>>, String> {
    let file = match ir_index::overlay::stores::open_regular_nofollow(path) {
        Ok(f) => f,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let mut buf = Vec::new();
    file.take(max_bytes + 1)
        .read_to_end(&mut buf)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if buf.len() as u64 > max_bytes {
        return Err(format!("{}: exceeds {max_bytes}-byte metadata limit", path.display()));
    }
    Ok(Some(buf))
}

fn sync_parent_dir(dir: &Path) -> io::Result<()> {
    File::open(dir)?.sync_all()
}

fn stage_bytes(path: &Path, bytes: &[u8]) -> Result<PathBuf, String> {
    ensure_regular_or_missing(path)?;
    let existing_perms = match fs::symlink_metadata(path) {
        Ok(meta) => Some(meta.permissions()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let parent = parent_dir(path);
    fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    let name = path
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| format!("invalid target filename: {}", path.display()))?;
    for _ in 0..16 {
        let nonce = STAGE_NONCE.fetch_add(1, Ordering::Relaxed);
        let tmp = parent.join(format!(".tmp-{}-{nonce:x}-{name}", std::process::id()));
        let mut opts = OpenOptions::new();
        opts.create_new(true).write(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        match opts.open(&tmp) {
            Ok(mut file) => {
                if let Some(perms) = &existing_perms
                    && let Err(e) = file.set_permissions(perms.clone())
                {
                    let _ = fs::remove_file(&tmp);
                    return Err(format!("{}: preserve permissions: {e}", tmp.display()));
                }
                if let Err(e) = file.write_all(bytes).and_then(|()| file.sync_all()) {
                    let _ = fs::remove_file(&tmp);
                    return Err(format!("{}: {e}", tmp.display()));
                }
                return Ok(tmp);
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("{}: {e}", tmp.display())),
        }
    }
    Err(format!("{}: could not allocate unique staging filename", path.display()))
}

fn atomic_write_bytes(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let tmp = stage_bytes(path, bytes)?;
    if let Err(e) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("rename {} -> {}: {e}", tmp.display(), path.display()));
    }
    sync_parent_dir(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    Ok(())
}

pub fn read_accepted_premises(dir: &Path) -> Result<BTreeSet<AcceptedPremise>, String> {
    let path = dir.join(ACCEPTED_PREMISES_FILE);
    let Some(bytes) = read_capped_regular_optional(&path, MAX_METADATA_BYTES)? else {
        return Ok(BTreeSet::new());
    };
    let file: AcceptedPremisesFile =
        serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    file.validate()?;
    Ok(file.premises)
}

fn write_accepted_premises(dir: &Path, premises: BTreeSet<AcceptedPremise>) -> Result<AcceptedPremisesFile, String> {
    let file = AcceptedPremisesFile {
        format_version: ACCEPTED_PREMISES_VERSION,
        premises,
    };
    let mut bytes = serde_json::to_vec_pretty(&file).map_err(|e| e.to_string())?;
    bytes.push(b'\n');
    atomic_write_bytes(&dir.join(ACCEPTED_PREMISES_FILE), &bytes)?;
    Ok(file)
}

/// Explicitly promote one supported workspace-wide `AssumptionProposal` into
/// the workspace's typed accepted premise set. Rejects freeform statements and
/// function-scoped (`entry: Some(...)`) proposals fail-closed.
/// Returns `(changed, updated_file)`.
pub fn accept_premise_from_proposal(
    dir: &Path,
    proposal: &ir_index::overlay::AssumptionProposal,
) -> Result<(bool, AcceptedPremisesFile), String> {
    proposal.validate()?;
    if proposal.entry.is_some() {
        return Err(format!(
            "assumption proposal {:?} is function-scoped (entry={:?}); only workspace-wide default_mxcsr may be accepted",
            proposal.id, proposal.entry
        ));
    }
    let premise = AcceptedPremise::parse_supported(&proposal.statement)?;
    let _lock = lock_build_exclusive(dir)?;
    let mut premises = read_accepted_premises(dir)?;
    let changed = premises.insert(premise);
    let file = if changed {
        write_accepted_premises(dir, premises)?
    } else {
        AcceptedPremisesFile { format_version: ACCEPTED_PREMISES_VERSION, premises }
    };
    Ok((changed, file))
}

/// Accept a typed premise strictly by matching an existing proposal ID in
/// `assumptions.jsonl` (never accepts raw unproposed text or freeform IDs).
/// Holds the shared `.presentation.lock` across the `.workspace.build.lock`
/// write in fixed order (presentation shared -> build exclusive) so a proposal
/// cannot disappear or enter pending recovery between verification and commit.
pub fn accept_premise_by_proposal_id_bound(
    overlay_path: &Path,
    dir: &Path,
    proposal_id: &str,
    expected_sha1: Option<&str>,
    expected_base: Option<u64>,
) -> Result<(bool, AcceptedPremise, AcceptedPremisesFile), String> {
    let asm_path = ir_index::overlay::stores::assumptions_path(overlay_path);
    super::tx::with_assumptions_checked_shared(overlay_path, expected_sha1, expected_base, |proposals| {
        let proposal = proposals
            .iter()
            .find(|p| p.id == proposal_id)
            .ok_or_else(|| format!("assumption proposal {proposal_id:?} not found in {}", asm_path.display()))?;
        proposal.validate()?;
        if proposal.entry.is_some() {
            return Err(format!(
                "assumption proposal {:?} is function-scoped (entry={:?}); only workspace-wide default_mxcsr may be accepted",
                proposal.id, proposal.entry
            ));
        }
        let premise = AcceptedPremise::parse_supported(&proposal.statement)?;
        let _lock = lock_build_exclusive(dir)?;
        let mut premises = read_accepted_premises(dir)?;
        let changed = premises.insert(premise);
        let file = if changed {
            write_accepted_premises(dir, premises)?
        } else {
            AcceptedPremisesFile { format_version: ACCEPTED_PREMISES_VERSION, premises }
        };
        Ok((changed, premise, file))
    })
}

pub fn accept_premise_by_proposal_id(
    overlay_path: &Path,
    dir: &Path,
    proposal_id: &str,
) -> Result<(bool, AcceptedPremise, AcceptedPremisesFile), String> {
    accept_premise_by_proposal_id_bound(overlay_path, dir, proposal_id, None, None)
}

/// Explicitly revoke a previously accepted typed premise while checking
/// presentation-workspace binding and absence of pending commits.
pub fn revoke_premise_bound(
    overlay_path: &Path,
    dir: &Path,
    premise: AcceptedPremise,
    expected_sha1: Option<&str>,
    expected_base: Option<u64>,
) -> Result<(bool, AcceptedPremisesFile), String> {
    super::tx::with_assumptions_checked_shared(overlay_path, expected_sha1, expected_base, |_| {
        let _lock = lock_build_exclusive(dir)?;
        let mut premises = read_accepted_premises(dir)?;
        let changed = premises.remove(&premise);
        let file = if changed {
            write_accepted_premises(dir, premises)?
        } else {
            AcceptedPremisesFile { format_version: ACCEPTED_PREMISES_VERSION, premises }
        };
        Ok((changed, file))
    })
}

/// Explicitly revoke a previously accepted typed premise.
/// Returns `(changed, updated_file)`.
pub fn revoke_premise(dir: &Path, premise: AcceptedPremise) -> Result<(bool, AcceptedPremisesFile), String> {
    let _lock = lock_build_exclusive(dir)?;
    let mut premises = read_accepted_premises(dir)?;
    let changed = premises.remove(&premise);
    let file = if changed {
        write_accepted_premises(dir, premises)?
    } else {
        AcceptedPremisesFile { format_version: ACCEPTED_PREMISES_VERSION, premises }
    };
    Ok((changed, file))
}

/// Semantic inputs that determine whether static analysis needs rebuilding.
/// Presentation stores (`Overlay v2`, `hypotheses.jsonl`, `assumptions.jsonl`)
/// are deliberately excluded.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticInputs {
    pub image_sha1: String,
    pub placement_digest: String,
    pub project_semantic_sha256: String,
    pub accepted_premises: BTreeSet<AcceptedPremise>,
    pub schema_version: u32,
    pub qidx_version: u32,
}

impl SemanticInputs {
    pub fn digest(&self) -> String {
        let mut h = Sha256::new();
        h.update(b"custom-ir-workspace-semantic-v1\0");
        for part in [
            self.image_sha1.as_bytes(),
            b"\0",
            self.placement_digest.as_bytes(),
            b"\0",
            self.project_semantic_sha256.as_bytes(),
            b"\0",
        ] {
            h.update(part);
        }
        h.update(&self.schema_version.to_le_bytes());
        h.update(&self.qidx_version.to_le_bytes());
        for p in &self.accepted_premises {
            h.update(p.as_str().as_bytes());
            h.update(b"\0");
        }
        hex_bytes(&h.finish())
    }
}

/// Content-bound build provenance (`workspace.build.json` v1).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BuildProvenance {
    pub format_version: u32,
    pub image_sha1: String,
    pub placement_digest: String,
    pub project_semantic_sha256: String,
    pub accepted_premises: BTreeSet<AcceptedPremise>,
    pub schema_version: u32,
    pub qidx_version: u32,
    pub archive_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub qidx_sha256: Option<String>,
    pub semantic_digest: String,
    pub presentation_revision: u64,
}

impl BuildProvenance {
    pub fn from_inputs(
        inputs: &SemanticInputs,
        archive_sha256: String,
        qidx_sha256: Option<String>,
        presentation_revision: u64,
    ) -> Self {
        Self {
            format_version: WORKSPACE_BUILD_VERSION,
            image_sha1: inputs.image_sha1.clone(),
            placement_digest: inputs.placement_digest.clone(),
            project_semantic_sha256: inputs.project_semantic_sha256.clone(),
            accepted_premises: inputs.accepted_premises.clone(),
            schema_version: inputs.schema_version,
            qidx_version: inputs.qidx_version,
            archive_sha256,
            qidx_sha256,
            semantic_digest: inputs.digest(),
            presentation_revision,
        }
    }

    pub fn validate(&self) -> Result<(), String> {
        if self.format_version != WORKSPACE_BUILD_VERSION {
            return Err(format!(
                "unsupported workspace build provenance format_version {}; expected {WORKSPACE_BUILD_VERSION}",
                self.format_version
            ));
        }
        let is_hex = |s: &str, len: usize| s.len() == len && s.bytes().all(|b| b.is_ascii_hexdigit());
        if !is_hex(&self.image_sha1, 40) {
            return Err("invalid build provenance image_sha1 (expected 40 hex chars)".into());
        }
        if !is_hex(&self.archive_sha256, 64) {
            return Err("invalid build provenance archive_sha256 (expected 64 hex chars)".into());
        }
        let is_token = |s: &str| !s.is_empty() && !s.bytes().any(|b| b.is_ascii_control() || b.is_ascii_whitespace());
        if !is_token(&self.placement_digest) {
            return Err("invalid build provenance placement_digest (must be non-empty token)".into());
        }
        if !is_token(&self.project_semantic_sha256) {
            return Err("invalid build provenance project_semantic_sha256 (must be non-empty token)".into());
        }
        if let Some(q) = &self.qidx_sha256
            && !is_hex(q, 64)
        {
            return Err("invalid build provenance qidx_sha256 (expected 64 hex chars)".into());
        }
        let expected = SemanticInputs {
            image_sha1: self.image_sha1.clone(),
            placement_digest: self.placement_digest.clone(),
            project_semantic_sha256: self.project_semantic_sha256.clone(),
            accepted_premises: self.accepted_premises.clone(),
            schema_version: self.schema_version,
            qidx_version: self.qidx_version,
        }
        .digest();
        if self.semantic_digest != expected {
            return Err("build provenance semantic_digest does not match recorded fields".into());
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RefreshAction {
    UpToDate,
    PresentationOnly,
    SemanticRebuild,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct RefreshPlan {
    pub action: RefreshAction,
    pub reasons: Vec<String>,
    pub semantic_digest: String,
    pub archive_present: bool,
    pub presentation_revision: u64,
}

pub fn file_sha256(path: &Path) -> Result<String, String> {
    let mut file = ir_index::overlay::stores::open_regular_nofollow(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let mut h = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = file.read(&mut buf).map_err(|e| format!("{}: {e}", path.display()))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Ok(hex_bytes(&h.finish()))
}

pub fn read_build_provenance(dir: &Path) -> Result<Option<BuildProvenance>, String> {
    let path = dir.join(BUILD_PROVENANCE_FILE);
    let Some(bytes) = read_capped_regular_optional(&path, MAX_METADATA_BYTES)? else {
        return Ok(None);
    };
    let prov: BuildProvenance =
        serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    prov.validate()?;
    Ok(Some(prov))
}

pub fn write_build_provenance_atomic(dir: &Path, prov: &BuildProvenance) -> Result<(), String> {
    prov.validate()?;
    let mut bytes = serde_json::to_vec_pretty(prov).map_err(|e| e.to_string())?;
    bytes.push(b'\n');
    let _lock = lock_build_exclusive(dir)?;
    let current_premises = read_accepted_premises(dir)?;
    if prov.accepted_premises != current_premises {
        return Err("accepted premises changed; refusing to write stale build provenance".into());
    }
    atomic_write_bytes(&dir.join(BUILD_PROVENANCE_FILE), &bytes)
}

/// Produce an explainable refresh plan reading `accepted_premises`,
/// `presentation_revision`, pending-publish marker, provenance, and artifact
/// digests under a single synchronized build-read snapshot.
pub fn plan_refresh_snapshot(
    dir: &Path,
    archive_path: &Path,
    qidx_path: Option<&Path>,
    mut build_inputs: impl FnMut(BTreeSet<AcceptedPremise>) -> SemanticInputs,
    mut read_presentation_revision: impl FnMut() -> Result<u64, String>,
) -> Result<RefreshPlan, String> {
    with_build_read_lock(dir, || {
        let accepted = read_accepted_premises(dir)?;
        let inputs = build_inputs(accepted);
        let rev = read_presentation_revision()?;
        plan_refresh_inner(dir, archive_path, qidx_path, &inputs, rev)
    })
}

/// Produce an explainable refresh plan distinguishing `up_to_date`,
/// `presentation_only` (`0` static rebuilds), and `semantic_rebuild`.
pub fn plan_refresh(
    dir: &Path,
    archive_path: &Path,
    qidx_path: Option<&Path>,
    inputs: &SemanticInputs,
    presentation_revision: u64,
) -> Result<RefreshPlan, String> {
    with_build_read_lock(dir, || plan_refresh_inner(dir, archive_path, qidx_path, inputs, presentation_revision))
}

fn plan_refresh_inner(
    dir: &Path,
    archive_path: &Path,
    qidx_path: Option<&Path>,
    inputs: &SemanticInputs,
    presentation_revision: u64,
) -> Result<RefreshPlan, String> {
    let semantic_digest = inputs.digest();
    let archive_present = archive_path
        .try_exists()
        .map_err(|e| format!("{}: {e}", archive_path.display()))?;
    let mut reasons = Vec::new();
    let commit_path = dir.join(BUILD_COMMIT_FILE);
    if commit_path.try_exists().map_err(|e| format!("{}: {e}", commit_path.display()))? {
        reasons.push("interrupted workspace publish detected (.workspace.build.commit.json); prior generation may be torn".into());
    }
    if !archive_present {
        reasons.push("missing static index archive".into());
    }
    let prov = read_build_provenance(dir)?;
    let Some(prov) = prov else {
        reasons.push("missing workspace.build.json provenance".into());
        return Ok(RefreshPlan {
            action: RefreshAction::SemanticRebuild,
            reasons,
            semantic_digest,
            archive_present,
            presentation_revision,
        });
    };
    if prov.schema_version != inputs.schema_version {
        reasons.push(format!(
            "schema version changed ({} -> {})",
            prov.schema_version, inputs.schema_version
        ));
    }
    if prov.qidx_version != inputs.qidx_version {
        reasons.push(format!(
            "qidx version changed ({} -> {})",
            prov.qidx_version, inputs.qidx_version
        ));
    }
    if prov.image_sha1 != inputs.image_sha1 {
        reasons.push("image SHA-1 changed".into());
    }
    if prov.placement_digest != inputs.placement_digest {
        reasons.push("image placement digest changed".into());
    }
    if prov.project_semantic_sha256 != inputs.project_semantic_sha256 {
        reasons.push("project manifest/facts semantic contract changed".into());
    }
    if prov.accepted_premises != inputs.accepted_premises {
        reasons.push(format!(
            "accepted typed premises changed ({:?} -> {:?})",
            prov.accepted_premises.iter().map(|p| p.as_str()).collect::<Vec<_>>(),
            inputs.accepted_premises.iter().map(|p| p.as_str()).collect::<Vec<_>>()
        ));
    }
    if prov.semantic_digest != semantic_digest {
        reasons.push("semantic workspace digest changed".into());
    }
    if archive_present {
        let actual_archive = file_sha256(archive_path)?;
        if actual_archive != prov.archive_sha256 {
            reasons.push("archive SHA-256 differs from build provenance".into());
        }
    }
    if let Some(qpath) = qidx_path {
        let exists = qpath.try_exists().map_err(|e| format!("{}: {e}", qpath.display()))?;
        match (exists, prov.qidx_sha256.as_deref()) {
            (false, _) => reasons.push("missing QIDX cache".into()),
            (true, None) => reasons.push("QIDX cache absent from build provenance".into()),
            (true, Some(want)) if file_sha256(qpath)? != want => {
                reasons.push("QIDX SHA-256 differs from build provenance".into());
            }
            (true, Some(_)) => {}
        }
    }
    if !reasons.is_empty() {
        return Ok(RefreshPlan {
            action: RefreshAction::SemanticRebuild,
            reasons,
            semantic_digest,
            archive_present,
            presentation_revision,
        });
    }
    if prov.presentation_revision != presentation_revision {
        return Ok(RefreshPlan {
            action: RefreshAction::PresentationOnly,
            reasons: vec![format!(
                "presentation revision changed ({} -> {}); 0 static rebuilds required",
                prov.presentation_revision, presentation_revision
            )],
            semantic_digest,
            archive_present,
            presentation_revision,
        });
    }
    Ok(RefreshPlan {
        action: RefreshAction::UpToDate,
        reasons: vec!["workspace archive and presentation revision match provenance".into()],
        semantic_digest,
        archive_present,
        presentation_revision,
    })
}

fn parent_dir(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
}

pub fn ensure_not_reserved_output(path: &Path, label: &str) -> Result<(), String> {
    let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
        return Err(format!("invalid {label} filename: {}", path.display()));
    };
    let lower = name.to_ascii_lowercase();
    if RESERVED_FILES.contains(&lower.as_str())
        || lower.starts_with(".tmp-")
        || lower.starts_with(".bak-")
        || lower.starts_with(".stage-")
    {
        return Err(format!("{label} cannot target reserved workspace file {name:?}"));
    }
    Ok(())
}

/// Detect whether `dir` behaves as case-insensitive/casefold without creating files
/// or being fooled by hard links between two spellings in a case-sensitive directory.
/// Ignores [`BUILD_LOCK_FILE`] so unlocked dry-runs and locked publishes observe the
/// same directory state. Returns `Some(true)` if casefold, `Some(false)` if proven
/// case-sensitive, and `None` when inconclusive (empty dir, unreadable, or saturated).
pub fn dir_is_casefold(dir: &Path, preferred_name: Option<&std::ffi::OsStr>) -> Option<bool> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let pick_probe = |name: &std::ffi::OsStr| -> Option<String> {
            if name == std::ffi::OsStr::new(BUILD_LOCK_FILE) {
                return None;
            }
            let s = name.to_str()?;
            s.bytes().any(|b| b.is_ascii_alphabetic()).then(|| s.to_owned())
        };
        let mut probe = preferred_name.and_then(pick_probe);
        if let Some(p) = probe.as_deref()
            && fs::symlink_metadata(dir.join(p)).is_err()
        {
            probe = None;
        }
        let mut names = Vec::new();
        for entry in fs::read_dir(dir).ok()? {
            let entry = entry.ok()?;
            let fname = entry.file_name();
            if probe.is_none() {
                probe = pick_probe(&fname);
            }
            names.push(fname);
        }
        let name_str = probe?;
        let orig = fs::symlink_metadata(dir.join(&name_str)).ok()?;
        let alpha_pos: Vec<usize> = name_str
            .bytes()
            .enumerate()
            .filter_map(|(i, b)| b.is_ascii_alphabetic().then_some(i))
            .collect();
        if alpha_pos.is_empty() {
            return None;
        }
        let present: BTreeSet<&std::ffi::OsStr> = names
            .iter()
            .map(std::ffi::OsString::as_os_str)
            .filter(|n| n.len() == name_str.len())
            .collect();
        let limit = 1u64 << alpha_pos.len().min(6);
        for mask in 0..limit {
            let mut bytes = name_str.as_bytes().to_vec();
            for (bit, &pos) in alpha_pos.iter().take(6).enumerate() {
                if (mask & (1u64 << bit)) != 0 {
                    bytes[pos] = bytes[pos].to_ascii_uppercase();
                } else {
                    bytes[pos] = bytes[pos].to_ascii_lowercase();
                }
            }
            let Ok(cand) = std::str::from_utf8(&bytes) else {
                continue;
            };
            if cand == name_str || present.contains(std::ffi::OsStr::new(cand)) {
                continue;
            }
            return match fs::symlink_metadata(dir.join(cand)) {
                Ok(alt) => Some(alt.dev() == orig.dev() && alt.ino() == orig.ino()),
                Err(e) if e.kind() == io::ErrorKind::NotFound => Some(false),
                Err(_) => None,
            };
        }
        None
    }
    #[cfg(not(unix))]
    {
        let _ = (dir, preferred_name);
        None
    }
}

/// Reject `path` if it names or aliases (including via casefold or hard link)
/// any reserved workspace metadata file inside `dir`.
pub fn ensure_no_reserved_alias(dir: &Path, path: &Path, label: &str) -> Result<(), String> {
    ensure_not_reserved_output(path, label)?;
    for &reserved in RESERVED_FILES {
        if ir_core::io::paths_alias(path, &dir.join(reserved)) {
            return Err(format!("{label} cannot alias reserved workspace file {reserved:?}"));
        }
    }
    let leaf = path.file_name().unwrap_or_default();
    if !leaf.as_encoded_bytes().is_ascii() {
        let same_dir = {
            #[cfg(unix)]
            {
                use std::os::unix::fs::MetadataExt;
                let path_parent = parent_dir(path);
                let resolve_missing = |p: &Path| -> Option<(PathBuf, Vec<std::ffi::OsString>)> {
                    let mut cur = p;
                    let mut tail = Vec::new();
                    loop {
                        if let Ok(canon) = fs::canonicalize(cur) {
                            tail.reverse();
                            return Some((canon, tail));
                        }
                        match fs::symlink_metadata(cur) {
                            Ok(meta) if meta.file_type().is_symlink() => return None,
                            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                                let seg = cur.file_name()?;
                                tail.push(seg.to_os_string());
                                cur = cur.parent()?;
                                if cur.as_os_str().is_empty() {
                                    cur = Path::new(".");
                                }
                            }
                            _ => return None,
                        }
                    }
                };
                let dir_id = |p: &Path| fs::metadata(p).ok().map(|m| (m.dev(), m.ino()));
                let lift_to_ancestor = |base: &Path, tail: &[std::ffi::OsString], target_id: (u64, u64)| {
                    let mut cur = base.to_path_buf();
                    let mut prefix = Vec::new();
                    for _ in 0..256 {
                        let cid = dir_id(&cur)?;
                        if cid == target_id {
                            prefix.reverse();
                            prefix.extend(tail.iter().cloned());
                            return Some((cur, prefix));
                        }
                        let seg = cur.file_name().map(std::ffi::OsStr::to_os_string)?;
                        let parent = cur.parent()?;
                        if parent == cur {
                            return None;
                        }
                        prefix.push(seg);
                        cur = parent.to_path_buf();
                    }
                    None
                };
                let tails_may_alias = |common: &Path, ta: &[std::ffi::OsString], tb: &[std::ffi::OsString]| {
                    if ta.len() != tb.len() {
                        return false;
                    }
                    let mut cur = common.to_path_buf();
                    let mut casefold: Option<bool> = None;
                    for (ca, cb) in ta.iter().zip(tb) {
                        if ca == cb {
                            cur.push(ca);
                            continue;
                        }
                        match (fs::symlink_metadata(cur.join(ca)), fs::symlink_metadata(cur.join(cb))) {
                            (Ok(_), Err(e)) | (Err(e), Ok(_)) if e.kind() == io::ErrorKind::NotFound => {
                                return false;
                            }
                            (Ok(ma), Ok(mb)) => {
                                if ma.dev() != mb.dev() || ma.ino() != mb.ino() {
                                    return false;
                                }
                                cur.push(ca);
                                continue;
                            }
                            _ => {}
                        }
                        let ba = ca.as_encoded_bytes();
                        let bb = cb.as_encoded_bytes();
                        if ba.is_ascii() && bb.is_ascii() && !ba.eq_ignore_ascii_case(bb) {
                            return false;
                        }
                        let cf = *casefold.get_or_insert_with(|| dir_is_casefold(&cur, None) != Some(false));
                        if !cf {
                            return false;
                        }
                        cur.push(ca);
                    }
                    true
                };
                match (fs::metadata(dir), fs::metadata(path_parent)) {
                    (Ok(dm), Ok(pm)) => dm.dev() == pm.dev() && dm.ino() == pm.ino(),
                    _ => {
                        dir == path_parent
                            || match (resolve_missing(dir), resolve_missing(path_parent)) {
                                (Some((base_a, tail_a)), Some((base_b, tail_b))) => {
                                    let (Some(id_a), Some(id_b)) = (dir_id(&base_a), dir_id(&base_b)) else {
                                        return Err(format!(
                                            "{label}: cannot inspect workspace ancestry for {}",
                                            path.display()
                                        ));
                                    };
                                    if id_a == id_b {
                                        tails_may_alias(&base_a, &tail_a, &tail_b)
                                    } else if let Some((common, ext_b)) = lift_to_ancestor(&base_b, &tail_b, id_a) {
                                        tails_may_alias(&common, &tail_a, &ext_b)
                                    } else if let Some((common, ext_a)) = lift_to_ancestor(&base_a, &tail_a, id_b) {
                                        tails_may_alias(&common, &ext_a, &tail_b)
                                    } else {
                                        false
                                    }
                                }
                                _ => true,
                            }
                    }
                }
            }
            #[cfg(not(unix))]
            {
                fs::canonicalize(dir).ok() == fs::canonicalize(parent_dir(path)).ok()
            }
        };
        if same_dir && dir_is_casefold(dir, Some(std::ffi::OsStr::new(BUILD_PROVENANCE_FILE))) != Some(false) {
            return Err(format!(
                "{label} {} cannot use a non-ASCII filename inside casefold or unverified workspace {}",
                path.display(),
                dir.display()
            ));
        }
    }
    Ok(())
}

pub fn target_key(path: &Path) -> Result<(PathBuf, std::ffi::OsString), String> {
    let name = path
        .file_name()
        .ok_or_else(|| format!("invalid target filename: {}", path.display()))?
        .to_os_string();
    let parent = parent_dir(path);
    let mut cur = PathBuf::new();
    let mut stack: Vec<std::ffi::OsString> = Vec::new();
    let mut has_missing = false;
    for comp in parent.components() {
        match comp {
            std::path::Component::RootDir => {
                cur.push(comp);
                stack.clear();
            }
            std::path::Component::Prefix(p) => {
                cur.push(p.as_os_str());
            }
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                if stack.pop().is_none() {
                    cur.push(comp);
                }
            }
            std::path::Component::Normal(seg) => {
                if !has_missing {
                    let probe = {
                        let mut p = cur.clone();
                        for s in &stack { p.push(s); }
                        p.push(seg);
                        p
                    };
                    match fs::canonicalize(&probe) {
                        Ok(canon) => {
                            cur = canon;
                            stack.clear();
                            continue;
                        }
                        Err(e) if e.kind() == io::ErrorKind::NotFound => {
                            has_missing = true;
                        }
                        Err(e) => return Err(format!("{}: {e}", probe.display())),
                    }
                }
                stack.push(seg.to_os_string());
            }
        }
    }
    let base = if cur.as_os_str().is_empty() {
        fs::canonicalize(".").map_err(|e| format!(".: {e}"))?
    } else if !has_missing {
        fs::canonicalize(&cur).map_err(|e| format!("{}: {e}", cur.display()))?
    } else {
        cur
    };
    let mut resolved = base;
    for seg in stack {
        resolved.push(seg);
    }
    Ok((resolved, name))
}

fn sync_unique_parents(items: &[(PathBuf, PathBuf)]) -> Result<(), String> {
    let mut dirs = BTreeSet::new();
    for (target, _) in items {
        dirs.insert(parent_dir(target).to_path_buf());
    }
    for d in dirs {
        sync_parent_dir(&d).map_err(|e| format!("{}: {e}", d.display()))?;
    }
    Ok(())
}

/// Atomically publish a newly built `(archive, optional qidx, provenance)`
/// bundle under an exclusive build lock: pre-stages and fsyncs all targets
/// first, backs up existing files via same-directory hard links (zero full-file
/// RAM buffering), rejects aliased targets, and surfaces any rollback failure.
/// Validate publish targets, alias freedom, premises consistency, and compute
/// the resulting [`BuildProvenance`] without staging or modifying any file.
pub fn preview_publish_archive(
    dir: &Path,
    archive_path: &Path,
    new_archive_bytes: &[u8],
    qidx_target: Option<(&Path, &[u8])>,
    inputs: &SemanticInputs,
    presentation_revision: u64,
) -> Result<BuildProvenance, String> {
    with_build_read_lock(dir, || {
        let current_premises = read_accepted_premises(dir)?;
        if inputs.accepted_premises != current_premises {
            return Err("accepted premises changed during build; refusing to publish stale generation".into());
        }
        ensure_no_reserved_alias(dir, archive_path, "archive_path")?;
        ensure_regular_or_missing(archive_path)?;
        let prov_path = dir.join(BUILD_PROVENANCE_FILE);
        ensure_regular_or_missing(&prov_path)?;
        let archive_key = target_key(archive_path)?;
        let prov_key = target_key(&prov_path)?;
        if archive_key == prov_key {
            return Err("archive_path cannot alias workspace.build.json".into());
        }
        if let Some((qp, _)) = qidx_target {
            ensure_no_reserved_alias(dir, qp, "qidx_target")?;
            ensure_regular_or_missing(qp)?;
            let qidx_key = target_key(qp)?;
            if qidx_key == archive_key || qidx_key == prov_key {
                return Err("qidx_target cannot alias archive_path or workspace.build.json".into());
            }
        }
        let archive_sha256 = hex_bytes(&arch_common::sha256::digest(new_archive_bytes));
        let qidx_sha256 = qidx_target.map(|(_, b)| hex_bytes(&arch_common::sha256::digest(b)));
        let prov = BuildProvenance::from_inputs(inputs, archive_sha256, qidx_sha256, presentation_revision);
        prov.validate()?;
        Ok(prov)
    })
}

/// Check the pinned workspace, not the user-facing archive path. Unlike
/// explicit outputs, inputs named like metadata in *other* directories are
/// fine. An existing alias can also be a symlink or a hard link.
pub(crate) fn check_build_inputs(dir: &Path, inputs: &[(&str, &Path)]) -> Result<(), String> {
    if !inputs.is_empty() {
        let targets = BUILD_METADATA_FILES.map(|name| dir.join(name));
        let (parent, _) = target_key(&targets[0])?;
        for &(role, input) in inputs {
            let (input_parent, leaf) = target_key(input)?;
            let same_dir = input_parent == parent || ir_core::io::paths_alias(&input_parent, &parent);
            if same_dir && !leaf.as_encoded_bytes().is_ascii()
                && dir_is_casefold(dir, Some(std::ffi::OsStr::new(BUILD_PROVENANCE_FILE))) != Some(false)
            {
                return Err(format!("{role} {} may alias workspace metadata in a casefold directory", input.display()));
            }
            for (name, target) in BUILD_METADATA_FILES.iter().zip(&targets) {
                if (same_dir && leaf.as_encoded_bytes().eq_ignore_ascii_case(name.as_bytes()))
                    || ir_core::io::paths_alias(input, target)
                {
                    return Err(format!("{role} {} cannot alias workspace metadata {name}", input.display()));
                }
            }
        }
    }
    // Never infer permission to replace arbitrary contents from the filename.
    read_build_provenance(dir).map(|_| ())
}

pub(crate) fn check_origin_aliases(
    origins: &[crate::index_build::OriginFile],
    target: &Path,
    role: &str,
) -> Result<(), String> {
    for origin in origins {
        if origin.matches_existing(target) {
            return Err(format!(
                "refusing to overwrite source {} via {role} {}",
                origin.path.display(),
                target.display()
            ));
        }
    }
    Ok(())
}

pub(crate) struct PublishOptions<'a> {
    pub presentation_revision: u64,
    pub protected_inputs: &'a [(&'a str, &'a Path)],
    pub protected_origins: &'a [crate::index_build::OriginFile],
    pub fail_before_publish: bool,
}

pub fn stage_and_publish_archive(
    dir: &Path,
    archive_path: &Path,
    new_archive_bytes: &[u8],
    qidx_target: Option<(&Path, &[u8])>,
    inputs: &SemanticInputs,
    presentation_revision: u64,
    fail_before_publish: bool,
) -> Result<BuildProvenance, String> {
    publish_archive(dir, archive_path, new_archive_bytes, qidx_target, inputs, PublishOptions {
        presentation_revision, protected_inputs: &[], protected_origins: &[], fail_before_publish,
    })
}

pub(crate) fn publish_archive(
    dir: &Path,
    archive_path: &Path,
    new_archive_bytes: &[u8],
    qidx_target: Option<(&Path, &[u8])>,
    inputs: &SemanticInputs,
    options: PublishOptions<'_>,
) -> Result<BuildProvenance, String> {
    let PublishOptions {
        presentation_revision,
        protected_inputs,
        protected_origins,
        fail_before_publish,
    } = options;
    let _lock = lock_build_exclusive(dir)?;
    // The preflight snapshot can change during discovery or lock acquisition.
    check_build_inputs(dir, protected_inputs)?;
    check_origin_aliases(protected_origins, archive_path, "archive_path")?;
    for name in BUILD_METADATA_FILES {
        check_origin_aliases(protected_origins, &dir.join(name), name)?;
    }
    if let Some((qp, _)) = qidx_target {
        check_origin_aliases(protected_origins, qp, "qidx_target")?;
    }
    let current_premises = read_accepted_premises(dir)?;
    if inputs.accepted_premises != current_premises {
        return Err("accepted premises changed during build; refusing to publish stale generation".into());
    }
    ensure_no_reserved_alias(dir, archive_path, "archive_path")?;
    ensure_regular_or_missing(archive_path)?;
    let prov_path = dir.join(BUILD_PROVENANCE_FILE);
    let commit_path = dir.join(BUILD_COMMIT_FILE);
    let archive_key = target_key(archive_path)?;
    let prov_key = target_key(&prov_path)?;
    if archive_key == prov_key {
        return Err("archive_path cannot alias workspace.build.json".into());
    }
    if let Some((qp, _)) = qidx_target {
        ensure_no_reserved_alias(dir, qp, "qidx_target")?;
        ensure_regular_or_missing(qp)?;
        let qidx_key = target_key(qp)?;
        if qidx_key == archive_key || qidx_key == prov_key {
            return Err("qidx_target cannot alias archive_path or workspace.build.json".into());
        }
    }
    let archive_sha256 = hex_bytes(&arch_common::sha256::digest(new_archive_bytes));
    let qidx_sha256 = qidx_target.map(|(_, b)| hex_bytes(&arch_common::sha256::digest(b)));
    let prov = BuildProvenance::from_inputs(inputs, archive_sha256, qidx_sha256, presentation_revision);
    prov.validate()?;
    let mut prov_bytes = serde_json::to_vec_pretty(&prov).map_err(|e| e.to_string())?;
    prov_bytes.push(b'\n');

    if fail_before_publish {
        return Err("injected rebuild/publish failure before atomic swap; prior workspace preserved".into());
    }

    // Phase 1: pre-stage and fsync ALL new files before renaming any target.
    let mut items: Vec<(PathBuf, PathBuf)> = Vec::with_capacity(3);
    let cleanup_stages = |stages: &[(PathBuf, PathBuf)]| {
        for (_, tmp) in stages {
            let _ = fs::remove_file(tmp);
        }
    };
    let archive_tmp = stage_bytes(archive_path, new_archive_bytes)?;
    items.push((archive_path.to_path_buf(), archive_tmp));
    if let Some((qp, qb)) = qidx_target {
        match stage_bytes(qp, qb) {
            Ok(tmp) => items.push((qp.to_path_buf(), tmp)),
            Err(e) => {
                cleanup_stages(&items);
                return Err(e);
            }
        }
    }
    match stage_bytes(&prov_path, &prov_bytes) {
        Ok(tmp) => items.push((prov_path.clone(), tmp)),
        Err(e) => {
            cleanup_stages(&items);
            return Err(e);
        }
    }
    // Re-verify reserved aliases and pairwise canonical distinctness after staging created parent dirs.
    ensure_no_reserved_alias(dir, archive_path, "archive_path").inspect_err(|_| {
        cleanup_stages(&items);
    })?;
    if let Some((qp, _)) = qidx_target {
        ensure_no_reserved_alias(dir, qp, "qidx_target").inspect_err(|_| {
            cleanup_stages(&items);
        })?;
    }
    let mut seen_keys = BTreeSet::new();
    for (target, _) in &items {
        let key = target_key(target).inspect_err(|_| {
            cleanup_stages(&items);
        })?;
        if !seen_keys.insert(key) {
            cleanup_stages(&items);
            return Err(format!("publish targets resolve to the same path: {}", target.display()));
        }
    }

    // Phase 2: link existing targets to same-dir backup paths (zero RAM copy).
    let mut backups: Vec<(PathBuf, Option<PathBuf>)> = Vec::with_capacity(items.len());
    for (target, _) in &items {
        if target.try_exists().map_err(|e| {
            cleanup_stages(&items);
            format!("{}: {e}", target.display())
        })? {
            let parent = parent_dir(target);
            let name = target.file_name().and_then(|n| n.to_str()).unwrap_or("target");
            let mut linked = None;
            let mut last_err = None;
            for _ in 0..16 {
                let nonce = STAGE_NONCE.fetch_add(1, Ordering::Relaxed);
                let bak = parent.join(format!(".bak-{}-{nonce:x}-{name}", std::process::id()));
                match fs::hard_link(target, &bak) {
                    Ok(()) => {
                        linked = Some(bak);
                        break;
                    }
                    Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(e) => {
                        last_err = Some(format!("backup hard_link {} -> {}: {e}", target.display(), bak.display()));
                        break;
                    }
                }
            }
            let Some(bak) = linked else {
                for (_, old_bak) in &backups {
                    if let Some(p) = old_bak { let _ = fs::remove_file(p); }
                }
                cleanup_stages(&items);
                return Err(last_err.unwrap_or_else(|| {
                    format!("{}: could not allocate unique backup filename", target.display())
                }));
            };
            backups.push((target.clone(), Some(bak)));
        } else {
            backups.push((target.clone(), None));
        }
    }

    // Phase 3: write durable pending-commit marker, rename pre-staged files into place,
    // and remove marker only after parent directory fsync confirms durability.
    let commit_payload = serde_json::json!({
        "format_version": WORKSPACE_BUILD_VERSION,
        "semantic_digest": prov.semantic_digest,
        "archive_sha256": prov.archive_sha256,
    });
    let mut commit_bytes = serde_json::to_vec_pretty(&commit_payload).map_err(|e| e.to_string())?;
    commit_bytes.push(b'\n');
    if let Err(e) = atomic_write_bytes(&commit_path, &commit_bytes) {
        for (_, bak) in &backups {
            if let Some(p) = bak { let _ = fs::remove_file(p); }
        }
        cleanup_stages(&items);
        return Err(e);
    }

    let mut installed = 0usize;
    let mut publish_err = None;
    for (target, tmp) in &items {
        if let Err(e) = fs::rename(tmp, target) {
            publish_err = Some(format!("rename {} -> {}: {e}", tmp.display(), target.display()));
            break;
        }
        installed += 1;
    }
    if let Some(err) = publish_err {
        cleanup_stages(&items[installed..]);
        let mut rollback_errs = Vec::new();
        for (target, bak) in backups[..installed].iter().rev() {
            match bak {
                Some(bak_path) => {
                    if let Err(e) = fs::rename(bak_path, target) {
                        rollback_errs.push(format!("restore {} -> {}: {e}", bak_path.display(), target.display()));
                    }
                }
                None => {
                    if let Err(e) = ensure_regular_or_missing(target).and_then(|()| match fs::remove_file(target) {
                        Ok(()) => Ok(()),
                        Err(ioe) if ioe.kind() == io::ErrorKind::NotFound => Ok(()),
                        Err(ioe) => Err(format!("remove {}: {ioe}", target.display())),
                    }) {
                        rollback_errs.push(e);
                    }
                }
            }
        }
        for (_, bak) in &backups[installed..] {
            if let Some(bak_path) = bak {
                let _ = fs::remove_file(bak_path);
            }
        }
        if let Err(e) = sync_unique_parents(&items) {
            rollback_errs.push(format!("parent sync during rollback: {e}"));
        }
        if !rollback_errs.is_empty() {
            return Err(format!("{err}; rollback incomplete (pending marker retained): {}", rollback_errs.join("; ")));
        }
        let _ = fs::remove_file(&commit_path);
        let _ = sync_parent_dir(dir);
        return Err(err);
    }
    if let Err(e) = sync_unique_parents(&items) {
        let kept: Vec<String> = backups
            .iter()
            .filter_map(|(_, b)| b.as_ref().map(|p| p.display().to_string()))
            .collect();
        return Err(format!(
            "committed rename succeeded but parent directory fsync failed (durability unconfirmed; pending marker and backups retained: {kept:?}): {e}"
        ));
    }
    let _ = fs::remove_file(&commit_path);
    for (_, bak) in backups {
        if let Some(bak_path) = bak {
            let _ = fs::remove_file(bak_path);
        }
    }
    let _ = sync_unique_parents(&items);
    Ok(prov)
}

fn hex_bytes(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(s, "{b:02x}");
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_index::overlay::{ASSUMPTIONS_VERSION, AssumptionProposal, OverlayProvenance};

    fn temp_dir(tag: &str) -> PathBuf {
        let nonce = STAGE_NONCE.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("custom_ir_refresh_{tag}_{}_{nonce}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("temp dir");
        dir
    }

    fn base_inputs() -> SemanticInputs {
        SemanticInputs {
            image_sha1: "a".repeat(40),
            placement_digest: "b".repeat(64),
            project_semantic_sha256: "c".repeat(64),
            accepted_premises: BTreeSet::new(),
            schema_version: 32,
            qidx_version: 15,
        }
    }

    #[test]
    fn index_build_revalidates_inputs_and_provenance_under_publish_lock() -> Result<(), String> {
        let dir = temp_dir("publish-recheck");
        let archive = dir.join("image.index");
        let source = dir.join("source");
        let metadata = dir.join(BUILD_PROVENANCE_FILE);
        let inputs = base_inputs();
        let mut current = stage_and_publish_archive(&dir, &archive, b"prior", None, &inputs, 1, false)?;
        let paths = [("source", source.as_path())];
        check_build_inputs(&dir, &paths)?;
        // A new hard link between preflight and publication must be caught
        // even though the provenance still parses and validates.
        fs::hard_link(&metadata, &source).map_err(|e| e.to_string())?;
        let err = publish_archive(&dir, &archive, b"new", None, &inputs, PublishOptions {
            presentation_revision: 2, protected_inputs: &paths, protected_origins: &[], fail_before_publish: false,
        }).expect_err("late input alias");
        assert!(err.contains("cannot alias workspace metadata"), "{err}");
        assert_eq!(read_build_provenance(&dir)?, Some(current.clone()));
        fs::remove_file(source).map_err(|e| e.to_string())?;
        current.semantic_digest = "0".repeat(64);
        let invalid = serde_json::to_vec(&current).map_err(|e| e.to_string())?;
        fs::write(&metadata, &invalid).map_err(|e| e.to_string())?;
        let err = stage_and_publish_archive(&dir, &archive, b"new", None, &inputs, 2, false)
            .expect_err("late provenance corruption");
        assert!(err.contains("semantic_digest"), "{err}");
        assert_eq!(fs::read(metadata).map_err(|e| e.to_string())?, invalid);
        assert_eq!(fs::read(archive).map_err(|e| e.to_string())?, b"prior");
        assert!(!dir.join(BUILD_COMMIT_FILE).exists());
        let _ = fs::remove_dir_all(dir);
        Ok(())
    }

    #[test]
    fn premise_lifecycle_rejects_freeform_and_triggers_semantic_rebuild() -> Result<(), String> {
        let dir = temp_dir("premises");
        let good = AssumptionProposal {
            format_version: ASSUMPTIONS_VERSION,
            id: "asm-mxcsr".into(),
            entry: None,
            statement: "default_mxcsr".into(),
            rationale: Some("caller ensures default rounding".into()),
            provenance: OverlayProvenance::Analyst,
        };
        let bad = AssumptionProposal {
            statement: "trust me this pointer is never null".into(),
            ..good.clone()
        };
        assert!(accept_premise_from_proposal(&dir, &bad).is_err());
        assert!(read_accepted_premises(&dir)?.is_empty());

        let (changed, accepted) = accept_premise_from_proposal(&dir, &good)?;
        assert!(changed);
        assert!(accepted.premises.contains(&AcceptedPremise::DefaultMxcsr));
        let (changed_again, _) = accept_premise_from_proposal(&dir, &good)?;
        assert!(!changed_again);
        let (rev_changed, revoked) = revoke_premise(&dir, AcceptedPremise::DefaultMxcsr)?;
        assert!(rev_changed);
        assert!(revoked.premises.is_empty());
        let (rev_again, _) = revoke_premise(&dir, AcceptedPremise::DefaultMxcsr)?;
        assert!(!rev_again);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn plan_distinguishes_up_to_date_presentation_only_and_semantic_rebuild() -> Result<(), String> {
        let dir = temp_dir("plan");
        let archive = dir.join("image.index");
        let qidx = dir.join("image.qidx");
        let inputs = base_inputs();

        // Missing provenance/archive -> SemanticRebuild.
        let p0 = plan_refresh(&dir, &archive, Some(&qidx), &inputs, 0)?;
        assert_eq!(p0.action, RefreshAction::SemanticRebuild);

        // Injected failure before swap leaves workspace untouched.
        assert!(stage_and_publish_archive(&dir, &archive, b"v1", Some((&qidx, b"q1")), &inputs, 1, true).is_err());
        assert!(!archive.exists() && !qidx.exists());

        // Atomic publish succeeds -> UpToDate.
        stage_and_publish_archive(&dir, &archive, b"v1", Some((&qidx, b"q1")), &inputs, 1, false)?;
        let p1 = plan_refresh(&dir, &archive, Some(&qidx), &inputs, 1)?;
        assert_eq!(p1.action, RefreshAction::UpToDate);

        // Presentation-only edit (revision 1 -> 2) -> PresentationOnly (0 static rebuilds).
        let p2 = plan_refresh(&dir, &archive, Some(&qidx), &inputs, 2)?;
        assert_eq!(p2.action, RefreshAction::PresentationOnly);
        assert_eq!(p2.semantic_digest, p1.semantic_digest);

        // Accepting DefaultMxcsr -> SemanticRebuild.
        let mut with_mxcsr = inputs.clone();
        with_mxcsr.accepted_premises.insert(AcceptedPremise::DefaultMxcsr);
        let p3 = plan_refresh(&dir, &archive, Some(&qidx), &with_mxcsr, 2)?;
        assert_eq!(p3.action, RefreshAction::SemanticRebuild);
        assert_ne!(p3.semantic_digest, p1.semantic_digest);

        // Corrupting archive bytes -> SemanticRebuild.
        fs::write(&archive, b"tampered").map_err(|e| e.to_string())?;
        let p4 = plan_refresh(&dir, &archive, Some(&qidx), &inputs, 1)?;
        assert_eq!(p4.action, RefreshAction::SemanticRebuild);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn rejects_function_scoped_premise_tampered_provenance_and_aliased_targets() -> Result<(), String> {
        let dir = temp_dir("guards");
        let scoped = AssumptionProposal {
            format_version: ASSUMPTIONS_VERSION,
            id: "asm-scoped".into(),
            entry: Some("0x1000".into()),
            statement: "default_mxcsr".into(),
            rationale: None,
            provenance: OverlayProvenance::Analyst,
        };
        assert!(accept_premise_from_proposal(&dir, &scoped).is_err());

        let inputs = base_inputs();
        let mut prov = BuildProvenance::from_inputs(&inputs, "d".repeat(64), None, 1);
        assert!(prov.validate().is_ok());
        prov.semantic_digest = "0".repeat(64);
        assert!(prov.validate().is_err());

        let alias = dir.join(".").join(BUILD_PROVENANCE_FILE);
        assert!(stage_and_publish_archive(&dir, &alias, b"bad", None, &inputs, 1, false).is_err());
        // Missing intermediate dir followed by `..` must still be rejected as alias!
        let sneaky = dir.join("missing_dir").join("..").join("workspace.build.json");
        assert!(stage_and_publish_archive(&dir, &sneaky, b"bad", None, &inputs, 1, false).is_err());
        // Reserved lock file cannot be targeted.
        let lock_alias = dir.join(BUILD_LOCK_FILE);
        assert!(stage_and_publish_archive(&dir, &lock_alias, b"bad", None, &inputs, 1, false).is_err());
        // Interrupted publish commit marker forces SemanticRebuild.
        fs::write(dir.join(BUILD_COMMIT_FILE), b"{}").map_err(|e| e.to_string())?;
        let torn_plan = plan_refresh(&dir, &dir.join("missing.index"), None, &inputs, 1)?;
        assert_eq!(torn_plan.action, RefreshAction::SemanticRebuild);
        assert!(torn_plan.reasons.iter().any(|r| r.contains("interrupted")));
        let _ = fs::remove_file(dir.join(BUILD_COMMIT_FILE));
        // Stale accepted_premises rejected under publish lock.
        let mut stale = inputs.clone();
        stale.accepted_premises.insert(AcceptedPremise::DefaultMxcsr);
        assert!(stage_and_publish_archive(&dir, &dir.join("stale.index"), b"v1", None, &stale, 1, false).is_err());

        // Publishing into a not-yet-created subdirectory works cleanly without mutating on fail_before_publish.
        let nested = dir.join("nested").join("out").join("image.index");
        assert!(stage_and_publish_archive(&dir, &nested, b"v1", None, &inputs, 1, true).is_err());
        assert!(!dir.join("nested").exists());
        stage_and_publish_archive(&dir, &nested, b"v1", None, &inputs, 1, false)?;
        assert_eq!(plan_refresh(&dir, &nested, None, &inputs, 1)?.action, RefreshAction::UpToDate);

        // Symlinked provenance / accepted_premises files fail closed.
        #[cfg(unix)]
        {
            let real_target = dir.join("real.json");
            fs::write(&real_target, b"{}").map_err(|e| e.to_string())?;
            let link_premises = dir.join(ACCEPTED_PREMISES_FILE);
            let _ = fs::remove_file(&link_premises);
            std::os::unix::fs::symlink(&real_target, &link_premises).map_err(|e| e.to_string())?;
            assert!(read_accepted_premises(&dir).is_err());
            let link_prov = dir.join(BUILD_PROVENANCE_FILE);
            let _ = fs::remove_file(&link_prov);
            std::os::unix::fs::symlink(&real_target, &link_prov).map_err(|e| e.to_string())?;
            assert!(read_build_provenance(&dir).is_err());
        }
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn bound_premise_accept_rejects_pending_commit_and_snapshot_plan_stays_consistent() -> Result<(), String> {
        let dir = temp_dir("bound_premise");
        let overlay = dir.join("notes.overlay.json");
        let asm_path = ir_index::overlay::stores::assumptions_path(&overlay);
        let prop = AssumptionProposal {
            format_version: ASSUMPTIONS_VERSION,
            id: "asm-mxcsr-1".into(),
            entry: None,
            statement: "default_mxcsr".into(),
            rationale: None,
            provenance: OverlayProvenance::Analyst,
        };
        let encoded = ir_index::overlay::stores::encode_jsonl(&[prop], "assumptions")?;
        fs::write(&asm_path, encoded).map_err(|e| e.to_string())?;

        // Pending presentation commit blocks premise acceptance and revocation fail-closed.
        let pending = dir.join(".presentation.commit.json");
        fs::write(&pending, b"{}").map_err(|e| e.to_string())?;
        assert!(accept_premise_by_proposal_id_bound(&overlay, &dir, "asm-mxcsr-1", None, None).is_err());
        assert!(revoke_premise_bound(&overlay, &dir, AcceptedPremise::DefaultMxcsr, None, None).is_err());
        fs::remove_file(&pending).map_err(|e| e.to_string())?;

        // Once clean, accept succeeds once and second accept is a no-op.
        let (changed1, _, _) = accept_premise_by_proposal_id_bound(&overlay, &dir, "asm-mxcsr-1", None, None)?;
        let (changed2, _, _) = accept_premise_by_proposal_id_bound(&overlay, &dir, "asm-mxcsr-1", None, None)?;
        assert!(changed1 && !changed2);

        // Snapshot plan sees the accepted premise and distinguishes presentation-only vs rebuild.
        let archive = dir.join("image.index");
        let mut inputs = base_inputs();
        inputs.accepted_premises.insert(AcceptedPremise::DefaultMxcsr);
        stage_and_publish_archive(&dir, &archive, b"v1", None, &inputs, 1, false)?;
        let snap = plan_refresh_snapshot(
            &dir,
            &archive,
            None,
            |accepted| SemanticInputs { accepted_premises: accepted, ..base_inputs() },
            || Ok(2),
        )?;
        assert_eq!(snap.action, RefreshAction::PresentationOnly);
        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
