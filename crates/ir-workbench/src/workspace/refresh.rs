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
const BUILD_LOCK_FILE: &str = ".workspace.build.lock";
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

fn with_build_read_lock<T>(dir: &Path, f: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
    let lock_path = dir.join(BUILD_LOCK_FILE);
    let file = match ir_index::overlay::stores::open_regular_nofollow(&lock_path) {
        Ok(file) => Some(file),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(format!("{}: {e}", lock_path.display())),
    };
    let _guard = if let Some(file) = file {
        let deadline = Instant::now() + LOCK_TIMEOUT;
        let mut backoff = Duration::from_millis(1);
        loop {
            match file.try_lock_shared() {
                Ok(()) => break Some(LockGuard(file)),
                Err(std::fs::TryLockError::WouldBlock) if Instant::now() < deadline => {
                    std::thread::sleep(backoff);
                    backoff = (backoff * 2).min(Duration::from_millis(10));
                }
                Err(e) => {
                    return Err(format!("{}: shared build lock error: {e}", lock_path.display()));
                }
            }
        }
    } else {
        None
    };
    f()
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
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    let name = path
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| format!("invalid target filename: {}", path.display()))?;
    for _ in 0..16 {
        let nonce = STAGE_NONCE.fetch_add(1, Ordering::Relaxed);
        let tmp = parent.join(format!(".tmp-{}-{nonce:x}-{name}", std::process::id()));
        match OpenOptions::new().create_new(true).write(true).open(&tmp) {
            Ok(mut file) => {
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
pub fn accept_premise_from_proposal(
    dir: &Path,
    proposal: &ir_index::overlay::AssumptionProposal,
) -> Result<AcceptedPremisesFile, String> {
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
    premises.insert(premise);
    write_accepted_premises(dir, premises)
}

/// Accept a typed premise strictly by matching an existing proposal ID in
/// `assumptions.jsonl` (never accepts raw unproposed text or freeform IDs).
pub fn accept_premise_by_proposal_id(
    overlay_path: &Path,
    dir: &Path,
    proposal_id: &str,
) -> Result<(AcceptedPremise, AcceptedPremisesFile), String> {
    // Read assumptions under shared `.presentation.lock` BEFORE taking
    // `.workspace.build.lock` so locks never nest and pending commits fail closed.
    let proposals = super::tx::read_assumptions_consistent_shared(overlay_path)?;
    let asm_path = ir_index::overlay::stores::assumptions_path(overlay_path);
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
    premises.insert(premise);
    let file = write_accepted_premises(dir, premises)?;
    Ok((premise, file))
}

/// Explicitly revoke a previously accepted typed premise.
pub fn revoke_premise(dir: &Path, premise: AcceptedPremise) -> Result<AcceptedPremisesFile, String> {
    let _lock = lock_build_exclusive(dir)?;
    let mut premises = read_accepted_premises(dir)?;
    premises.remove(&premise);
    write_accepted_premises(dir, premises)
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
    atomic_write_bytes(&dir.join(BUILD_PROVENANCE_FILE), &bytes)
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

fn target_key(path: &Path) -> Result<(PathBuf, std::ffi::OsString), String> {
    let name = path
        .file_name()
        .ok_or_else(|| format!("invalid target filename: {}", path.display()))?
        .to_os_string();
    let mut cur = parent_dir(path).to_path_buf();
    let mut tail = Vec::new();
    let canon_ancestor = loop {
        match fs::canonicalize(&cur) {
            Ok(c) => break c,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                if let Some(comp) = cur.file_name() {
                    tail.push(comp.to_os_string());
                }
                if !cur.pop() || cur.as_os_str().is_empty() {
                    cur = PathBuf::from(".");
                    break fs::canonicalize(&cur).map_err(|ce| format!("{}: {ce}", cur.display()))?;
                }
            }
            Err(e) => return Err(format!("{}: {e}", cur.display())),
        }
    };
    let mut resolved = canon_ancestor;
    for comp in tail.into_iter().rev() {
        resolved.push(comp);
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
pub fn stage_and_publish_archive(
    dir: &Path,
    archive_path: &Path,
    new_archive_bytes: &[u8],
    qidx_target: Option<(&Path, &[u8])>,
    inputs: &SemanticInputs,
    presentation_revision: u64,
    fail_before_publish: bool,
) -> Result<BuildProvenance, String> {
    let _lock = lock_build_exclusive(dir)?;
    ensure_regular_or_missing(archive_path)?;
    let prov_path = dir.join(BUILD_PROVENANCE_FILE);
    let archive_key = target_key(archive_path)?;
    let prov_key = target_key(&prov_path)?;
    if archive_key == prov_key {
        return Err("archive_path cannot alias workspace.build.json".into());
    }
    if let Some((qp, _)) = qidx_target {
        ensure_regular_or_missing(qp)?;
        let qidx_key = target_key(qp)?;
        if qidx_key == archive_key || qidx_key == prov_key {
            return Err("qidx_target cannot alias archive_path or workspace.build.json".into());
        }
    }
    let archive_sha256 = hex_bytes(&arch_common::sha256::digest(new_archive_bytes));
    let qidx_sha256 = qidx_target.map(|(_, b)| hex_bytes(&arch_common::sha256::digest(b)));
    let prov = BuildProvenance::from_inputs(inputs, archive_sha256, qidx_sha256, presentation_revision);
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

    // Phase 3: rename pre-staged files into place; rollback strictly on error.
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
        let _ = sync_unique_parents(&items);
        if !rollback_errs.is_empty() {
            return Err(format!("{err}; rollback incomplete: {}", rollback_errs.join("; ")));
        }
        return Err(err);
    }
    let sync_result = sync_unique_parents(&items);
    for (_, bak) in backups {
        if let Some(bak_path) = bak {
            let _ = fs::remove_file(bak_path);
        }
    }
    if let Err(e) = sync_result {
        return Err(format!(
            "committed rename succeeded but parent directory fsync failed (durability unconfirmed): {e}"
        ));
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

        let accepted = accept_premise_from_proposal(&dir, &good)?;
        assert!(accepted.premises.contains(&AcceptedPremise::DefaultMxcsr));
        let revoked = revoke_premise(&dir, AcceptedPremise::DefaultMxcsr)?;
        assert!(revoked.premises.is_empty());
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
}
