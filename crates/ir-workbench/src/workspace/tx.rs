//! Single workbench-owned, solver-neutral presentation edit transaction engine.
//!
//! Coordinates atomic multi-store updates across `overlay.json` (Overlay v2),
//! `hypotheses.jsonl`, and `assumptions.jsonl` with:
//! - durable monotonic [`Revision`] (strictly distinct from process-local `GenerationId`),
//! - bounded exclusive file locking (`.presentation.lock`, 2s retry, explicit `Drop` unlock),
//! - deterministic conflict preview (`Fail` / `Skip` / `Merge` / `Replace`),
//! - staged writes + a single recoverable commit point (`.presentation.commit.json`),
//! - parent-directory fsyncs, and
//! - conflict-aware inverse undo journal (`.presentation.journal.jsonl`).
use std::{
    collections::BTreeMap,
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use arch_common::image_sha1;
use ir_index::overlay::{
    AnchoredLocal, AssumptionProposal, EnumDef, HypothesisRecord,
    MAX_OVERLAY_BYTES, Overlay, ReturnLaneHint, SiteNote, Stamped, StructDef,
    stores::{
        assumptions_path, encode_jsonl, hypotheses_path, read_assumptions_optional,
        read_hypotheses_optional, sync_parent_dir,
    },
};
use serde::{Deserialize, Serialize};

const LOCK_FILE: &str = ".presentation.lock";
const COMMIT_FILE: &str = ".presentation.commit.json";
const JOURNAL_FILE: &str = ".presentation.journal.jsonl";
const MAX_JOURNAL_BYTES: usize = 32 << 20;
const LOCK_TIMEOUT: Duration = Duration::from_secs(2);

/// Durable on-disk presentation revision number (never a process-local `GenerationId`).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
pub struct Revision(pub u64);

impl Revision {
    pub fn get(self) -> u64 { self.0 }
    pub fn next(self) -> Result<Self, String> {
        self.0.checked_add(1).map(Self).ok_or_else(|| "presentation revision overflow".into())
    }
}

/// Explicit conflict resolution mode for previews and commits.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ConflictPolicy {
    /// Abort before writing if any incoming edit conflicts with existing state.
    #[default]
    Fail,
    /// Leave conflicting items untouched and record them in `PreviewReport::skipped`.
    Skip,
    /// Fill only vacant properties; preserve existing values and their provenance.
    Merge,
    /// Explicitly overwrite conflicting items with incoming values and provenance.
    Replace,
}

/// Typed proposed edit against the presentation stores.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case", deny_unknown_fields)]
pub enum EditOp {
    SetImageBase { base: u64 },
    SetFunction {
        key: String,
        #[serde(default)]
        name: Option<Stamped<String>>,
        #[serde(default)]
        comment: Option<Stamped<String>>,
        #[serde(default)]
        return_hint: Option<Stamped<ReturnLaneHint>>,
        #[serde(default)]
        param_names: BTreeMap<String, Stamped<String>>,
        #[serde(default)]
        param_types: BTreeMap<String, Stamped<String>>,
        #[serde(default)]
        locals: Vec<AnchoredLocal>,
    },
    DeleteFunction { key: String },
    SetGlobal {
        key: String,
        #[serde(default)]
        name: Option<Stamped<String>>,
        #[serde(default)]
        type_hint: Option<Stamped<String>>,
        #[serde(default)]
        comment: Option<Stamped<String>>,
    },
    DeleteGlobal { key: String },
    SetStruct { name: String, def: StructDef },
    DeleteStruct { name: String },
    SetEnum { name: String, def: EnumDef },
    DeleteEnum { name: String },
    SetSiteNote { key: String, note: SiteNote },
    DeleteSiteNote { key: String },
    UpsertHypothesis { record: HypothesisRecord },
    DeleteHypothesis { id: String },
    UpsertAssumption { proposal: AssumptionProposal },
    DeleteAssumption { id: String },
}

/// Deterministic summary of conflicts and planned changes.
#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct PreviewReport {
    pub base_revision: Revision,
    pub next_revision: Revision,
    pub policy: ConflictPolicy,
    pub applied: Vec<String>,
    pub skipped: Vec<String>,
    pub conflicts: Vec<String>,
    pub overlay_changed: bool,
    pub hypotheses_changed: bool,
    pub assumptions_changed: bool,
}

impl PreviewReport {
    pub fn any_change(&self) -> bool {
        self.overlay_changed || self.hypotheses_changed || self.assumptions_changed
    }
}

/// Result of a committed transaction.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CommitResult {
    pub revision: Revision,
    pub changed: bool,
    pub preview: PreviewReport,
}

/// Expected `overlay.json` base-address placement checked under the store lock.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum PlacementExpectation {
    /// Do not constrain `overlay.json`'s `image_base`.
    #[default]
    Any,
    /// Require `overlay.json` to remain unmapped (`image_base == None`).
    Unmapped,
    /// Legacy optional-base check: allow absent `image_base` or `Some(base)`.
    OptionalBase(u64),
    /// Strictly require `overlay.json` to carry `image_base == Some(base)`.
    Base(u64),
}

impl PlacementExpectation {
    pub fn from_optional_base(base: Option<u64>) -> Self {
        match base {
            Some(b) => Self::OptionalBase(b),
            None => Self::Any,
        }
    }

    pub fn from_bound_base(base: Option<u64>) -> Self {
        match base {
            Some(b) => Self::Base(b),
            None => Self::Unmapped,
        }
    }

    fn expected_base(self) -> Option<u64> {
        match self {
            Self::Any | Self::Unmapped => None,
            Self::OptionalBase(b) | Self::Base(b) => Some(b),
        }
    }

    fn check_overlay(self, overlay: &Overlay) -> Result<(), String> {
        match self {
            Self::Any => Ok(()),
            Self::Unmapped => {
                if overlay.image_base.is_some() {
                    return Err("overlay image_base is set for an unmapped index placement".into());
                }
                Ok(())
            }
            Self::OptionalBase(base) => overlay.check_base(Some(base)),
            Self::Base(base) => {
                if overlay.image_base != Some(base) {
                    return Err(format!(
                        "overlay image_base {:?} does not match required base {base:#x}",
                        overlay.image_base
                    ));
                }
                Ok(())
            }
        }
    }
}

/// Fault injection point for crash-recovery testing (never set by normal callers).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CommitFault {
    BeforeCommitPoint,
    AfterCommitPoint,
}

/// Releases the advisory lock immediately on drop (including early error paths).
struct LockGuard(File);
impl Drop for LockGuard {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
struct StagedTarget {
    stage_name: String,
    target_name: String,
    sha1: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
struct CommitManifest {
    overlay_name: String,
    before_revision: u64,
    after_revision: u64,
    files: Vec<StagedTarget>,
    #[serde(default)]
    remove_targets: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
struct StoreSnapshot {
    name: String,
    existed: bool,
    sha1: String,
    bytes: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
struct JournalEntry {
    overlay_name: String,
    image_sha1: String,
    #[serde(default)]
    image_base: Option<u64>,
    before_revision: u64,
    after_revision: u64,
    before: Vec<StoreSnapshot>,
    after_sha1: BTreeMap<String, String>,
}

#[derive(Clone)]
struct StoreState {
    overlay_path: PathBuf,
    hyp_path: PathBuf,
    asm_path: PathBuf,
    parent: PathBuf,
}

impl StoreState {
    fn new(overlay_path: &Path) -> Result<Self, String> {
        if overlay_path
            .extension()
            .and_then(|ext| ext.to_str())
            .is_some_and(|ext| ext.eq_ignore_ascii_case("index") || ext.eq_ignore_ascii_case("qidx"))
        {
            return Err("overlay output cannot be an .index or .qidx path".into());
        }
        let parent = overlay_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf();
        Ok(Self {
            overlay_path: overlay_path.to_path_buf(),
            hyp_path: hypotheses_path(overlay_path),
            asm_path: assumptions_path(overlay_path),
            parent,
        })
    }

    fn overlay_name(&self) -> Result<String, String> {
        let name = self.overlay_path
            .file_name()
            .and_then(|n| n.to_str())
            .map(str::to_owned)
            .ok_or_else(|| format!("invalid overlay filename: {}", self.overlay_path.display()))?;
        if matches!(
            name.as_str(),
            LOCK_FILE
                | COMMIT_FILE
                | JOURNAL_FILE
                | "hypotheses.jsonl"
                | "assumptions.jsonl"
                | super::refresh::BUILD_PROVENANCE_FILE
                | super::refresh::ACCEPTED_PREMISES_FILE
                | super::refresh::BUILD_LOCK_FILE
                | super::refresh::BUILD_COMMIT_FILE
        )
            || name.starts_with(".stage-")
            || name.starts_with(".tmp-")
            || name.starts_with(".bak-")
            || name.contains(['/', '\\'])
            || name == "."
            || name == ".."
        {
            return Err(format!("reserved or invalid overlay filename: {name:?}"));
        }
        Ok(name)
    }

    fn is_owned_target(&self, name: &str) -> Result<bool, String> {
        let overlay = self.overlay_name()?;
        Ok(name == overlay || name == "hypotheses.jsonl" || name == "assumptions.jsonl" || name == JOURNAL_FILE)
    }

    fn ensure_not_symlink(path: &Path) -> Result<(), String> {
        match fs::symlink_metadata(path) {
            Ok(meta) if meta.file_type().is_symlink() => {
                Err(format!("{}: refusing symlink in presentation workspace", path.display()))
            }
            Ok(meta) if !meta.is_file() => {
                Err(format!("{}: expected a regular file", path.display()))
            }
            Ok(_) => Ok(()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(format!("{}: {e}", path.display())),
        }
    }

    fn check_owned_paths(&self) -> Result<(), String> {
        Self::ensure_not_symlink(&self.overlay_path)?;
        Self::ensure_not_symlink(&self.hyp_path)?;
        Self::ensure_not_symlink(&self.asm_path)?;
        Self::ensure_not_symlink(&self.parent.join(JOURNAL_FILE))?;
        Self::ensure_not_symlink(&self.parent.join(COMMIT_FILE))?;
        Ok(())
    }

    fn check_journal_owner(&self, journal: &[JournalEntry]) -> Result<(), String> {
        let overlay_name = self.overlay_name()?;
        if let Some(foreign) = journal.iter().find(|e| e.overlay_name != overlay_name) {
            return Err(format!(
                "presentation directory {} is owned by overlay {:?}, not {:?}",
                self.parent.display(),
                foreign.overlay_name,
                overlay_name
            ));
        }
        Ok(())
    }

    fn lock(&self) -> Result<LockGuard, String> {
        fs::create_dir_all(&self.parent).map_err(|e| format!("{}: {e}", self.parent.display()))?;
        let lock_path = self.parent.join(LOCK_FILE);
        Self::ensure_not_symlink(&lock_path)?;
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .open(&lock_path)
            .map_err(|e| format!("{}: {e}", lock_path.display()))?;
        let deadline = Instant::now() + LOCK_TIMEOUT;
        let mut backoff = Duration::from_millis(1);
        loop {
            match file.try_lock() {
                Ok(()) => return Ok(LockGuard(file)),
                Err(std::fs::TryLockError::WouldBlock) if Instant::now() < deadline => {
                    std::thread::sleep(backoff);
                    backoff = (backoff * 2).min(Duration::from_millis(10));
                }
                Err(e) => return Err(format!("{}: lock contention or error: {e}", lock_path.display())),
            }
        }
    }

    fn try_lock_existing_readonly(&self) -> Result<Option<LockGuard>, String> {
        let lock_path = self.parent.join(LOCK_FILE);
        Self::ensure_not_symlink(&lock_path)?;
        let mut opts = OpenOptions::new();
        opts.read(true);
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.custom_flags(0o400000 | 0o4000);
        }
        let file = match opts.open(&lock_path) {
            Ok(f) => f,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(format!("{}: {e}", lock_path.display())),
        };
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
            match file.try_lock_shared() {
                Ok(()) => return Ok(Some(LockGuard(file))),
                Err(std::fs::TryLockError::WouldBlock) if Instant::now() < deadline => {
                    std::thread::sleep(backoff);
                    backoff = (backoff * 2).min(Duration::from_millis(10));
                }
                Err(e) => return Err(format!("{}: lock contention or error: {e}", lock_path.display())),
            }
        }
    }

    /// Run a strictly non-mutating read against a consistent store snapshot.
    /// If `.presentation.lock` exists, acquires a shared lock. If absent, runs
    /// optimistically and re-verifies absence afterwards, retrying under the
    /// shared lock if a concurrent first writer created it. Never creates files
    /// or directories, and fails on traversal/metadata errors.
    fn with_consistent_read_lock<T>(&self, mut f: impl FnMut() -> Result<T, String>) -> Result<T, String> {
        let lock_path = self.parent.join(LOCK_FILE);
        for _ in 0..8 {
            if let Some(_guard) = self.try_lock_existing_readonly()? {
                return f();
            }
            let result = f();
            Self::ensure_not_symlink(&lock_path)?;
            let appeared = lock_path.try_exists().map_err(|e| format!("{}: {e}", lock_path.display()))?;
            if !appeared {
                return result;
            }
            // A concurrent first writer materialized the lock; retry cleanly under shared lock.
        }
        Err(format!("{}: persistent first-writer lock contention during read", lock_path.display()))
    }

    fn ensure_no_pending_commit(&self) -> Result<(), String> {
        let commit_path = self.parent.join(COMMIT_FILE);
        Self::ensure_not_symlink(&commit_path)?;
        if commit_path.exists() {
            return Err(format!(
                "{}: incomplete presentation transaction present; run recovery or retry write",
                commit_path.display()
            ));
        }
        Ok(())
    }

    fn recover_locked(&self) -> Result<bool, String> {
        self.check_owned_paths()?;
        let commit_path = self.parent.join(COMMIT_FILE);
        if !commit_path.exists() {
            return Ok(false);
        }
        let raw = fs::read(&commit_path).map_err(|e| format!("{}: {e}", commit_path.display()))?;
        let manifest: CommitManifest = serde_json::from_slice(&raw)
            .map_err(|e| format!("{}: corrupt commit manifest (preserved for inspection): {e}", commit_path.display()))?;
        let overlay_name = self.overlay_name()?;
        if manifest.overlay_name != overlay_name {
            return Err(format!(
                "{}: pending commit manifest belongs to overlay {:?}, not {:?}",
                commit_path.display(),
                manifest.overlay_name,
                overlay_name
            ));
        }
        let mut install_targets = std::collections::BTreeSet::new();
        let mut stage_names = std::collections::BTreeSet::new();
        for f in &manifest.files {
            if !self.is_owned_target(&f.target_name)? {
                return Err(format!("recovery refused unowned target {:?}", f.target_name));
            }
            let legacy_stage = format!(".stage-{}-{}", manifest.after_revision, f.target_name);
            let stage_prefix = format!(".stage-{}-", manifest.after_revision);
            let stage_suffix = format!("-{}", f.target_name);
            let valid_nonce_stage = f.stage_name.strip_prefix(&stage_prefix)
                .and_then(|s| s.strip_suffix(&stage_suffix))
                .is_some_and(|nonce| !nonce.is_empty() && nonce.bytes().all(|b| b.is_ascii_hexdigit()));
            if f.stage_name != legacy_stage && !valid_nonce_stage {
                return Err(format!(
                    "recovery refused mismatched stage {:?} for target {:?}",
                    f.stage_name, f.target_name
                ));
            }
            if !stage_names.insert(f.stage_name.as_str()) {
                return Err(format!("recovery refused duplicate stage {:?}", f.stage_name));
            }
            if !install_targets.insert(f.target_name.as_str()) {
                return Err(format!("recovery refused duplicate install target {:?}", f.target_name));
            }
            Self::ensure_not_symlink(&self.parent.join(&f.stage_name))?;
            Self::ensure_not_symlink(&self.parent.join(&f.target_name))?;
        }
        if !install_targets.contains(overlay_name.as_str()) {
            return Err(format!("recovery refused commit manifest missing overlay target {overlay_name:?}"));
        }
        let mut remove_set = std::collections::BTreeSet::new();
        for target in &manifest.remove_targets {
            if !self.is_owned_target(target)? {
                return Err(format!("recovery refused unowned removal target {target:?}"));
            }
            if target == &overlay_name {
                return Err(format!("recovery refused removal of overlay target {overlay_name:?}"));
            }
            if install_targets.contains(target.as_str()) {
                return Err(format!("recovery refused target {target:?} in both install and remove lists"));
            }
            if !remove_set.insert(target.as_str()) {
                return Err(format!("recovery refused duplicate removal target {target:?}"));
            }
            Self::ensure_not_symlink(&self.parent.join(target))?;
        }
        // Verify every file is either already installed with the expected digest
        // or still staged with the expected digest. Preserve manifest & stages
        // on any inconsistency so recovery never tears a committed transaction.
        let mut to_install = Vec::new();
        for f in &manifest.files {
            let src = self.parent.join(&f.stage_name);
            let dst = self.parent.join(&f.target_name);
            let dst_ok = read_regular_optional_bytes(&dst)?
                .is_some_and(|b| hex_sha1(&b) == f.sha1);
            if dst_ok {
                continue;
            }
            let src_ok = read_regular_optional_bytes(&src)?
                .is_some_and(|b| hex_sha1(&b) == f.sha1);
            if !src_ok {
                return Err(format!(
                    "recovery inconsistency for {} (stage {} missing or checksum mismatch); recovery state preserved",
                    f.target_name, f.stage_name
                ));
            }
            to_install.push((src, dst));
        }
        for (src, dst) in to_install {
            fs::rename(&src, &dst).map_err(|e| format!("recover {} -> {}: {e}", src.display(), dst.display()))?;
        }
        for target in &manifest.remove_targets {
            let dst = self.parent.join(target);
            match fs::remove_file(&dst) {
                Ok(()) => {}
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(format!("recover remove {}: {e}", dst.display())),
            }
        }
        sync_parent_dir(&self.parent).map_err(|e| e.to_string())?;
        // Remove only stages whose contents match this verified manifest.
        for f in &manifest.files {
            let src = self.parent.join(&f.stage_name);
            if read_regular_optional_bytes(&src)?.is_some_and(|b| hex_sha1(&b) == f.sha1) {
                match fs::remove_file(&src) {
                    Ok(()) => {}
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                    Err(e) => return Err(format!("recover cleanup {}: {e}", src.display())),
                }
            }
        }
        fs::remove_file(&commit_path).map_err(|e| format!("{}: {e}", commit_path.display()))?;
        sync_parent_dir(&self.parent).map_err(|e| e.to_string())?;
        Ok(true)
    }

    fn load_live(&self, expected_sha1: &str, placement: PlacementExpectation) -> Result<(Overlay, Vec<HypothesisRecord>, Vec<AssumptionProposal>, bool), String> {
        let (overlay, existed) = match Overlay::read_optional(&self.overlay_path)? {
            Some(ov) => {
                ov.check_image(expected_sha1, false)?;
                placement.check_overlay(&ov)?;
                (ov, true)
            }
            None => {
                let mut ov = Overlay::new(expected_sha1)?;
                ov.image_base = placement.expected_base();
                (ov, false)
            }
        };
        let hyps = read_hypotheses_optional(&self.hyp_path)?;
        let asms = read_assumptions_optional(&self.asm_path)?;
        Ok((overlay, hyps, asms, existed))
    }

    fn read_journal(&self) -> Result<Vec<JournalEntry>, String> {
        let path = self.parent.join(JOURNAL_FILE);
        Self::ensure_not_symlink(&path)?;
        if !path.exists() {
            return Ok(Vec::new());
        }
        let mut bytes = Vec::new();
        File::open(&path)
            .map_err(|e| format!("{}: {e}", path.display()))?
            .take(MAX_JOURNAL_BYTES as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if bytes.len() > MAX_JOURNAL_BYTES {
            return Err("presentation undo journal exceeds 32 MiB".into());
        }
        let text = std::str::from_utf8(&bytes).map_err(|e| e.to_string())?;
        let mut entries = Vec::new();
        for line in text.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            entries.push(serde_json::from_str(trimmed).map_err(|e| e.to_string())?);
        }
        Ok(entries)
    }

    fn publish_locked(
        &self,
        before_revision: u64,
        after_revision: u64,
        staged_items: Vec<(String, Vec<u8>)>,
        remove_targets: Vec<String>,
        fault: Option<CommitFault>,
    ) -> Result<(), String> {
        let overlay_name = self.overlay_name()?;
        let base_mode = target_file_mode(&self.overlay_path);
        let nonce = {
            let ns = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            format!("{:x}{:x}", std::process::id(), ns)
        };
        let mut files = Vec::with_capacity(staged_items.len());
        for (target_name, bytes) in staged_items {
            if !self.is_owned_target(&target_name)? {
                return Err(format!("refusing to stage unowned target {target_name:?}"));
            }
            let stage_name = format!(".stage-{after_revision}-{nonce}-{target_name}");
            let stage_path = self.parent.join(&stage_name);
            let mode = if target_name == JOURNAL_FILE {
                Some(0o600)
            } else {
                target_file_mode(&self.parent.join(&target_name)).or(base_mode)
            };
            write_synced_stage_file(&stage_path, &bytes, mode)?;
            files.push(StagedTarget {
                stage_name,
                target_name,
                sha1: hex_sha1(&bytes),
            });
        }
        sync_parent_dir(&self.parent).map_err(|e| e.to_string())?;
        if fault == Some(CommitFault::BeforeCommitPoint) {
            return Err("injected crash before commit point".into());
        }
        let manifest = CommitManifest {
            overlay_name,
            before_revision,
            after_revision,
            files: files.clone(),
            remove_targets: remove_targets.clone(),
        };
        let manifest_bytes = serde_json::to_vec(&manifest).map_err(|e| e.to_string())?;
        let commit_tmp = self.parent.join(format!(".stage-commit-{after_revision}-{nonce}"));
        write_synced_stage_file(&commit_tmp, &manifest_bytes, base_mode)?;
        let commit_path = self.parent.join(COMMIT_FILE);
        fs::rename(&commit_tmp, &commit_path).map_err(|e| format!("{}: {e}", commit_path.display()))?;
        sync_parent_dir(&self.parent).map_err(|e| e.to_string())?;
        // Single recoverable commit point is now durable on disk.
        if fault == Some(CommitFault::AfterCommitPoint) {
            return Err("injected crash after commit point".into());
        }
        for f in &files {
            let src = self.parent.join(&f.stage_name);
            let dst = self.parent.join(&f.target_name);
            fs::rename(&src, &dst).map_err(|e| format!("publish {} -> {}: {e}", src.display(), dst.display()))?;
        }
        for target in &remove_targets {
            let dst = self.parent.join(target);
            match fs::remove_file(&dst) {
                Ok(()) => {}
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(format!("remove {}: {e}", dst.display())),
            }
        }
        sync_parent_dir(&self.parent).map_err(|e| e.to_string())?;
        fs::remove_file(&commit_path).map_err(|e| format!("{}: {e}", commit_path.display()))?;
        sync_parent_dir(&self.parent).map_err(|e| e.to_string())?;
        Ok(())
    }
}

/// Read a consistent `(overlay, hypotheses)` pair under the exclusive lock,
/// recovering any committed transaction first and validating optional identity
/// and journal ownership.
pub fn read_consistent(
    overlay_path: &Path,
    expected_sha1: Option<&str>,
    expected_base: Option<u64>,
) -> Result<(Option<Overlay>, Vec<HypothesisRecord>), String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;
    let journal = store.read_journal()?;
    store.check_journal_owner(&journal)?;
    let ov = Overlay::read_optional(&store.overlay_path)?;
    if let (Some(o), Some(sha1)) = (&ov, expected_sha1) {
        o.check_image(sha1, false)?;
    }
    if let (Some(o), Some(base)) = (&ov, expected_base) {
        o.check_base(Some(base))?;
    }
    let hyps = read_hypotheses_optional(&store.hyp_path)?;
    Ok((ov, hyps))
}

/// Read a consistent `(overlay, hypotheses)` pair under the shared lock when
/// `.presentation.lock` exists (or via optimistic lock-absence recheck without
/// creating files/directories or replaying pending commits), validating optional
/// identity and journal ownership. Propagates filesystem metadata errors.
pub fn read_consistent_shared(
    overlay_path: &Path,
    expected_sha1: Option<&str>,
    expected_base: Option<u64>,
) -> Result<(Option<Overlay>, Vec<HypothesisRecord>), String> {
    read_consistent_shared_inner(overlay_path, expected_sha1, expected_base, true)
}

/// Read only the requested overlay JSON consistently under the shared lock
/// without parsing sibling `hypotheses.jsonl` or enforcing writer journal
/// ownership against a read-only sibling file (such as `--overlay other.json`
/// beside a managed `overlay.json`), while still refusing pending/torn commits,
/// symlinked store paths, and identity/base mismatches.
pub fn read_consistent_overlay_shared(
    overlay_path: &Path,
    expected_sha1: Option<&str>,
    expected_base: Option<u64>,
) -> Result<Option<Overlay>, String> {
    Ok(read_consistent_shared_inner(overlay_path, expected_sha1, expected_base, false)?.0)
}

fn read_consistent_shared_inner(
    overlay_path: &Path,
    expected_sha1: Option<&str>,
    expected_base: Option<u64>,
    load_hypotheses: bool,
) -> Result<(Option<Overlay>, Vec<HypothesisRecord>), String> {
    let store = StoreState::new(overlay_path)?;
    let _ = store.overlay_name()?;
    if !store.parent.try_exists().map_err(|e| format!("{}: {e}", store.parent.display()))? {
        return Ok((None, Vec::new()));
    }
    store.with_consistent_read_lock(|| {
        store.check_owned_paths()?;
        store.ensure_no_pending_commit()?;
        if load_hypotheses {
            let journal = store.read_journal()?;
            store.check_journal_owner(&journal)?;
        }
        let ov = Overlay::read_optional(&store.overlay_path)?;
        if let (Some(o), Some(sha1)) = (&ov, expected_sha1) {
            o.check_image(sha1, false)?;
        }
        if let (Some(o), Some(base)) = (&ov, expected_base) {
            o.check_base(Some(base))?;
        }
        let hyps = if load_hypotheses {
            read_hypotheses_optional(&store.hyp_path)?
        } else {
            Vec::new()
        };
        Ok((ov, hyps))
    })
}

/// Strictly read-only read of `(overlay, hypotheses)` without creating
/// directories, lock files, or replaying pending commits. Refuses if a pending
/// commit manifest exists.
pub fn read_consistent_readonly(overlay_path: &Path) -> Result<(Option<Overlay>, Vec<HypothesisRecord>), String> {
    read_consistent_shared(overlay_path, None, None)
}

/// Execute `f` with the verified `assumptions.jsonl` slice held under the
/// shared `.presentation.lock` (when present), checking journal owner, optional
/// image SHA-1/base binding, and absence of pending commits so callers can
/// atomically chain into `.workspace.build.lock` with a fixed lock order.
pub fn with_assumptions_checked_shared<T>(
    overlay_path: &Path,
    expected_sha1: Option<&str>,
    expected_base: Option<u64>,
    mut f: impl FnMut(&[ir_index::overlay::AssumptionProposal]) -> Result<T, String>,
) -> Result<T, String> {
    let store = StoreState::new(overlay_path)?;
    let _ = store.overlay_name()?;
    if !store.parent.try_exists().map_err(|e| format!("{}: {e}", store.parent.display()))? {
        return f(&[]);
    }
    store.with_consistent_read_lock(|| {
        store.check_owned_paths()?;
        store.ensure_no_pending_commit()?;
        let journal = store.read_journal()?;
        store.check_journal_owner(&journal)?;
        if let Some(ov) = Overlay::read_optional(&store.overlay_path)? {
            if let Some(sha1) = expected_sha1 {
                ov.check_image(sha1, false)?;
            }
            if let Some(base) = expected_base {
                ov.check_base(Some(base))?;
            }
        }
        let asms = read_assumptions_optional(&store.asm_path)?;
        f(&asms)
    })
}

/// Read `assumptions.jsonl` consistently under the shared `.presentation.lock`
/// when it exists (refusing pending commits and symlinks, without creating
/// directories or lock files).
pub fn read_assumptions_consistent_shared(
    overlay_path: &Path,
) -> Result<Vec<ir_index::overlay::AssumptionProposal>, String> {
    with_assumptions_checked_shared(overlay_path, None, None, |asms| Ok(asms.to_vec()))
}

/// Commit edits and return the newly persisted `(overlay, hypotheses)` snapshot
/// read under the same exclusive lock (no post-commit race window).
pub fn commit_returning_state(
    overlay_path: &Path,
    expected_sha1: &str,
    expected_base: Option<u64>,
    expected_revision: Option<Revision>,
    policy: ConflictPolicy,
    ops: &[EditOp],
) -> Result<(CommitResult, Option<Overlay>, Vec<HypothesisRecord>), String> {
    commit_returning_state_with_placement(
        overlay_path,
        expected_sha1,
        PlacementExpectation::from_optional_base(expected_base),
        expected_revision,
        policy,
        ops,
    )
}

/// Like [`commit_returning_state`], enforcing an explicit [`PlacementExpectation`]
/// (including [`PlacementExpectation::Unmapped`]) under the exclusive lock before publication.
pub fn commit_returning_state_with_placement(
    overlay_path: &Path,
    expected_sha1: &str,
    placement: PlacementExpectation,
    expected_revision: Option<Revision>,
    policy: ConflictPolicy,
    ops: &[EditOp],
) -> Result<(CommitResult, Option<Overlay>, Vec<HypothesisRecord>), String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;
    let (res, ov, hyps) = commit_locked(&store, expected_sha1, placement, expected_revision, policy, ops, None)?;
    Ok((res, ov, hyps))
}

/// Conflict-aware undo returning the newly persisted `(overlay, hypotheses)`
/// snapshot under the same exclusive lock.
pub fn undo_returning_state(
    overlay_path: &Path,
    expected_revision: Option<Revision>,
    expected_sha1: Option<&str>,
    expected_base: Option<u64>,
) -> Result<(Revision, Option<Overlay>, Vec<HypothesisRecord>), String> {
    undo_returning_state_with_placement(
        overlay_path,
        expected_revision,
        expected_sha1,
        PlacementExpectation::from_optional_base(expected_base),
    )
}

/// Like [`undo_returning_state`], enforcing an explicit [`PlacementExpectation`]
/// (including [`PlacementExpectation::Unmapped`]) under the exclusive lock before publication.
pub fn undo_returning_state_with_placement(
    overlay_path: &Path,
    expected_revision: Option<Revision>,
    expected_sha1: Option<&str>,
    placement: PlacementExpectation,
) -> Result<(Revision, Option<Overlay>, Vec<HypothesisRecord>), String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;
    // Preflight-validate hypotheses before publishing undo so a malformed
    // untouched sidecar never causes undo to commit and then return Err.
    let _ = read_hypotheses_optional(&store.hyp_path)?;
    let next = undo_locked(&store, expected_revision, expected_sha1, placement)?;
    let ov = Overlay::read_optional(&store.overlay_path)?;
    let hyps = read_hypotheses_optional(&store.hyp_path)?;
    Ok((next, ov, hyps))
}

/// Read `overlay.json` and its sibling `hypotheses.jsonl` together under one
/// shared-read lock (releasing the lock immediately before returning so callers
/// never hold workspace locks across analysis or solver work).
pub fn read_overlay_and_hypotheses(
    overlay_path: &Path,
) -> Result<(Overlay, Vec<HypothesisRecord>), String> {
    let store = StoreState::new(overlay_path)?;
    store.with_consistent_read_lock(|| {
        store.check_owned_paths()?;
        store.ensure_no_pending_commit()?;
        let overlay = Overlay::read(&store.overlay_path)?;
        let hypotheses = read_hypotheses_optional(&store.hyp_path)?;
        Ok((overlay, hypotheses))
    })
}

/// Recover any incomplete transaction from a prior crash under exclusive lock.
pub fn recover(overlay_path: &Path) -> Result<bool, String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()
}

/// Read the current durable revision from disk without mutating any store.
pub fn current_revision(overlay_path: &Path) -> Result<Revision, String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;
    match Overlay::read_optional(&store.overlay_path)? {
        Some(ov) => Ok(Revision(ov.revision)),
        None => Ok(Revision(0)),
    }
}

/// Preview proposed edits deterministically without modifying disk state.
pub fn preview(
    overlay_path: &Path,
    expected_sha1: &str,
    expected_base: Option<u64>,
    expected_revision: Option<Revision>,
    policy: ConflictPolicy,
    ops: &[EditOp],
) -> Result<PreviewReport, String> {
    preview_with_placement(
        overlay_path,
        expected_sha1,
        PlacementExpectation::from_optional_base(expected_base),
        expected_revision,
        policy,
        ops,
    )
}

/// Like [`preview`], enforcing an explicit [`PlacementExpectation`]
/// (including [`PlacementExpectation::Unmapped`]) under the read lock.
pub fn preview_with_placement(
    overlay_path: &Path,
    expected_sha1: &str,
    placement: PlacementExpectation,
    expected_revision: Option<Revision>,
    policy: ConflictPolicy,
    ops: &[EditOp],
) -> Result<PreviewReport, String> {
    let store = StoreState::new(overlay_path)?;
    let _ = store.overlay_name()?;
    if !store.parent.try_exists().map_err(|e| format!("{}: {e}", store.parent.display()))? {
        let mut overlay = Overlay::new(expected_sha1)?;
        overlay.image_base = placement.expected_base();
        let mut hyps = Vec::new();
        let mut asms = Vec::new();
        if let Some(want) = expected_revision
            && want != Revision(0)
        {
            return Err(format!(
                "stale presentation revision: expected {}, disk has 0",
                want.get()
            ));
        }
        let (_, _, _, report) = apply_ops(&mut overlay, &mut hyps, &mut asms, false, policy, ops)?;
        placement.check_overlay(&overlay)?;
        overlay.canonicalize()?;
        return Ok(report);
    }
    store.with_consistent_read_lock(|| {
        store.check_owned_paths()?;
        store.ensure_no_pending_commit()?;
        let journal = store.read_journal()?;
        store.check_journal_owner(&journal)?;
        let (mut overlay, mut hyps, mut asms, existed) = store.load_live(expected_sha1, placement)?;
        if let Some(want) = expected_revision
            && Revision(overlay.revision) != want
        {
            return Err(format!(
                "stale presentation revision: expected {}, disk has {}",
                want.get(),
                overlay.revision
            ));
        }
        let (_, _, _, report) = apply_ops(&mut overlay, &mut hyps, &mut asms, existed, policy, ops)?;
        placement.check_overlay(&overlay)?;
        overlay.canonicalize()?;
        Ok(report)
    })
}

/// Atomically apply typed edits under exclusive lock with revision recheck,
/// single recoverable commit point, parent-dir fsync, and undo journal entry.
pub fn commit(
    overlay_path: &Path,
    expected_sha1: &str,
    expected_base: Option<u64>,
    expected_revision: Option<Revision>,
    policy: ConflictPolicy,
    ops: &[EditOp],
) -> Result<CommitResult, String> {
    commit_with_fault(overlay_path, expected_sha1, expected_base, expected_revision, policy, ops, None)
}

/// Like [`commit`], with optional fault injection for crash-recovery tests.
pub fn commit_with_fault(
    overlay_path: &Path,
    expected_sha1: &str,
    expected_base: Option<u64>,
    expected_revision: Option<Revision>,
    policy: ConflictPolicy,
    ops: &[EditOp],
    fault: Option<CommitFault>,
) -> Result<CommitResult, String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;
    let placement = PlacementExpectation::from_optional_base(expected_base);
    let (res, _, _) = commit_locked(&store, expected_sha1, placement, expected_revision, policy, ops, fault)?;
    Ok(res)
}

#[allow(clippy::too_many_arguments)]
fn commit_locked(
    store: &StoreState,
    expected_sha1: &str,
    placement: PlacementExpectation,
    expected_revision: Option<Revision>,
    policy: ConflictPolicy,
    ops: &[EditOp],
    fault: Option<CommitFault>,
) -> Result<(CommitResult, Option<Overlay>, Vec<HypothesisRecord>), String> {
    let overlay_name = store.overlay_name()?;
    let hyp_name = "hypotheses.jsonl".to_owned();
    let asm_name = "assumptions.jsonl".to_owned();

    let (mut overlay, mut hyps, mut asms, overlay_existed) = store.load_live(expected_sha1, placement)?;
    let mut journal = store.read_journal()?;
    store.check_journal_owner(&journal)?;
    let before_rev = Revision(overlay.revision);
    if let Some(want) = expected_revision
        && before_rev != want
    {
        return Err(format!(
            "stale presentation revision: expected {}, disk has {}",
            want.get(),
            before_rev.get()
        ));
    }

    let before_overlay_bytes = if overlay_existed {
        Some(fs::read(&store.overlay_path).map_err(|e| e.to_string())?)
    } else {
        None
    };
    let before_hyp_bytes = read_optional_bytes(&store.hyp_path)?;
    let before_asm_bytes = read_optional_bytes(&store.asm_path)?;

    let (ov_changed, hyp_changed, asm_changed, mut report) =
        apply_ops(&mut overlay, &mut hyps, &mut asms, overlay_existed, policy, ops)?;
    placement.check_overlay(&overlay)?;
    if !ov_changed && !hyp_changed && !asm_changed {
        let ov_out = if overlay_existed { Some(overlay) } else { None };
        return Ok((
            CommitResult {
                revision: before_rev,
                changed: false,
                preview: report,
            },
            ov_out,
            hyps,
        ));
    }

    let next_rev = before_rev.next()?;
    overlay.revision = next_rev.get();
    overlay.canonicalize()?;
    report.next_revision = next_rev;

    let mut staged = Vec::new();
    let mut before_snaps = Vec::new();
    let mut after_sha1 = BTreeMap::new();

    // Always bump overlay.json revision so every committed transaction advances the durable revision.
    let overlay_bytes = encode_overlay(&overlay)?;
    after_sha1.insert(overlay_name.clone(), hex_sha1(&overlay_bytes));
    before_snaps.push(snapshot_entry(&overlay_name, before_overlay_bytes.as_deref()));
    staged.push((overlay_name, overlay_bytes));

    if hyp_changed {
        hyps.sort_by(|a, b| a.id.cmp(&b.id));
        if hyps.windows(2).any(|w| w[0].id == w[1].id) {
            return Err("duplicate hypothesis id in transaction".into());
        }
        let bytes = encode_jsonl(&hyps, "hypotheses")?;
        after_sha1.insert(hyp_name.clone(), hex_sha1(&bytes));
        before_snaps.push(snapshot_entry(&hyp_name, before_hyp_bytes.as_deref()));
        staged.push((hyp_name, bytes));
    }

    if asm_changed {
        asms.sort_by(|a, b| a.id.cmp(&b.id));
        if asms.windows(2).any(|w| w[0].id == w[1].id) {
            return Err("duplicate assumption id in transaction".into());
        }
        let bytes = encode_jsonl(&asms, "assumptions")?;
        after_sha1.insert(asm_name.clone(), hex_sha1(&bytes));
        before_snaps.push(snapshot_entry(&asm_name, before_asm_bytes.as_deref()));
        staged.push((asm_name, bytes));
    }

    journal.push(JournalEntry {
        overlay_name: store.overlay_name()?,
        image_sha1: overlay.image_sha1.clone(),
        image_base: overlay.image_base,
        before_revision: before_rev.get(),
        after_revision: next_rev.get(),
        before: before_snaps,
        after_sha1,
    });
    let journal_bytes = encode_journal(&journal)?;
    staged.push((JOURNAL_FILE.to_owned(), journal_bytes));

    store.publish_locked(before_rev.get(), next_rev.get(), staged, Vec::new(), fault)?;
    Ok((
        CommitResult {
            revision: next_rev,
            changed: true,
            preview: report,
        },
        Some(overlay),
        hyps,
    ))
}

/// Conflict-aware undo of the latest committed transaction.
/// Refuses cleanly if any store touched by that transaction changed afterward.
pub fn undo(overlay_path: &Path, expected_revision: Option<Revision>) -> Result<Revision, String> {
    undo_checked(overlay_path, expected_revision, None, None)
}

/// Like [`undo`], additionally verifying the overlay belongs to the expected
/// image digest and base before publishing or returning success.
pub fn undo_checked(
    overlay_path: &Path,
    expected_revision: Option<Revision>,
    expected_sha1: Option<&str>,
    expected_base: Option<u64>,
) -> Result<Revision, String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;
    undo_locked(
        &store,
        expected_revision,
        expected_sha1,
        PlacementExpectation::from_optional_base(expected_base),
    )
}

fn undo_locked(
    store: &StoreState,
    expected_revision: Option<Revision>,
    expected_sha1: Option<&str>,
    placement: PlacementExpectation,
) -> Result<Revision, String> {
    let overlay_name = store.overlay_name()?;
    let mut journal = store.read_journal()?;
    store.check_journal_owner(&journal)?;
    let Some(entry) = journal.pop() else {
        return Err("no presentation transaction to undo".into());
    };
    if entry.overlay_name != overlay_name {
        return Err(format!(
            "cannot undo: journal entry belongs to overlay {:?}, not {:?}",
            entry.overlay_name, overlay_name
        ));
    }
    let live_overlay = Overlay::read_optional(&store.overlay_path)?;
    if let (Some(ov), Some(sha1)) = (&live_overlay, expected_sha1) {
        ov.check_image(sha1, false)?;
    }
    if let Some(ov) = &live_overlay {
        placement.check_overlay(ov)?;
    }
    if placement == PlacementExpectation::Unmapped && entry.image_base.is_some() {
        return Err("overlay image_base is set for an unmapped index placement".into());
    }
    if let Some(sha1) = expected_sha1
        && !entry.image_sha1.eq_ignore_ascii_case(sha1)
    {
        return Err("cannot undo: journal entry image_sha1 does not match bound image".into());
    }
    let live_rev = live_overlay.as_ref().map_or(Revision(0), |ov| Revision(ov.revision));
    if let Some(want) = expected_revision
        && live_rev != want
    {
        return Err(format!(
            "stale presentation revision: expected {}, disk has {}",
            want.get(),
            live_rev.get()
        ));
    }
    if live_rev.get() != entry.after_revision {
        return Err(format!(
            "cannot undo revision {}: current revision is {} (intervening edit occurred)",
            entry.after_revision,
            live_rev.get()
        ));
    }
    for (name, want_sha1) in &entry.after_sha1 {
        if !store.is_owned_target(name)? {
            return Err(format!("undo refused unowned target {name:?}"));
        }
        let path = store.parent.join(name);
        StoreState::ensure_not_symlink(&path)?;
        let live_bytes = fs::read(&path).map_err(|e| format!("undo conflict checking {}: {e}", path.display()))?;
        if hex_sha1(&live_bytes) != *want_sha1 {
            return Err(format!(
                "cannot undo revision {}: {name} was modified externally",
                entry.after_revision
            ));
        }
    }

    let next_rev = live_rev.next()?;
    let mut staged = Vec::new();
    let mut remove_targets = Vec::new();
    for snap in &entry.before {
        if !store.is_owned_target(&snap.name)? {
            return Err(format!("undo refused unowned snapshot target {:?}", snap.name));
        }
        if !snap.existed {
            if snap.name == overlay_name {
                // Keep overlay.json present with a strictly monotonic revision and
                // preserve its bound image_base so placement checks remain enforced.
                let live = live_overlay.as_ref().ok_or("missing live overlay during undo")?;
                let mut empty = Overlay::new(&live.image_sha1)?;
                empty.image_base = live.image_base.or(entry.image_base);
                empty.revision = next_rev.get();
                staged.push((overlay_name.clone(), encode_overlay(&empty)?));
            } else {
                remove_targets.push(snap.name.clone());
            }
            continue;
        }
        let mut bytes = decode_hex(&snap.bytes)?;
        if snap.name == overlay_name {
            let mut restored: Overlay = serde_json::from_slice(&bytes).map_err(|e| e.to_string())?;
            if let Some(sha1) = expected_sha1 {
                restored.check_image(sha1, false)?;
            }
            placement.check_overlay(&restored)?;
            restored.revision = next_rev.get();
            restored.canonicalize()?;
            bytes = encode_overlay(&restored)?;
            // Only re-anchor the predecessor journal entry when the restored
            // snapshot still matches what that predecessor actually wrote;
            // never legitimize an intervening external edit between commits.
            if let Some(prev) = journal.last_mut()
                && prev.overlay_name == overlay_name
                && prev.after_sha1.get(&overlay_name).is_some_and(|want| *want == snap.sha1)
            {
                prev.after_revision = next_rev.get();
                prev.after_sha1.insert(overlay_name.clone(), hex_sha1(&bytes));
            }
        }
        staged.push((snap.name.clone(), bytes));
    }
    staged.push((JOURNAL_FILE.to_owned(), encode_journal(&journal)?));
    store.publish_locked(live_rev.get(), next_rev.get(), staged, remove_targets, None)?;
    Ok(next_rev)
}

/// Summary of the durable presentation stores in a workspace directory.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WorkspaceStatus {
    pub overlay_exists: bool,
    pub revision: Revision,
    pub overlay_version: Option<u32>,
    pub image_sha1: Option<String>,
    pub image_base: Option<u64>,
    pub hypothesis_count: usize,
    pub assumption_count: usize,
    pub undo_depth: usize,
}

/// Read a consistent snapshot of the durable presentation store status without
/// modifying any files on disk.
pub fn status(overlay_path: &Path) -> Result<WorkspaceStatus, String> {
    let store = StoreState::new(overlay_path)?;
    let _ = store.overlay_name()?;
    if !store.parent.try_exists().map_err(|e| format!("{}: {e}", store.parent.display()))? {
        return Ok(WorkspaceStatus {
            overlay_exists: false,
            revision: Revision(0),
            overlay_version: None,
            image_sha1: None,
            image_base: None,
            hypothesis_count: 0,
            assumption_count: 0,
            undo_depth: 0,
        });
    }
    store.with_consistent_read_lock(|| {
        store.check_owned_paths()?;
        store.ensure_no_pending_commit()?;
        let journal = store.read_journal()?;
        store.check_journal_owner(&journal)?;
        let ov = Overlay::read_optional(&store.overlay_path)?;
        let hyps = read_hypotheses_optional(&store.hyp_path)?;
        let asms = read_assumptions_optional(&store.asm_path)?;
        let undo_depth = journal.len();
        Ok(WorkspaceStatus {
            overlay_exists: ov.is_some(),
            revision: ov.as_ref().map_or(Revision(0), |o| Revision(o.revision)),
            overlay_version: ov.as_ref().map(|o| o.overlay_version),
            image_sha1: ov.as_ref().map(|o| o.image_sha1.clone()),
            image_base: ov.as_ref().and_then(|o| o.image_base),
            hypothesis_count: hyps.len(),
            assumption_count: asms.len(),
            undo_depth,
        })
    })
}

/// Atomically migrate an `Overlay v1` file to `Overlay v2` and move embedded
/// hypotheses into `hypotheses.jsonl` under the exclusive workspace lock via
/// the single recoverable commit point. Idempotent when already `v2`.
pub fn migrate_v1_to_v2(overlay_path: &Path) -> Result<(usize, Revision), String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;
    let journal = store.read_journal()?;
    if !journal.is_empty() {
        store.check_journal_owner(&journal)?;
    }

    StoreState::ensure_not_symlink(&store.overlay_path)?;
    let mut raw = Vec::new();
    File::open(&store.overlay_path)
        .map_err(|e| format!("{}: {e}", store.overlay_path.display()))?
        .take(MAX_OVERLAY_BYTES as u64 + 1)
        .read_to_end(&mut raw)
        .map_err(|e| format!("{}: {e}", store.overlay_path.display()))?;
    if raw.len() > MAX_OVERLAY_BYTES {
        return Err("overlay exceeds 16 MiB".into());
    }
    let (mut overlay, migrated_hyps) = ir_index::overlay::migrate_v1_to_v2(&raw)?;
    let probe: serde_json::Value = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
    let already_v2 = probe.get("overlay_version").and_then(serde_json::Value::as_u64)
        == Some(u64::from(ir_index::overlay::OVERLAY_VERSION));
    if already_v2 {
        return Ok((0, Revision(overlay.revision)));
    }
    if !journal.is_empty() {
        return Err("cannot migrate Overlay v1 over a non-empty v2 undo journal".into());
    }

    let before_rev = Revision(0);
    let next_rev = Revision(overlay.revision.max(1));
    overlay.revision = next_rev.get();
    overlay.canonicalize()?;

    let overlay_name = store.overlay_name()?;
    let hyp_name = "hypotheses.jsonl".to_owned();
    let mut staged = Vec::new();
    let overlay_bytes = encode_overlay(&overlay)?;
    staged.push((overlay_name, overlay_bytes));

    let mut added_count = 0usize;
    if !migrated_hyps.is_empty() {
        let mut hyps = read_hypotheses_optional(&store.hyp_path)?;
        let by_id: BTreeMap<String, HypothesisRecord> =
            hyps.iter().map(|h| (h.id.clone(), h.clone())).collect();
        for rec in migrated_hyps {
            if let Some(existing) = by_id.get(&rec.id) {
                if existing != &rec {
                    return Err(format!(
                        "migration conflict: hypothesis {:?} already exists in hypotheses.jsonl with a different claim",
                        rec.id
                    ));
                }
                continue;
            }
            hyps.push(rec);
            added_count += 1;
        }
        hyps.sort_by(|a, b| a.id.cmp(&b.id));
        hyps.dedup_by(|a, b| a.id == b.id);
        let hyp_bytes = encode_jsonl(&hyps, "hypotheses")?;
        staged.push((hyp_name, hyp_bytes));
    }

    store.publish_locked(before_rev.get(), next_rev.get(), staged, Vec::new(), None)?;
    Ok((added_count, next_rev))
}

fn apply_ops(
    overlay: &mut Overlay,
    hyps: &mut Vec<HypothesisRecord>,
    asms: &mut Vec<AssumptionProposal>,
    overlay_existed: bool,
    policy: ConflictPolicy,
    ops: &[EditOp],
) -> Result<(bool, bool, bool, PreviewReport), String> {
    let base_revision = Revision(overlay.revision);
    let mut report = PreviewReport {
        base_revision,
        next_revision: base_revision,
        policy,
        ..Default::default()
    };
    let mut ov_changed = false;
    let mut hyp_changed = false;
    let mut asm_changed = false;

    let mut hyp_map: BTreeMap<String, HypothesisRecord> =
        std::mem::take(hyps).into_iter().map(|h| (h.id.clone(), h)).collect();
    let mut asm_map: BTreeMap<String, AssumptionProposal> =
        std::mem::take(asms).into_iter().map(|a| (a.id.clone(), a)).collect();

    for op in ops {
        match op {
            EditOp::SetImageBase { base } => {
                if let Some(existing) = overlay.image_base && existing != *base {
                    let msg = format!("image_base conflict: existing {existing:#x}, incoming {base:#x}");
                    report.conflicts.push(msg.clone());
                    match policy {
                        ConflictPolicy::Fail => return Err(msg),
                        ConflictPolicy::Skip | ConflictPolicy::Merge => {
                            report.skipped.push("image_base".into());
                            continue;
                        }
                        ConflictPolicy::Replace => {}
                    }
                }
                if overlay.image_base != Some(*base) || !overlay_existed {
                    overlay.image_base = Some(*base);
                    ov_changed = true;
                    report.applied.push("image_base".into());
                }
            }
            EditOp::SetFunction { key, name, comment, return_hint, param_names, param_types, locals } => {
                let mut note = overlay.functions.get(key).cloned().unwrap_or_default();
                let mut changed = false;
                merge_stamped(format!("fn:{key}.name"), &mut note.name, name, policy, &mut report, &mut changed)?;
                merge_stamped(format!("fn:{key}.comment"), &mut note.comment, comment, policy, &mut report, &mut changed)?;
                merge_stamped(format!("fn:{key}.return_hint"), &mut note.return_hint, return_hint, policy, &mut report, &mut changed)?;
                for (reg, val) in param_names {
                    merge_map_stamped(format!("fn:{key}.param_name:{reg}"), &mut note.param_names, reg, val, policy, &mut report, &mut changed)?;
                }
                for (reg, val) in param_types {
                    merge_map_stamped(format!("fn:{key}.param_type:{reg}"), &mut note.param_types, reg, val, policy, &mut report, &mut changed)?;
                }
                for incoming in locals {
                    if let Some(pos) = note.locals.iter().position(|l| l.anchor == incoming.anchor && l.body_id == incoming.body_id) {
                        if note.locals[pos] != *incoming {
                            let anchor_label = match &incoming.anchor {
                                ir_index::overlay::LocalAnchor::Frame(f) => format!(
                                    "frame[entry_sp{}:bv{}]",
                                    ir_index::display::Offset(f.entry_sp_offset.into()),
                                    f.width_bits
                                ),
                                ir_index::overlay::LocalAnchor::AbiParam(p) => format!("abi[{}]", p.reg),
                                ir_index::overlay::LocalAnchor::MachineOrigin(o) => format!(
                                    "origin[{:#x}/ctx{}@{}.{}.{}:bv{}]",
                                    o.window_pc, o.window_ctx, o.local_site, o.phase, o.op_ordinal, o.width_bits
                                ),
                            };
                            let msg = format!("fn:{key}.local:{anchor_label} conflict");
                            report.conflicts.push(msg.clone());
                            match policy {
                                ConflictPolicy::Fail => return Err(msg),
                                ConflictPolicy::Skip | ConflictPolicy::Merge => report.skipped.push(format!("fn:{key}.local")),
                                ConflictPolicy::Replace => {
                                    note.locals[pos] = incoming.clone();
                                    changed = true;
                                    report.applied.push(format!("fn:{key}.local"));
                                }
                            }
                        }
                    } else {
                        note.locals.push(incoming.clone());
                        changed = true;
                        report.applied.push(format!("fn:{key}.local"));
                    }
                }
                if changed {
                    overlay.functions.insert(key.clone(), note);
                    ov_changed = true;
                }
            }
            EditOp::DeleteFunction { key } => {
                if overlay.functions.remove(key).is_some() {
                    ov_changed = true;
                    report.applied.push(format!("delete fn:{key}"));
                }
            }
            EditOp::SetGlobal { key, name, type_hint, comment } => {
                let mut note = overlay.globals.get(key).cloned().unwrap_or_default();
                let mut changed = false;
                merge_stamped(format!("global:{key}.name"), &mut note.name, name, policy, &mut report, &mut changed)?;
                merge_stamped(format!("global:{key}.type_hint"), &mut note.type_hint, type_hint, policy, &mut report, &mut changed)?;
                merge_stamped(format!("global:{key}.comment"), &mut note.comment, comment, policy, &mut report, &mut changed)?;
                if changed {
                    overlay.globals.insert(key.clone(), note);
                    ov_changed = true;
                }
            }
            EditOp::DeleteGlobal { key } => {
                if overlay.globals.remove(key).is_some() {
                    ov_changed = true;
                    report.applied.push(format!("delete global:{key}"));
                }
            }
            EditOp::SetStruct { name, def } => {
                if let Some(existing) = overlay.structs.get(name) {
                    if existing != def {
                        let msg = format!("struct:{name} layout conflict");
                        report.conflicts.push(msg.clone());
                        match policy {
                            ConflictPolicy::Fail => return Err(msg),
                            ConflictPolicy::Skip | ConflictPolicy::Merge => {
                                report.skipped.push(format!("struct:{name}"));
                                continue;
                            }
                            ConflictPolicy::Replace => {}
                        }
                    } else {
                        continue;
                    }
                }
                overlay.structs.insert(name.clone(), def.clone());
                ov_changed = true;
                report.applied.push(format!("struct:{name}"));
            }
            EditOp::DeleteStruct { name } => {
                if overlay.structs.remove(name).is_some() {
                    ov_changed = true;
                    report.applied.push(format!("delete struct:{name}"));
                }
            }
            EditOp::SetEnum { name, def } => {
                if let Some(existing) = overlay.enums.get(name) {
                    if existing != def {
                        let msg = format!("enum:{name} conflict");
                        report.conflicts.push(msg.clone());
                        match policy {
                            ConflictPolicy::Fail => return Err(msg),
                            ConflictPolicy::Skip | ConflictPolicy::Merge => {
                                report.skipped.push(format!("enum:{name}"));
                                continue;
                            }
                            ConflictPolicy::Replace => {}
                        }
                    } else {
                        continue;
                    }
                }
                overlay.enums.insert(name.clone(), def.clone());
                ov_changed = true;
                report.applied.push(format!("enum:{name}"));
            }
            EditOp::DeleteEnum { name } => {
                if overlay.enums.remove(name).is_some() {
                    ov_changed = true;
                    report.applied.push(format!("delete enum:{name}"));
                }
            }
            EditOp::SetSiteNote { key, note } => {
                let mut cur = overlay.site_notes.get(key).cloned().unwrap_or_default();
                let mut changed = false;
                merge_stamped(format!("site:{key}.comment"), &mut cur.comment, &note.comment, policy, &mut report, &mut changed)?;
                let incoming_eval = (
                    note.decoded_string.as_ref(),
                    note.decoded_utf16le.as_ref(),
                    note.evaluated_bytes_hex.as_ref(),
                    note.evaluated_provenance,
                );
                let has_incoming_eval = incoming_eval.0.is_some()
                    || incoming_eval.1.is_some()
                    || incoming_eval.2.is_some()
                    || incoming_eval.3.is_some();
                if has_incoming_eval {
                    let cur_eval = (
                        cur.decoded_string.as_ref(),
                        cur.decoded_utf16le.as_ref(),
                        cur.evaluated_bytes_hex.as_ref(),
                        cur.evaluated_provenance,
                    );
                    let has_cur_eval = cur_eval.0.is_some()
                        || cur_eval.1.is_some()
                        || cur_eval.2.is_some()
                        || cur_eval.3.is_some();
                    if !has_cur_eval {
                        cur.decoded_string.clone_from(&note.decoded_string);
                        cur.decoded_utf16le.clone_from(&note.decoded_utf16le);
                        cur.evaluated_bytes_hex.clone_from(&note.evaluated_bytes_hex);
                        cur.evaluated_provenance = note.evaluated_provenance;
                        changed = true;
                    } else if cur_eval != incoming_eval {
                        let label = format!("site:{key}.evaluated");
                        let msg = format!("{label} conflict");
                        report.conflicts.push(msg.clone());
                        match policy {
                            ConflictPolicy::Fail => return Err(msg),
                            ConflictPolicy::Skip | ConflictPolicy::Merge => report.skipped.push(label),
                            ConflictPolicy::Replace => {
                                cur.decoded_string.clone_from(&note.decoded_string);
                                cur.decoded_utf16le.clone_from(&note.decoded_utf16le);
                                cur.evaluated_bytes_hex.clone_from(&note.evaluated_bytes_hex);
                                cur.evaluated_provenance = note.evaluated_provenance;
                                changed = true;
                            }
                        }
                    }
                }
                if changed {
                    overlay.site_notes.insert(key.clone(), cur);
                    ov_changed = true;
                    report.applied.push(format!("site:{key}"));
                }
            }
            EditOp::DeleteSiteNote { key } => {
                if overlay.site_notes.remove(key).is_some() {
                    ov_changed = true;
                    report.applied.push(format!("delete site:{key}"));
                }
            }
            EditOp::UpsertHypothesis { record } => {
                record.validate()?;
                if let Some(existing) = hyp_map.get(&record.id) {
                    if existing == record {
                        continue;
                    }
                    let msg = format!("hypothesis:{} conflict", record.id);
                    report.conflicts.push(msg.clone());
                    match policy {
                        ConflictPolicy::Fail => return Err(msg),
                        ConflictPolicy::Skip | ConflictPolicy::Merge => {
                            report.skipped.push(format!("hypothesis:{}", record.id));
                            continue;
                        }
                        ConflictPolicy::Replace => {}
                    }
                }
                report.applied.push(format!("hypothesis:{}", record.id));
                hyp_map.insert(record.id.clone(), record.clone());
                hyp_changed = true;
            }
            EditOp::DeleteHypothesis { id } => {
                if hyp_map.remove(id).is_some() {
                    hyp_changed = true;
                    report.applied.push(format!("delete hypothesis:{id}"));
                }
            }
            EditOp::UpsertAssumption { proposal } => {
                proposal.validate()?;
                if let Some(existing) = asm_map.get(&proposal.id) {
                    if existing == proposal {
                        continue;
                    }
                    let msg = format!("assumption:{} conflict", proposal.id);
                    report.conflicts.push(msg.clone());
                    match policy {
                        ConflictPolicy::Fail => return Err(msg),
                        ConflictPolicy::Skip | ConflictPolicy::Merge => {
                            report.skipped.push(format!("assumption:{}", proposal.id));
                            continue;
                        }
                        ConflictPolicy::Replace => {}
                    }
                }
                report.applied.push(format!("assumption:{}", proposal.id));
                asm_map.insert(proposal.id.clone(), proposal.clone());
                asm_changed = true;
            }
            EditOp::DeleteAssumption { id } => {
                if asm_map.remove(id).is_some() {
                    asm_changed = true;
                    report.applied.push(format!("delete assumption:{id}"));
                }
            }
        }
    }

    *hyps = hyp_map.into_values().collect();
    *asms = asm_map.into_values().collect();
    report.overlay_changed = ov_changed;
    report.hypotheses_changed = hyp_changed;
    report.assumptions_changed = asm_changed;
    if ov_changed || hyp_changed || asm_changed {
        report.next_revision = base_revision.next()?;
    }
    Ok((ov_changed, hyp_changed, asm_changed, report))
}

fn merge_stamped<T: Clone + Eq>(
    label: String,
    slot: &mut Option<Stamped<T>>,
    incoming: &Option<Stamped<T>>,
    policy: ConflictPolicy,
    report: &mut PreviewReport,
    changed: &mut bool,
) -> Result<(), String> {
    let Some(incoming) = incoming else { return Ok(()); };
    match slot {
        None => {
            *slot = Some(incoming.clone());
            *changed = true;
            report.applied.push(label);
        }
        Some(existing) if existing == incoming => {}
        Some(_) => {
            let msg = format!("{label} conflict");
            report.conflicts.push(msg.clone());
            match policy {
                ConflictPolicy::Fail => return Err(msg),
                ConflictPolicy::Skip | ConflictPolicy::Merge => report.skipped.push(label),
                ConflictPolicy::Replace => {
                    *slot = Some(incoming.clone());
                    *changed = true;
                    report.applied.push(label);
                }
            }
        }
    }
    Ok(())
}

fn merge_map_stamped(
    label: String,
    map: &mut BTreeMap<String, Stamped<String>>,
    key: &str,
    incoming: &Stamped<String>,
    policy: ConflictPolicy,
    report: &mut PreviewReport,
    changed: &mut bool,
) -> Result<(), String> {
    match map.get(key) {
        None => {
            map.insert(key.to_owned(), incoming.clone());
            *changed = true;
            report.applied.push(label);
        }
        Some(existing) if existing == incoming => {}
        Some(_) => {
            let msg = format!("{label} conflict");
            report.conflicts.push(msg.clone());
            match policy {
                ConflictPolicy::Fail => return Err(msg),
                ConflictPolicy::Skip | ConflictPolicy::Merge => report.skipped.push(label),
                ConflictPolicy::Replace => {
                    map.insert(key.to_owned(), incoming.clone());
                    *changed = true;
                    report.applied.push(label);
                }
            }
        }
    }
    Ok(())
}

fn encode_overlay(overlay: &Overlay) -> Result<Vec<u8>, String> {
    let mut bytes = serde_json::to_vec_pretty(overlay).map_err(|e| e.to_string())?;
    bytes.push(b'\n');
    if bytes.len() > MAX_OVERLAY_BYTES {
        return Err("overlay exceeds 16 MiB".into());
    }
    Ok(bytes)
}

fn encode_journal(entries: &[JournalEntry]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    for entry in entries {
        serde_json::to_writer(&mut out, entry).map_err(|e| e.to_string())?;
        out.push(b'\n');
    }
    if out.len() > MAX_JOURNAL_BYTES {
        return Err("presentation undo journal exceeds 32 MiB".into());
    }
    Ok(out)
}

fn target_file_mode(path: &Path) -> Option<u32> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::symlink_metadata(path).ok().filter(|m| m.is_file()).map(|m| m.permissions().mode() & 0o777)
    }
    #[cfg(not(unix))]
    {
        let _ = path;
        None
    }
}

fn write_synced_stage_file(path: &Path, bytes: &[u8], mode: Option<u32>) -> Result<(), String> {
    StoreState::ensure_not_symlink(path)?;
    let mut opts = OpenOptions::new();
    opts.create_new(true).write(true);
    let target_mode = mode.unwrap_or(0o600);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(target_mode);
    }
    let mut file = opts
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        // Apply exact mode bits regardless of process umask.
        file.set_permissions(fs::Permissions::from_mode(target_mode))
            .map_err(|e| format!("{}: {e}", path.display()))?;
    }
    file.write_all(bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    file.sync_all().map_err(|e| format!("{}: {e}", path.display()))
}

fn read_regular_optional_bytes(path: &Path) -> Result<Option<Vec<u8>>, String> {
    StoreState::ensure_not_symlink(path)?;
    read_optional_bytes(path)
}

fn read_optional_bytes(path: &Path) -> Result<Option<Vec<u8>>, String> {
    match fs::read(path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

fn snapshot_entry(name: &str, bytes: Option<&[u8]>) -> StoreSnapshot {
    match bytes {
        Some(b) => StoreSnapshot {
            name: name.to_owned(),
            existed: true,
            sha1: hex_sha1(b),
            bytes: hex_encode(b),
        },
        None => StoreSnapshot {
            name: name.to_owned(),
            existed: false,
            sha1: String::new(),
            bytes: String::new(),
        },
    }
}

fn hex_sha1(bytes: &[u8]) -> String {
    hex_encode(&image_sha1(bytes))
}

fn hex_encode(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn decode_hex(text: &str) -> Result<Vec<u8>, String> {
    if !text.len().is_multiple_of(2) {
        return Err("corrupt undo journal hex length".into());
    }
    let mut out = Vec::with_capacity(text.len() / 2);
    for i in (0..text.len()).step_by(2) {
        let byte = u8::from_str_radix(&text[i..i + 2], 16)
            .map_err(|e| format!("corrupt undo journal hex byte: {e}"))?;
        out.push(byte);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_index::overlay::OverlayProvenance;

    fn temp_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "custom_ir_tx_{tag}_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos())
        ));
        fs::create_dir_all(&dir).expect("temp dir");
        dir
    }

    #[test]
    fn preview_stale_revision_merge_and_conflict_aware_undo() -> Result<(), String> {
        let dir = temp_dir("lifecycle");
        let ov_path = dir.join("overlay.json");
        let sha = "a".repeat(40);

        // Preview does not mutate disk.
        let op1 = EditOp::SetFunction {
            key: "0x100".into(),
            name: Some(Stamped::new("human_fn".into(), OverlayProvenance::Analyst)),
            comment: None,
            return_hint: None,
            param_names: BTreeMap::new(),
            param_types: BTreeMap::new(),
            locals: Vec::new(),
        };
        let p = preview(&ov_path, &sha, Some(0x1000), Some(Revision(0)), ConflictPolicy::Fail, std::slice::from_ref(&op1))?;
        assert!(p.overlay_changed && p.next_revision == Revision(1));
        assert!(!ov_path.exists());

        // Commit rev 1.
        let r1 = commit(&ov_path, &sha, Some(0x1000), Some(Revision(0)), ConflictPolicy::Fail, &[op1])?;
        assert_eq!(r1.revision, Revision(1));

        // Stale revision fails closed.
        assert!(commit(&ov_path, &sha, Some(0x1000), Some(Revision(0)), ConflictPolicy::Replace, &[]).is_err());

        // Merge preserves Analyst name provenance while filling vacant comment with Agent provenance.
        let op2 = EditOp::SetFunction {
            key: "0x100".into(),
            name: Some(Stamped::new("agent_guess".into(), OverlayProvenance::Agent)),
            comment: Some(Stamped::new("agent note".into(), OverlayProvenance::Agent)),
            return_hint: None,
            param_names: BTreeMap::new(),
            param_types: BTreeMap::new(),
            locals: Vec::new(),
        };
        assert!(commit(&ov_path, &sha, Some(0x1000), Some(Revision(1)), ConflictPolicy::Fail, std::slice::from_ref(&op2)).is_err());
        let r2 = commit(&ov_path, &sha, Some(0x1000), Some(Revision(1)), ConflictPolicy::Merge, &[op2])?;
        assert_eq!(r2.revision, Revision(2));
        assert_eq!(r2.preview.skipped.len(), 1);
        let ov = Overlay::read(&ov_path)?;
        let f = ov.functions.get("0x100").expect("fn");
        assert_eq!(f.name_str(), Some("human_fn"));
        assert_eq!(f.name.as_ref().map(|s| s.provenance), Some(OverlayProvenance::Analyst));
        assert_eq!(f.comment_str(), Some("agent note"));
        assert_eq!(f.comment.as_ref().map(|s| s.provenance), Some(OverlayProvenance::Agent));

        // External modification breaks conflict-aware undo cleanly.
        let mut tampered = fs::read(&ov_path).map_err(|e| e.to_string())?;
        tampered.push(b' ');
        fs::write(&ov_path, tampered).map_err(|e| e.to_string())?;
        assert!(undo(&ov_path, Some(Revision(2))).is_err());

        // Clean undo after restoring exact rev 2 bytes.
        let mut clean = ov;
        clean.write_replace_atomic(&ov_path)?;
        let rev3 = undo(&ov_path, Some(Revision(2)))?;
        assert_eq!(rev3, Revision(3));
        let restored = Overlay::read(&ov_path)?;
        assert_eq!(restored.revision, 3);
        assert_eq!(restored.functions["0x100"].name_str(), Some("human_fn"));
        assert!(restored.functions["0x100"].comment.is_none());

        // Undo rev 1 leaves overlay.json present at monotonic rev 4 (empty).
        let rev4 = undo(&ov_path, Some(Revision(3)))?;
        assert_eq!(rev4, Revision(4));
        let empty = Overlay::read(&ov_path)?;
        assert_eq!(empty.revision, 4);
        assert!(empty.functions.is_empty());

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn crash_recovery_before_and_after_commit_point() -> Result<(), String> {
        let dir = temp_dir("crash");
        let ov_path = dir.join("overlay.json");
        let hyp_path = hypotheses_path(&ov_path);
        let sha = "b".repeat(40);
        let hyp = HypothesisRecord {
            format_version: 1,
            id: "h1".into(),
            entry: "0x100".into(),
            entry_mode_unknown: false,
            kind: "non-null".into(),
            claim: serde_json::json!({"reg": "rdi"}),
            evidence_refs: Vec::new(),
            legacy_status: None,
            provenance: OverlayProvenance::ObservedHypothesis,
            notes: None,
        };
        let ops = vec![
            EditOp::SetFunction {
                key: "0x100".into(),
                name: Some(Stamped::new("f".into(), OverlayProvenance::Analyst)),
                comment: None,
                return_hint: None,
                param_names: BTreeMap::new(),
                param_types: BTreeMap::new(),
                locals: Vec::new(),
            },
            EditOp::UpsertHypothesis { record: hyp },
        ];

        // Crash BEFORE commit point: neither store published; recover cleans stage files.
        assert!(commit_with_fault(&ov_path, &sha, Some(0), Some(Revision(0)), ConflictPolicy::Fail, &ops, Some(CommitFault::BeforeCommitPoint)).is_err());
        assert!(!ov_path.exists() && !hyp_path.exists());
        recover(&ov_path)?;
        assert!(!ov_path.exists() && !hyp_path.exists());

        // Crash AFTER commit point: recover replays forward atomically to BOTH stores.
        assert!(commit_with_fault(&ov_path, &sha, Some(0), Some(Revision(0)), ConflictPolicy::Fail, &ops, Some(CommitFault::AfterCommitPoint)).is_err());
        assert!(!ov_path.exists() && !hyp_path.exists());
        assert!(recover(&ov_path)?);
        assert_eq!(Overlay::read(&ov_path)?.revision, 1);
        assert_eq!(read_hypotheses_optional(&hyp_path)?.len(), 1);

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn adversarial_partial_rename_recovery_and_corrupt_manifest() -> Result<(), String> {
        let dir = temp_dir("partial_recover");
        let ov_path = dir.join("overlay.json");
        let hyp_path = hypotheses_path(&ov_path);
        let sha = "c".repeat(40);
        let hyp = HypothesisRecord {
            format_version: 1,
            id: "hp1".into(),
            entry: "0x200".into(),
            entry_mode_unknown: false,
            kind: "non-null".into(),
            claim: serde_json::json!({"reg": "rsi"}),
            evidence_refs: Vec::new(),
            legacy_status: None,
            provenance: OverlayProvenance::ObservedHypothesis,
            notes: None,
        };
        let ops = vec![
            EditOp::SetImageBase { base: 0x1000 },
            EditOp::UpsertHypothesis { record: hyp },
        ];
        assert!(commit_with_fault(&ov_path, &sha, Some(0x1000), Some(Revision(0)), ConflictPolicy::Fail, &ops, Some(CommitFault::AfterCommitPoint)).is_err());
        let commit_path = dir.join(COMMIT_FILE);
        let manifest: CommitManifest = serde_json::from_slice(&fs::read(&commit_path).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        // Simulate crash AFTER renaming ONLY overlay.json, leaving hypotheses + journal staged.
        let ov_entry = manifest.files.iter().find(|f| f.target_name == "overlay.json").expect("overlay stage");
        fs::rename(dir.join(&ov_entry.stage_name), &ov_path).map_err(|e| e.to_string())?;
        assert!(ov_path.exists() && !hyp_path.exists());
        assert!(recover(&ov_path)?);
        assert_eq!(Overlay::read(&ov_path)?.revision, 1);
        assert_eq!(read_hypotheses_optional(&hyp_path)?.len(), 1);
        assert!(!commit_path.exists());

        // Corrupt commit manifest MUST fail closed and preserve itself.
        fs::write(&commit_path, b"{not json").map_err(|e| e.to_string())?;
        assert!(recover(&ov_path).is_err());
        assert!(commit_path.exists());
        fs::remove_file(&commit_path).map_err(|e| e.to_string())?;

        // Parseable manifest listing same target in install & remove MUST fail closed.
        let bad = CommitManifest {
            overlay_name: "overlay.json".into(),
            before_revision: 1,
            after_revision: 2,
            files: vec![StagedTarget {
                stage_name: ".stage-2-abc-overlay.json".into(),
                target_name: "overlay.json".into(),
                sha1: "0".repeat(40),
            }],
            remove_targets: vec!["overlay.json".into()],
        };
        fs::write(&commit_path, serde_json::to_vec(&bad).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
        assert!(recover(&ov_path).is_err());
        assert!(commit_path.exists());
        assert!(ov_path.exists());

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn adversarial_init_cross_overlay_and_external_edit_undo() -> Result<(), String> {
        let dir = temp_dir("cross_undo");
        let a = dir.join("a.json");
        let b = dir.join("b.json");
        let sha = "d".repeat(40);

        // Fresh overlay init with only SetImageBase creates revision 1.
        let init = commit(&a, &sha, Some(0x400000), Some(Revision(0)), ConflictPolicy::Fail, &[EditOp::SetImageBase { base: 0x400000 }])?;
        assert!(init.changed && init.revision == Revision(1));
        assert!(a.exists());
        assert_eq!(Overlay::read(&a)?.image_base, Some(0x400000));

        // Second overlay filename in same dir is rejected by journal owner check.
        assert!(commit(&b, &sha, Some(0x400000), Some(Revision(0)), ConflictPolicy::Fail, &[EditOp::SetImageBase { base: 0x400000 }]).is_err());
        assert!(undo(&b, Some(Revision(1))).is_err());
        assert!(status(&b).is_err());

        // Multi-step undo MUST NOT legitimize an external edit between commits A and B.
        let mut ext = Overlay::read(&a)?;
        ext.functions.insert("0x100".into(), ir_index::overlay::FunctionNote {
            name: Some(Stamped::new("external_edit".into(), OverlayProvenance::Analyst)),
            ..Default::default()
        });
        ext.write_replace_atomic(&a)?;
        let op_b = EditOp::SetGlobal {
            key: "0x5000".into(),
            name: Some(Stamped::new("g".into(), OverlayProvenance::Analyst)),
            type_hint: None,
            comment: None,
        };
        let r2 = commit(&a, &sha, Some(0x400000), Some(Revision(1)), ConflictPolicy::Fail, &[op_b])?;
        assert_eq!(r2.revision, Revision(2));
        let r3 = undo(&a, Some(Revision(2)))?;
        assert_eq!(r3, Revision(3));
        assert_eq!(Overlay::read(&a)?.functions["0x100"].name_str(), Some("external_edit"));
        // Now undoing tx A (rev 1) must FAIL because tx A's after_sha1 != external edit.
        assert!(undo(&a, Some(Revision(3))).is_err());
        assert_eq!(Overlay::read(&a)?.functions["0x100"].name_str(), Some("external_edit"));

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn adversarial_site_note_atomic_merge_and_readonly_preview() -> Result<(), String> {
        let dir = temp_dir("site_merge");
        let missing_dir = dir.join("never_created");
        let missing_ov = missing_dir.join("overlay.json");
        let sha = "e".repeat(40);
        // Status and preview must not create missing dirs or lock files.
        assert!(!status(&missing_ov)?.overlay_exists);
        assert!(!missing_dir.exists());
        let p = preview(&missing_ov, &sha, Some(0), Some(Revision(0)), ConflictPolicy::Fail, &[EditOp::SetImageBase { base: 0 }])?;
        assert!(p.overlay_changed);
        assert!(!missing_dir.exists());

        let ov_path = dir.join("overlay.json");
        let note1 = EditOp::SetSiteNote {
            key: "0x100@0x104".into(),
            note: SiteNote {
                comment: None,
                decoded_string: Some("old".into()),
                decoded_utf16le: None,
                evaluated_bytes_hex: Some("6f6c64".into()),
                evaluated_provenance: Some(OverlayProvenance::EvaluatedConstant),
            },
        };
        commit(&ov_path, &sha, Some(0), Some(Revision(0)), ConflictPolicy::Fail, &[note1])?;
        let note2 = EditOp::SetSiteNote {
            key: "0x100@0x104".into(),
            note: SiteNote {
                comment: None,
                decoded_string: None,
                decoded_utf16le: None,
                evaluated_bytes_hex: Some("deadbeef".into()),
                evaluated_provenance: Some(OverlayProvenance::EvaluatedConstant),
            },
        };
        // Merge must NOT mix new bytes with old decoded string.
        let res = commit(&ov_path, &sha, Some(0), Some(Revision(1)), ConflictPolicy::Merge, std::slice::from_ref(&note2))?;
        assert!(!res.changed && res.preview.conflicts.len() == 1);
        let cur = &Overlay::read(&ov_path)?.site_notes["0x100@0x104"];
        assert_eq!(cur.decoded_string.as_deref(), Some("old"));
        assert_eq!(cur.evaluated_bytes_hex.as_deref(), Some("6f6c64"));
        // Invalid enum member must fail preview canonicalization without modifying disk.
        let mut bad_members = BTreeMap::new();
        bad_members.insert(0x100, Stamped::new("TOO_BIG".into(), OverlayProvenance::Analyst));
        let bad_enum = EditOp::SetEnum { name: "Bad".into(), def: EnumDef { width: 8, bitflags: false, members: bad_members } };
        assert!(preview(&ov_path, &sha, Some(0), Some(Revision(1)), ConflictPolicy::Replace, &[bad_enum]).is_err());

        // Concurrent writers racing revision 1: exactly one wins.
        let p1 = ov_path.clone();
        let p2 = ov_path.clone();
        let s1 = sha.clone();
        let s2 = sha.clone();
        let t1 = std::thread::spawn(move || {
            commit(&p1, &s1, Some(0), Some(Revision(1)), ConflictPolicy::Replace, &[EditOp::SetGlobal {
                key: "0x10".into(), name: Some(Stamped::new("w1".into(), OverlayProvenance::Analyst)), type_hint: None, comment: None,
            }])
        });
        let t2 = std::thread::spawn(move || {
            commit(&p2, &s2, Some(0), Some(Revision(1)), ConflictPolicy::Replace, &[EditOp::SetGlobal {
                key: "0x20".into(), name: Some(Stamped::new("w2".into(), OverlayProvenance::Analyst)), type_hint: None, comment: None,
            }])
        });
        let r1 = t1.join().expect("t1");
        let r2 = t2.join().expect("t2");
        assert_eq!(usize::from(r1.is_ok()) + usize::from(r2.is_ok()), 1);

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn recovery_rejects_duplicate_stage_names_and_readonly_lock_synchronizes() -> Result<(), String> {
        let dir = temp_dir("dup_stage_and_lock");
        let ov_name = "0a-hypotheses.jsonl";
        let ov_path = dir.join(ov_name);
        let sha = "f".repeat(40);
        // Legacy stage for `0a-hypotheses.jsonl` aliases hex-nonce `0a` stage for `hypotheses.jsonl`.
        let stage = format!(".stage-1-{ov_name}");
        let manifest = CommitManifest {
            overlay_name: ov_name.into(),
            before_revision: 0,
            after_revision: 1,
            files: vec![
                StagedTarget { target_name: ov_name.into(), stage_name: stage.clone(), sha1: sha.clone() },
                StagedTarget { target_name: "hypotheses.jsonl".into(), stage_name: stage, sha1: sha },
            ],
            remove_targets: Vec::new(),
        };
        fs::write(dir.join(COMMIT_FILE), serde_json::to_vec(&manifest).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
        let err = recover(&ov_path).expect_err("duplicate stage_name must be rejected");
        assert!(err.contains("duplicate stage"), "{err}");
        let _ = fs::remove_dir_all(&dir);

        // Optimistic lock-absence read must NOT create .presentation.lock on a fresh dir,
        // and must acquire a shared lock when a lock file already exists.
        let fresh = temp_dir("first_reader_lock");
        let fresh_ov = fresh.join("overlay.json");
        let store = StoreState::new(&fresh_ov)?;
        assert!(store.try_lock_existing_readonly()?.is_none());
        assert!(!fresh.join(LOCK_FILE).exists());
        let st = status(&fresh_ov)?;
        assert!(!st.overlay_exists);
        assert!(!fresh.join(LOCK_FILE).exists());
        let writer_guard = store.lock()?;
        assert!(store.try_lock_existing_readonly().is_err());
        drop(writer_guard);
        let ro_guard = store.try_lock_existing_readonly()?.expect("shared lock when lock exists");
        let writer_file = OpenOptions::new().read(true).write(true).open(fresh.join(LOCK_FILE))
            .map_err(|e| e.to_string())?;
        assert!(matches!(writer_file.try_lock(), Err(std::fs::TryLockError::WouldBlock)),
            "exclusive writer lock must block while read_only holds shared lock");
        drop(ro_guard);
        writer_file.try_lock().map_err(|e| format!("writer lock after release: {e}"))?;
        let _ = fs::remove_dir_all(&fresh);
        Ok(())
    }

    #[test]
    fn unmapped_placement_rejects_mapped_overlay_on_preview_commit_and_undo() -> Result<(), String> {
        let dir = temp_dir("unmapped_placement");
        let ov_path = dir.join("overlay.json");
        let sha = "1".repeat(40);
        let op1 = EditOp::SetGlobal {
            key: "0x10".into(),
            name: Some(Stamped::new("g1".into(), OverlayProvenance::Analyst)),
            type_hint: None,
            comment: None,
        };
        let (r1, ov1, _) = commit_returning_state_with_placement(
            &ov_path,
            &sha,
            PlacementExpectation::Unmapped,
            Some(Revision(0)),
            ConflictPolicy::Fail,
            std::slice::from_ref(&op1),
        )?;
        assert_eq!(r1.revision, Revision(1));
        assert_eq!(ov1.expect("overlay").image_base, None);

        // SetImageBase must be refused under Unmapped on both preview and commit.
        let set_base = [EditOp::SetImageBase { base: 0x1000 }];
        assert!(
            preview_with_placement(&ov_path, &sha, PlacementExpectation::Unmapped, Some(Revision(1)), ConflictPolicy::Replace, &set_base)
                .is_err_and(|e| e.contains("unmapped"))
        );
        assert!(
            commit_returning_state_with_placement(&ov_path, &sha, PlacementExpectation::Unmapped, Some(Revision(1)), ConflictPolicy::Replace, &set_base)
                .is_err_and(|e| e.contains("unmapped"))
        );

        // Externally replace overlay.json with image_base: Some(0x1000), same SHA-1 and revision.
        let clean_bytes = fs::read(&ov_path).map_err(|e| e.to_string())?;
        let mut mapped = Overlay::read(&ov_path)?;
        mapped.image_base = Some(0x1000);
        mapped.write_replace_atomic(&ov_path)?;
        let mapped_bytes = fs::read(&ov_path).map_err(|e| e.to_string())?;

        let op2 = EditOp::SetGlobal {
            key: "0x20".into(),
            name: Some(Stamped::new("g2".into(), OverlayProvenance::Analyst)),
            type_hint: None,
            comment: None,
        };
        assert!(
            preview_with_placement(&ov_path, &sha, PlacementExpectation::Unmapped, Some(Revision(1)), ConflictPolicy::Replace, std::slice::from_ref(&op2))
                .is_err_and(|e| e.contains("unmapped"))
        );
        assert!(
            commit_returning_state_with_placement(&ov_path, &sha, PlacementExpectation::Unmapped, Some(Revision(1)), ConflictPolicy::Replace, std::slice::from_ref(&op2))
                .is_err_and(|e| e.contains("unmapped"))
        );
        assert!(
            undo_returning_state_with_placement(&ov_path, Some(Revision(1)), Some(&sha), PlacementExpectation::Unmapped)
                .is_err_and(|e| e.contains("unmapped"))
        );
        assert_eq!(fs::read(&ov_path).map_err(|e| e.to_string())?, mapped_bytes);

        // Legacy None (PlacementExpectation::Any) still permits the mapped overlay.
        assert!(preview(&ov_path, &sha, None, Some(Revision(1)), ConflictPolicy::Replace, &[op2]).is_ok());

        // Restore unmapped rev 1 bytes and verify undo succeeds cleanly.
        fs::write(&ov_path, &clean_bytes).map_err(|e| e.to_string())?;
        let (rev2, ov2, _) = undo_returning_state_with_placement(
            &ov_path,
            Some(Revision(1)),
            Some(&sha),
            PlacementExpectation::Unmapped,
        )?;
        assert_eq!(rev2, Revision(2));
        assert_eq!(ov2.expect("overlay").image_base, None);

        // Strict PlacementExpectation::Base(0x1000) must reject absent image_base and SetImageBase Replace.
        assert!(
            preview_with_placement(&ov_path, &sha, PlacementExpectation::Base(0x1000), Some(Revision(2)), ConflictPolicy::Replace, &[])
                .is_err_and(|e| e.contains("required base"))
        );
        fs::write(&ov_path, &mapped_bytes).map_err(|e| e.to_string())?;
        let change_base = EditOp::SetImageBase { base: 0x2000 };
        assert!(
            preview_with_placement(&ov_path, &sha, PlacementExpectation::Base(0x1000), Some(Revision(1)), ConflictPolicy::Replace, std::slice::from_ref(&change_base))
                .is_err_and(|e| e.contains("required base"))
        );
        assert!(
            commit_returning_state_with_placement(&ov_path, &sha, PlacementExpectation::Base(0x1000), Some(Revision(1)), ConflictPolicy::Replace, &[change_base])
                .is_err_and(|e| e.contains("required base"))
        );
        assert_eq!(fs::read(&ov_path).map_err(|e| e.to_string())?, mapped_bytes);

        let _ = fs::remove_dir_all(&dir);
        Ok(())
    }
}
