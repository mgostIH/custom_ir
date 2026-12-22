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
        self.overlay_path
            .file_name()
            .and_then(|n| n.to_str())
            .map(str::to_owned)
            .ok_or_else(|| format!("invalid overlay filename: {}", self.overlay_path.display()))
    }

    fn lock(&self) -> Result<LockGuard, String> {
        fs::create_dir_all(&self.parent).map_err(|e| format!("{}: {e}", self.parent.display()))?;
        let lock_path = self.parent.join(LOCK_FILE);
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

    fn recover_locked(&self) -> Result<bool, String> {
        let commit_path = self.parent.join(COMMIT_FILE);
        if !commit_path.exists() {
            cleanup_stages(&self.parent);
            return Ok(false);
        }
        let raw = fs::read(&commit_path).map_err(|e| format!("{}: {e}", commit_path.display()))?;
        let manifest: CommitManifest = match serde_json::from_slice(&raw) {
            Ok(m) => m,
            Err(_) => {
                let _ = fs::remove_file(&commit_path);
                cleanup_stages(&self.parent);
                sync_parent_dir(&self.parent).map_err(|e| e.to_string())?;
                return Ok(true);
            }
        };
        let all_valid = manifest.files.iter().all(|f| {
            let p = self.parent.join(&f.stage_name);
            fs::read(&p).ok().is_some_and(|b| hex_sha1(&b) == f.sha1)
        });
        if all_valid {
            for f in &manifest.files {
                let src = self.parent.join(&f.stage_name);
                let dst = self.parent.join(&f.target_name);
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
        }
        fs::remove_file(&commit_path).map_err(|e| format!("{}: {e}", commit_path.display()))?;
        cleanup_stages(&self.parent);
        sync_parent_dir(&self.parent).map_err(|e| e.to_string())?;
        Ok(true)
    }

    fn load_live(&self, expected_sha1: &str, expected_base: Option<u64>) -> Result<(Overlay, Vec<HypothesisRecord>, Vec<AssumptionProposal>, bool), String> {
        let (overlay, existed) = match Overlay::read_optional(&self.overlay_path)? {
            Some(ov) => {
                ov.check_image(expected_sha1, false)?;
                if let Some(base) = expected_base {
                    ov.check_base(Some(base))?;
                }
                (ov, true)
            }
            None => {
                let mut ov = Overlay::new(expected_sha1)?;
                ov.image_base = expected_base;
                (ov, false)
            }
        };
        let hyps = read_hypotheses_optional(&self.hyp_path)?;
        let asms = read_assumptions_optional(&self.asm_path)?;
        Ok((overlay, hyps, asms, existed))
    }

    fn read_journal(&self) -> Result<Vec<JournalEntry>, String> {
        let path = self.parent.join(JOURNAL_FILE);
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
        let mut files = Vec::with_capacity(staged_items.len());
        for (target_name, bytes) in staged_items {
            let stage_name = format!(".stage-{after_revision}-{target_name}");
            let stage_path = self.parent.join(&stage_name);
            write_synced_file(&stage_path, &bytes)?;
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
            before_revision,
            after_revision,
            files: files.clone(),
            remove_targets: remove_targets.clone(),
        };
        let manifest_bytes = serde_json::to_vec(&manifest).map_err(|e| e.to_string())?;
        let commit_tmp = self.parent.join(format!(".stage-commit-{after_revision}"));
        write_synced_file(&commit_tmp, &manifest_bytes)?;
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
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;
    let (mut overlay, mut hyps, mut asms, _) = store.load_live(expected_sha1, expected_base)?;
    if let Some(want) = expected_revision
        && Revision(overlay.revision) != want
    {
        return Err(format!(
            "stale presentation revision: expected {}, disk has {}",
            want.get(),
            overlay.revision
        ));
    }
    let (_, _, _, report) = apply_ops(&mut overlay, &mut hyps, &mut asms, policy, ops)?;
    Ok(report)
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

    let overlay_name = store.overlay_name()?;
    let hyp_name = "hypotheses.jsonl".to_owned();
    let asm_name = "assumptions.jsonl".to_owned();

    let (mut overlay, mut hyps, mut asms, overlay_existed) = store.load_live(expected_sha1, expected_base)?;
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
        apply_ops(&mut overlay, &mut hyps, &mut asms, policy, ops)?;
    if !ov_changed && !hyp_changed && !asm_changed {
        return Ok(CommitResult {
            revision: before_rev,
            changed: false,
            preview: report,
        });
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

    let mut journal = store.read_journal()?;
    journal.push(JournalEntry {
        before_revision: before_rev.get(),
        after_revision: next_rev.get(),
        before: before_snaps,
        after_sha1,
    });
    let journal_bytes = encode_journal(&journal)?;
    staged.push((JOURNAL_FILE.to_owned(), journal_bytes));

    store.publish_locked(before_rev.get(), next_rev.get(), staged, Vec::new(), fault)?;
    Ok(CommitResult {
        revision: next_rev,
        changed: true,
        preview: report,
    })
}

/// Conflict-aware undo of the latest committed transaction.
/// Refuses cleanly if any store touched by that transaction changed afterward.
pub fn undo(overlay_path: &Path, expected_revision: Option<Revision>) -> Result<Revision, String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;

    let mut journal = store.read_journal()?;
    let Some(entry) = journal.pop() else {
        return Err("no presentation transaction to undo".into());
    };
    let live_overlay = Overlay::read_optional(&store.overlay_path)?;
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
        let path = store.parent.join(name);
        let live_bytes = fs::read(&path).map_err(|e| format!("undo conflict checking {}: {e}", path.display()))?;
        if hex_sha1(&live_bytes) != *want_sha1 {
            return Err(format!(
                "cannot undo revision {}: {name} was modified externally",
                entry.after_revision
            ));
        }
    }

    let next_rev = live_rev.next()?;
    let overlay_name = store.overlay_name()?;
    let mut staged = Vec::new();
    let mut remove_targets = Vec::new();
    for snap in &entry.before {
        if !snap.existed {
            if snap.name == overlay_name {
                // Keep overlay.json present with a strictly monotonic revision.
                let sha1 = live_overlay.as_ref().ok_or("missing live overlay during undo")?.image_sha1.clone();
                let mut empty = Overlay::new(&sha1)?;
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
            restored.revision = next_rev.get();
            restored.canonicalize()?;
            bytes = encode_overlay(&restored)?;
            // Keep multi-step undo coherent while preserving monotonic revisions
            // and still rejecting any intervening external edit.
            if let Some(prev) = journal.last_mut() {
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

/// Read a consistent snapshot of the durable presentation store status.
pub fn status(overlay_path: &Path) -> Result<WorkspaceStatus, String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;
    let ov = Overlay::read_optional(&store.overlay_path)?;
    let hyps = read_hypotheses_optional(&store.hyp_path)?;
    let asms = read_assumptions_optional(&store.asm_path)?;
    let undo_depth = store.read_journal()?.len();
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
}

/// Atomically migrate an `Overlay v1` file to `Overlay v2` and move embedded
/// hypotheses into `hypotheses.jsonl` under the exclusive workspace lock via
/// the single recoverable commit point. Idempotent when already `v2`.
pub fn migrate_v1_to_v2(overlay_path: &Path) -> Result<(usize, Revision), String> {
    let store = StoreState::new(overlay_path)?;
    let _lock = store.lock()?;
    store.recover_locked()?;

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

    let before_rev = Revision(0);
    let next_rev = Revision(overlay.revision.max(1));
    overlay.revision = next_rev.get();
    overlay.canonicalize()?;

    let overlay_name = store.overlay_name()?;
    let hyp_name = store
        .hyp_path
        .file_name()
        .and_then(|n| n.to_str())
        .map(str::to_owned)
        .ok_or_else(|| format!("invalid hypotheses filename: {}", store.hyp_path.display()))?;
    let mut staged = Vec::new();
    let overlay_bytes = encode_overlay(&overlay)?;
    staged.push((overlay_name, overlay_bytes));

    let hyp_count = migrated_hyps.len();
    if !migrated_hyps.is_empty() {
        let mut hyps = read_hypotheses_optional(&store.hyp_path)?;
        let existing_ids: std::collections::BTreeSet<String> =
            hyps.iter().map(|h| h.id.clone()).collect();
        for rec in migrated_hyps {
            if !existing_ids.contains(&rec.id) {
                hyps.push(rec);
            }
        }
        hyps.sort_by(|a, b| a.id.cmp(&b.id));
        hyps.dedup_by(|a, b| a.id == b.id);
        let hyp_bytes = encode_jsonl(&hyps, "hypotheses")?;
        staged.push((hyp_name, hyp_bytes));
    }

    store.publish_locked(before_rev.get(), next_rev.get(), staged, Vec::new(), None)?;
    Ok((hyp_count, next_rev))
}

fn apply_ops(
    overlay: &mut Overlay,
    hyps: &mut Vec<HypothesisRecord>,
    asms: &mut Vec<AssumptionProposal>,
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
                if overlay.image_base != Some(*base) {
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
                            let msg = format!("fn:{key}.local:{:?} conflict", incoming.anchor);
                            report.conflicts.push(msg.clone());
                            match policy {
                                ConflictPolicy::Fail => return Err(msg),
                                ConflictPolicy::Skip | ConflictPolicy::Merge => report.skipped.push(msg),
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
                if note.decoded_string.is_some() && cur.decoded_string != note.decoded_string {
                    cur.decoded_string.clone_from(&note.decoded_string);
                    changed = true;
                }
                if note.decoded_utf16le.is_some() && cur.decoded_utf16le != note.decoded_utf16le {
                    cur.decoded_utf16le.clone_from(&note.decoded_utf16le);
                    changed = true;
                }
                if note.evaluated_bytes_hex.is_some() && cur.evaluated_bytes_hex != note.evaluated_bytes_hex {
                    cur.evaluated_bytes_hex.clone_from(&note.evaluated_bytes_hex);
                    changed = true;
                }
                if note.evaluated_provenance.is_some() && cur.evaluated_provenance != note.evaluated_provenance {
                    cur.evaluated_provenance = note.evaluated_provenance;
                    changed = true;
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

fn write_synced_file(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let mut file = OpenOptions::new()
        .create(true)
        .write(true)
        .truncate(true)
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    file.write_all(bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    file.sync_all().map_err(|e| format!("{}: {e}", path.display()))
}

fn read_optional_bytes(path: &Path) -> Result<Option<Vec<u8>>, String> {
    match fs::read(path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

fn cleanup_stages(parent: &Path) {
    let Ok(entries) = fs::read_dir(parent) else { return; };
    for entry in entries.flatten() {
        let name = entry.file_name();
        if name.to_string_lossy().starts_with(".stage-") {
            let _ = fs::remove_file(entry.path());
        }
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
}
