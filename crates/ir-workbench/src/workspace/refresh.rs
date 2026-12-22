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
    io::{self, Write},
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use arch_common::sha256::Sha256;
use serde::{Deserialize, Serialize};

pub const WORKSPACE_BUILD_VERSION: u32 = 1;
pub const ACCEPTED_PREMISES_VERSION: u32 = 1;
pub const BUILD_PROVENANCE_FILE: &str = "workspace.build.json";
pub const ACCEPTED_PREMISES_FILE: &str = "accepted_premises.json";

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

fn ensure_not_symlink(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => {
            Err(format!("{}: refusing symlink path", path.display()))
        }
        Ok(_) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

fn sync_parent_dir(dir: &Path) -> io::Result<()> {
    File::open(dir)?.sync_all()
}

fn atomic_write_bytes(path: &Path, bytes: &[u8]) -> Result<(), String> {
    ensure_not_symlink(path)?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    let name = path
        .file_name()
        .and_then(|n| n.to_str())
        .ok_or_else(|| format!("invalid target filename: {}", path.display()))?;
    let nonce = STAGE_NONCE.fetch_add(1, Ordering::Relaxed);
    let tmp = parent.join(format!(".tmp-{}-{nonce:x}-{name}", std::process::id()));
    let mut file = OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(&tmp)
        .map_err(|e| format!("{}: {e}", tmp.display()))?;
    if let Err(e) = file.write_all(bytes).and_then(|()| file.sync_all()) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("{}: {e}", tmp.display()));
    }
    drop(file);
    if let Err(e) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("rename {} -> {}: {e}", tmp.display(), path.display()));
    }
    sync_parent_dir(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
    Ok(())
}

pub fn read_accepted_premises(dir: &Path) -> Result<BTreeSet<AcceptedPremise>, String> {
    let path = dir.join(ACCEPTED_PREMISES_FILE);
    ensure_not_symlink(&path)?;
    if !path.try_exists().map_err(|e| format!("{}: {e}", path.display()))? {
        return Ok(BTreeSet::new());
    }
    let bytes = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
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

/// Explicitly promote one supported `AssumptionProposal` into the workspace's
/// typed accepted premise set. Rejects unsupported/freeform statements fail-closed.
pub fn accept_premise_from_proposal(
    dir: &Path,
    proposal: &ir_index::overlay::AssumptionProposal,
) -> Result<AcceptedPremisesFile, String> {
    proposal.validate()?;
    let premise = AcceptedPremise::parse_supported(&proposal.statement)?;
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
    let asm_path = ir_index::overlay::stores::assumptions_path(overlay_path);
    let proposals = ir_index::overlay::read_assumptions_optional(&asm_path)?;
    let proposal = proposals
        .iter()
        .find(|p| p.id == proposal_id)
        .ok_or_else(|| format!("assumption proposal {proposal_id:?} not found in {}", asm_path.display()))?;
    let premise = AcceptedPremise::parse_supported(&proposal.statement)?;
    let file = accept_premise_from_proposal(dir, proposal)?;
    Ok((premise, file))
}

/// Explicitly revoke a previously accepted typed premise.
pub fn revoke_premise(dir: &Path, premise: AcceptedPremise) -> Result<AcceptedPremisesFile, String> {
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
    ensure_not_symlink(path)?;
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(hex_bytes(&arch_common::sha256::digest(&bytes)))
}

pub fn read_build_provenance(dir: &Path) -> Result<Option<BuildProvenance>, String> {
    let path = dir.join(BUILD_PROVENANCE_FILE);
    ensure_not_symlink(&path)?;
    if !path.try_exists().map_err(|e| format!("{}: {e}", path.display()))? {
        return Ok(None);
    }
    let bytes = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let prov: BuildProvenance =
        serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    prov.validate()?;
    Ok(Some(prov))
}

pub fn write_build_provenance_atomic(dir: &Path, prov: &BuildProvenance) -> Result<(), String> {
    prov.validate()?;
    let mut bytes = serde_json::to_vec_pretty(prov).map_err(|e| e.to_string())?;
    bytes.push(b'\n');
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
        reasons.push("project.json semantic contract changed".into());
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

/// Atomically publish a newly built `(archive, optional qidx, provenance)`
/// bundle, restoring prior files byte-for-byte if any rename step fails.
pub fn stage_and_publish_archive(
    dir: &Path,
    archive_path: &Path,
    new_archive_bytes: &[u8],
    qidx_target: Option<(&Path, &[u8])>,
    inputs: &SemanticInputs,
    presentation_revision: u64,
    fail_before_publish: bool,
) -> Result<BuildProvenance, String> {
    fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    ensure_not_symlink(archive_path)?;
    let archive_sha256 = hex_bytes(&arch_common::sha256::digest(new_archive_bytes));
    let qidx_sha256 = qidx_target.map(|(_, b)| hex_bytes(&arch_common::sha256::digest(b)));
    let prov = BuildProvenance::from_inputs(inputs, archive_sha256, qidx_sha256, presentation_revision);
    let mut prov_bytes = serde_json::to_vec_pretty(&prov).map_err(|e| e.to_string())?;
    prov_bytes.push(b'\n');

    if fail_before_publish {
        return Err("injected rebuild/publish failure before atomic swap; prior workspace preserved".into());
    }

    let prov_path = dir.join(BUILD_PROVENANCE_FILE);
    let mut backups: Vec<(PathBuf, Option<Vec<u8>>)> = Vec::new();
    let backup = |p: &Path| -> Result<Option<Vec<u8>>, String> {
        ensure_not_symlink(p)?;
        if p.try_exists().map_err(|e| format!("{}: {e}", p.display()))? {
            Ok(Some(fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?))
        } else {
            Ok(None)
        }
    };
    backups.push((archive_path.to_path_buf(), backup(archive_path)?));
    if let Some((qp, _)) = qidx_target {
        backups.push((qp.to_path_buf(), backup(qp)?));
    }
    backups.push((prov_path.clone(), backup(&prov_path)?));

    let result = (|| -> Result<(), String> {
        atomic_write_bytes(archive_path, new_archive_bytes)?;
        if let Some((qp, qb)) = qidx_target {
            atomic_write_bytes(qp, qb)?;
        }
        atomic_write_bytes(&prov_path, &prov_bytes)?;
        Ok(())
    })();
    if let Err(err) = result {
        // Best-effort rollback of every target to its exact pre-publish bytes.
        for (path, prior) in backups.into_iter().rev() {
            match prior {
                Some(bytes) => { let _ = atomic_write_bytes(&path, &bytes); }
                None => { let _ = fs::remove_file(&path); }
            }
        }
        return Err(err);
    }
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
}
