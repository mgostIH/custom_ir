//! Rebind an existing archive and optional QIDX to a workspace generation.
//! Publishing a refresh never discovers a new program or promotes an overlay.
use super::{
    project_semantic_digest,
    refresh::{self, AcceptedPremise, BuildProvenance, RefreshPlan, SemanticInputs},
    tx,
};
use std::{collections::BTreeSet, path::Path};

#[derive(serde::Serialize)]
pub struct Status {
    pub build_provenance: Option<BuildProvenance>,
    pub accepted_premises: BTreeSet<AcceptedPremise>,
    pub presentation: Option<tx::WorkspaceStatus>,
}

pub fn status(dir: &Path, overlay: Option<&Path>) -> Result<Status, String> {
    let presentation = overlay.map(tx::status).transpose()?;
    refresh::with_build_read_lock(dir, || {
        Ok(Status {
            build_provenance: refresh::read_build_provenance(dir)?,
            accepted_premises: refresh::read_accepted_premises(dir)?,
            presentation: presentation.clone(),
        })
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Publication {
    Preview,
    Commit,
}

pub struct Refresh<'a> {
    pub dir: &'a Path,
    pub index: &'a Path,
    pub image_sha1: &'a str,
    pub placement_digest: Option<&'a str>,
    pub qidx: Option<&'a Path>,
    pub project: Option<&'a Path>,
    pub overlay: Option<&'a Path>,
}

fn placement_digest(header: &ir_index::Header) -> Result<String, String> {
    let bytes =
        serde_json::to_vec(&header.semantic_contract.placement).map_err(|e| e.to_string())?;
    Ok(arch_common::sha256::digest(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect())
}

impl Refresh<'_> {
    fn revision(&self) -> Result<u64, String> {
        self.overlay
            .map(tx::status)
            .transpose()
            .map(|p| p.map_or(0, |s| s.revision.get()))
    }

    pub fn plan(&self) -> Result<RefreshPlan, String> {
        let placement = match self.placement_digest {
            Some(p) => p.to_owned(),
            None => placement_digest(ir_index::WorkspaceSession::open(self.index)?.header())?,
        };
        let project = project_semantic_digest(self.project)?;
        refresh::plan_refresh_snapshot(
            self.dir,
            self.index,
            self.qidx,
            |accepted_premises| SemanticInputs {
                image_sha1: self.image_sha1.to_owned(),
                placement_digest: placement.clone(),
                project_semantic_sha256: project.clone(),
                accepted_premises,
                schema_version: ir_index::CURRENT_SCHEMA_VERSION,
                qidx_version: ir_index::QIDX_VERSION,
            },
            || self.revision(),
        )
    }

    pub fn publish(&self, mode: Publication) -> Result<BuildProvenance, String> {
        let Self {
            dir,
            index,
            image_sha1,
            placement_digest: placement,
            qidx,
            project,
            overlay,
        } = *self;
        let project_semantic_sha256 = project_semantic_digest(project)?;
        let inputs: Vec<_> = project
            .map(|p| ("project", p))
            .into_iter()
            .chain(overlay.map(|p| ("overlay", p)))
            .collect();
        refresh::check_build_inputs(dir, &inputs)?;
        for (role, p) in &inputs {
            if ir_core::io::paths_alias(p, index)
                || qidx.is_some_and(|q| ir_core::io::paths_alias(p, q))
            {
                return Err(format!(
                    "cannot replace {role} {} with workspace output",
                    p.display()
                ));
            }
        }
        let read_bounded = |p: &Path, label: &str| -> Result<Vec<u8>, String> {
            const MAX_ARCHIVE_BYTES: u64 = 512 << 20;
            let mut f = ir_index::overlay::stores::open_regular_nofollow(p)
                .map_err(|e| format!("{}: {e}", p.display()))?;
            let meta = f.metadata().map_err(|e| format!("{}: {e}", p.display()))?;
            if !meta.is_file() {
                return Err(format!("{}: {label} must be a regular file", p.display()));
            }
            if meta.len() > MAX_ARCHIVE_BYTES {
                return Err(format!("{}: {label} exceeds 512 MiB limit", p.display()));
            }
            let mut buf = Vec::with_capacity(meta.len() as usize);
            std::io::Read::read_to_end(
                &mut std::io::Read::take(&mut f, MAX_ARCHIVE_BYTES + 1),
                &mut buf,
            )
            .map_err(|e| format!("{}: {e}", p.display()))?;
            if buf.len() as u64 > MAX_ARCHIVE_BYTES {
                return Err(format!("{}: {label} exceeds 512 MiB limit", p.display()));
            }
            Ok(buf)
        };
        let accepted_premises = refresh::read_accepted_premises(dir)?;
        let archive_bytes = read_bounded(index, "archive")?;
        let read_jobs = std::thread::available_parallelism().map_or(1, |n| n.get().clamp(1, 8));
        let parsed_index =
            ir_index::Index::read_with_jobs(std::io::Cursor::new(&archive_bytes), read_jobs)
                .map_err(|e| format!("{}: invalid index archive: {e}", index.display()))?;
        let actual_sha1 = &parsed_index.header.semantic_contract.sha1;
        if !actual_sha1.eq_ignore_ascii_case(image_sha1) {
            return Err(format!(
                "{}: archive image_sha1 {actual_sha1} does not match requested SHA-1 {image_sha1}",
                index.display()
            ));
        }

        let actual_placement_digest = placement_digest(&parsed_index.header)?;
        if let Some(requested) = placement
            && requested != actual_placement_digest
        {
            return Err(format!(
                "{}: archive placement digest {actual_placement_digest} does not match requested placement {requested}",
                index.display()
            ));
        }
        let archive_has_mxcsr = parsed_index
            .header
            .semantic_contract
            .assumptions
            .assume_default_mxcsr
            == ir_index::MxcsrAssumption::DefaultControlsAtOpSites;
        let premise_has_mxcsr = accepted_premises.contains(&refresh::AcceptedPremise::DefaultMxcsr);
        if premise_has_mxcsr != archive_has_mxcsr {
            return Err(format!(
                "{}: archive default_mxcsr={archive_has_mxcsr} disagrees with accepted premises default_mxcsr={premise_has_mxcsr}; rebuild the index with the accepted setting before refresh",
                index.display()
            ));
        }
        if let Some(prev) = refresh::read_build_provenance(dir)?
            && prev.project_semantic_sha256 != project_semantic_sha256
        {
            return Err(format!(
                "{}: project semantic digest changed since last build; check the project and rebuild for the changed inputs instead of using refresh",
                dir.display()
            ));
        }
        let qidx_bytes = match qidx {
            Some(p) => {
                let bytes = read_bounded(p, "qidx")?;
                // Validate directly against the immutable in-memory archive & qidx
                // snapshots (never reopen either path from disk -> zero TOCTOU).
                ir_index::WorkspaceSession::validate_cache_bytes(&archive_bytes, &bytes)
                    .map_err(|e| format!("{}: invalid qidx cache: {e}", p.display()))?;
                Some((p, bytes))
            }
            None => None,
        };
        let pres_rev = self.revision()?;
        let semantic = SemanticInputs {
            image_sha1: actual_sha1.clone(),
            placement_digest: actual_placement_digest,
            project_semantic_sha256,
            accepted_premises,
            schema_version: ir_index::CURRENT_SCHEMA_VERSION,
            qidx_version: ir_index::QIDX_VERSION,
        };
        let cache = qidx_bytes.as_ref().map(|(p, b)| (*p, b.as_slice()));
        match mode {
            Publication::Preview => refresh::preview_publish_archive(
                dir,
                index,
                &archive_bytes,
                cache,
                &semantic,
                pres_rev,
            ),
            Publication::Commit => refresh::publish_archive(
                dir,
                index,
                &archive_bytes,
                cache,
                &semantic,
                refresh::PublishOptions {
                    presentation_revision: pres_rev,
                    protected_inputs: &inputs,
                    protected_origins: &[],
                    fail_before_publish: false,
                },
            ),
        }
    }
}
