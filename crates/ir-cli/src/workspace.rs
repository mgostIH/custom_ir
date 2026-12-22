//! `custom-ir workspace`: explainable refresh planning and explicit typed premise lifecycle.
use std::{
    io::Write,
    path::{Path, PathBuf},
};

use ir_workbench::workspace::refresh::{
    self, AcceptedPremise, SemanticInputs,
};

pub(super) const USAGE: &str = "\
Usage: custom-ir workspace status --dir DIR [--overlay PATH]
       custom-ir workspace plan --dir DIR --index PATH [--qidx PATH] --image-sha1 HEX
                                [--placement-digest HEX] [--project PATH] [--overlay PATH]
       custom-ir workspace premise accept --dir DIR --overlay PATH --id PROPOSAL_ID
       custom-ir workspace premise revoke --dir DIR --premise default_mxcsr
       custom-ir workspace premise list --dir DIR";

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter();
    let Some(sub) = args.next() else {
        return Err(USAGE.into());
    };
    if matches!(sub.as_str(), "-h" | "--help") {
        return writeln!(out, "{USAGE}").map_err(|e| e.to_string());
    }
    match sub.as_str() {
        "status" => {
            let (mut dir, mut overlay) = (None, None);
            while let Some(arg) = args.next() {
                match arg.as_str() {
                    "--dir" => dir = Some(PathBuf::from(args.next().ok_or("--dir requires PATH")?)),
                    "--overlay" => overlay = Some(PathBuf::from(args.next().ok_or("--overlay requires PATH")?)),
                    other => return Err(format!("unknown workspace status argument {other:?}\n{USAGE}")),
                }
            }
            let dir = dir.ok_or("workspace status requires --dir")?;
            let premises = refresh::read_accepted_premises(&dir)?;
            let prov = refresh::read_build_provenance(&dir)?;
            let pres = match overlay.as_deref() {
                Some(p) => Some(ir_workbench::workspace::tx::status(p)?),
                None => None,
            };
            let report = serde_json::json!({
                "dir": dir.display().to_string(),
                "accepted_premises": premises.iter().map(|p| p.as_str()).collect::<Vec<_>>(),
                "build_provenance": prov,
                "presentation": pres,
            });
            writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())
        }
        "plan" => {
            let (mut dir, mut index, mut qidx, mut sha1, mut placement, mut project, mut overlay) =
                (None, None, None, None, None, None, None);
            while let Some(arg) = args.next() {
                match arg.as_str() {
                    "--dir" => dir = Some(PathBuf::from(args.next().ok_or("--dir requires PATH")?)),
                    "--index" => index = Some(PathBuf::from(args.next().ok_or("--index requires PATH")?)),
                    "--qidx" => qidx = Some(PathBuf::from(args.next().ok_or("--qidx requires PATH")?)),
                    "--image-sha1" => sha1 = Some(args.next().ok_or("--image-sha1 requires HEX")?),
                    "--placement-digest" => placement = Some(args.next().ok_or("--placement-digest requires HEX")?),
                    "--project" => project = Some(PathBuf::from(args.next().ok_or("--project requires PATH")?)),
                    "--overlay" => overlay = Some(PathBuf::from(args.next().ok_or("--overlay requires PATH")?)),
                    other => return Err(format!("unknown workspace plan argument {other:?}\n{USAGE}")),
                }
            }
            let dir = dir.ok_or("workspace plan requires --dir")?;
            let index = index.ok_or("workspace plan requires --index")?;
            let image_sha1 = sha1.ok_or("workspace plan requires --image-sha1")?;
            let accepted_premises = refresh::read_accepted_premises(&dir)?;
            let project_semantic_sha256 = project_semantic_digest(project.as_deref())?;
            let placement_digest = placement.unwrap_or_else(|| "unspecified".into());
            let presentation_revision = match overlay.as_deref() {
                Some(p) => ir_workbench::workspace::tx::status(p)?.revision.get(),
                None => 0,
            };
            let inputs = SemanticInputs {
                image_sha1,
                placement_digest,
                project_semantic_sha256,
                accepted_premises,
                schema_version: ir_index::CURRENT_SCHEMA_VERSION,
                qidx_version: ir_index::QIDX_VERSION,
            };
            let plan = refresh::plan_refresh(&dir, &index, qidx.as_deref(), &inputs, presentation_revision)?;
            writeln!(out, "{}", serde_json::to_string_pretty(&plan).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())
        }
        "premise" => {
            let Some(action) = args.next() else {
                return Err(USAGE.into());
            };
            match action.as_str() {
                "list" => {
                    let mut dir = None;
                    while let Some(arg) = args.next() {
                        match arg.as_str() {
                            "--dir" => dir = Some(PathBuf::from(args.next().ok_or("--dir requires PATH")?)),
                            other => return Err(format!("unknown workspace premise list argument {other:?}\n{USAGE}")),
                        }
                    }
                    let dir = dir.ok_or("workspace premise list requires --dir")?;
                    let premises = refresh::read_accepted_premises(&dir)?;
                    let report = serde_json::json!({
                        "accepted_premises": premises.iter().map(|p| p.as_str()).collect::<Vec<_>>(),
                    });
                    writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
                        .map_err(|e| e.to_string())
                }
                "accept" => {
                    let (mut dir, mut overlay, mut id) = (None, None, None);
                    while let Some(arg) = args.next() {
                        match arg.as_str() {
                            "--dir" => dir = Some(PathBuf::from(args.next().ok_or("--dir requires PATH")?)),
                            "--overlay" => overlay = Some(PathBuf::from(args.next().ok_or("--overlay requires PATH")?)),
                            "--id" => id = Some(args.next().ok_or("--id requires PROPOSAL_ID")?),
                            other => return Err(format!("unknown workspace premise accept argument {other:?}\n{USAGE}")),
                        }
                    }
                    let dir = dir.ok_or("workspace premise accept requires --dir")?;
                    let overlay = overlay.ok_or("workspace premise accept requires --overlay")?;
                    let id = id.ok_or("workspace premise accept requires --id")?;
                    let (premise, file) = refresh::accept_premise_by_proposal_id(&overlay, &dir, &id)?;
                    writeln!(
                        out,
                        "accepted typed premise {} ({} total; semantic_rebuild required on next refresh)",
                        premise.as_str(),
                        file.premises.len()
                    )
                    .map_err(|e| e.to_string())
                }
                "revoke" => {
                    let (mut dir, mut premise_raw) = (None, None);
                    while let Some(arg) = args.next() {
                        match arg.as_str() {
                            "--dir" => dir = Some(PathBuf::from(args.next().ok_or("--dir requires PATH")?)),
                            "--premise" => premise_raw = Some(args.next().ok_or("--premise requires NAME")?),
                            other => return Err(format!("unknown workspace premise revoke argument {other:?}\n{USAGE}")),
                        }
                    }
                    let dir = dir.ok_or("workspace premise revoke requires --dir")?;
                    let premise_raw = premise_raw.ok_or("workspace premise revoke requires --premise")?;
                    let premise = AcceptedPremise::parse_supported(&premise_raw)?;
                    let file = refresh::revoke_premise(&dir, premise)?;
                    writeln!(
                        out,
                        "revoked typed premise {} ({} remaining; semantic_rebuild required on next refresh)",
                        premise.as_str(),
                        file.premises.len()
                    )
                    .map_err(|e| e.to_string())
                }
                other => Err(format!("unknown workspace premise action {other:?}\n{USAGE}")),
            }
        }
        other => Err(format!("unknown workspace subcommand {other:?}\n{USAGE}")),
    }
}

pub(crate) fn project_semantic_digest(project: Option<&Path>) -> Result<String, String> {
    let Some(path) = project else {
        return Ok("none".into());
    };
    let root = if path.is_dir() {
        path
    } else {
        path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."))
    };
    let manifest = if path.is_dir() { path.join("manifest.json") } else { path.to_path_buf() };
    let mut h = arch_common::sha256::Sha256::new();
    h.update(b"custom-ir-project-semantic-v1\0");
    h.update(refresh::file_sha256(&manifest)?.as_bytes());
    h.update(b"\0");
    let facts_dir = root.join("facts");
    let facts_exists = match std::fs::symlink_metadata(&facts_dir) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(format!("{}: refusing symlink facts directory", facts_dir.display()));
        }
        Ok(meta) if !meta.file_type().is_dir() => {
            return Err(format!("{}: expected facts directory", facts_dir.display()));
        }
        Ok(_) => true,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
        Err(e) => return Err(format!("{}: {e}", facts_dir.display())),
    };
    if facts_exists {
        let mut names = Vec::new();
        for entry in std::fs::read_dir(&facts_dir).map_err(|e| format!("{}: {e}", facts_dir.display()))? {
            let entry = entry.map_err(|e| format!("{}: {e}", facts_dir.display()))?;
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) == Some("jsonl") {
                names.push(path);
            }
        }
        names.sort();
        for fact in names {
            let fname = fact.file_name().and_then(|n| n.to_str()).unwrap_or("");
            h.update(fname.as_bytes());
            h.update(b"=");
            h.update(refresh::file_sha256(&fact)?.as_bytes());
            h.update(b"\0");
        }
    }
    let mut out = String::with_capacity(64);
    for b in h.finish() {
        use std::fmt::Write;
        let _ = write!(out, "{b:02x}");
    }
    Ok(out)
}
