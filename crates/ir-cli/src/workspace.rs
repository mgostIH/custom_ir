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
       custom-ir workspace plan --dir DIR --index FILE --image-sha1 HEX [inputs]
       custom-ir workspace refresh --dir DIR --index FILE --image-sha1 HEX [inputs] [--dry-run]

Check which analysis inputs changed, publish an existing index or manage assumptions.
Example: custom-ir workspace status --dir work --overlay work/overlay.json

status   Show accepted premises and build metadata in DIR. Add --overlay for
         its current revision, record counts and undo information.
plan     Compare inputs with DIR/workspace.build.json and explain whether the
         index needs rebuilding, only annotations changed, or nothing changed.
refresh  Validate and republish the existing --index and optional --qidx at
         their current paths (512 MiB each). Write DIR/workspace.build.json.
         This does not rebuild either file. --dry-run checks without publishing.

Inputs for plan and refresh:
  --image-sha1 HEX        Expected image SHA-1 (40 lowercase hex digits).
  --placement-digest HEX  SHA-256 of placement JSON (default: derive from index).
  --qidx FILE             Include the matching query cache (default: none).
  --project PATH          Hash a project directory or manifest and its facts,
                          receipt package and linked indexes (default: none).
  --overlay PATH          Track the presentation revision (default: 0).

Proposals in assumptions.jsonl beside the overlay do not affect proofs:
  custom-ir workspace assumption list --overlay PATH
  custom-ir workspace assumption add --overlay PATH --id ID --statement TEXT
      [--entry PC] [--rationale TEXT] [--provenance SOURCE] [--conflict POLICY]
      [--image-sha1 HEX] [--base HEX] [--expected-rev N]
  custom-ir workspace assumption delete --overlay PATH --id ID
      [--image-sha1 HEX] [--base HEX] [--expected-rev N]

  add records a statement and optional reason. Scope it to one function with
  --entry (0x1000 for context 0, 0x1000/ctx1 for context 1), else workspace-wide.
  SOURCE: analyst (default), agent, imported or observed_hypothesis.
  On a conflicting ID, replace (default) overwrites the proposal, fail aborts,
  and skip or merge keeps the old proposal. delete removes only the proposal.
  Changes advance the overlay revision. --expected-rev checks its current value.
  --image-sha1 and --base check the image and hex load base; use --image-sha1
  to add to a new overlay. Otherwise use the existing overlay's binding.

Accepted premises in DIR/accepted_premises.json:
  custom-ir workspace premise list --dir DIR [--format text|json]
  custom-ir workspace premise accept --dir DIR --overlay PATH --id ID [--format text|json]
  custom-ir workspace premise revoke --dir DIR --premise default_mxcsr [--format text|json]

  accept takes the ID of an existing workspace-wide default_mxcsr proposal
  (default x86 floating-point controls). Check that --overlay belongs to DIR
  before accepting. revoke removes the accepted premise but keeps the proposal.
  If the set changes, rebuild the index with matching assumptions before refresh.
  Output is JSON except premise accept and revoke, which default to text.";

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
            let project_semantic_sha256 = project_semantic_digest(project.as_deref())?;
            let placement_digest = match placement {
                Some(p) => p,
                None => {
                    let parsed = ir_index::WorkspaceSession::open(&index)
                        .map_err(|e| format!("{}: invalid index archive: {e}", index.display()))?;
                    let json = serde_json::to_vec(&parsed.header().semantic_contract.placement)
                        .map_err(|e| e.to_string())?;
                    arch_common::sha256::digest(&json).iter().map(|b| format!("{b:02x}")).collect()
                }
            };
            let overlay_ref = overlay.as_deref();
            let plan = refresh::plan_refresh_snapshot(
                &dir,
                &index,
                qidx.as_deref(),
                |accepted_premises| SemanticInputs {
                    image_sha1: image_sha1.clone(),
                    placement_digest: placement_digest.clone(),
                    project_semantic_sha256: project_semantic_sha256.clone(),
                    accepted_premises,
                    schema_version: ir_index::CURRENT_SCHEMA_VERSION,
                    qidx_version: ir_index::QIDX_VERSION,
                },
                || match overlay_ref {
                    Some(p) => Ok(ir_workbench::workspace::tx::status(p)?.revision.get()),
                    None => Ok(0),
                },
            )?;
            writeln!(out, "{}", serde_json::to_string_pretty(&plan).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())
        }
        "refresh" => {
            let (mut dir, mut index, mut qidx, mut sha1, mut placement, mut project, mut overlay, mut dry_run) =
                (None, None, None, None, None, None, None, false);
            while let Some(arg) = args.next() {
                match arg.as_str() {
                    "--dir" => dir = Some(PathBuf::from(args.next().ok_or("--dir requires PATH")?)),
                    "--index" => index = Some(PathBuf::from(args.next().ok_or("--index requires PATH")?)),
                    "--qidx" => qidx = Some(PathBuf::from(args.next().ok_or("--qidx requires PATH")?)),
                    "--image-sha1" => sha1 = Some(args.next().ok_or("--image-sha1 requires HEX")?),
                    "--placement-digest" => placement = Some(args.next().ok_or("--placement-digest requires HEX")?),
                    "--project" => project = Some(PathBuf::from(args.next().ok_or("--project requires PATH")?)),
                    "--overlay" => overlay = Some(PathBuf::from(args.next().ok_or("--overlay requires PATH")?)),
                    "--dry-run" => dry_run = true,
                    other => return Err(format!("unknown workspace refresh argument {other:?}\n{USAGE}")),
                }
            }
            let dir = dir.ok_or("workspace refresh requires --dir")?;
            let index = index.ok_or("workspace refresh requires --index")?;
            let image_sha1 = sha1.ok_or("workspace refresh requires --image-sha1")?;
            let project_semantic_sha256 = project_semantic_digest(project.as_deref())?;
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
                std::io::Read::read_to_end(&mut std::io::Read::take(&mut f, MAX_ARCHIVE_BYTES + 1), &mut buf)
                    .map_err(|e| format!("{}: {e}", p.display()))?;
                if buf.len() as u64 > MAX_ARCHIVE_BYTES {
                    return Err(format!("{}: {label} exceeds 512 MiB limit", p.display()));
                }
                Ok(buf)
            };
            let accepted_premises = refresh::read_accepted_premises(&dir)?;
            let archive_bytes = read_bounded(&index, "archive")?;
            let read_jobs = std::thread::available_parallelism().map_or(1, |n| n.get().clamp(1, 8));
            let parsed_index = ir_index::Index::read_with_jobs(std::io::Cursor::new(&archive_bytes), read_jobs)
                .map_err(|e| format!("{}: invalid index archive: {e}", index.display()))?;
            let actual_sha1 = &parsed_index.header.semantic_contract.sha1;
            if !actual_sha1.eq_ignore_ascii_case(&image_sha1) {
                return Err(format!(
                    "{}: archive image_sha1 {actual_sha1} does not match --image-sha1 {image_sha1}",
                    index.display()
                ));
            }
            let actual_placement_json = serde_json::to_vec(&parsed_index.header.semantic_contract.placement)
                .map_err(|e| e.to_string())?;
            let actual_placement_digest: String = arch_common::sha256::digest(&actual_placement_json)
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect();
            if let Some(requested) = placement.as_deref()
                && requested != actual_placement_digest
            {
                return Err(format!(
                    "{}: archive placement digest {actual_placement_digest} does not match --placement-digest {requested}",
                    index.display()
                ));
            }
            let archive_has_mxcsr = parsed_index.header.semantic_contract.assumptions.assume_default_mxcsr
                == ir_index::MxcsrAssumption::DefaultControlsAtOpSites;
            let premise_has_mxcsr = accepted_premises.contains(&refresh::AcceptedPremise::DefaultMxcsr);
            if premise_has_mxcsr != archive_has_mxcsr {
                return Err(format!(
                    "{}: archive default_mxcsr={archive_has_mxcsr} disagrees with accepted premises default_mxcsr={premise_has_mxcsr}; rebuild the index with the accepted setting before refresh",
                    index.display()
                ));
            }
            if let Some(prev) = refresh::read_build_provenance(&dir)?
                && prev.project_semantic_sha256 != project_semantic_sha256
            {
                return Err(format!(
                    "{}: project semantic digest changed since last build; check --project and rebuild for the changed inputs instead of using refresh",
                    dir.display()
                ));
            }
            let qidx_bytes = match qidx.as_deref() {
                Some(p) => {
                    let bytes = read_bounded(p, "qidx")?;
                    // Validate directly against the immutable in-memory archive & qidx
                    // snapshots (never reopen either path from disk -> zero TOCTOU).
                    ir_index::WorkspaceSession::validate_cache_bytes(&archive_bytes, &bytes)
                        .map_err(|e| format!("{}: invalid qidx cache: {e}", p.display()))?;
                    Some((p.to_path_buf(), bytes))
                }
                None => None,
            };
            let pres_rev = match overlay.as_deref() {
                Some(p) => ir_workbench::workspace::tx::status(p)?.revision.get(),
                None => 0,
            };
            let inputs = SemanticInputs {
                image_sha1: actual_sha1.clone(),
                placement_digest: actual_placement_digest,
                project_semantic_sha256,
                accepted_premises: accepted_premises.clone(),
                schema_version: ir_index::CURRENT_SCHEMA_VERSION,
                qidx_version: ir_index::QIDX_VERSION,
            };
            let qidx_ref = qidx_bytes.as_ref().map(|(p, b)| (p.as_path(), b.as_slice()));
            let prov = if dry_run {
                refresh::preview_publish_archive(&dir, &index, &archive_bytes, qidx_ref, &inputs, pres_rev)?
            } else {
                refresh::stage_and_publish_archive(
                    &dir,
                    &index,
                    &archive_bytes,
                    qidx_ref,
                    &inputs,
                    pres_rev,
                    false,
                )?
            };
            let report = serde_json::json!({
                "published": !dry_run,
                "accepted_premises": accepted_premises.iter().map(|p| p.as_str()).collect::<Vec<_>>(),
                "build_provenance": prov,
            });
            writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())
        }
        "assumption" => {
            let Some(action) = args.next() else {
                return Err(USAGE.into());
            };
            match action.as_str() {
                "list" => {
                    let mut overlay = None;
                    while let Some(arg) = args.next() {
                        match arg.as_str() {
                            "--overlay" => overlay = Some(PathBuf::from(args.next().ok_or("--overlay requires PATH")?)),
                            other => return Err(format!("unknown workspace assumption list argument {other:?}\n{USAGE}")),
                        }
                    }
                    let overlay = overlay.ok_or("workspace assumption list requires --overlay")?;
                    let records = ir_workbench::workspace::tx::read_assumptions_consistent_shared(&overlay)?;
                    let report = serde_json::json!({
                        "assumptions": records,
                    });
                    writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
                        .map_err(|e| e.to_string())
                }
                "add" => {
                    let (mut overlay, mut id, mut statement, mut entry, mut rationale, mut prov_raw) =
                        (None, None, None, None, None, None);
                    let (mut sha1, mut base_raw, mut conflict_raw, mut expected_rev) =
                        (None, None, None, None);
                    while let Some(arg) = args.next() {
                        match arg.as_str() {
                            "--overlay" => overlay = Some(PathBuf::from(args.next().ok_or("--overlay requires PATH")?)),
                            "--id" => id = Some(args.next().ok_or("--id requires ID")?),
                            "--statement" => statement = Some(args.next().ok_or("--statement requires TEXT")?),
                            "--entry" => entry = Some(args.next().ok_or("--entry requires a canonical PC such as 0x1000 or 0x1000/ctx1")?),
                            "--rationale" => rationale = Some(args.next().ok_or("--rationale requires TEXT")?),
                            "--provenance" => prov_raw = Some(args.next().ok_or("--provenance requires VALUE")?),
                            "--image-sha1" => sha1 = Some(args.next().ok_or("--image-sha1 requires HEX")?),
                            "--base" => base_raw = Some(args.next().ok_or("--base requires HEX")?),
                            "--conflict" => conflict_raw = Some(args.next().ok_or("--conflict requires POLICY")?),
                            "--expected-rev" => {
                                let raw = args.next().ok_or("--expected-rev requires N")?;
                                expected_rev = Some(ir_workbench::workspace::tx::Revision(
                                    raw.parse::<u64>().map_err(|_| format!("invalid --expected-rev {raw:?}; expected a nonnegative decimal revision"))?,
                                ));
                            }
                            other => return Err(format!("unknown workspace assumption add argument {other:?}\n{USAGE}")),
                        }
                    }
                    let overlay = overlay.ok_or("workspace assumption add requires --overlay")?;
                    let id = id.ok_or("workspace assumption add requires --id")?;
                    let statement = statement.ok_or("workspace assumption add requires --statement")?;
                    let provenance = parse_provenance(prov_raw.as_deref())?;
                    let policy = parse_conflict_policy(conflict_raw.as_deref(), ir_workbench::workspace::tx::ConflictPolicy::Replace)?;
                    let base = base_raw.as_deref().map(parse_hex_u64).transpose()?;
                    let (expected_sha1, expected_base) = resolve_overlay_binding(&overlay, sha1.as_deref(), base)?;
                    let proposal = ir_index::overlay::AssumptionProposal {
                        format_version: ir_index::overlay::ASSUMPTIONS_VERSION,
                        id: id.clone(),
                        entry,
                        statement,
                        rationale,
                        provenance,
                    };
                    proposal.validate()?;
                    let op = ir_workbench::workspace::tx::EditOp::UpsertAssumption { proposal };
                    let res = ir_workbench::workspace::tx::commit(
                        &overlay,
                        &expected_sha1,
                        expected_base,
                        expected_rev,
                        policy,
                        &[op],
                    )?;
                    let report = serde_json::json!({
                        "id": id,
                        "revision": res.revision.get(),
                        "changed": res.changed,
                    });
                    writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
                        .map_err(|e| e.to_string())
                }
                "delete" => {
                    let (mut overlay, mut id, mut sha1, mut base_raw, mut expected_rev) =
                        (None, None, None, None, None);
                    while let Some(arg) = args.next() {
                        match arg.as_str() {
                            "--overlay" => overlay = Some(PathBuf::from(args.next().ok_or("--overlay requires PATH")?)),
                            "--id" => id = Some(args.next().ok_or("--id requires ID")?),
                            "--image-sha1" => sha1 = Some(args.next().ok_or("--image-sha1 requires HEX")?),
                            "--base" => base_raw = Some(args.next().ok_or("--base requires HEX")?),
                            "--expected-rev" => {
                                let raw = args.next().ok_or("--expected-rev requires N")?;
                                expected_rev = Some(ir_workbench::workspace::tx::Revision(
                                    raw.parse::<u64>().map_err(|_| format!("invalid --expected-rev {raw:?}; expected a nonnegative decimal revision"))?,
                                ));
                            }
                            other => return Err(format!("unknown workspace assumption delete argument {other:?}\n{USAGE}")),
                        }
                    }
                    let overlay = overlay.ok_or("workspace assumption delete requires --overlay")?;
                    let id = id.ok_or("workspace assumption delete requires --id")?;
                    let base = base_raw.as_deref().map(parse_hex_u64).transpose()?;
                    let (expected_sha1, expected_base) = resolve_overlay_binding(&overlay, sha1.as_deref(), base)?;
                    let op = ir_workbench::workspace::tx::EditOp::DeleteAssumption { id: id.clone() };
                    let res = ir_workbench::workspace::tx::commit(
                        &overlay,
                        &expected_sha1,
                        expected_base,
                        expected_rev,
                        ir_workbench::workspace::tx::ConflictPolicy::Replace,
                        &[op],
                    )?;
                    let report = serde_json::json!({
                        "id": id,
                        "revision": res.revision.get(),
                        "changed": res.changed,
                    });
                    writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
                        .map_err(|e| e.to_string())
                }
                other => Err(format!("unknown workspace assumption action {other:?}\n{USAGE}")),
            }
        }
        "premise" => {
            let Some(action) = args.next() else {
                return Err(USAGE.into());
            };
            match action.as_str() {
                "list" => {
                    let (mut dir, mut format) = (None, None);
                    while let Some(arg) = args.next() {
                        match arg.as_str() {
                            "--dir" => dir = Some(PathBuf::from(args.next().ok_or("--dir requires PATH")?)),
                            "--format" => format = Some(args.next().ok_or("--format requires text|json")?),
                            other => return Err(format!("unknown workspace premise list argument {other:?}\n{USAGE}")),
                        }
                    }
                    let dir = dir.ok_or("workspace premise list requires --dir")?;
                    let premises = refresh::read_accepted_premises(&dir)?;
                    let list: Vec<&str> = premises.iter().map(|p| p.as_str()).collect();
                    match format.as_deref() {
                        None | Some("json") => {
                            let report = serde_json::json!({ "accepted_premises": list });
                            writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
                                .map_err(|e| e.to_string())
                        }
                        Some("text") => {
                            for p in list {
                                writeln!(out, "{p}").map_err(|e| e.to_string())?;
                            }
                            Ok(())
                        }
                        Some(other) => Err(format!("unknown --format {other:?}; expected text or json")),
                    }
                }
                "accept" => {
                    let (mut dir, mut overlay, mut id, mut format) = (None, None, None, None);
                    while let Some(arg) = args.next() {
                        match arg.as_str() {
                            "--dir" => dir = Some(PathBuf::from(args.next().ok_or("--dir requires PATH")?)),
                            "--overlay" => overlay = Some(PathBuf::from(args.next().ok_or("--overlay requires PATH")?)),
                            "--id" => id = Some(args.next().ok_or("--id requires PROPOSAL_ID")?),
                            "--format" => format = Some(args.next().ok_or("--format requires text|json")?),
                            other => return Err(format!("unknown workspace premise accept argument {other:?}\n{USAGE}")),
                        }
                    }
                    let dir = dir.ok_or("workspace premise accept requires --dir")?;
                    let overlay = overlay.ok_or("workspace premise accept requires --overlay")?;
                    let id = id.ok_or("workspace premise accept requires --id")?;
                    let json_out = match format.as_deref() {
                        Some("json") => true,
                        None | Some("text") => false,
                        Some(other) => return Err(format!("unknown --format {other:?}; expected text or json")),
                    };
                    let (changed, premise, file) = refresh::accept_premise_by_proposal_id(&overlay, &dir, &id)?;
                    if json_out {
                        let report = serde_json::json!({
                            "action": "accept",
                            "premise": premise.as_str(),
                            "changed": changed,
                            "rebuild_required": changed,
                            "accepted_premises": file.premises.iter().map(|p| p.as_str()).collect::<Vec<_>>(),
                        });
                        writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
                            .map_err(|e| e.to_string())
                    } else {
                        let status = if changed {
                            "rebuild the index with the updated premises before refresh"
                        } else {
                            "unchanged; no new rebuild required by this command"
                        };
                        writeln!(
                            out,
                            "premise {} is accepted ({} total; {status})",
                            premise.as_str(),
                            file.premises.len()
                        )
                        .map_err(|e| e.to_string())
                    }
                }
                "revoke" => {
                    let (mut dir, mut premise_raw, mut format) = (None, None, None);
                    while let Some(arg) = args.next() {
                        match arg.as_str() {
                            "--dir" => dir = Some(PathBuf::from(args.next().ok_or("--dir requires PATH")?)),
                            "--premise" => premise_raw = Some(args.next().ok_or("--premise requires NAME")?),
                            "--format" => format = Some(args.next().ok_or("--format requires text|json")?),
                            other => return Err(format!("unknown workspace premise revoke argument {other:?}\n{USAGE}")),
                        }
                    }
                    let dir = dir.ok_or("workspace premise revoke requires --dir")?;
                    let premise_raw = premise_raw.ok_or("workspace premise revoke requires --premise")?;
                    let json_out = match format.as_deref() {
                        Some("json") => true,
                        None | Some("text") => false,
                        Some(other) => return Err(format!("unknown --format {other:?}; expected text or json")),
                    };
                    let premise = AcceptedPremise::parse_supported(&premise_raw)?;
                    let (changed, file) = refresh::revoke_premise(&dir, premise)?;
                    if json_out {
                        let report = serde_json::json!({
                            "action": "revoke",
                            "premise": premise.as_str(),
                            "changed": changed,
                            "rebuild_required": changed,
                            "accepted_premises": file.premises.iter().map(|p| p.as_str()).collect::<Vec<_>>(),
                        });
                        writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
                            .map_err(|e| e.to_string())
                    } else {
                        let status = if changed {
                            "rebuild the index with the updated premises before refresh"
                        } else {
                            "unchanged; no new rebuild required by this command"
                        };
                        writeln!(
                            out,
                            "premise {} is not accepted ({} remaining; {status})",
                            premise.as_str(),
                            file.premises.len()
                        )
                        .map_err(|e| e.to_string())
                    }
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
    let manifest_bytes = {
        let file = ir_index::overlay::stores::open_regular_nofollow(&manifest)
            .map_err(|e| format!("{}: {e}", manifest.display()))?;
        let mut buf = Vec::new();
        std::io::Read::read_to_end(&mut std::io::Read::take(file, (16 << 20) + 1), &mut buf)
            .map_err(|e| format!("{}: {e}", manifest.display()))?;
        if buf.len() > (16 << 20) {
            return Err(format!("{}: exceeds 16 MiB manifest limit", manifest.display()));
        }
        buf
    };
    let mut h = arch_common::sha256::Sha256::new();
    h.update(b"custom-ir-project-semantic-v1\0");
    h.update(&arch_common::sha256::digest(&manifest_bytes));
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
                names.push((entry.file_name(), path));
            }
        }
        names.sort_by(|(a, _), (b, _)| a.as_encoded_bytes().cmp(b.as_encoded_bytes()));
        for (fname, fact) in names {
            h.update(fname.as_encoded_bytes());
            h.update(b"=");
            h.update(refresh::file_sha256(&fact)?.as_bytes());
            h.update(b"\0");
        }
    }
    // Include referenced receipt_package and linked_libraries indexes from manifest.json.
    // Match Project::load_with strict relative, component-by-component no-symlink policy.
    let parsed_manifest: serde_json::Value = serde_json::from_slice(&manifest_bytes)
        .map_err(|e| format!("{}: invalid manifest JSON: {e}", manifest.display()))?;
    let map = parsed_manifest
        .as_object()
        .ok_or_else(|| format!("{}: manifest.json must be a JSON object", manifest.display()))?;
    let resolve_project_rel = |rel: &str| -> Result<PathBuf, String> {
        let rel_path = Path::new(rel);
        if rel.is_empty() || rel_path.is_absolute() {
            return Err(format!("{}: project reference {rel:?} must be a non-empty relative path", manifest.display()));
        }
        let mut cur = root.to_path_buf();
        for comp in rel_path.components() {
            match comp {
                std::path::Component::Normal(seg) => {
                    cur.push(seg);
                    let meta = std::fs::symlink_metadata(&cur)
                        .map_err(|e| format!("{}: {e}", cur.display()))?;
                    if meta.file_type().is_symlink() {
                        return Err(format!("{}: refusing symlink in project reference {rel:?}", cur.display()));
                    }
                }
                std::path::Component::CurDir
                | std::path::Component::ParentDir
                | std::path::Component::RootDir
                | std::path::Component::Prefix(_) => {
                    return Err(format!("{}: invalid component in project reference {rel:?}", manifest.display()));
                }
            }
        }
        Ok(cur)
    };
    if let Some(pkg_path) = map
        .get("receipt_package")
        .and_then(|v| v.get("path"))
        .and_then(serde_json::Value::as_str)
    {
        let pkg_dir = resolve_project_rel(pkg_path)?;
        let pkg_meta = std::fs::symlink_metadata(&pkg_dir)
            .map_err(|e| format!("{}: {e}", pkg_dir.display()))?;
        if pkg_meta.file_type().is_symlink() || !pkg_meta.file_type().is_dir() {
            return Err(format!("{}: receipt_package path must be a regular directory", pkg_dir.display()));
        }
        let mut stack = vec![pkg_dir.clone()];
        let mut pkg_files = Vec::new();
        while let Some(dir) = stack.pop() {
            for entry in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
                let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
                let p = entry.path();
                let meta = std::fs::symlink_metadata(&p).map_err(|e| format!("{}: {e}", p.display()))?;
                if meta.file_type().is_symlink() {
                    return Err(format!("{}: refusing symlink in receipt_package", p.display()));
                } else if meta.file_type().is_dir() {
                    stack.push(p);
                } else if meta.file_type().is_file() {
                    let rel = p.strip_prefix(&pkg_dir).unwrap_or(&p).as_os_str().as_encoded_bytes().to_vec();
                    pkg_files.push((rel, p));
                }
            }
        }
        pkg_files.sort_by(|(a, _), (b, _)| a.cmp(b));
        for (rel, p) in pkg_files {
            h.update(b"receipt:");
            h.update(&rel);
            h.update(b"=");
            h.update(refresh::file_sha256(&p)?.as_bytes());
            h.update(b"\0");
        }
    }
    if let Some(serde_json::Value::Array(libs)) = map.get("linked_libraries") {
        let mut lib_entries = Vec::new();
        for lib in libs {
            if let (Some(name), Some(index)) = (
                lib.get("name").and_then(serde_json::Value::as_str),
                lib.get("index").and_then(serde_json::Value::as_str),
            ) {
                lib_entries.push((name, index));
            }
        }
        lib_entries.sort();
        for (name, index) in lib_entries {
            let lib_path = resolve_project_rel(index)?;
            h.update(b"lib:");
            h.update(name.as_bytes());
            h.update(b"=");
            h.update(refresh::file_sha256(&lib_path)?.as_bytes());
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

fn parse_provenance(raw: Option<&str>) -> Result<ir_index::overlay::OverlayProvenance, String> {
    use ir_index::overlay::OverlayProvenance;
    match raw {
        None | Some("analyst") => Ok(OverlayProvenance::Analyst),
        Some("agent") => Ok(OverlayProvenance::Agent),
        Some("imported") => Ok(OverlayProvenance::Imported),
        Some("observed_hypothesis") => Ok(OverlayProvenance::ObservedHypothesis),
        Some(other) => Err(format!(
            "unknown provenance {other:?}; expected analyst, agent, imported, or observed_hypothesis"
        )),
    }
}

fn parse_conflict_policy(
    raw: Option<&str>,
    default: ir_workbench::workspace::tx::ConflictPolicy,
) -> Result<ir_workbench::workspace::tx::ConflictPolicy, String> {
    use ir_workbench::workspace::tx::ConflictPolicy;
    match raw {
        None => Ok(default),
        Some("fail") => Ok(ConflictPolicy::Fail),
        Some("skip") => Ok(ConflictPolicy::Skip),
        Some("merge") => Ok(ConflictPolicy::Merge),
        Some("replace") => Ok(ConflictPolicy::Replace),
        Some(other) => Err(format!("unknown conflict policy {other:?}; expected fail, skip, merge, or replace")),
    }
}

fn parse_hex_u64(raw: &str) -> Result<u64, String> {
    ir_index::overlay::parse_address(raw).ok_or_else(|| format!("--base expects a hexadecimal load address, got {raw:?}"))
}

fn resolve_overlay_binding(
    overlay_path: &Path,
    explicit_sha1: Option<&str>,
    explicit_base: Option<u64>,
) -> Result<(String, Option<u64>), String> {
    let (ov, _) = ir_workbench::workspace::tx::read_consistent_shared(overlay_path, explicit_sha1, explicit_base)?;
    match (ov, explicit_sha1) {
        (Some(ov), _) => Ok((ov.image_sha1, explicit_base.or(ov.image_base))),
        (None, Some(sha1)) => Ok((sha1.to_owned(), explicit_base)),
        (None, None) => Err(format!(
            "{}: overlay does not exist; check --overlay, create it with custom-ir overlay init or supply --image-sha1",
            overlay_path.display()
        )),
    }
}
