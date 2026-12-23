use ir_image::ImageBytes;
use std::{
    collections::BTreeMap,
    io::Write,
    path::{Path, PathBuf},
};

use ir_index::overlay::{
    AbiParamAnchor, AnchoredLocal, EnumDef, FrameSlotAnchor, LocalAnchor, Overlay,
    OverlayProvenance, ReturnLaneHint, SiteNote, Stamped, parse_address, parse_pc, pc_key, site_key,
};
use ir_workbench::workspace::tx::{self, ConflictPolicy, EditOp, Revision};

use crate::image_bytes::Options as ImageOptions;

mod c_header;
mod dwarf;

pub(crate) const USAGE: &str = "Usage: custom-ir overlay init --output PATH (--pe|--elf|--real|--n64) IMAGE\n\
  custom-ir overlay migrate --overlay PATH\n\
  custom-ir overlay undo --overlay PATH [--revision N]\n\
  custom-ir overlay set-fn --overlay PATH --entry PC[/ctxN] [--name NAME] [--comment TEXT]\n\
      [--param REG=NAME]... [--param-type REG=TYPE]... [--frame-local OFFSET:WIDTH=NAME]...\n\
      [--abi-local REG=NAME]... [--return-name NAME] [--return-type TYPE] [--return-enum ENUM]\n\
      [--revision N] [--conflict fail|skip|merge|replace] [--dry-run]\n\
  custom-ir overlay delete-fn --overlay PATH --entry PC[/ctxN] [--revision N] [--dry-run]\n\
  custom-ir overlay set-global --overlay PATH --addr HEX [--name NAME] [--type TYPE]\n\
      [--comment TEXT] [--revision N] [--conflict fail|skip|merge|replace] [--dry-run]\n\
  custom-ir overlay delete-global --overlay PATH --addr HEX [--revision N] [--dry-run]\n\
  custom-ir overlay delete-struct --overlay PATH --name NAME [--revision N] [--dry-run]\n\
  custom-ir overlay set-enum --overlay PATH --name NAME --width 8|16|32|64 [--bitflags]\n\
      --member HEX=LABEL... [--revision N] [--conflict fail|skip|merge|replace] [--dry-run]\n\
  custom-ir overlay delete-enum --overlay PATH --name NAME [--revision N] [--dry-run]\n\
  custom-ir overlay set-site-note --overlay PATH --entry PC[/ctxN] --pc PC[/ctxN] --comment TEXT\n\
      [--revision N] [--conflict fail|skip|merge|replace] [--dry-run]\n\
  custom-ir overlay delete-site-note --overlay PATH --entry PC[/ctxN] --pc PC[/ctxN] [--revision N] [--dry-run]\n\
  custom-ir overlay import-c --header PATH --overlay PATH [--abi win64|sysv|aapcs|o32] [--ptr-bits 64|32]\n\
      [--image-sha1 SHA1 | (--pe|--elf|--real|--n64) IMAGE] [--revision N] [--conflict fail|skip|merge|replace] [--dry-run]\n\
  custom-ir overlay import-dwarf --elf PATH --overlay PATH [--base HEX] [--revision N] [--conflict fail|skip|merge|replace] [--dry-run]\n\
  custom-ir overlay import-trace --trace FILE --overlay PATH [--index INDEX | --image-sha1 SHA1 | (--pe|--elf|--real|--n64) IMAGE]\n\
      [--base HEX] [--overlay-base HEX] [--revision N] [--conflict fail|skip|merge|replace] [--dry-run]\n\
  custom-ir overlay search --overlay PATH [--pattern TEXT] [--provenance PROV] [--kind all|fn|global|struct|enum|site] [--limit N] [--format text|json]
  custom-ir overlay apply-batch --batch FILE --overlay PATH [--image-sha1 SHA1 | (--pe|--elf|--real|--n64) IMAGE]\n\
      [--revision N] [--conflict fail|skip|merge|replace] [--dry-run]\n\
Overlay v2 data is presentation-only; hypotheses live in hypotheses.jsonl and never supply proof premises.";

#[derive(Default)]
pub(crate) struct Options {
    pub(crate) path: Option<PathBuf>,
    pub(crate) allow_mismatch: bool,
}

impl Options {
    pub(crate) fn take(&mut self, flag: &str, args: &mut impl Iterator<Item = String>) -> Result<bool, String> {
        match flag {
            "--overlay" => {
                let value = argument(flag, args)?;
                if self.path.replace(value.into()).is_some() { return Err("repeated --overlay".into()); }
            }
            "--allow-sha1-mismatch" => {
                if std::mem::replace(&mut self.allow_mismatch, true) { return Err("repeated --allow-sha1-mismatch".into()); }
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    pub(crate) fn load(&self, project: Option<&Path>, identity: Option<ir_workbench::workspace::Identity<'_>>) -> Result<Option<Overlay>, String> {
        ir_workbench::workspace::presentation_overlay(identity, self.path.as_deref(), project, self.allow_mismatch)
    }
}

pub(crate) fn index_base(header: &ir_index::Header) -> Option<u64> {
    ir_workbench::workspace::Identity::index(header).overlay_base()
}

pub(crate) fn argument(flag: &str, args: &mut impl Iterator<Item = String>) -> Result<String, String> {
    args.next().filter(|s| !s.is_empty() && !s.starts_with("--")).ok_or_else(|| format!("{flag} requires a value"))
}

pub(crate) fn update(path: &Path, image_sha1: Option<&str>) -> Result<Overlay, String> {
    if let Some(overlay) = Overlay::read_optional(path)? {
        if let Some(digest) = image_sha1 { overlay.check_image(digest, false)?; }
        Ok(overlay)
    } else {
        Overlay::new(image_sha1.ok_or("a new overlay requires --image-sha1 or a guest image")?)
    }
}

fn parse_policy(text: Option<&str>, default: ConflictPolicy) -> Result<ConflictPolicy, String> {
    match text {
        None => Ok(default),
        Some("fail") => Ok(ConflictPolicy::Fail),
        Some("skip") => Ok(ConflictPolicy::Skip),
        Some("merge") => Ok(ConflictPolicy::Merge),
        Some("replace") => Ok(ConflictPolicy::Replace),
        Some(other) => Err(format!("invalid --conflict {other:?}; expected fail, skip, merge, or replace")),
    }
}

fn parse_kv(text: &str, flag: &str) -> Result<(String, String), String> {
    let (k, v) = text.split_once('=').ok_or_else(|| format!("{flag} expects KEY=VALUE, got {text:?}"))?;
    if k.trim().is_empty() || v.trim().is_empty() {
        return Err(format!("{flag} key and value must be nonempty"));
    }
    Ok((k.trim().to_owned(), v.trim().to_owned()))
}

fn parse_signed_coord(text: &str) -> Option<i64> {
    let trimmed = text.trim();
    if let Some(rest) = trimmed.strip_prefix("-0x").or_else(|| trimmed.strip_prefix("-0X")) {
        u64::from_str_radix(rest, 16).ok().and_then(|v| i64::try_from(v).ok()).and_then(i64::checked_neg)
    } else if let Some(rest) = trimmed.strip_prefix("+0x").or_else(|| trimmed.strip_prefix("+0X"))
        .or_else(|| trimmed.strip_prefix("0x")).or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(rest, 16).ok().and_then(|v| i64::try_from(v).ok())
    } else {
        trimmed.parse().ok()
    }
}

fn parse_frame_local(text: &str) -> Result<AnchoredLocal, String> {
    let (spec, name) = parse_kv(text, "--frame-local")?;
    let (off_s, width_s) = spec
        .split_once(':')
        .ok_or_else(|| format!("--frame-local expects OFFSET:WIDTH=NAME, got {text:?}"))?;
    let entry_sp_offset: i64 = parse_signed_coord(off_s)
        .ok_or_else(|| format!("invalid --frame-local offset {off_s:?}"))?;
    let width_bits: u16 = width_s
        .trim()
        .parse()
        .map_err(|_| format!("invalid --frame-local width {width_s:?}"))?;
    Ok(AnchoredLocal {
        body_id: None,
        anchor: LocalAnchor::Frame(FrameSlotAnchor {
            entry_sp_offset,
            width_bits,
            scope_end_offset: None,
        }),
        name: Stamped::new(name, OverlayProvenance::Analyst),
        type_hint: None,
        enum_ref: None,
        comment: None,
    })
}

fn parse_revision(raw: Option<&str>) -> Result<Option<Revision>, String> {
    raw.map(|s| s.parse::<u64>().map(Revision).map_err(|_| "--revision expects a nonnegative integer".into()))
        .transpose()
}

struct TxRequest<'a> {
    path: &'a Path,
    sha1: &'a str,
    base: Option<u64>,
    expected_rev: Option<Revision>,
    policy: ConflictPolicy,
    dry_run: bool,
}

fn read_existing_overlay(path: &Path, dry_run: bool) -> Result<Overlay, String> {
    let (ov, _) = if dry_run {
        tx::read_consistent_readonly(path)?
    } else {
        tx::read_consistent(path, None, None)?
    };
    ov.ok_or_else(|| format!("{}: overlay does not exist", path.display()))
}

fn parse_site_pc(entry: ir_analysis::Pc, raw: &str) -> Result<ir_analysis::Pc, String> {
    let mut selector = ir_index::overlay::PcSelector::parse(raw)
        .ok_or_else(|| format!("invalid --pc {raw:?}"))?;
    if selector.context.is_none() {
        selector.context = Some(entry.0);
    }
    Ok(selector.resolve(entry.0))
}

fn format_tx_summary(label: &str, res: &tx::CommitResult, out: &mut impl Write) -> Result<(), String> {
    writeln!(
        out,
        "{label} (revision {}, applied {}, skipped {}, conflicts {})",
        res.revision.get(),
        res.preview.applied.len(),
        res.preview.skipped.len(),
        res.preview.conflicts.len()
    )
    .map_err(|e| e.to_string())
}

fn update_recovered(path: &Path, image_sha1: Option<&str>, dry_run: bool) -> Result<Overlay, String> {
    let (existing, _) = if dry_run {
        let (ov, hyps) = tx::read_consistent_readonly(path)?;
        if let (Some(o), Some(sha1)) = (&ov, image_sha1) {
            o.check_image(sha1, false)?;
        }
        (ov, hyps)
    } else {
        tx::read_consistent(path, image_sha1, None)?
    };
    match existing {
        Some(ov) => Ok(ov),
        None => Overlay::new(image_sha1.ok_or("a new overlay requires --image-sha1 or a guest image")?),
    }
}

fn run_tx(
    req: TxRequest<'_>,
    ops: &[EditOp],
    out: &mut impl Write,
) -> Result<Option<tx::CommitResult>, String> {
    if req.dry_run {
        let preview = tx::preview(req.path, req.sha1, req.base, req.expected_rev, req.policy, ops)?;
        serde_json::to_writer_pretty(&mut *out, &preview).map_err(|e| e.to_string())?;
        writeln!(out).map_err(|e| e.to_string())?;
        return Ok(None);
    }
    let result = tx::commit(req.path, req.sha1, req.base, req.expected_rev, req.policy, ops)?;
    Ok(Some(result))
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter().peekable();
    let Some(command) = args.next() else { return Err(USAGE.into()); };
    if matches!(command.as_str(), "-h" | "--help") {
        return writeln!(out, "{USAGE}").map_err(|e| e.to_string());
    }
    let (mut output, mut path, mut header, mut elf, mut sha1, mut ptr_bits) = (None, None, None, None, None, None);
    let (mut abi, mut base, mut conflict, mut revision) = (None, None, None, None);
    let (mut entry_arg, mut addr_arg, mut name_arg, mut type_arg, mut comment_arg) = (None, None, None, None, None);
    let (mut ret_name, mut ret_type, mut ret_enum, mut width_arg) = (None, None, None, None);
    let mut pc_arg = None;
    let (mut params, mut param_types, mut members, mut frame_locals, mut abi_locals) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let (mut dry_run, mut bitflags) = (false, false);
    let mut image = ImageOptions::default();
    let (mut trace_path, mut index_path, mut batch_path) = (None, None, None);
    let (mut pattern_arg, mut provenance_arg, mut kind_arg, mut format_arg, mut limit_arg) = (None, None, None, None, None);
    let mut overlay_base = None;
    while let Some(flag) = args.next() {
        match (command.as_str(), flag.as_str()) {
            (_, "--dry-run") if !matches!(command.as_str(), "init" | "migrate" | "undo") => {
                dry_run = true;
                continue;
            }
            ("set-enum", "--bitflags") => { bitflags = true; continue; }
            ("set-fn", "--param") => { params.push(argument(&flag, &mut args)?); continue; }
            ("set-fn", "--param-type") => { param_types.push(argument(&flag, &mut args)?); continue; }
            ("set-fn", "--frame-local") => { frame_locals.push(argument(&flag, &mut args)?); continue; }
            ("set-fn", "--abi-local") => { abi_locals.push(argument(&flag, &mut args)?); continue; }
            ("set-enum", "--member") => { members.push(argument(&flag, &mut args)?); continue; }
            _ => {}
        }
        let slot = match (command.as_str(), flag.as_str()) {
            ("init", "--output") => &mut output,
            (
                "undo" | "set-fn" | "delete-fn" | "set-global" | "delete-global" | "delete-struct"
                | "set-enum" | "delete-enum" | "set-site-note" | "delete-site-note"
                | "import-c" | "import-dwarf" | "import-trace" | "apply-batch",
                "--revision",
            ) => &mut revision,
            ("set-fn" | "delete-fn" | "set-site-note" | "delete-site-note", "--entry") => &mut entry_arg,
            ("set-site-note" | "delete-site-note", "--pc") => &mut pc_arg,
            ("set-fn", "--return-name") => &mut ret_name,
            ("set-fn", "--return-type") => &mut ret_type,
            ("set-fn", "--return-enum") => &mut ret_enum,
            ("set-global" | "delete-global", "--addr") => &mut addr_arg,
            ("set-global", "--type") => &mut type_arg,
            ("set-fn" | "set-global" | "set-enum" | "delete-struct" | "delete-enum", "--name") => &mut name_arg,
            ("set-fn" | "set-global" | "set-site-note", "--comment") => &mut comment_arg,
            ("set-enum", "--width") => &mut width_arg,
            ("set-fn" | "set-global" | "set-enum" | "set-site-note" | "import-c" | "import-dwarf" | "import-trace" | "apply-batch", "--conflict") => &mut conflict,
            ("apply-batch", "--batch") => &mut batch_path,
            ("apply-batch", "--image-sha1") => &mut sha1,
            ("import-c", "--header") => &mut header,
            ("import-c", "--ptr-bits") => &mut ptr_bits,
            ("import-c", "--abi") => &mut abi,
            ("search", "--pattern") => &mut pattern_arg,
            ("search", "--provenance") => &mut provenance_arg,
            ("search", "--kind") => &mut kind_arg,
            ("search", "--format") => &mut format_arg,
            ("search", "--limit") => &mut limit_arg,
            (
                "import-c" | "import-dwarf" | "import-trace" | "apply-batch" | "migrate" | "undo"
                | "set-fn" | "delete-fn" | "set-global" | "delete-global" | "delete-struct"
                | "set-enum" | "delete-enum" | "set-site-note" | "delete-site-note" | "search",
                "--overlay",
            ) => &mut path,
            ("import-dwarf", "--base") => &mut base,
            ("import-c", "--image-sha1") => &mut sha1,
            ("import-dwarf", "--elf") => &mut elf,
            ("import-trace", "--trace") => &mut trace_path,
            ("import-trace", "--index") => &mut index_path,
            ("import-trace", "--image-sha1") => &mut sha1,
            ("import-trace", "--base") => &mut base,
            ("import-trace", "--overlay-base") => &mut overlay_base,
            ("init" | "import-c" | "import-trace" | "apply-batch", _) if image.take(&flag, &mut args)? => continue,
            _ => return Err(format!("unknown overlay command or option {command} {flag}\n{USAGE}")),
        };
        if slot.replace(argument(&flag, &mut args)?).is_some() { return Err(format!("repeated {flag}")); }
    }
    let expected_rev = parse_revision(revision.as_deref())?;
    match command.as_str() {
        "search" => {
            let path = PathBuf::from(path.ok_or("overlay search requires --overlay")?);
            let existing = read_existing_overlay(&path, true)?;
            let limit = limit_arg.as_deref()
                .map(|s| s.parse::<usize>().map_err(|_| "--limit expects a nonnegative decimal count"))
                .transpose()?;
            let json = match format_arg.as_deref() {
                None | Some("text") => false,
                Some("json") => true,
                Some(other) => return Err(format!("--format {other}: expected text or json")),
            };
            let kind = kind_arg.as_deref().unwrap_or("all");
            if !matches!(kind, "all" | "fn" | "global" | "struct" | "enum" | "site") {
                return Err(format!("--kind {kind}: expected all, fn, global, struct, enum, or site"));
            }
            overlay_search(
                &existing,
                pattern_arg.as_deref(),
                provenance_arg.as_deref(),
                kind,
                limit,
                json,
                out,
            )
        }
        "migrate" => {
            let path = PathBuf::from(path.ok_or("overlay migrate requires --overlay")?);
            let (hyp_count, rev) = tx::migrate_v1_to_v2(&path)?;
            writeln!(out, "migrated {} to Overlay v{} ({} hypothesis record(s), revision {})",
                path.display(), ir_index::overlay::OVERLAY_VERSION, hyp_count, rev.get())
                .map_err(|e| e.to_string())
        }
        "undo" => {
            let path = PathBuf::from(path.ok_or("overlay undo requires --overlay")?);
            let next = tx::undo(&path, expected_rev)?;
            writeln!(out, "undone to revision {}", next.get()).map_err(|e| e.to_string())
        }
        "init" => {
            let output = PathBuf::from(output.ok_or("overlay init requires --output")?);
            let image = image.load()?.ok_or("overlay init requires a guest image")?;
            if Overlay::read_optional(&output)?.is_some() { return Err("overlay already exists".into()); }
            let res = tx::commit(
                &output,
                image.digest(),
                Some(image.load_base()),
                Some(Revision(0)),
                ConflictPolicy::Fail,
                &[EditOp::SetImageBase { base: image.load_base() }],
            )?;
            writeln!(out, "initialized overlay {} (revision {})", output.display(), res.revision.get())
                .map_err(|e| e.to_string())
        }
        "set-fn" => {
            let path = PathBuf::from(path.ok_or("overlay set-fn requires --overlay")?);
            let entry_raw = entry_arg.ok_or("overlay set-fn requires --entry")?;
            let pc = parse_pc(&entry_raw).ok_or_else(|| format!("invalid --entry {entry_raw:?}"))?;
            let existing = read_existing_overlay(&path, dry_run)?;
            let policy = parse_policy(conflict.as_deref(), ConflictPolicy::Replace)?;
            let mut param_map = BTreeMap::new();
            for kv in params {
                let (k, v) = parse_kv(&kv, "--param")?;
                param_map.insert(k, Stamped::new(v, OverlayProvenance::Analyst));
            }
            let mut type_map = BTreeMap::new();
            for kv in param_types {
                let (k, v) = parse_kv(&kv, "--param-type")?;
                type_map.insert(k, Stamped::new(v, OverlayProvenance::Analyst));
            }
            let return_hint = (ret_name.is_some() || ret_type.is_some() || ret_enum.is_some())
                .then(|| Stamped::new(ReturnLaneHint { name: ret_name, type_hint: ret_type, enum_ref: ret_enum }, OverlayProvenance::Analyst));
            let mut locals = Vec::new();
            for spec in frame_locals {
                locals.push(parse_frame_local(&spec)?);
            }
            for kv in abi_locals {
                let (reg, name) = parse_kv(&kv, "--abi-local")?;
                locals.push(AnchoredLocal {
                    body_id: None,
                    anchor: LocalAnchor::AbiParam(AbiParamAnchor { reg }),
                    name: Stamped::new(name, OverlayProvenance::Analyst),
                    type_hint: None,
                    enum_ref: None,
                    comment: None,
                });
            }
            let op = EditOp::SetFunction {
                key: pc_key(pc).to_string(),
                name: name_arg.map(|v| Stamped::new(v, OverlayProvenance::Analyst)),
                comment: comment_arg.map(|v| Stamped::new(v, OverlayProvenance::Analyst)),
                return_hint,
                param_names: param_map,
                param_types: type_map,
                locals,
            };
            let req = TxRequest { path: &path, sha1: &existing.image_sha1, base: existing.image_base, expected_rev, policy, dry_run };
            if let Some(res) = run_tx(req, &[op], out)? {
                let verb = if res.changed { "updated" } else { "unchanged" };
                writeln!(out, "{verb} function {} (revision {})", pc_key(pc), res.revision.get()).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "delete-fn" => {
            let path = PathBuf::from(path.ok_or("overlay delete-fn requires --overlay")?);
            let entry_raw = entry_arg.ok_or("overlay delete-fn requires --entry")?;
            let pc = parse_pc(&entry_raw).ok_or_else(|| format!("invalid --entry {entry_raw:?}"))?;
            let existing = read_existing_overlay(&path, dry_run)?;
            let op = EditOp::DeleteFunction { key: pc_key(pc).to_string() };
            let req = TxRequest { path: &path, sha1: &existing.image_sha1, base: existing.image_base, expected_rev, policy: ConflictPolicy::Replace, dry_run };
            if let Some(res) = run_tx(req, &[op], out)? {
                let verb = if res.changed { "deleted" } else { "unchanged" };
                writeln!(out, "{verb} function {} (revision {})", pc_key(pc), res.revision.get()).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "set-global" => {
            let path = PathBuf::from(path.ok_or("overlay set-global requires --overlay")?);
            let addr_raw = addr_arg.ok_or("overlay set-global requires --addr")?;
            let addr = parse_address(&addr_raw).ok_or_else(|| format!("invalid --addr {addr_raw:?}"))?;
            let existing = read_existing_overlay(&path, dry_run)?;
            let policy = parse_policy(conflict.as_deref(), ConflictPolicy::Replace)?;
            let op = EditOp::SetGlobal {
                key: format!("{addr:#x}"),
                name: name_arg.map(|v| Stamped::new(v, OverlayProvenance::Analyst)),
                type_hint: type_arg.map(|v| Stamped::new(v, OverlayProvenance::Analyst)),
                comment: comment_arg.map(|v| Stamped::new(v, OverlayProvenance::Analyst)),
            };
            let req = TxRequest { path: &path, sha1: &existing.image_sha1, base: existing.image_base, expected_rev, policy, dry_run };
            if let Some(res) = run_tx(req, &[op], out)? {
                let verb = if res.changed { "updated" } else { "unchanged" };
                writeln!(out, "{verb} global {addr:#x} (revision {})", res.revision.get()).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "delete-global" => {
            let path = PathBuf::from(path.ok_or("overlay delete-global requires --overlay")?);
            let addr_raw = addr_arg.ok_or("overlay delete-global requires --addr")?;
            let addr = parse_address(&addr_raw).ok_or_else(|| format!("invalid --addr {addr_raw:?}"))?;
            let existing = read_existing_overlay(&path, dry_run)?;
            let op = EditOp::DeleteGlobal { key: format!("{addr:#x}") };
            let req = TxRequest { path: &path, sha1: &existing.image_sha1, base: existing.image_base, expected_rev, policy: ConflictPolicy::Replace, dry_run };
            if let Some(res) = run_tx(req, &[op], out)? {
                let verb = if res.changed { "deleted" } else { "unchanged" };
                writeln!(out, "{verb} global {addr:#x} (revision {})", res.revision.get()).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "delete-struct" => {
            let path = PathBuf::from(path.ok_or("overlay delete-struct requires --overlay")?);
            let name = name_arg.ok_or("overlay delete-struct requires --name")?;
            let existing = read_existing_overlay(&path, dry_run)?;
            let op = EditOp::DeleteStruct { name: name.clone() };
            let req = TxRequest { path: &path, sha1: &existing.image_sha1, base: existing.image_base, expected_rev, policy: ConflictPolicy::Replace, dry_run };
            if let Some(res) = run_tx(req, &[op], out)? {
                let verb = if res.changed { "deleted" } else { "unchanged" };
                writeln!(out, "{verb} struct {name} (revision {})", res.revision.get()).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "set-enum" => {
            let path = PathBuf::from(path.ok_or("overlay set-enum requires --overlay")?);
            let name = name_arg.ok_or("overlay set-enum requires --name")?;
            let width: u16 = width_arg.ok_or("overlay set-enum requires --width")?.parse()
                .map_err(|_| "--width expects 8, 16, 32, or 64")?;
            if !matches!(width, 8 | 16 | 32 | 64) {
                return Err("--width expects 8, 16, 32, or 64".into());
            }
            let mut map = BTreeMap::new();
            for kv in members {
                let (k, v) = parse_kv(&kv, "--member")?;
                let val = parse_address(&k).ok_or_else(|| format!("invalid enum member value {k:?}"))?;
                if map.insert(val, Stamped::new(v, OverlayProvenance::Analyst)).is_some() {
                    return Err(format!("duplicate enum member key {val:#x} ({k:?})"));
                }
            }
            let existing = read_existing_overlay(&path, dry_run)?;
            let policy = parse_policy(conflict.as_deref(), ConflictPolicy::Replace)?;
            let op = EditOp::SetEnum { name: name.clone(), def: EnumDef { width, bitflags, members: map } };
            let req = TxRequest { path: &path, sha1: &existing.image_sha1, base: existing.image_base, expected_rev, policy, dry_run };
            if let Some(res) = run_tx(req, &[op], out)? {
                let verb = if res.changed { "updated" } else { "unchanged" };
                writeln!(out, "{verb} enum {name} (revision {})", res.revision.get()).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "delete-enum" => {
            let path = PathBuf::from(path.ok_or("overlay delete-enum requires --overlay")?);
            let name = name_arg.ok_or("overlay delete-enum requires --name")?;
            let existing = read_existing_overlay(&path, dry_run)?;
            let op = EditOp::DeleteEnum { name: name.clone() };
            let req = TxRequest { path: &path, sha1: &existing.image_sha1, base: existing.image_base, expected_rev, policy: ConflictPolicy::Replace, dry_run };
            if let Some(res) = run_tx(req, &[op], out)? {
                let verb = if res.changed { "deleted" } else { "unchanged" };
                writeln!(out, "{verb} enum {name} (revision {})", res.revision.get()).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "set-site-note" => {
            let path = PathBuf::from(path.ok_or("overlay set-site-note requires --overlay")?);
            let entry_raw = entry_arg.ok_or("overlay set-site-note requires --entry")?;
            let pc_raw = pc_arg.ok_or("overlay set-site-note requires --pc")?;
            let comment = comment_arg.ok_or("overlay set-site-note requires --comment")?;
            let entry = parse_pc(&entry_raw).ok_or_else(|| format!("invalid --entry {entry_raw:?}"))?;
            let source = parse_site_pc(entry, &pc_raw)?;
            let existing = read_existing_overlay(&path, dry_run)?;
            let policy = parse_policy(conflict.as_deref(), ConflictPolicy::Replace)?;
            let key = site_key(entry, source).to_string();
            let note = SiteNote {
                comment: Some(Stamped::new(comment, OverlayProvenance::Analyst)),
                ..Default::default()
            };
            let op = EditOp::SetSiteNote { key: key.clone(), note };
            let req = TxRequest { path: &path, sha1: &existing.image_sha1, base: existing.image_base, expected_rev, policy, dry_run };
            if let Some(res) = run_tx(req, &[op], out)? {
                let verb = if res.changed { "updated" } else { "unchanged" };
                writeln!(out, "{verb} site note {key} (revision {})", res.revision.get()).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "delete-site-note" => {
            let path = PathBuf::from(path.ok_or("overlay delete-site-note requires --overlay")?);
            let entry_raw = entry_arg.ok_or("overlay delete-site-note requires --entry")?;
            let pc_raw = pc_arg.ok_or("overlay delete-site-note requires --pc")?;
            let entry = parse_pc(&entry_raw).ok_or_else(|| format!("invalid --entry {entry_raw:?}"))?;
            let source = parse_site_pc(entry, &pc_raw)?;
            let existing = read_existing_overlay(&path, dry_run)?;
            let key = site_key(entry, source).to_string();
            let op = EditOp::DeleteSiteNote { key: key.clone() };
            let req = TxRequest { path: &path, sha1: &existing.image_sha1, base: existing.image_base, expected_rev, policy: ConflictPolicy::Replace, dry_run };
            if let Some(res) = run_tx(req, &[op], out)? {
                let verb = if res.changed { "deleted" } else { "unchanged" };
                writeln!(out, "{verb} site note {key} (revision {})", res.revision.get()).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "import-trace" => {
            let path = PathBuf::from(path.ok_or("overlay import-trace requires --overlay")?);
            let source = PathBuf::from(trace_path.ok_or("overlay import-trace requires --trace")?);
            if usize::from(index_path.is_some()) + usize::from(sha1.is_some()) + usize::from(image.is_set()) > 1 {
                return Err("select only one of --index, --image-sha1 or a guest image".into());
            }
            let index = index_path.map(ir_index::WorkspaceSession::open).transpose()?;
            let header = index.as_ref().map(ir_index::WorkspaceSession::header);
            let image = image.load()?;
            let explicit = base.as_deref().map(|text| ir_index::overlay::parse_address(text).ok_or("--base requires a hexadecimal address")).transpose()?;
            let overlay = update_recovered(&path, sha1.as_deref().or(header.map(|h| h.semantic_contract.sha1.as_str())).or(image.as_ref().map(|image| image.digest())), dry_run)?;
            let inferred = header.and_then(crate::trace_audit::index_base).or(image.as_ref().map(crate::trace_audit::image_base));
            if let (Some(a), Some(b)) = (explicit, inferred) && a != b {
                return Err(format!("--base {a:#x} disagrees with index image base {b:#x}"));
            }
            let overlay_base = overlay_base.as_deref().map(|text| ir_index::overlay::parse_address(text)
                .ok_or("--overlay-base requires a hexadecimal address")).transpose()?;
            let bound_placement = header.and_then(index_base).or(image.as_ref().map(|image| image.load_base()));
            if let (Some(a), Some(b)) = (overlay_base, bound_placement) && a != b {
                return Err(format!("--overlay-base {a:#x} disagrees with bound overlay placement {b:#x}"));
            }
            let placement = bound_placement.or(overlay_base).ok_or(
                "import-trace needs --overlay-base HEX (0 for GBA, matching --base for PIE), or an --index or guest image with known placement",
            )?;
            let trace_base = inferred.or(explicit)
                .ok_or("overlay import-trace requires --index, a guest image or --base for RVA normalization")?;
            if bound_placement.is_none() && placement != trace_base && overlay_base != Some(0) {
                return Err(format!("trace --base {trace_base:#x} conflicts with overlay image_base {placement:#x}"));
            }
            overlay.check_base(Some(placement))?;
            let trace = ir_index::trace::Trace::load(&source, &overlay.image_sha1, trace_base)?;
            let isa = header.map(|h| h.semantic_contract.isa.as_str()).or_else(|| image.as_ref().map(crate::trace_audit::isa));
            let trace = if let Some(isa) = isa { trace.bind_isa(isa)? } else { trace };
            let mut ops = vec![EditOp::SetImageBase { base: placement }];
            ops.extend(trace_hypothesis_ops(&overlay.image_sha1, trace)?);
            let policy = parse_policy(conflict.as_deref(), ConflictPolicy::Fail)?;
            let req = TxRequest { path: &path, sha1: &overlay.image_sha1, base: Some(placement), expected_rev, policy, dry_run };
            if let Some(res) = run_tx(req, &ops, out)? {
                let imported = res.preview.applied.iter().filter(|s| s.starts_with("hypothesis:")).count();
                writeln!(out, "imported {imported} observed-hypothesis record(s) into {}; not proof premises",
                    ir_index::overlay::stores::hypotheses_path(&path).display())
                    .map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "import-c" => {
            let path = PathBuf::from(path.ok_or("overlay import-c requires --overlay")?);
            let header = PathBuf::from(header.ok_or("overlay import-c requires --header")?);
            if image.is_set() && sha1.is_some() { return Err("--image-sha1 and a guest image are mutually exclusive".into()); }
            use c_header::Abi;
            let ptr_bytes = match ptr_bits.as_deref() {
                None => None, Some("32") => Some(4), Some("64") => Some(8),
                Some(_) => return Err("--ptr-bits requires 64 or 32".into()),
            };
            let image = image.load()?;
            let inferred = image.as_ref().map(|image| match image.bytes() {
                ImageBytes::Pe(_) => Abi::Win64, ImageBytes::Elf(_) => Abi::Sysv,
                ImageBytes::Gba { .. } => Abi::Aapcs, ImageBytes::N64(_) => Abi::O32,
            });
            let explicit = match abi.as_deref() {
                None => None, Some("win64") => Some(Abi::Win64), Some("sysv") => Some(Abi::Sysv),
                Some("aapcs") => Some(Abi::Aapcs), Some("o32") => Some(Abi::O32),
                Some(_) => return Err("--abi requires win64, sysv, aapcs or o32".into()),
            };
            if explicit.zip(inferred).is_some_and(|(a, b)| a != b) { return Err("--abi conflicts with guest image".into()); }
            let layout = explicit.or(inferred);
            if layout.zip(ptr_bytes).is_some_and(|(abi, ptr)| abi.ptr() != ptr) {
                return Err("--ptr-bits conflicts with target ABI".into());
            }
            let ptr_bytes = ptr_bytes.or(layout.map(Abi::ptr)).unwrap_or(8);
            let digest = image.as_ref().map(|image| image.digest()).or(sha1.as_deref());
            let overlay = update_recovered(&path, digest, dry_run)?;
            let base = image.as_ref().map(|i| i.load_base()).or(overlay.image_base);
            if let Some(image) = &image {
                overlay.check_base(Some(image.load_base()))?;
            }
            let bytes = read_regular(&header, c_header::MAX_BYTES)?;
            let text = std::str::from_utf8(&bytes).map_err(|e| format!("{}: {e}", header.display()))?;
            let (structs, enums, warnings) = c_header::parse_all_with_warnings(text, ptr_bytes, layout).map_err(|e| format!("{}: {e}", header.display()))?;
            for warning in warnings {
                if dry_run {
                    eprintln!("warning: {warning}");
                } else {
                    writeln!(out, "warning: {warning}").map_err(|e| e.to_string())?;
                }
            }
            let mut ops = Vec::new();
            if let Some(b) = base { ops.push(EditOp::SetImageBase { base: b }); }
            ops.extend(structs.into_iter().map(|(name, def)| EditOp::SetStruct { name, def }));
            ops.extend(enums.into_iter().map(|(name, def)| EditOp::SetEnum { name, def }));
            let policy = parse_policy(conflict.as_deref(), ConflictPolicy::Merge)?;
            let req = TxRequest { path: &path, sha1: &overlay.image_sha1, base, expected_rev, policy, dry_run };
            if let Some(res) = run_tx(req, &ops, out)? {
                format_tx_summary("imported C header", &res, out)?;
            }
            Ok(())
        }
        "apply-batch" => {
            const MAX_BATCH_BYTES: usize = 16 << 20;
            const MAX_BATCH_OPS: usize = 4096;
            #[derive(serde::Deserialize)]
            #[serde(deny_unknown_fields)]
            struct BatchFile {
                #[serde(default)]
                format_version: Option<u32>,
                ops: Vec<EditOp>,
            }
            let path = PathBuf::from(path.ok_or("overlay apply-batch requires --overlay")?);
            let batch_file = PathBuf::from(batch_path.ok_or("overlay apply-batch requires --batch")?);
            if image.is_set() && sha1.is_some() { return Err("--image-sha1 and a guest image are mutually exclusive".into()); }
            let image = image.load()?;
            let digest = image.as_ref().map(|i| i.digest()).or(sha1.as_deref());
            let overlay = update_recovered(&path, digest, dry_run)?;
            let base = image.as_ref().map(|i| i.load_base()).or(overlay.image_base);
            if let Some(image) = &image {
                overlay.check_base(Some(image.load_base()))?;
            }
            let bytes = read_regular(&batch_file, MAX_BATCH_BYTES)?;
            let batch: BatchFile = serde_json::from_slice(&bytes)
                .map_err(|e| format!("{}: invalid batch JSON: {e}", batch_file.display()))?;
            if let Some(v) = batch.format_version && v != 1 {
                return Err(format!("{}: unsupported batch format_version {v}; expected 1", batch_file.display()));
            }
            if batch.ops.is_empty() {
                return Err(format!("{}: batch ops array is empty", batch_file.display()));
            }
            if batch.ops.len() > MAX_BATCH_OPS {
                return Err(format!("{}: batch exceeds {MAX_BATCH_OPS} ops", batch_file.display()));
            }
            let policy = parse_policy(conflict.as_deref(), ConflictPolicy::Fail)?;
            let req = TxRequest { path: &path, sha1: &overlay.image_sha1, base, expected_rev, policy, dry_run };
            if let Some(res) = run_tx(req, &batch.ops, out)? {
                format_tx_summary("applied overlay batch", &res, out)?;
            }
            Ok(())
        }
        "import-dwarf" => {
            let path = PathBuf::from(path.ok_or("overlay import-dwarf requires --overlay")?);
            let elf = PathBuf::from(elf.ok_or("overlay import-dwarf requires --elf")?);
            let bytes = read_regular(&elf, dwarf::MAX_ELF_BYTES)?;
            let digest = crate::inspect::target::hex_digest(arch_common::image_sha1(&bytes));
            let overlay = update_recovered(&path, Some(&digest), dry_run)?;
            let explicit_base = base.as_deref().map(|text| ir_index::overlay::parse_address(text).ok_or("--base requires a hexadecimal address")).transpose()?;
            let (base, ops) = dwarf::propose(&bytes, explicit_base).map_err(|e| format!("{}: {e}", elf.display()))?;
            overlay.check_base(Some(base))?;
            let policy = parse_policy(conflict.as_deref(), ConflictPolicy::Merge)?;
            let req = TxRequest { path: &path, sha1: &overlay.image_sha1, base: Some(base), expected_rev, policy, dry_run };
            if let Some(res) = run_tx(req, &ops, out)? {
                format_tx_summary("imported DWARF info", &res, out)?;
            }
            Ok(())
        }
        _ => Err(USAGE.into()),
    }
}

fn trace_hypothesis_ops(image_sha1: &str, trace: ir_index::trace::Trace) -> Result<Vec<EditOp>, String> {
    use ir_index::overlay::{EvidenceRef, HYPOTHESES_VERSION, HypothesisRecord, HypothesisStatus, OverlayProvenance};
    use serde_json::json;
    let mut ops = Vec::new();
    for row in trace.observations.into_values() {
        let unknown_mode = |pc| ir_index::overlay::PcSelector { pc, context: None }.to_string();
        let entry = unknown_mode(row.entry);
        let site = row.site.map(unknown_mode);
        let at = site.as_deref().unwrap_or("entry");
        let mut push = |id: String, kind: &str, claim| {
            let id = format!("trace-{entry}-{at}-{id}");
            let record = HypothesisRecord {
                format_version: HYPOTHESES_VERSION,
                id,
                entry: entry.clone(),
                entry_mode_unknown: true,
                kind: kind.into(),
                claim,
                evidence_refs: vec![EvidenceRef {
                    kind: "trace-import".into(),
                    reference: at.into(),
                    image_sha1: Some(image_sha1.to_ascii_lowercase()),
                }],
                legacy_status: Some(HypothesisStatus::Hypothesis),
                provenance: OverlayProvenance::ObservedHypothesis,
                notes: None,
            };
            ops.push(EditOp::UpsertHypothesis { record });
        };
        for reg in row.non_null_regs {
            push(format!("non-null-{reg}"), "non-null", json!({"site":site, "reg":reg}));
        }
        for (reg, [min, max]) in row.reg_ranges {
            push(format!("reg-range-{reg}-{min:x}-{max:x}"), "reg-range",
                json!({"site":site, "reg":reg, "min":format!("{min:#x}"), "max":format!("{max:#x}")}));
        }
    }
    Ok(ops)
}

fn overlay_search(
    overlay: &Overlay,
    pattern: Option<&str>,
    provenance_filter: Option<&str>,
    kind_filter: &str,
    limit: Option<usize>,
    json: bool,
    out: &mut impl Write,
) -> Result<(), String> {
    let normalize_prov = |s: &str| -> String {
        s.chars().filter(|c| !matches!(c, '-' | '_')).flat_map(char::to_lowercase).collect()
    };
    let valid_provenances = [
        OverlayProvenance::Analyst,
        OverlayProvenance::Agent,
        OverlayProvenance::Imported,
        OverlayProvenance::EvaluatedConstant,
        OverlayProvenance::Rtti,
        OverlayProvenance::DebugInfo,
        OverlayProvenance::ObservedHypothesis,
    ];
    let prov_needle = if let Some(raw) = provenance_filter {
        let norm = normalize_prov(raw);
        if !valid_provenances.iter().any(|p| normalize_prov(&p.to_string()) == norm) {
            return Err(format!(
                "--provenance {raw:?}: expected analyst, agent, imported, evaluated-constant, rtti, debug-info, or observed-hypothesis"
            ));
        }
        Some(norm)
    } else {
        None
    };
    let needle = pattern.map(str::to_lowercase);
    let mut hits = Vec::<serde_json::Value>::new();
    let matches_text = |text: &str| needle.as_deref().is_none_or(|n| text.to_lowercase().contains(n));
    let matches_prov = |prov: &str| prov_needle.as_deref().is_none_or(|p| normalize_prov(prov) == p);
    let mut push = |kind: &str, key: &str, field: &str, value: &str, prov: &str| {
        if (kind_filter == "all" || kind_filter == kind) && matches_text(value) && matches_prov(prov) {
            hits.push(serde_json::json!({
                "kind": kind,
                "key": key,
                "field": field,
                "value": value,
                "provenance": prov,
            }));
        }
    };
    for (key, note) in &overlay.functions {
        if let Some(s) = &note.name { push("fn", key, "name", &s.value, &s.provenance.to_string()); }
        if let Some(s) = &note.comment { push("fn", key, "comment", &s.value, &s.provenance.to_string()); }
        if let Some(s) = &note.return_hint {
            let prov = s.provenance.to_string();
            if let Some(name) = &s.value.name { push("fn", key, "return_name", name, &prov); }
            if let Some(ty) = &s.value.type_hint { push("fn", key, "return_type", ty, &prov); }
            if let Some(en) = &s.value.enum_ref { push("fn", key, "return_enum", en, &prov); }
        }
        for (reg, s) in &note.param_names { push("fn", key, &format!("param:{reg}"), &s.value, &s.provenance.to_string()); }
        for (reg, s) in &note.param_types { push("fn", key, &format!("param_type:{reg}"), &s.value, &s.provenance.to_string()); }
        for local in &note.locals {
            let prov = local.name.provenance.to_string();
            push("fn", key, "local", &local.name.value, &prov);
            if let Some(s) = &local.type_hint { push("fn", key, "local_type", &s.value, &s.provenance.to_string()); }
            if let Some(en) = &local.enum_ref { push("fn", key, "local_enum", en, &prov); }
            if let Some(c) = &local.comment { push("fn", key, "local_comment", &c.value, &c.provenance.to_string()); }
        }
    }
    for (key, note) in &overlay.globals {
        if let Some(s) = &note.name { push("global", key, "name", &s.value, &s.provenance.to_string()); }
        if let Some(s) = &note.type_hint { push("global", key, "type", &s.value, &s.provenance.to_string()); }
        if let Some(s) = &note.comment { push("global", key, "comment", &s.value, &s.provenance.to_string()); }
    }
    for (name, def) in &overlay.structs {
        // Struct and enum names carry no independent provenance stamp; do not borrow a child's stamp.
        push("struct", name, "name", name, "unstamped");
        for f in &def.fields {
            let fprov = f.provenance.to_string();
            let off = ir_index::display::Offset(i128::from(f.offset));
            push("struct", name, &format!("field:{off}"), &f.name, &fprov);
            if let Some(t) = &f.type_hint {
                push("struct", name, &format!("field_type:{off}"), t, &fprov);
            }
            if let Some(en) = &f.enum_ref {
                push("struct", name, &format!("field_enum:{off}"), en, &fprov);
            }
            if let Some(c) = &f.comment {
                push("struct", name, &format!("field_comment:{off}"), c, &fprov);
            }
        }
    }
    for (name, def) in &overlay.enums {
        push("enum", name, "name", name, "unstamped");
        for (val, label) in &def.members {
            push("enum", name, &format!("member:{val:#x}"), &label.value, &label.provenance.to_string());
        }
    }
    for (key, note) in &overlay.site_notes {
        let eval_prov = note.evaluated_provenance.map_or_else(|| "unstamped".to_owned(), |p| p.to_string());
        if let Some(s) = &note.comment { push("site", key, "comment", &s.value, &s.provenance.to_string()); }
        if let Some(s) = &note.decoded_string { push("site", key, "decoded_string", s, &eval_prov); }
        if let Some(s) = &note.decoded_utf16le { push("site", key, "decoded_utf16le", s, &eval_prov); }
        if let Some(s) = &note.evaluated_bytes_hex { push("site", key, "evaluated_bytes_hex", s, &eval_prov); }
    }
    let total = hits.len();
    if let Some(cap) = limit { hits.truncate(cap); }
    let omitted = total.saturating_sub(hits.len());
    if json {
        let doc = serde_json::json!({
            "query": "overlay-search",
            "total_matches": total,
            "omitted_matches": omitted,
            "matches": hits,
        });
        serde_json::to_writer(&mut *out, &doc).map_err(|e| e.to_string())?;
        return writeln!(out).map_err(|e| e.to_string());
    }
    writeln!(out, "Overlay search: {total} match(es) (presentation-only; not proof premises)").map_err(|e| e.to_string())?;
    for h in &hits {
        writeln!(out, "  {} {} {}={} [{}]",
            ir_eval::bytes::escape_safe_text(h["kind"].as_str().unwrap_or("")),
            ir_eval::bytes::escape_safe_text(h["key"].as_str().unwrap_or("")),
            ir_eval::bytes::escape_safe_text(h["field"].as_str().unwrap_or("")),
            ir_eval::bytes::escape_safe_text(h["value"].as_str().unwrap_or("")),
            ir_eval::bytes::escape_safe_text(h["provenance"].as_str().unwrap_or("")))
            .map_err(|e| e.to_string())?;
    }
    if omitted != 0 {
        writeln!(out, "  ... {omitted} match(es) omitted (adjust --limit)").map_err(|e| e.to_string())?;
    }
    Ok(())
}

fn read_regular(path: &Path, max: usize) -> Result<Vec<u8>, String> {
    use std::io::Read;
    if !std::fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?.is_file() {
        return Err(format!("{}: expected a regular file", path.display()));
    }
    let mut bytes = Vec::new();
    std::fs::File::open(path).map_err(|e| format!("{}: {e}", path.display()))?
        .take(max as u64 + 1).read_to_end(&mut bytes).map_err(|e| format!("{}: {e}", path.display()))?;
    if bytes.len() > max { return Err(format!("{}: exceeds {max} bytes", path.display())); }
    Ok(bytes)
}
