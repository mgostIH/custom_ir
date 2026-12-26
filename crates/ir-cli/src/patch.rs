//! CLI patch-set management (`custom-ir patch ...`) and shared helpers for
//! `--patch PATH` single-function local re-analysis across CLI commands.
use std::{
    collections::BTreeSet,
    io::Write,
    path::{Path, PathBuf},
};

use ir_image::{AdmittedImage, AdmissionPolicy, ImageRevision, ImageSource, PatchEdit, PatchSet, PlacementRequest, RevisionId};
use ir_index::PatchImpact;
use ir_workbench::workspace::patches::{
    self, PATCH_SET_VERSION, PatchEditFile, PatchSetFile, ReboundOverlay, decode_hex_bytes,
    export_patched_bytes, list_workspace_patches_tolerant, parse_hex_u64, read_patch_file,
};
use serde_json::json;

use crate::{format::TextFormat, image_bytes::Image};

pub(crate) const USAGE: &str = r#"Usage: custom-ir patch init (--file FILE [--name NAME] | --workspace DIR --name NAME) IMAGE
       custom-ir patch add SET IMAGE --addr ADDR --original HEX --replacement HEX [--label TEXT]
       custom-ir patch remove SET IMAGE --addr ADDR
       custom-ir patch list --workspace DIR [--format text|json]
       custom-ir patch show SET [--format text|json]
       custom-ir patch verify SET IMAGE [--format text|json]
       custom-ir patch impact SET IMAGE --index FILE [--cache FILE] [--format text|json]
       custom-ir patch export SET IMAGE --out NEW_FILE

Record fixed-length byte changes without editing the input binary.
Example: custom-ir patch init --file edits.json --elf app.elf

SET    --file FILE or --workspace DIR --name NAME for DIR/patches/NAME.json.
       With --file, init can store a name without changing the path. Use 1 to 64
       ASCII letters, digits, dots, underscores or hyphens. No leading/trailing
       dot, double dot or reserved name such as base.
IMAGE  --elf PATH [--base ADDR] | --pe PATH [--base ADDR] | --n64 ROM |
       --rom GBA_ROM | --real [GBA_ROM|DIR] | --real --checkout DIR
       --real DIR reads a matched GBA ELF and ROM; omit DIR for the configured
       checkout. --base sets the load address (PIE default 0x555555554000,
       PE default preferred base). ELF and PE files: up to 512 MiB.
       Use the same image and placement each time.

init    Create a new empty patch set. The file is a JSON object with
        "format_version": 1, base_sha1, target, static_base, revision_id,
        edits and optional name at the top level, not under a patch_set key.
        Each edit has addr, original_hex, replacement_hex and optional label.
        File limit: 2 MiB. Choose an unused --file path or workspace name.
add     Check --original against the base image and update the set in place.
        --addr is a guest virtual address, not a file offset. ADDR is decimal
        unless prefixed with 0x. Supply different, equal-length strings of hex
        byte pairs without spaces. --label adds a note (256 bytes, no controls).
        Up to 4096 disjoint edits and 64 KiB changed bytes per set.
remove  Update the set in place, deleting the edit starting at --addr.
list    Scan patches/*.json and report skipped files (256 sets, 1024 entries).
show    Print the stored set without loading an image.
verify  Check identity, placement and original bytes in memory, not behavioral
        equivalence. JSON also lists up to 64 affected function names.
impact  Find patched functions, data readers, proof dependents, callers and
        the reanalysis cone in the matching base index. A bounded revision
        probe checks transfer coverage; gaps may invalidate the whole index.
        --cache must be a query cache of that exact index.
export  Write a new, private, non-executable --out file in an existing directory.
        ELF/PE edits need contiguous, unambiguous file backing. N64 output
        uses normalized z64 byte order.

Reports default to text. Patch storage and export require Linux x86 or x86-64.
Use a separate patch file, not a presentation overlay."#;

pub(crate) struct PatchMeta {
    pub base_sha1: String,
    pub effective_sha1: String,
    pub static_base: u64,
    pub revision_id: RevisionId,
    pub patches: PatchSet,
}

impl PatchMeta {
    pub(crate) fn from_revision(rev: &ImageRevision) -> Self {
        Self {
            base_sha1: rev.base_sha1().to_owned(),
            effective_sha1: rev.effective_sha1().to_owned(),
            static_base: rev.admitted_image().load_base(),
            revision_id: rev.revision_id(),
            patches: rev.patches().clone(),
        }
    }

    pub(crate) fn is_patched(&self) -> bool {
        !self.patches.is_empty()
    }

    pub(crate) fn unavailable_note(&self, index_sha1: &str) -> String {
        format!(
            "Unavailable (patched revision {}; base index covers base {index_sha1})",
            self.revision_id.short()
        )
    }

    pub(crate) fn json(&self, index_joins: Option<&str>) -> serde_json::Value {
        let mut obj = json!({
            "revision_id": self.revision_id.to_id_string(),
            "short_id": self.revision_id.short(),
            "base_sha1": self.base_sha1,
            "effective_sha1": self.effective_sha1,
            "patched": self.is_patched(),
            "edit_count": self.patches.edits().len(),
            "total_bytes": self.patches.total_bytes(),
        });
        if let Some(note) = index_joins {
            obj["index_joins"] = serde_json::Value::String(note.to_owned());
        }
        obj
    }
}

pub(crate) use ir_sdk::patch::AffectedSymbols;

pub(crate) fn affected_symbols_summary(base: &AdmittedImage, patches: &PatchSet) -> AffectedSymbols {
    ir_sdk::patch::affected_symbols_summary(base, patches)
}

pub(crate) fn load_and_bind(patch_path: &Path, base: &AdmittedImage) -> Result<ImageRevision, String> {
    ir_sdk::patch::load_and_bind(patch_path, base).map_err(|e| e.to_string())
}

pub(crate) fn apply_to_image(base: Image, patch_path: &Path) -> Result<(Image, PatchMeta), String> {
    let path = base.path.clone();
    let rev = load_and_bind(patch_path, &base)?;
    let meta = PatchMeta::from_revision(&rev);
    Ok((Image::from_admitted(path, rev.into_admitted()), meta))
}

pub(crate) fn rebind_overlay(
    overlay: &ir_index::overlay::Overlay,
    base: &AdmittedImage,
    patch_meta: &PatchMeta,
    func_bounds: Option<(u64, u64)>,
) -> Result<ReboundOverlay, String> {
    ir_sdk::patch::rebind_overlay(overlay, base, &patch_meta.patches, func_bounds)
        .map_err(|e| e.to_string())
}

/// Admit an image together with its raw backing bytes (and optional source file path for export safety).
pub(crate) struct RawImage {
    pub image: Image,
    pub raw_bytes: Vec<u8>,
    pub source_file: PathBuf,
}

const MAX_EXECUTABLE_BYTES: usize = 512 << 20;

pub(crate) fn load_raw_image(
    elf: Option<&Path>,
    pe: Option<&Path>,
    n64: Option<&Path>,
    rom: Option<&Path>,
    real: Option<Option<&Path>>,
    checkout: Option<&Path>,
    base: Option<u64>,
) -> Result<RawImage, String> {
    let selected = usize::from(elf.is_some())
        + usize::from(pe.is_some())
        + usize::from(n64.is_some())
        + usize::from(rom.is_some())
        + usize::from(real.is_some());
    if selected != 1 {
        return Err("choose exactly one image input: --elf, --pe, --n64, --rom, or --real".into());
    }
    if base.is_some() && elf.is_none() && pe.is_none() {
        return Err("--base requires --elf or --pe".into());
    }
    if checkout.is_some() && real.is_none() {
        return Err("--checkout requires --real".into());
    }
    if let Some(path) = elf {
        let raw_bytes = ir_core::io::read_file(path, MAX_EXECUTABLE_BYTES)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let image = Image::admit(path, ImageSource::Elf(&raw_bytes), base)?;
        return Ok(RawImage { image, raw_bytes, source_file: path.to_path_buf() });
    }
    if let Some(path) = pe {
        let raw_bytes = ir_core::io::read_file(path, MAX_EXECUTABLE_BYTES)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let image = Image::admit(path, ImageSource::Pe(&raw_bytes), base)?;
        return Ok(RawImage { image, raw_bytes, source_file: path.to_path_buf() });
    }
    if let Some(path) = n64 {
        let raw_bytes = ir_core::io::read_file(path, ir_image::n64::MAX_ROM_BYTES)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let image = Image::admit(path, ImageSource::N64(raw_bytes.clone()), None)?;
        return Ok(RawImage { image, raw_bytes, source_file: path.to_path_buf() });
    }
    if let Some(path) = rom {
        let raw_bytes = ir_core::io::read_file(path, gba_image::MAX_ROM_BYTES)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let admitted = ir_image::admit(
            ImageSource::Gba { rom: &raw_bytes, symbols: None },
            PlacementRequest::default(),
            AdmissionPolicy::AllowRawCartridge,
        )
        .map_err(|e| e.to_string())?;
        return Ok(RawImage {
            image: Image::from_admitted(path.to_path_buf(), admitted),
            raw_bytes,
            source_file: path.to_path_buf(),
        });
    }
    let direct = real.expect("one selected");
    match (direct, checkout) {
        (Some(p), None) if p.is_file() => {
            let raw_bytes = ir_core::io::read_file(p, gba_image::MAX_ROM_BYTES)
                .map_err(|e| format!("{}: {e}", p.display()))?;
            let admitted = ir_image::admit(
                ImageSource::Gba { rom: &raw_bytes, symbols: None },
                PlacementRequest::default(),
                AdmissionPolicy::AllowRawCartridge,
            )
            .map_err(|e| e.to_string())?;
            Ok(RawImage {
                image: Image::from_admitted(p.to_path_buf(), admitted),
                raw_bytes,
                source_file: p.to_path_buf(),
            })
        }
        (d, c) => {
            let dir = gba_image::checkout(
                crate::image_bytes::real_dir(d.map(Path::to_path_buf), c.map(Path::to_path_buf))?,
            )?;
            let Some(gba_image::Images { elf: elf_bytes, rom: rom_bytes }) = gba_image::read_images(&dir)? else {
                return Err(format!("missing GBA cartridge ELF or ROM in {}", dir.display()));
            };
            let source_file = dir.join("pokeemerald.gba");
            let image = Image::cartridge(dir, rom_bytes.clone(), elf_bytes)?;
            Ok(RawImage { image, raw_bytes: rom_bytes, source_file })
        }
    }
}

#[cfg(test)]
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

#[test]
fn patched_decode_budget_preserves_the_first_blocker() {
    let mut bytes = pe_fixture::fixture(false);
    let at = pe_fixture::file_offset(&bytes, pe_fixture::ENTRY_RVA);
    // Discovery visits fallthrough first. SHA1MSG1 terminates that arm
    // unmodeled; only the taken sibling can request a third decode.
    bytes[at..at + 7].copy_from_slice(&[
        0x74, 0x04,             // jz .return
        0x0f, 0x38, 0xc9, 0xc0, // sha1msg1 %xmm0,%xmm0
        0xc3,                   // .return: ret
    ]);
    let image = ir_image::admit(ImageSource::Pe(&bytes), PlacementRequest::default(), AdmissionPolicy::default()).expect("PE");
    let pc = ir_analysis::Pc(arch_common::registers::x86::LONG.0, image.load_base() + u64::from(pe_fixture::ENTRY_RVA));
    for (mut budget, expected, remaining) in [
        (1, "patched_decode_budget_hit", 0),
        (2, "patched_unmodeled", 0), // the sibling's budget hit must not replace the first blocker
        (4, "patched_unmodeled", 1), // both arms visited, exactly three decodes
    ] {
        assert_eq!(ir_sdk::patch::probe_patched_calls(&image, pc, Default::default(), &BTreeSet::new(), &mut budget), Err(expected));
        assert_eq!(budget, remaining);
    }
}

#[derive(serde::Serialize)]
struct Revision<'a> {
    revision_id: String,
    base_sha1: &'a str,
    effective_sha1: &'a str,
    edit_count: usize,
}

#[derive(serde::Serialize)]
pub(crate) struct ImpactReport<'a> {
    #[serde(flatten)]
    revision: Revision<'a>,
    #[serde(flatten)]
    impact: PatchImpact<'a>,
}

impl ImpactReport<'_> {
    pub(crate) fn write_json(&self, out: &mut impl Write) -> Result<(), String> {
        ir_index::display::write_address_json(out, self).map_err(|e| e.to_string())?;
        writeln!(out).map_err(|e| e.to_string())
    }

    pub(crate) fn write_page(&self, section: Option<&str>, offset: usize, limit: usize,
        members: Option<(usize, usize)>, out: &mut impl Write) -> Result<(usize, bool), String> {
        #[derive(serde::Serialize)]
        struct Page<'a, T> {
            #[serde(flatten)]
            revision: &'a Revision<'a>,
            #[serde(flatten)]
            page: T,
        }
        let (count, nestable, page) = self.impact.page(section, offset, limit, members)?;
        ir_index::display::write_address_json(out, &Page { revision: &self.revision, page }).map_err(|e| e.to_string())?;
        Ok((count, nestable))
    }
}

pub(crate) fn impact<'a>(
    base: &'a Image, effective: &'a AdmittedImage, patches: &PatchSet, index: &'a ir_index::Index,
) -> Result<ImpactReport<'a>, String> {
    let impact = ir_sdk::patch::analyze_patch_impact_images(base, effective, patches, index)
        .map_err(|e| e.to_string())?
        .into_inner();
    Ok(ImpactReport {
        revision: Revision {
            revision_id: effective.revision_id().to_id_string(),
            base_sha1: base.digest(),
            effective_sha1: effective.digest(),
            edit_count: patches.edits().len(),
        },
        impact,
    })
}

pub(crate) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut it = args.into_iter().peekable();
    let Some(sub) = it.next() else {
        return writeln!(out, "{USAGE}").map_err(|e| e.to_string());
    };
    if matches!(sub.as_str(), "--help" | "-h" | "help") {
        return writeln!(out, "{USAGE}").map_err(|e| e.to_string());
    }
    let mut file: Option<PathBuf> = None;
    let mut workspace: Option<PathBuf> = None;
    let mut name: Option<String> = None;
    let mut elf: Option<PathBuf> = None;
    let mut pe: Option<PathBuf> = None;
    let mut n64: Option<PathBuf> = None;
    let mut rom: Option<PathBuf> = None;
    let mut real: Option<Option<PathBuf>> = None;
    let mut checkout: Option<PathBuf> = None;
    let mut base: Option<u64> = None;
    let mut addr: Option<u64> = None;
    let mut orig: Option<String> = None;
    let mut repl: Option<String> = None;
    let mut label: Option<String> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut format = TextFormat::Text;
    let mut index = None;
    let mut cache = None;
    let mut seen = BTreeSet::new();

    while let Some(flag) = it.next() {
        if sub == "impact" {
            if matches!(flag.as_str(), "--addr" | "--original" | "--replacement" | "--label" | "--out") {
                return Err(format!("patch impact does not accept {flag}"));
            }
            if !seen.insert(flag.clone()) { return Err(format!("patch impact: repeated {flag}")); }
        }
        let mut take_val = || {
            it.next()
                .filter(|v| !v.is_empty() && !v.starts_with("--"))
                .ok_or_else(|| format!("{flag} requires a value"))
        };
        match flag.as_str() {
            "--file" => file = Some(PathBuf::from(take_val()?)),
            "--workspace" => workspace = Some(PathBuf::from(take_val()?)),
            "--name" => name = Some(take_val()?),
            "--elf" => elf = Some(PathBuf::from(take_val()?)),
            "--pe" => pe = Some(PathBuf::from(take_val()?)),
            "--n64" => n64 = Some(PathBuf::from(take_val()?)),
            "--rom" => rom = Some(PathBuf::from(take_val()?)),
            "--real" => real = Some(crate::image_bytes::optional_path(&mut it)?.map(PathBuf::from)),
            "--checkout" => checkout = Some(PathBuf::from(crate::image_bytes::checkout_path(&mut it)?)),
            "--base" => base = Some(parse_hex_u64(&take_val()?, "--base")?),
            "--addr" => addr = Some(parse_hex_u64(&take_val()?, "--addr")?),
            "--original" => orig = Some(take_val()?),
            "--replacement" => repl = Some(take_val()?),
            "--label" => label = Some(take_val()?),
            "--out" => out_path = Some(PathBuf::from(take_val()?)),
            "--index" if sub == "impact" => index = Some(take_val()?),
            "--cache" if sub == "impact" => cache = Some(take_val()?),
            "--format" => {
                format = match take_val()?.as_str() {
                    "text" => TextFormat::Text,
                    "json" => TextFormat::Json,
                    other => return Err(format!("unknown --format {other:?}; expected text or json")),
                };
            }
            "--help" | "-h" => return writeln!(out, "{USAGE}").map_err(|e| e.to_string()),
            other => return Err(format!("unknown option {other:?}\n\n{USAGE}")),
        }
    }

    let load_img = || {
        load_raw_image(
            elf.as_deref(),
            pe.as_deref(),
            n64.as_deref(),
            rom.as_deref(),
            real.as_ref().map(|o| o.as_deref()),
            checkout.as_deref(),
            base,
        )
    };

    let resolve_patch_path = |cmd: &str| -> Result<PathBuf, String> {
        match (&file, &workspace, &name) {
            (Some(p), None, _) => Ok(p.clone()),
            (None, Some(ws), Some(n)) => {
                patches::validate_patch_name(n)?;
                Ok(ws.join(patches::PATCHES_DIR).join(format!("{n}.json")))
            }
            (Some(_), Some(_), _) => Err(format!("patch {cmd}: use either --file FILE or --workspace DIR --name NAME, not both")),
            _ => Err(format!("patch {cmd} requires --file PATCH.json or --workspace DIR --name NAME")),
        }
    };

    match sub.as_str() {
        "init" => {
            let patch_path = resolve_patch_path("init")?;
            if patch_path.file_name().and_then(|n| n.to_str()) == Some(patches::PATCH_LOCK_FILE) {
                return Err(format!("patch init: {} is reserved for locking; choose a different --file path", patches::PATCH_LOCK_FILE));
            }
            if let Some(n) = &name {
                patches::validate_patch_name(n)?;
            }
            let raw = load_img()?;
            if let (Ok(a), Ok(b)) = (std::fs::canonicalize(&raw.source_file), std::fs::canonicalize(&patch_path))
                && a == b
            {
                return Err(format!("patch init: refusing to overwrite the original input binary {}; choose a new patch path", raw.source_file.display()));
            }
            let ps = PatchSetFile::new_empty(name.clone(), &raw.image);
            let written_path = if let (None, Some(ws), Some(n)) = (&file, &workspace, &name) {
                patches::save_workspace_patch_mode(ws, n, &ps, false)?
            } else {
                patches::write_patch_file_exclusive(&patch_path, &ps)?;
                patch_path
            };
            writeln!(
                out,
                "Initialized patch set {} (base={}, target={}, format_version={PATCH_SET_VERSION})",
                written_path.display(),
                ps.base_sha1,
                ps.target
            )
            .map_err(|e| e.to_string())
        }
        "add" => {
            let patch_path = resolve_patch_path("add")?;
            let addr = addr.ok_or("patch add requires --addr HEX")?;
            let orig_hex = orig.ok_or("patch add requires --original HEX")?;
            let repl_hex = repl.ok_or("patch add requires --replacement HEX")?;
            let raw = load_img()?;
            let edit = PatchEdit::new(
                addr,
                decode_hex_bytes(&orig_hex, "--original")?,
                decode_hex_bytes(&repl_hex, "--replacement")?,
                label,
            )
            .map_err(|e| e.to_string())?;
            let single = PatchSet::from_edits(vec![edit]).map_err(|e| e.to_string())?;
            let next_rev = patches::with_patch_file_lock(&patch_path, |lock| {
                let current = lock.read()?;
                let rev = current.bind_and_apply(&raw.image)?;
                let merged = rev.patches().compose(&single).map_err(|e| e.to_string())?;
                let next_rev = raw.image.with_patch_set(merged).map_err(|e| e.to_string())?;
                let updated = PatchSetFile::from_revision(current.name, &next_rev);
                lock.write(&updated)?;
                Ok(next_rev)
            })?;
            writeln!(
                out,
                "Updated {} -> revision {} ({} edit(s), {} byte(s))",
                patch_path.display(),
                next_rev.revision_id().short(),
                next_rev.patches().edits().len(),
                next_rev.patches().total_bytes()
            )
            .map_err(|e| e.to_string())
        }
        "remove" => {
            let patch_path = resolve_patch_path("remove")?;
            let addr = addr.ok_or("patch remove requires --addr HEX")?;
            let raw = load_img()?;
            let next_rev = patches::with_patch_file_lock(&patch_path, |lock| {
                let current = lock.read()?;
                let rev = current.bind_and_apply(&raw.image)?;
                let kept: Vec<PatchEdit> = rev
                    .patches()
                    .edits()
                    .iter()
                    .filter(|e| e.addr() != addr)
                    .cloned()
                    .collect();
                if kept.len() == rev.patches().edits().len() {
                    return Err(format!("{}: no patch edit starts at {addr:#x}; use patch show to find the start address", patch_path.display()));
                }
                let next_set = PatchSet::from_edits(kept).map_err(|e| e.to_string())?;
                let next_rev = raw.image.with_patch_set(next_set).map_err(|e| e.to_string())?;
                let updated = PatchSetFile::from_revision(current.name, &next_rev);
                lock.write(&updated)?;
                Ok(next_rev)
            })?;
            writeln!(
                out,
                "Removed edit at {addr:#x} from {} -> revision {} ({} edit(s))",
                patch_path.display(),
                next_rev.revision_id().short(),
                next_rev.patches().edits().len()
            )
            .map_err(|e| e.to_string())
        }
        "list" => {
            let ws = workspace.ok_or("patch list requires --workspace DIR")?;
            let list = list_workspace_patches_tolerant(&ws)?;
            let (entries, skipped) = (list.entries, list.skipped);
            if format == TextFormat::Json {
                let items: Vec<_> = entries
                    .iter()
                    .map(|(n, f)| {
                        json!({
                            "name": n,
                            "revision_id": f.revision_id,
                            "base_sha1": f.base_sha1,
                            "target": f.target,
                            "static_base": f.static_base,
                            "edit_count": f.edits.len(),
                        })
                    })
                    .collect();
                let skipped_json: Vec<_> = skipped
                    .iter()
                    .map(|(file, reason)| json!({"file": file, "reason": reason}))
                    .collect();
                let text = serde_json::to_string_pretty(&json!({
                    "format_version": PATCH_SET_VERSION,
                    "patches": items,
                    "skipped": skipped_json,
                }))
                .map_err(|e| e.to_string())?;
                return writeln!(out, "{text}").map_err(|e| e.to_string());
            }
            if entries.is_empty() && skipped.is_empty() {
                return writeln!(out, "(no patch sets)").map_err(|e| e.to_string());
            }
            for (n, f) in entries {
                writeln!(out, "{n}\t{}\t{}\t{} edit(s)", &f.revision_id[..f.revision_id.len().min(12)], f.target, f.edits.len())
                    .map_err(|e| e.to_string())?;
            }
            for (file, reason) in skipped {
                writeln!(out, "skipped\t{file}\t{reason}").map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        "show" => {
            let patch_path = resolve_patch_path("show")?;
            let parsed = read_patch_file(&patch_path)?;
            if format == TextFormat::Json {
                let text = serde_json::to_string_pretty(&parsed).map_err(|e| e.to_string())?;
                return writeln!(out, "{text}").map_err(|e| e.to_string());
            }
            writeln!(
                out,
                "patch_set v{} revision={} target={} static_base={} base_sha1={} ({} edit(s))",
                parsed.format_version, parsed.revision_id, parsed.target, parsed.static_base, parsed.base_sha1, parsed.edits.len()
            )
            .map_err(|e| e.to_string())?;
            for edit in &parsed.edits {
                write_edit_line(out, edit)?;
            }
            Ok(())
        }
        "verify" => {
            let patch_path = resolve_patch_path("verify")?;
            let raw = load_img()?;
            let parsed = read_patch_file(&patch_path)?;
            let rev = parsed.bind_and_apply(&raw.image)?;
            let meta = PatchMeta::from_revision(&rev);
            let sym = affected_symbols_summary(&raw.image, &meta.patches);
            if format == TextFormat::Json {
                let text = serde_json::to_string_pretty(&json!({
                    "verified": true,
                    "patch": meta.json(None),
                    "affected_symbols": sym.shown,
                    "affected_symbols_total": sym.total,
                    "affected_symbols_omitted": sym.omitted,
                    "edits": parsed.edits,
                }))
                .map_err(|e| e.to_string())?;
                return writeln!(out, "{text}").map_err(|e| e.to_string());
            }
            writeln!(
                out,
                "OK revision={} base={} effective={} ({} edit(s), {} byte(s))",
                meta.revision_id.short(),
                meta.base_sha1,
                meta.effective_sha1,
                meta.patches.edits().len(),
                meta.patches.total_bytes()
            )
            .map_err(|e| e.to_string())
        }
        "impact" => {
            let index = index.ok_or("patch impact requires --index FILE")?;
            if file.is_some() && name.is_some() { return Err("patch impact: --name requires --workspace".into()); }
            let patch_path = resolve_patch_path("impact")?;
            let raw = load_img()?;
            let revision = load_and_bind(&patch_path, &raw.image)?;
            let mut session = crate::query::open(&index, cache.as_deref())?;
            let report = impact(&raw.image, revision.admitted_image(), revision.patches(), session.report_snapshot()?)?;
            if format == TextFormat::Json { return report.write_json(out); }
            writeln!(out, "Patch impact revision={} ({} edits)", revision.revision_id().short(), report.revision.edit_count)
                .map_err(|e| e.to_string())?;
            report.impact.write_text(out).map_err(|e| e.to_string())
        }
        "export" => {
            let patch_path = resolve_patch_path("export")?;
            let dst = out_path.ok_or("patch export requires --out NEW_BINARY")?;
            let raw = load_img()?;
            if let (Ok(a), Ok(b)) = (std::fs::canonicalize(&raw.source_file), std::fs::canonicalize(&dst))
                && a == b
            {
                return Err(format!("patch export: refusing to overwrite the original input binary {}; choose a new --out path", raw.source_file.display()));
            }
            let parsed = read_patch_file(&patch_path)?;
            let rev = parsed.bind_and_apply(&raw.image)?;
            let patched_bytes = export_patched_bytes(&raw.image, &raw.raw_bytes, &rev)?;
            patches::write_new_file_safe(&dst, &patched_bytes)?;
            writeln!(
                out,
                "Exported {} byte(s) for revision {} to {} (source {} untouched)",
                patched_bytes.len(),
                rev.revision_id().short(),
                dst.display(),
                raw.source_file.display()
            )
            .map_err(|e| e.to_string())
        }
        other => Err(format!("unknown patch subcommand {other:?}\n\n{USAGE}")),
    }
}

fn write_edit_line(out: &mut impl Write, edit: &PatchEditFile) -> Result<(), String> {
    let lbl = edit.label.as_deref().unwrap_or("");
    writeln!(out, "  {}  {} -> {}  {}", edit.addr, edit.original_hex, edit.replacement_hex, lbl)
        .map_err(|e| e.to_string())
}
