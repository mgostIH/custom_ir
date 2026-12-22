use ir_image::ImageBytes;
use std::{io::Write, path::{Path, PathBuf}};

use ir_index::overlay::Overlay;

use crate::image_bytes::Options as ImageOptions;

mod c_header;
mod dwarf;

pub(crate) const USAGE: &str = "Usage: custom-ir overlay init --output PATH (--pe|--elf|--real|--n64) IMAGE\n\
  custom-ir overlay migrate --overlay PATH\n\
  custom-ir overlay import-c --header PATH --overlay PATH [--abi win64|sysv|aapcs|o32] [--ptr-bits 64|32]\n\
      [--image-sha1 SHA1 | (--pe|--elf|--real|--n64) IMAGE]\n\
  custom-ir overlay import-dwarf --elf PATH --overlay PATH [--base HEX]\n\
  custom-ir overlay import-trace --trace FILE --overlay PATH [--index INDEX | --image-sha1 SHA1 | (--pe|--elf|--real|--n64) IMAGE]\n\
      [--base HEX] [--overlay-base HEX]\n\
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

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter().peekable();
    let Some(command) = args.next() else { return Err(USAGE.into()); };
    if matches!(command.as_str(), "-h" | "--help") {
        return writeln!(out, "{USAGE}").map_err(|e| e.to_string());
    }
    let (mut output, mut path, mut header, mut elf, mut sha1, mut ptr_bits) = (None, None, None, None, None, None);
    let (mut abi, mut base) = (None, None);
    let mut image = ImageOptions::default();
    let (mut trace_path, mut index_path) = (None, None);
    let mut overlay_base = None;
    while let Some(flag) = args.next() {
        let slot = match (command.as_str(), flag.as_str()) {
            ("init", "--output") => &mut output,
            ("import-c", "--header") => &mut header,
            ("import-c", "--ptr-bits") => &mut ptr_bits,
            ("import-c", "--abi") => &mut abi,
            ("import-c" | "import-dwarf" | "import-trace" | "migrate", "--overlay") => &mut path,
            ("import-dwarf", "--base") => &mut base,
            ("import-c", "--image-sha1") => &mut sha1,
            ("import-dwarf", "--elf") => &mut elf,
            ("import-trace", "--trace") => &mut trace_path,
            ("import-trace", "--index") => &mut index_path,
            ("import-trace", "--image-sha1") => &mut sha1,
            ("import-trace", "--base") => &mut base,
            ("import-trace", "--overlay-base") => &mut overlay_base,
            ("init" | "import-c" | "import-trace", _) if image.take(&flag, &mut args)? => continue,
            _ => return Err(format!("unknown overlay command or option {command} {flag}\n{USAGE}")),
        };
        if slot.replace(argument(&flag, &mut args)?).is_some() { return Err(format!("repeated {flag}")); }
    }
    match command.as_str() {
        "migrate" => {
            let path = PathBuf::from(path.ok_or("overlay migrate requires --overlay")?);
            let bytes = read_regular(&path, ir_index::overlay::MAX_OVERLAY_BYTES)?;
            let (mut overlay, migrated_hyps) = ir_index::overlay::migrate_v1_to_v2(&bytes)?;
            let hyp_path = ir_index::overlay::stores::hypotheses_path(&path);
            let mut existing = ir_index::overlay::read_hypotheses_optional(&hyp_path)?;
            for record in migrated_hyps {
                if !existing.iter().any(|h| h.id == record.id) {
                    existing.push(record);
                }
            }
            if !existing.is_empty() {
                ir_index::overlay::write_hypotheses_atomic(&hyp_path, &existing)?;
            }
            overlay.write_replace_atomic(&path)?;
            writeln!(out, "migrated {} to Overlay v{} ({} hypothesis record(s) in {})",
                path.display(), ir_index::overlay::OVERLAY_VERSION, existing.len(), hyp_path.display())
                .map_err(|e| e.to_string())
        }
        "init" => {
            let output = PathBuf::from(output.ok_or("overlay init requires --output")?);
            let image = image.load()?.ok_or("overlay init requires a guest image")?;
            if Overlay::read_optional(&output)?.is_some() { return Err("overlay already exists".into()); }
            let mut overlay = Overlay::new(image.digest())?;
            overlay.image_base = Some(image.load_base());
            overlay.write_atomic(&output)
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
            let mut overlay = update(&path, sha1.as_deref().or(header.map(|h| h.semantic_contract.sha1.as_str())).or(image.as_ref().map(|image| image.digest())))?;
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
            overlay.image_base = Some(placement);
            let trace = ir_index::trace::Trace::load(&source, &overlay.image_sha1, trace_base)?;
            let isa = header.map(|h| h.semantic_contract.isa.as_str()).or_else(|| image.as_ref().map(crate::trace_audit::isa));
            let trace = if let Some(isa) = isa { trace.bind_isa(isa)? } else { trace };
            let hyp_path = ir_index::overlay::stores::hypotheses_path(&path);
            let mut hypotheses = ir_index::overlay::read_hypotheses_optional(&hyp_path)?;
            let imported = import_observations(&mut hypotheses, &overlay.image_sha1, trace)?;
            ir_index::overlay::write_hypotheses_atomic(&hyp_path, &hypotheses)?;
            overlay.write_atomic(&path)?;
            writeln!(out, "imported {imported} observed-hypothesis record(s) into {}; not proof premises", hyp_path.display()).map_err(|e| e.to_string())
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
            let mut overlay = update(&path, digest)?;
            if let Some(image) = &image {
                overlay.check_base(Some(image.load_base()))?;
                overlay.image_base = Some(image.load_base());
            }
            let bytes = read_regular(&header, c_header::MAX_BYTES)?;
            let text = std::str::from_utf8(&bytes).map_err(|e| format!("{}: {e}", header.display()))?;
            overlay.structs.extend(c_header::parse(text, ptr_bytes, layout).map_err(|e| format!("{}: {e}", header.display()))?);
            overlay.write_atomic(&path)
        }
        "import-dwarf" => {
            let path = PathBuf::from(path.ok_or("overlay import-dwarf requires --overlay")?);
            let elf = PathBuf::from(elf.ok_or("overlay import-dwarf requires --elf")?);
            let bytes = read_regular(&elf, dwarf::MAX_ELF_BYTES)?;
            let digest = crate::inspect::target::hex_digest(arch_common::image_sha1(&bytes));
            let mut overlay = update(&path, Some(&digest))?;
            let base = base.as_deref().map(|text| ir_index::overlay::parse_address(text).ok_or("--base requires a hexadecimal address")).transpose()?;
            dwarf::import(&bytes, &mut overlay, base).map_err(|e| format!("{}: {e}", elf.display()))?;
            overlay.write_atomic(&path)
        }
        _ => Err(USAGE.into()),
    }
}

fn import_observations(
    hypotheses: &mut Vec<ir_index::overlay::HypothesisRecord>,
    image_sha1: &str,
    trace: ir_index::trace::Trace,
) -> Result<usize, String> {
    use ir_index::overlay::{EvidenceRef, HYPOTHESES_VERSION, HypothesisRecord, HypothesisStatus, OverlayProvenance};
    use serde_json::json;
    let mut existing: std::collections::BTreeMap<_, _> = std::mem::take(hypotheses)
        .into_iter().map(|h| (h.id.clone(), h)).collect();
    let before = existing.len();
    for row in trace.observations.into_values() {
        let unknown_mode = |pc| ir_index::overlay::PcSelector { pc, context: None }.to_string();
        let entry = unknown_mode(row.entry);
        let site = row.site.map(unknown_mode);
        let at = site.as_deref().unwrap_or("entry");
        let mut insert = |id: String, kind: &str, claim| -> Result<(), String> {
            let id = format!("trace-{entry}-{at}-{id}");
            let h = HypothesisRecord {
                format_version: HYPOTHESES_VERSION,
                id: id.clone(),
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
            match existing.entry(id) {
                std::collections::btree_map::Entry::Vacant(slot) => { slot.insert(h); }
                std::collections::btree_map::Entry::Occupied(slot) if slot.get() == &h => {}
                std::collections::btree_map::Entry::Occupied(slot) => {
                    return Err(format!("hypothesis id {:?} already exists with different content", slot.key()));
                }
            }
            Ok(())
        };
        for reg in row.non_null_regs {
            insert(format!("non-null-{reg}"), "non-null", json!({"site":site, "reg":reg}))?;
        }
        for (reg, [min, max]) in row.reg_ranges {
            insert(format!("reg-range-{reg}-{min:x}-{max:x}"), "reg-range",
                json!({"site":site, "reg":reg, "min":format!("{min:#x}"), "max":format!("{max:#x}")}))?;
        }
    }
    let count = existing.len() - before;
    *hypotheses = existing.into_values().collect();
    Ok(count)
}

fn read_regular(path: &Path, cap: usize) -> Result<Vec<u8>, String> {
    if !std::fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?.is_file() {
        return Err(format!("{}: expected a regular file", path.display()));
    }
    ir_core::io::read_file(path, cap).map_err(|e| format!("{}: {e}", path.display()))
}
