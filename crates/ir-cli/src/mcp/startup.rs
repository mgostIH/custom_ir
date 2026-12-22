//! Resolve all filesystem-backed resources before accepting requests.
use ir_image::ImageBytes;
use std::{io::{BufRead, Write}, path::Path};
use ir_analysis::project::Project;
use crate::{guest, image_bytes::Options as ImageOptions, target::{BoundTarget, ExecutionPermission}};
use super::{Active, BoundImage, USAGE, overlay, serve_requests};

const MAX_OUTPUT: usize = 4 << 20;
const DEFAULT_OUTPUT: usize = 64 << 10;

pub(crate) fn run(args: Vec<String>, mut input: impl BufRead, mut out: impl Write) -> Result<(), String> {
    let (mut index, mut cache, mut cap) = (None, None, None);
    let mut project = None;
    let mut overlay_path = None;
    let mut trace_path = None;
    let mut snapshot = None;
    let mut trace_base = None;
    let mut writable_overlay = false;
    let mut allow_live_runtime = false;
    let mut assume_default_mxcsr = false;
    let mut rom_path: Option<std::path::PathBuf> = None;
    let mut image = ImageOptions::default();
    let mut auto = false;
    let mut args = args.into_iter().peekable();
    while let Some(flag) = args.next() {
        if flag == "--base" && args.next_if(|s| s == "auto").is_some() {
            if std::mem::replace(&mut auto,true) { return Err("repeated --base".into()); }
            continue;
        }
        if flag == "--rom" {
            if rom_path.is_some() { return Err("repeated --rom".into()); }
            if image.is_set() { return Err("--rom cannot be combined with --pe, --elf, --n64, or --real".into()); }
            let val = args.next().filter(|s| !s.is_empty() && !s.starts_with("--"))
                .ok_or("--rom requires a value")?;
            rom_path = Some(std::path::PathBuf::from(val));
            continue;
        }
        if image.take(&flag, &mut args)? {
            if rom_path.is_some() { return Err("--rom cannot be combined with --pe, --elf, --n64, or --real".into()); }
            continue;
        }
        if flag == "--writable-overlay" {
            if std::mem::replace(&mut writable_overlay, true) { return Err("repeated --writable-overlay".into()); }
            continue;
        }
        if flag == "--allow-live-runtime" {
            if std::mem::replace(&mut allow_live_runtime, true) { return Err("repeated --allow-live-runtime".into()); }
            continue;
        }
        if flag == "--assume-default-mxcsr" {
            if std::mem::replace(&mut assume_default_mxcsr, true) { return Err("repeated --assume-default-mxcsr".into()); }
            continue;
        }
        let slot = match flag.as_str() {
            "--index" => &mut index,
            "--cache" => &mut cache,
            "--trace" => &mut trace_path,
            "--snapshot" => &mut snapshot,
            "--trace-base" => &mut trace_base,
            "--overlay" => &mut overlay_path,
            "--project" => &mut project,
            "--max-output-bytes" => &mut cap,
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        };
        if slot.is_some() {
            return Err(format!("repeated {flag}"));
        }
        *slot = Some(args.next().filter(|s| !s.is_empty() && !s.starts_with("--"))
            .ok_or_else(|| format!("{flag} requires a value"))?);
    }
    if index.is_none() && cache.is_some() {
        return Err("--cache requires --index".into());
    }
    let cap = cap.as_deref().map_or(Ok(DEFAULT_OUTPUT), str::parse::<usize>)
        .map_err(|_| "--max-output-bytes expects a nonnegative byte count")?.min(MAX_OUTPUT);
    let trace_base = crate::trace_audit::trace_base(trace_base.as_deref(), trace_path.is_some())?;
    if trace_base.is_some() && (image.is_set() || index.is_none()) {
        return Err("--trace-base requires index-only startup with --trace".into());
    }
    if auto && (!image.executable() || image.base().is_some() || trace_path.is_none()) {
        return Err("--base auto requires a relocatable image and --trace, without another --base".into());
    }
    if rom_path.is_some() && !allow_live_runtime {
        return Err("--rom requires --allow-live-runtime (use --real PATH for static cartridge inspection)".into());
    }
    let live_path = if allow_live_runtime && rom_path.is_none() {
        if let Some(path) = image.elf_path() {
            if !crate::runtime::LIVE_SUPPORTED { return Err("--allow-live-runtime with --elf requires Linux x86-64".into()); }
            Some(std::fs::canonicalize(path).map_err(|e| format!("{}: {e}", path.display()))?)
        } else {
            None
        }
    } else { None };
    let mut active = index.as_deref().map(|path| Active::open(path, cache.as_deref())).transpose()?;
    let header = active.as_ref().map(|a| a.session.header());
    let mut capture = None;
    // As in eval --snapshot, place an unbased PIE before interpreting
    // runtime register or memory words. Never reopen the trace per request.
    let retain_image = project.is_some() || allow_live_runtime;
    let (image, mut source) = if let Some(path) = trace_path.as_deref().filter(|_| image.executable() && image.base().is_none()) {
        image.load_with_data(auto, Some(&mut |digest| {
            let trace = match header.and_then(crate::trace_audit::index_base) {
                Some(base) if !auto => ir_index::trace::Trace::load(Path::new(path), digest, base)?,
                _ => ir_index::trace::Trace::load_runtime(Path::new(path), digest)?,
            };
            let base = trace.image_base;
            capture = Some(trace.bind_isa("x86")?);
            Ok(base)
        }), retain_image)?
    } else { image.load_for_project(retain_image)? };
    let live_source = if allow_live_runtime {
        if project.is_some() { source.clone() } else { source.take() }
    } else { None };
    let live_target = match (&live_source, image.as_ref().map(|img| img.bytes())) {
        (Some(bytes), Some(ImageBytes::Elf(elf))) => {
            // Live probes normalize against the index's own base; trace attachment
            // checks its placement separately. Keep the session free for requests.
            if let Some(header) = header {
                BoundTarget::check_index(elf.profile(), &elf.digest, None, header)
                    .map_err(|_| "runtime index does not match the ELF image or architecture")?;
            }
            Some(BoundTarget::bind_precomputed(elf.profile(), elf.placement(), elf.digest.clone(), bytes, None)
                .map_err(|e| e.to_string())?)
        }
        _ => None,
    };
    let live = match (&live_path, &live_target, image.as_ref().map(|img| img.bytes())) {
        (Some(path), Some(target), Some(ImageBytes::Elf(elf))) => Some(crate::runtime::LiveImage {
            path, elf, target: target.for_execution(ExecutionPermission::opt_in()),
        }),
        _ => None,
    };
    let mut trace = if let Some(trace) = capture {
        let image = image.as_ref().ok_or("missing executable")?;
        if let Some(header) = header { image.check_index(header)?; }
        if trace.image_base != image.load_base() { return Err("trace base does not match fixed image".into()); }
        Some(trace)
    } else {
        trace_path.as_deref().map(|path| match (image.as_ref(), header) {
            (None, Some(header)) => crate::trace_audit::load_at(path, header, trace_base),
            _ => crate::trace_audit::load_bound(path, image.as_ref(), header),
        }).transpose()?
    };
    if let Some(path) = snapshot {
        trace.as_mut().ok_or("--snapshot requires --trace")?.attach_snapshots(Path::new(&path))?;
    }
    let project = project.as_deref().map(Path::new);
    let index_project = if image.is_none() && let Some(path) = project {
        let contract = &header.ok_or("--project requires a startup image or index")?.semantic_contract;
        let loaded = Project::load(path)?;
        loaded.check_image(&contract.sha1, &contract.isa, &contract.abi)?;
        loaded.check_placement(contract.placement.load_base())?;
        Some(loaded)
    } else { None };
    let gba_rom = if allow_live_runtime && live_path.is_none() {
        if !cfg!(unix) {
            return Err("--allow-live-runtime with --rom/--real requires a Unix host".into());
        }
        let (path, sha1, len) = if let Some(rom) = rom_path.as_deref() {
            let canon = std::fs::canonicalize(rom).map_err(|e| format!("{}: {e}", rom.display()))?;
            if !std::fs::metadata(&canon).map_err(|e| format!("{}: {e}", canon.display()))?.is_file() {
                return Err("--rom requires a regular file".into());
            }
            let bytes = ir_core::io::read_file(&canon, gba_image::MAX_ROM_BYTES)
                .map_err(|e| format!("{}: {e}", canon.display()))?;
            if bytes.is_empty() { return Err("ROM file is empty".into()); }
            (canon, arch_common::image_sha1(&bytes), bytes.len() as u64)
        } else if let Some(img) = image.as_ref() && let ImageBytes::Gba { rom, .. } = img.bytes() {
            let candidate = if img.path.is_dir() { img.path.join("pokeemerald.gba") } else { img.path.clone() };
            let canon = std::fs::canonicalize(&candidate).map_err(|e| format!("{}: {e}", candidate.display()))?;
            if rom.is_empty() { return Err("ROM file is empty".into()); }
            (canon, arch_common::image_sha1(rom), rom.len() as u64)
        } else {
            return Err("--allow-live-runtime requires --elf, --rom, or --real at startup".into());
        };
        Some((path, sha1, len))
    } else {
        None
    };
    let mut serve = |bound: Option<&BoundImage<'_, '_>>| {
        if let Some(bound) = bound
            && let Some(project) = bound.project_data
            && matches!(bound.image.bytes(), ImageBytes::N64(_))
            && project.manifest.contracts.iter().any(|c| c == "immutable-boot-ranges") {
            return Err("MCP startup --project does not support the N64 immutable-boot-ranges contract".into());
        }
        let project_data = bound.and_then(|b| b.project_data).or(index_project.as_ref());
        let image = bound.map(|bound| bound.image);
        let classes = image.filter(|_| trace.is_some()).map(crate::inspect::executable::bound_trace_classes)
            .transpose()?.unwrap_or_default();
        let trace = trace.as_ref().map(|trace| ir_report::pseudo::TracePresentation { trace, classes: &classes });
        let mut overlay = overlay::State::open(overlay_path.as_ref().map(Into::into), project, writable_overlay, image,
            active.as_ref().map(|active| &active.session))?;
        let gba = gba_rom.as_ref().map(|(path, sha1, len)| crate::runtime::GbaLiveImage { path, sha1: *sha1, len: *len });
        serve_requests(&mut input, &mut out, &mut active, bound, project_data, &mut overlay, trace, live, gba, cap)
    };
    match image.as_ref() {
        Some(image) => guest::with_image_policy(image, source, project, assume_default_mxcsr, |bound| serve(Some(bound))),
        None => serve(None),
    }
}
