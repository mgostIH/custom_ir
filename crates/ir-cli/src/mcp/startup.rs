//! Resolve all filesystem-backed resources before accepting requests.
use ir_image::ImageBytes;
use std::{io::{BufRead, Write}, path::Path};
use ir_workbench::workspace::{Capabilities, Capability, Identity, IndependentIndex, OpenOptions, Package, WorkspaceGeneration};
use crate::{guest, image_bytes::Options as ImageOptions, target::{BoundTarget, ExecutionPermission}};
use super::{Active, Archive, BoundImage, USAGE, overlay, serve_requests};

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
    let mut writable_patches = false;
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
                .ok_or("--rom requires a GBA ROM file path")?;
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
        if flag == "--writable-patches" {
            if std::mem::replace(&mut writable_patches, true) { return Err("repeated --writable-patches".into()); }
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
        .map_err(|_| "--max-output-bytes expects a positive byte count")?.min(MAX_OUTPUT);
    if cap == 0 {
        return Err("--max-output-bytes must be positive".into());
    }
    let trace_base = crate::trace_audit::trace_base(trace_base.as_deref(), trace_path.is_some())?;
    if trace_base.is_some() && (image.is_set() || index.is_none()) {
        return Err("--trace-base requires --index and --trace without a static image; use --base for PIE or PE placement".into());
    }
    if auto && (!image.executable() || image.base().is_some() || trace_path.is_none()) {
        return Err("--base auto requires a relocatable image (--elf or --pe) and --trace, without another --base".into());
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
    let mut index = index.as_deref().map(|path| Active::open(path, cache.as_deref())).transpose()?;
    let header = index.as_ref().map(ir_index::WorkspaceSession::header);
    let mut capture = None;
    // As in eval --snapshot, place an unbased PIE before interpreting
    // runtime register or memory words. Never reopen the trace per request.
    let retain_image = project.is_some() || allow_live_runtime;
    let (image, source) = if let Some(path) = trace_path.as_deref().filter(|_| image.executable() && image.base().is_none()) {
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
    let mut trace = if let Some(trace) = capture {
        let image = image.as_ref().ok_or("missing executable")?;
        if let Some(header) = header { image.check_index(header)?; }
        if trace.image_base != image.load_base() { return Err("trace base does not match the fixed image; use a trace recorded at the image's load address".into()); }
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
    if writable_patches && project.is_none() && overlay_path.is_none() {
        return Err("--writable-patches requires --project DIR or --overlay PATH".into());
    }
    let workspace_patches_dir = project
        .as_deref()
        .map(std::path::PathBuf::from)
        .or_else(|| {
            overlay_path.as_deref().map(|p| {
                match Path::new(p).parent() {
                    Some(d) if !d.as_os_str().is_empty() => d.to_path_buf(),
                    _ => std::path::PathBuf::from("."),
                }
            })
        });
    let persist_patches_dir = if writable_patches || (writable_overlay && project.is_some()) {
        workspace_patches_dir.clone()
    } else {
        None
    };
    let mut revisions = super::patch::RevisionStore::new(workspace_patches_dir, persist_patches_dir);
    let project = project.as_deref().map(Path::new);
    let (gba_rom, gdb_extra_kind) = if allow_live_runtime && live_path.is_none() {
        if !cfg!(unix) {
            return Err("--allow-live-runtime with --pe/--n64/--rom/--real requires a Unix host".into());
        }
        if let Some(rom) = rom_path.as_deref() {
            let canon = std::fs::canonicalize(rom).map_err(|e| format!("{}: {e}", rom.display()))?;
            if !std::fs::metadata(&canon).map_err(|e| format!("{}: {e}", canon.display()))?.is_file() {
                return Err("--rom requires a regular file".into());
            }
            let bytes = ir_core::io::read_file(&canon, gba_image::MAX_ROM_BYTES)
                .map_err(|e| format!("{}: {e}", canon.display()))?;
            if bytes.is_empty() { return Err(format!("--rom: {} is empty; supply a GBA ROM", canon.display())); }
            (Some((canon, arch_common::image_sha1(&bytes), bytes.len() as u64)), None)
        } else if let Some(img) = image.as_ref() && let ImageBytes::Gba { rom, .. } = img.bytes() {
            let candidate = if img.path.is_dir() { img.path.join("pokeemerald.gba") } else { img.path.clone() };
            let canon = std::fs::canonicalize(&candidate).map_err(|e| format!("{}: {e}", candidate.display()))?;
            if rom.is_empty() { return Err(format!("--real: {} is empty; supply a GBA ROM", canon.display())); }
            (Some((canon, arch_common::image_sha1(rom), rom.len() as u64)), None)
        } else if let Some(img) = image.as_ref() && matches!(img.bytes(), ImageBytes::Pe(_) | ImageBytes::N64(_)) {
            let canon = std::fs::canonicalize(&img.path).map_err(|e| format!("{}: {e}", img.path.display()))?;
            if !std::fs::metadata(&canon).map_err(|e| format!("{}: {e}", canon.display()))?.is_file() {
                return Err("--pe/--n64 requires a regular file".into());
            }
            let kind = if matches!(img.bytes(), ImageBytes::Pe(_)) {
                crate::runtime::GdbExtraKind::Pe
            } else {
                crate::runtime::GdbExtraKind::N64
            };
            (None, Some((canon, kind)))
        } else {
            return Err("--allow-live-runtime requires --elf, --pe, --n64, --rom, or --real at startup".into());
        }
    } else {
        (None, None)
    };
    if let (Some((_, digest, _)), Some(header)) = (&gba_rom, header) {
        Identity::target(&ir_image::hex_digest(*digest), arch_common::MachineTarget::GBA,
            ir_index::ImagePlacement::Cartridge { load_base: gba_image::ROM }).check_index(&header.semantic_contract)?;
    }
    // A standalone archive may still serve archive-only queries alongside a
    // different guest. Never bind its coordinates to that guest. Mixed tools
    // require a generation-pinned Bound archive; PIE runtime probes keep an
    // explicit same-target session that independently normalizes RVAs.
    let mut independent = None;
    let mut pie_runtime = None;
    if let (Some(image), Some(header)) = (&image, header) {
        let identity = Identity::image(image);
        let contract = &header.semantic_contract;
        if live_path.is_some() && !identity.same_target(contract) {
            return Err("runtime index does not match the ELF image or architecture; use a matching --index or omit it for live execution".into());
        }
        let standalone = project.is_none() && overlay_path.is_none() && trace.is_none() && !writable_overlay;
        let unmapped_boot = matches!(image.bytes(), ImageBytes::N64(_))
            && contract.placement == ir_index::ImagePlacement::Unmapped && identity.same_target(contract);
        if standalone && (unmapped_boot || (live_path.is_some() || !image.digest().eq_ignore_ascii_case(&contract.sha1))
            && identity.check_index(contract).is_err())
        {
            if live_path.is_some() && identity.same_target(contract) {
                pie_runtime = index.take();
            } else {
                independent = index.take().map(IndependentIndex::new);
            }
        }
    }
    let mut capabilities = Capabilities::default().with(Capability::Presentation);
    if image.is_some() {
        capabilities = capabilities.with(Capability::ImageAnalysis);
        if project.is_some() { capabilities = capabilities.with(Capability::Proof); }
    } else if !allow_live_runtime && !writable_overlay {
        capabilities = capabilities.with(Capability::QueryOnly);
    }
    if writable_overlay { capabilities = capabilities.with(Capability::WritableOverlay); }
    if allow_live_runtime { capabilities = capabilities.with(Capability::LiveRuntime); }
    let project_overlay_path = project.map(|p| p.join("overlay.json"));
    let options = OpenOptions { capabilities, input: project.map(Package::Project), mxcsr: assume_default_mxcsr,
        index, overlay: overlay_path.as_deref().map(Path::new) };
    WorkspaceGeneration::open(image, source, options, |generation, sessions| {
        let image = generation.image();
        let project = generation.project();
        if let Some(project) = project
            && matches!(image.map(|i| i.bytes()), Some(ImageBytes::N64(_)))
            && project.manifest.contracts.iter().any(|c| c == "immutable-boot-ranges") {
            return Err("MCP startup --project does not support the N64 immutable-boot-ranges contract; use custom-ir n64 --n64 FILE --project DIR".into());
        }
        let archive = match (sessions.index, independent, pie_runtime.as_mut()) {
            (Some(pinned), _, _) => Some(Archive::Bound(pinned)),
            (None, Some(indep), _) => Some(Archive::Independent(indep)),
            (None, None, Some(pie)) => Some(Archive::PieRuntime(pie)),
            (None, None, None) => None,
        };
        let mut active = archive.map(Active::new).transpose()?;
        let overlay_source = sessions.overlay_output.clone()
            .or_else(|| overlay_path.as_deref().map(std::path::PathBuf::from))
            .or_else(|| project_overlay_path.clone());
        let (overlay_val, hypotheses, startup_sha1, startup_base) = match overlay_source.as_deref() {
            Some(path) if writable_overlay => {
                let idx_hdr = active.as_ref().map(|a| match &a.archive {
                    Archive::Bound(p) => p.header(),
                    Archive::Independent(i) => i.header(),
                    Archive::PieRuntime(s) => s.header(),
                });
                let want_sha1 = image
                    .map(|i| i.digest())
                    .or_else(|| idx_hdr.map(|h| h.semantic_contract.sha1.as_str()));
                let want_base = image
                    .map(|i| i.load_base())
                    .or_else(|| idx_hdr.and_then(|h| Identity::index(h).overlay_base()));
                let (ov, hyps) = ir_workbench::workspace::tx::read_consistent(path, want_sha1, want_base)?;
                if image.is_none() && want_base.is_none() && ov.as_ref().is_some_and(|o| o.image_base.is_some()) {
                    return Err("overlay image_base is set for an unmapped index placement".into());
                }
                (ov.or(sessions.overlay), hyps, want_sha1.map(str::to_owned), want_base)
            }
            Some(path) => (
                sessions.overlay,
                ir_index::overlay::read_hypotheses_optional(
                    &ir_index::overlay::stores::hypotheses_path(path),
                )?,
                image.map(|i| i.digest().to_owned()),
                image.map(|i| i.load_base()),
            ),
            None => (
                sessions.overlay,
                Vec::new(),
                image.map(|i| i.digest().to_owned()),
                image.map(|i| i.load_base()),
            ),
        };
        let mut overlay = overlay::State {
            value: overlay_val,
            hypotheses,
            output: sessions.overlay_output,
            startup_sha1,
            startup_base,
        };
        let classes = image.filter(|_| trace.is_some()).map(crate::inspect::executable::bound_trace_classes)
            .transpose()?.unwrap_or_default();
        let trace = trace.as_ref().map(|trace| ir_report::pseudo::TracePresentation { trace, classes: &classes });
        let live_target;
        let live = if let (Some(path), Some(ImageBytes::Elf(elf))) = (&live_path, image.map(|i| i.bytes())) {
            let bytes = generation.source().expect("live ELF source");
            live_target = BoundTarget::bind_precomputed(elf.profile(), elf.placement(), elf.digest.clone(), bytes, None)
                .map_err(|e| e.to_string())?;
            Some(crate::runtime::LiveImage { path, elf, target: live_target.for_execution(ExecutionPermission::opt_in()), forward_stderr: false })
        } else { None };
        let gba = gba_rom.as_ref().map(|(path, sha1, len)| {
            let symbols = image.and_then(|img| match img.bytes() {
                ImageBytes::Gba { symbols: Some(elf_bytes), .. } => Some(elf_bytes.as_slice()),
                ImageBytes::Gba { symbols: None, .. } | ImageBytes::Elf(_) | ImageBytes::Pe(_) | ImageBytes::N64(_) => None,
            });
            crate::runtime::GbaLiveImage { path, sha1: *sha1, len: *len, symbols }
        });
        let extra = gdb_extra_kind.as_ref().and_then(|(path, kind)| {
            let bytes = generation.source()?;
            let base = image.and_then(|img| match img.bytes() {
                ImageBytes::Pe(pe) => Some(pe.base()),
                ImageBytes::Elf(_) | ImageBytes::Gba { .. } | ImageBytes::N64(_) => None,
            });
            Some(crate::runtime::GdbExtraImage {
                path,
                kind: *kind,
                sha1: arch_common::image_sha1(bytes),
                len: bytes.len() as u64,
                base,
            })
        });
        if let Some(img) = image {
            revisions.load_matching_workspace_patches(img);
        }
        let mut serve = |bound: Option<&BoundImage<'_, '_>>| serve_requests(&mut input, &mut out, generation.id(),
            &mut active, bound, project, &mut overlay, trace, live, gba, extra, &mut revisions, cap);
        match image {
            Some(image) => guest::with_bound(image, project, sessions.receipts, |bound| serve(Some(bound))),
            None => serve(None),
        }
    }).map_err(|e| e.to_string())?
}
