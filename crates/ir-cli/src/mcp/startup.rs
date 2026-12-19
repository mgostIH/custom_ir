//! Resolve all filesystem-backed resources before accepting requests.
use std::{io::{BufRead, Write}, path::Path};
use ir_analysis::project::{Project, ProvedBodies};
use crate::{guest, image_bytes::{Image, Options as ImageOptions}, target::{BoundTarget, ExecutionPermission}};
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
    let mut image = ImageOptions::default();
    let mut auto = false;
    let mut args = args.into_iter().peekable();
    while let Some(flag) = args.next() {
        if flag == "--base" && args.next_if(|s| s == "auto").is_some() {
            if std::mem::replace(&mut auto,true) { return Err("repeated --base".into()); }
            continue;
        }
        if image.take(&flag, &mut args)? { continue; }
        if flag == "--writable-overlay" {
            if std::mem::replace(&mut writable_overlay, true) { return Err("repeated --writable-overlay".into()); }
            continue;
        }
        if flag == "--allow-live-runtime" {
            if std::mem::replace(&mut allow_live_runtime, true) { return Err("repeated --allow-live-runtime".into()); }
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
    let live_path = if allow_live_runtime {
        if !crate::runtime::LIVE_SUPPORTED { return Err("--allow-live-runtime requires Linux x86-64".into()); }
        let path = image.elf_path().ok_or("--allow-live-runtime requires --elf at startup")?;
        Some(std::fs::canonicalize(path).map_err(|e| format!("{}: {e}", path.display()))?)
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
    let live_target = match (&live_source, &image) {
        (Some(bytes), Some(Image::Elf(elf))) => {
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
    let live = match (&live_path, &live_target, &image) {
        (Some(path), Some(target), Some(Image::Elf(elf))) => Some(crate::runtime::LiveImage {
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
    let mut serve = |bound: Option<&BoundImage<'_, '_>>| {
        if let Some(bound) = bound
            && let Some(project) = bound.project_data
        {
            if !matches!(bound.image, Image::Real { .. }) && !project.summaries.is_empty() {
                return Err("MCP startup --project does not support ELF, PE or N64 projects with summary receipts".into());
            }
            if matches!(bound.image, Image::N64 { .. }) && project.manifest.contracts.iter().any(|c| c == "immutable-boot-ranges") {
                return Err("MCP startup --project does not support the N64 immutable-boot-ranges contract".into());
            }
        }
        let project_data = bound.and_then(|bound| bound.project_data.map(|loaded| {
            let proved = if let (Image::Real { bytes, .. }, Some(cartridge)) = (bound.image, bound.cartridge) {
                // Check-only preconditions are valid for scoped checks, not body replacement.
                let inspection = if loaded.summaries.iter().any(check_only_receipt) {
                    let mut eligible = loaded.clone();
                    eligible.summaries.retain(|receipt| !check_only_receipt(receipt));
                    std::borrow::Cow::Owned(eligible)
                } else { std::borrow::Cow::Borrowed(loaded) };
                if inspection.summaries.is_empty() { Ok(ProvedBodies::default()) }
                else { crate::inspect::prove_cartridge_bodies(&inspection, bytes, cartridge, &cartridge.function_catalog()) }
            } else { Ok(ProvedBodies::default()) };
            (loaded, proved)
        })).or_else(|| index_project.as_ref().map(|p| (p,Ok(ProvedBodies::default()))));
        let image = bound.map(|bound| bound.image);
        let classes = image.filter(|_| trace.is_some()).map(crate::inspect::executable::bound_trace_classes)
            .transpose()?.unwrap_or_default();
        let trace = trace.as_ref().map(|trace| ir_report::pseudo::TracePresentation { trace, classes: &classes });
        let mut overlay = overlay::State::open(overlay_path.as_ref().map(Into::into), project, writable_overlay, image,
            active.as_ref().map(|active| &active.session))?;
        serve_requests(&mut input, &mut out, &mut active, bound, project_data.as_ref(), &mut overlay, trace, live, cap)
    };
    match image.as_ref() {
        Some(image) => guest::with_image(image, source, project, |bound| serve(Some(bound))),
        None => serve(None),
    }
}


fn check_only_receipt(receipt: &ir_analysis::project::VerifiedSummary) -> bool {
    receipt.guarded_return.is_none() && !receipt.contract.preconditions.is_empty()
}
