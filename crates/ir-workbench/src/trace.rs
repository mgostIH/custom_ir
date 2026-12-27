//! File and image identity for runtime evidence. Captures are observations,
//! not roots or assumptions for static analysis.
use crate::workspace::Identity;
use ir_image::{AdmittedImage, ImageBytes};
use ir_index::{Index, overlay::parse_address, trace::VERSION};
use serde::{Deserialize, Serialize};
use std::{io::Read, path::Path};

pub use ir_index::trace::{
    BoundTrace, EdgeKind, PROVENANCE, Trace,
    audit::{
        AuditStatus, Consistency, Counts as AuditCounts, OpenSite, Row as AuditRow, SiteAudit,
        Status as WitnessStatus, TraceAudit, Verdict, Witness, explain,
    },
    diff::{Coordinates, DiffFormat, Inventory, TraceDiff, TraceDiffRequest},
};

pub struct TraceAuditRequest<'a> {
    pub index: &'a Index,
    pub trace: &'a Trace,
}

pub fn trace_audit(request: TraceAuditRequest<'_>) -> Result<TraceAudit<'_>, String> {
    ir_index::trace::audit::audit(request.index, request.trace)
}

pub fn trace_diff(request: TraceDiffRequest<'_>) -> Result<TraceDiff<'_>, String> {
    ir_index::trace::diff::diff(request)
}

pub fn load_trace(index: &Index, path: &Path, static_base: Option<u64>) -> Result<Trace, String> {
    Identity::index(&index.header).trace(path, static_base)
}

const MAX_INPUT_BYTES: u64 = 16 << 20;
const MAX_ROWS: usize = 1 << 17;

/// Strict JSONL observations use absolute static guest addresses. Conversion
/// checks all source, owner and destination contexts against the image.
pub struct TraceImportRequest<'a> {
    pub image: &'a AdmittedImage,
    pub jsonl: &'a str,
}

pub struct ImportedTrace {
    pub trace: Trace,
    pub encoded: Vec<u8>,
    pub record_count: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RawRow {
    site: String,
    target: String,
    #[serde(default)]
    context: Option<u32>,
    #[serde(default)]
    dst_context: Option<u32>,
    #[serde(default = "default_count")]
    count: u64,
    #[serde(default)]
    edge_kind: Option<EdgeKind>,
    #[serde(default)]
    owner: Option<String>,
    #[serde(default)]
    owner_context: Option<u32>,
    #[serde(default)]
    vptr: Option<String>,
    #[serde(default)]
    vptr_offset: Option<i64>,
}

fn default_count() -> u64 {
    1
}

#[derive(Serialize)]
struct EdgeRecord {
    count: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    dst_context: Option<u32>,
    dst_rva: String,
    edge_kind: EdgeKind,
    kind: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    owner_context: Option<u32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    owner_rva: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    src_context: Option<u32>,
    src_rva: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    vptr_offset: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    vptr_rva: Option<String>,
}

#[derive(Serialize)]
struct Document<'a> {
    arch: &'a str,
    image_sha1: &'a str,
    module_base: String,
    records: Vec<EdgeRecord>,
    trace_version: u32,
}

pub fn trace_import(request: TraceImportRequest<'_>) -> Result<ImportedTrace, String> {
    convert(request, Path::new("capture"))
}

/// Pin the destination and refuse aliases before opening the input. The output
/// becomes visible only after a successful v2 parse of the exact staged bytes.
pub struct TraceFileImport<'a> {
    pub image: &'a AdmittedImage,
    pub sources: &'a [&'a Path],
    pub input: &'a Path,
    pub output: &'a Path,
}
pub fn import_file(request: TraceFileImport<'_>) -> Result<ImportedTrace, String> {
    use ir_core::io::{PinnedOutput, WritePolicy};
    let TraceFileImport {
        image,
        sources,
        input: input_path,
        output,
    } = request;
    let pin = PinnedOutput::prepare(output, WritePolicy::Replace)?;
    for &source in sources.iter().chain(std::iter::once(&input_path)) {
        if pin.aliases_path(source) {
            return Err(format!("trace output must not alias {}", source.display()));
        }
        if matches!(image.bytes(), ImageBytes::Gba { .. }) && source.is_dir() {
            for name in ["pokeemerald.gba", "pokeemerald.elf"] {
                if pin.aliases_path(&source.join(name)) {
                    return Err(format!("trace output must not alias {name}"));
                }
            }
        }
    }
    let file = ir_index::overlay::stores::open_regular_nofollow(input_path)
        .map_err(|e| format!("cannot read {}: {e}", input_path.display()))?;
    let mut text = String::new();
    file.take(MAX_INPUT_BYTES + 1)
        .read_to_string(&mut text)
        .map_err(|e| format!("cannot read {}: {e}", input_path.display()))?;

    let result = convert(
        TraceImportRequest {
            image,
            jsonl: &text,
        },
        input_path,
    )?;
    pin.write_atomic_bytes(&result.encoded)?;
    Ok(result)
}

fn convert(request: TraceImportRequest<'_>, input_path: &Path) -> Result<ImportedTrace, String> {
    let TraceImportRequest { image, jsonl: text } = request;
    if image.is_patched() {
        return Err("cannot bind a v2 capture to a patched image".into());
    }
    if text.len() as u64 > MAX_INPUT_BYTES {
        return Err(format!(
            "{}: exceeds {MAX_INPUT_BYTES} byte limit",
            input_path.display()
        ));
    }

    let (arch, _) = image.target().identity();
    let module_base = if matches!(image.bytes(), ImageBytes::Gba { .. }) {
        gba_image::ROM
    } else {
        image.load_base()
    };
    let sha1 = image.digest();
    let exec_ranges = image.executable().ranges();
    let in_exec = |pc: u64, ctx: Option<u32>| -> bool {
        if exec_ranges.is_empty() {
            return false;
        }
        let canon_pc = if arch == "gba" { pc & !1 } else { pc };
        exec_ranges.iter().any(|r| {
            let ctx_ok = ctx.is_none_or(|c| c == r.context);
            ctx_ok && canon_pc >= r.start && canon_pc < r.end
        })
    };

    let mut records = Vec::new();
    for (idx, raw_line) in text.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if records.len() >= MAX_ROWS {
            return Err(format!(
                "{}: exceeds {MAX_ROWS} row limit",
                input_path.display()
            ));
        }
        let row: RawRow = serde_json::from_str(line).map_err(|e| {
            format!(
                "{}:{}: invalid JSONL row: {e}",
                input_path.display(),
                idx + 1
            )
        })?;
        if row.count == 0 {
            return Err(format!(
                "{}:{}: count must be >= 1",
                input_path.display(),
                idx + 1
            ));
        }
        let site = parse_address(&row.site).ok_or_else(|| {
            format!(
                "{}:{}: invalid hex site {:?}",
                input_path.display(),
                idx + 1,
                row.site
            )
        })?;
        let target = parse_address(&row.target).ok_or_else(|| {
            format!(
                "{}:{}: invalid hex target {:?}",
                input_path.display(),
                idx + 1,
                row.target
            )
        })?;
        let site_ctx = row.context.or_else(|| (arch == "x86").then_some(0));
        let dst_ctx = row.dst_context.or(site_ctx);
        if !in_exec(site, site_ctx) {
            return Err(format!(
                "{}:{}: site {site:#x} is outside executable mappings",
                input_path.display(),
                idx + 1
            ));
        }
        if !in_exec(target, dst_ctx) {
            return Err(format!(
                "{}:{}: target {target:#x} is outside executable mappings",
                input_path.display(),
                idx + 1
            ));
        }
        let src_rva = site.checked_sub(module_base).ok_or_else(|| {
            format!(
                "{}:{}: site {site:#x} is below module_base {module_base:#x}",
                input_path.display(),
                idx + 1
            )
        })?;
        let dst_rva = target.checked_sub(module_base).ok_or_else(|| {
            format!(
                "{}:{}: target {target:#x} is below module_base {module_base:#x}",
                input_path.display(),
                idx + 1
            )
        })?;
        let owner_ctx = row.owner_context.or(site_ctx);
        let owner_rva = match row.owner.as_deref() {
            Some(raw) => {
                let owner_pc = parse_address(raw).ok_or_else(|| {
                    format!(
                        "{}:{}: invalid hex owner {raw:?}",
                        input_path.display(),
                        idx + 1
                    )
                })?;
                if !in_exec(owner_pc, owner_ctx) {
                    return Err(format!(
                        "{}:{}: owner {owner_pc:#x} is outside executable mappings",
                        input_path.display(),
                        idx + 1
                    ));
                }
                Some(format!(
                    "{:#x}",
                    owner_pc.checked_sub(module_base).ok_or_else(|| {
                        format!(
                            "{}:{}: owner {owner_pc:#x} is below module_base {module_base:#x}",
                            input_path.display(),
                            idx + 1
                        )
                    })?
                ))
            }
            None => None,
        };
        let vptr_rva = match row.vptr.as_deref() {
            Some(raw) => {
                let vp = parse_address(raw).ok_or_else(|| {
                    format!(
                        "{}:{}: invalid hex vptr {raw:?}",
                        input_path.display(),
                        idx + 1
                    )
                })?;
                Some(format!(
                    "{:#x}",
                    vp.checked_sub(module_base).ok_or_else(|| {
                        format!(
                            "{}:{}: vptr {vp:#x} is below module_base {module_base:#x}",
                            input_path.display(),
                            idx + 1
                        )
                    })?
                ))
            }
            None => None,
        };

        records.push(EdgeRecord {
            kind: "edge",
            src_rva: format!("{src_rva:#x}"),
            dst_rva: format!("{dst_rva:#x}"),
            count: row.count,
            edge_kind: row.edge_kind.unwrap_or(EdgeKind::IndirectCall),
            src_context: site_ctx,
            dst_context: dst_ctx,
            owner_context: owner_ctx.filter(|_| owner_rva.is_some()),
            owner_rva,
            vptr_rva,
            vptr_offset: row.vptr_offset,
        });
    }
    if records.is_empty() {
        return Err(format!(
            "{}: no observation rows found",
            input_path.display()
        ));
    }

    let record_count = records.len();
    let doc = Document {
        arch,
        image_sha1: sha1,
        module_base: format!("{module_base:#x}"),
        records,
        trace_version: VERSION,
    };
    let mut encoded = serde_json::to_vec_pretty(&doc).map_err(|e| e.to_string())?;
    encoded.push(b'\n');
    // Fail-closed round-trip validation on the exact bytes to be published (no temp-file TOCTOU).

    drop(doc);
    let text = std::str::from_utf8(&encoded).map_err(|e| e.to_string())?;
    let trace = Trace::parse(text, sha1, module_base)
        .and_then(|t| t.bind_isa(arch))
        .map_err(|e| format!("generated trace failed ir-trace v2 validation: {e}"))?;
    Ok(ImportedTrace {
        trace,
        encoded,
        record_count,
    })
}
