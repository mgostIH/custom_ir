//! `custom-ir trace import`: convert external JSONL transfer observations into
//! strictly image-bound, SHA-1-verified, schema-validated `ir-trace v2`.
//!
//! Imported edges are strictly existential observations (`observed-trace`, never
//! `Exhaustive`) and fail closed on malformed JSONL, unknown fields, zero counts,
//! invalid addresses, or coordinates outside the bound image's executable spans.
use std::{
    fs,
    io::{Read, Write},
    path::PathBuf,
};

use ir_image::ImageBytes;
use ir_index::{
    overlay::parse_address,
    trace::{EdgeKind, PROVENANCE, Trace, VERSION},
};
use serde::Deserialize;
use serde_json::json;

use crate::image_bytes::Options as ImageOptions;

const MAX_INPUT_BYTES: u64 = 16 << 20;
const MAX_ROWS: usize = 1 << 17;

pub(super) const USAGE: &str = "\
Usage: custom-ir trace import --input FILE.jsonl --output TRACE.json
                              (--elf|--pe|--n64|--real) IMAGE [--base HEX]
Convert external JSONL transfer observations into image-bound, validated ir-trace v2.
Each JSONL row accepts: {\"site\":\"0x...\",\"target\":\"0x...\",\"context\":0,\"count\":1}
(optional: \"edge_kind\", \"dst_context\", \"owner\", \"owner_context\", \"vptr\", \"vptr_offset\").";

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

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut iter = args.into_iter().peekable();
    let Some(sub) = iter.next() else {
        return Err(USAGE.into());
    };
    if matches!(sub.as_str(), "-h" | "--help") {
        return writeln!(out, "{USAGE}").map_err(|e| e.to_string());
    }
    if sub != "import" {
        return Err(format!("unknown trace subcommand {sub:?}\n{USAGE}"));
    }
    let (mut input_path, mut output_path) = (None, None);
    let mut image_opts = ImageOptions::default();
    while let Some(flag) = iter.next() {
        if image_opts.take(&flag, &mut iter)? {
            continue;
        }
        match flag.as_str() {
            "--input" => input_path = Some(PathBuf::from(iter.next().ok_or("--input requires PATH")?)),
            "--output" => output_path = Some(PathBuf::from(iter.next().ok_or("--output requires PATH")?)),
            "-h" | "--help" => return writeln!(out, "{USAGE}").map_err(|e| e.to_string()),
            other => return Err(format!("unknown trace import argument {other:?}\n{USAGE}")),
        }
    }
    let input_path = input_path.ok_or("trace import requires --input FILE.jsonl")?;
    let output_path = output_path.ok_or("trace import requires --output TRACE.json")?;
    let image = image_opts.load()?.ok_or("trace import requires a bound guest image (--elf|--pe|--n64|--real)")?;
    let arch = match image.bytes() {
        ImageBytes::Elf(_) | ImageBytes::Pe(_) => "x86",
        ImageBytes::Gba { .. } => "gba",
        ImageBytes::N64(_) => "mips",
    };
    let module_base = if matches!(image.bytes(), ImageBytes::Gba { .. }) {
        gba_image::ROM
    } else {
        image.load_base()
    };
    let sha1 = image.digest().to_owned();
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

    let file = ir_index::overlay::stores::open_regular_nofollow(&input_path)
        .map_err(|e| format!("{}: {e}", input_path.display()))?;
    let mut text = String::new();
    file.take(MAX_INPUT_BYTES + 1)
        .read_to_string(&mut text)
        .map_err(|e| format!("{}: {e}", input_path.display()))?;
    if text.len() as u64 > MAX_INPUT_BYTES {
        return Err(format!("{}: exceeds {MAX_INPUT_BYTES} byte limit", input_path.display()));
    }

    let mut records = Vec::new();
    for (idx, raw_line) in text.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if records.len() >= MAX_ROWS {
            return Err(format!("{}: exceeds {MAX_ROWS} row limit", input_path.display()));
        }
        let row: RawRow = serde_json::from_str(line)
            .map_err(|e| format!("{}:{}: invalid JSONL row: {e}", input_path.display(), idx + 1))?;
        if row.count == 0 {
            return Err(format!("{}:{}: count must be >= 1", input_path.display(), idx + 1));
        }
        let site = parse_address(&row.site)
            .ok_or_else(|| format!("{}:{}: invalid hex site {:?}", input_path.display(), idx + 1, row.site))?;
        let target = parse_address(&row.target)
            .ok_or_else(|| format!("{}:{}: invalid hex target {:?}", input_path.display(), idx + 1, row.target))?;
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
        let src_rva = site
            .checked_sub(module_base)
            .ok_or_else(|| format!("{}:{}: site {site:#x} is below module_base {module_base:#x}", input_path.display(), idx + 1))?;
        let dst_rva = target
            .checked_sub(module_base)
            .ok_or_else(|| format!("{}:{}: target {target:#x} is below module_base {module_base:#x}", input_path.display(), idx + 1))?;
        let owner_ctx = row.owner_context.or(site_ctx);
        let owner_rva = match row.owner.as_deref() {
            Some(raw) => {
                let owner_pc = parse_address(raw)
                    .ok_or_else(|| format!("{}:{}: invalid hex owner {raw:?}", input_path.display(), idx + 1))?;
                if !in_exec(owner_pc, owner_ctx) {
                    return Err(format!(
                        "{}:{}: owner {owner_pc:#x} is outside executable mappings",
                        input_path.display(),
                        idx + 1
                    ));
                }
                Some(format!("{:#x}", owner_pc.checked_sub(module_base).ok_or_else(|| {
                    format!("{}:{}: owner {owner_pc:#x} is below module_base {module_base:#x}", input_path.display(), idx + 1)
                })?))
            }
            None => None,
        };
        let vptr_rva = match row.vptr.as_deref() {
            Some(raw) => {
                let vp = parse_address(raw)
                    .ok_or_else(|| format!("{}:{}: invalid hex vptr {raw:?}", input_path.display(), idx + 1))?;
                Some(format!("{:#x}", vp.checked_sub(module_base).ok_or_else(|| {
                    format!("{}:{}: vptr {vp:#x} is below module_base {module_base:#x}", input_path.display(), idx + 1)
                })?))
            }
            None => None,
        };
        let mut rec = json!({
            "kind": "edge",
            "src_rva": format!("{src_rva:#x}"),
            "dst_rva": format!("{dst_rva:#x}"),
            "edge_kind": row.edge_kind.unwrap_or(EdgeKind::IndirectCall),
            "count": row.count,
        });
        if let Some(obj) = rec.as_object_mut() {
            if let Some(c) = site_ctx { obj.insert("src_context".into(), json!(c)); }
            if let Some(c) = dst_ctx { obj.insert("dst_context".into(), json!(c)); }
            if let Some(o) = &owner_rva { obj.insert("owner_rva".into(), json!(o)); }
            if let Some(c) = owner_ctx && owner_rva.is_some() { obj.insert("owner_context".into(), json!(c)); }
            if let Some(v) = vptr_rva { obj.insert("vptr_rva".into(), json!(v)); }
            if let Some(off) = row.vptr_offset { obj.insert("vptr_offset".into(), json!(off)); }
        }
        records.push(rec);
    }
    if records.is_empty() {
        return Err(format!("{}: no observation rows found", input_path.display()));
    }

    let doc = json!({
        "trace_version": VERSION,
        "image_sha1": sha1,
        "module_base": format!("{module_base:#x}"),
        "arch": arch,
        "records": records,
    });
    let encoded = serde_json::to_vec_pretty(&doc).map_err(|e| e.to_string())?;
    let parent = output_path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| std::path::Path::new("."));
    let tmp = {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NONCE: AtomicU64 = AtomicU64::new(1);
        let n = NONCE.fetch_add(1, Ordering::Relaxed);
        parent.join(format!(".trace-import-{}-{n}.tmp", std::process::id()))
    };
    {
        let mut opts = fs::OpenOptions::new();
        opts.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.mode(0o600);
        }
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.custom_flags(0o400000); // O_NOFOLLOW
        }
        let mut f = opts.open(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
        f.write_all(&encoded).and_then(|()| f.write_all(b"\n")).and_then(|()| f.sync_all())
            .map_err(|e| {
                let _ = fs::remove_file(&tmp);
                format!("{}: {e}", tmp.display())
            })?;
    }
    // Fail-closed round-trip validation through the real ir-trace v2 loader AND ISA binding.
    if let Err(e) = Trace::load(&tmp, &sha1, module_base).and_then(|t| t.bind_isa(arch)) {
        let _ = fs::remove_file(&tmp);
        return Err(format!("generated trace failed ir-trace v2 validation: {e}"));
    }
    fs::rename(&tmp, &output_path).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        format!("{}: {e}", output_path.display())
    })?;
    let report = json!({
        "output": output_path.display().to_string(),
        "trace_version": VERSION,
        "provenance": PROVENANCE,
        "image_sha1": sha1,
        "module_base": format!("{module_base:#x}"),
        "arch": arch,
        "records": records.len(),
    });
    writeln!(out, "{}", serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())
}
