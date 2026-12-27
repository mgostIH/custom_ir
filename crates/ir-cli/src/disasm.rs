//! Read-only instruction-with-bytes disassembly (`custom-ir disasm` and MCP `disasm`).
//!
//! Core disassembly orchestration lives in [`ir_sdk::inspect`].
use std::io::Write;

use ir_image::AdmittedImage;
use ir_index::overlay::PcSelector;

use crate::{format::TextFormat, image_bytes::Options as ImageOptions};

pub(crate) use ir_sdk::inspect::{
    DEFAULT_AFTER, DEFAULT_BEFORE, DEFAULT_MAX_BYTES, DisasmListing as DisasmReport,
    DisasmRequest, MAX_AFTER, MAX_BEFORE, MAX_BYTES_CAP,
};

pub(crate) fn resolve_disasm_symbol(image: &AdmittedImage, symbol: &str) -> Result<PcSelector, String> {
    ir_sdk::inspect::resolve_disasm_symbol(image, symbol).map_err(|e| e.to_string())
}

pub(crate) const USAGE: &str = "\
Show instructions and their machine bytes around a guest program counter (PC).
Usage: custom-ir disasm IMAGE (--address HEX[/ctxN] | --symbol NAME)
       [--before N] [--after N] [--max-bytes N] [--include-l0]
       [--base HEX] [--patch FILE] [--format text|json]
Example: custom-ir disasm --elf crates/ir-cli/tests/fixtures/link/host.elf --symbol host_fill

Choose one IMAGE
  --elf PATH | --pe PATH   Load an x86-64 ELF64 or PE32+ image.
  --base HEX               Set a 4 KiB-aligned load address for position-independent ELF
                           (default 0x555555554000) or PE (default preferred base).
                           Moving PE requires DIR64 relocations.
  --real [PATH]            GBA ROM at 0x08000000 or a matched cartridge ELF/ROM directory.
                           Omit PATH for the configured checkout or use --real --checkout DIR.
  --n64 PATH               Decode the normalized boot payload and mark MIPS delay slots.

  --address HEX[/ctxN]     Loaded guest PC, not a file offset. Alias: --addr.
                           GBA defaults to Thumb (/ctx1, even PC). For ARM use /ctx0 and
                           a 4-byte-aligned PC. N64 uses a 4-byte-aligned PC; omit /ctxN.
  --symbol NAME            Start at an ELF function or PE code export. Use --address
                           for GBA, N64 or ambiguous matches.
  --before N               Up to N earlier instructions (default 5, range 0 to 128).
  --after N                Up to N later instructions (default 12, range 0 to 256).
  --max-bytes N            Total machine bytes to display (default 512, range 1 to 4096).
                           The target instruction gets priority if it fits.
  --include-l0             Also show low-level IR operations or lift errors per instruction.
  --patch FILE             Apply a matching patch_set v1 JSON in memory without editing the image.
  --format text|json       Print a listing (default) or one JSON object.
  -h, --help               Show this help.

On x86-64, earlier instructions require a known function start and a verified path of
instruction boundaries to the PC (up to 65536 instructions). Otherwise decoding starts
at the requested PC with a warning. Synthetic import slots are not machine bytes.";

pub(crate) fn disasm_around(image: &AdmittedImage, req: &DisasmRequest) -> Result<DisasmReport, String> {
    ir_sdk::inspect::disassemble(image, req).map_err(|e| e.to_string())
}

pub(crate) fn write_report(out: &mut impl Write, report: &DisasmReport, json: bool) -> Result<(), String> {
    let format = if json {
        ir_sdk::ReportFormat::Json
    } else {
        ir_sdk::ReportFormat::Text
    };
    ir_sdk::inspect::write_disasm_report(out, report, format).map_err(|e| e.to_string())
}

pub(crate) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut it = args.into_iter().peekable();
    let mut image_opts = ImageOptions::default();
    let mut address: Option<PcSelector> = None;
    let mut symbol: Option<String> = None;
    let mut before = DEFAULT_BEFORE;
    let mut after = DEFAULT_AFTER;
    let mut max_bytes = DEFAULT_MAX_BYTES;
    let mut include_l0 = false;
    let mut patch_path: Option<std::path::PathBuf> = None;
    let mut format = TextFormat::Text;

    while let Some(flag) = it.next() {
        if image_opts.take(&flag, &mut it)? {
            continue;
        }
        match flag.as_str() {
            "--address" | "--addr" => {
                let val = it.next().ok_or_else(|| format!("{flag} requires 0xPC[/ctxN]"))?;
                let parsed = PcSelector::parse(&val)
                    .ok_or_else(|| format!("invalid address selector {val:?}; expected 0xPC[/ctxN]"))?;
                if address.replace(parsed).is_some() {
                    return Err("repeated --address/--addr".into());
                }
            }
            "--symbol" => {
                let val = it.next().ok_or("--symbol requires a name")?;
                if symbol.replace(val).is_some() {
                    return Err("repeated --symbol".into());
                }
            }
            "--before" => {
                let val = it.next().ok_or("--before requires a count")?;
                before = val.parse().map_err(|_| "--before expects a nonnegative integer")?;
            }
            "--after" => {
                let val = it.next().ok_or("--after requires a count")?;
                after = val.parse().map_err(|_| "--after expects a nonnegative integer")?;
            }
            "--max-bytes" => {
                let val = it.next().ok_or("--max-bytes requires a byte count")?;
                max_bytes = val.parse().map_err(|_| "--max-bytes expects a positive integer")?;
            }
            "--include-l0" => include_l0 = true,
            "--patch" => {
                let val = it.next().ok_or("--patch requires a path")?;
                if patch_path.replace(std::path::PathBuf::from(val)).is_some() {
                    return Err("repeated --patch".into());
                }
            }
            "--format" => {
                format = match it.next().as_deref() {
                    Some("text") => TextFormat::Text,
                    Some("json") => TextFormat::Json,
                    _ => return Err("--format expects text or json".into()),
                };
            }
            "--help" | "-h" => return writeln!(out, "{USAGE}").map_err(|e| e.to_string()),
            other => return Err(format!("unknown option {other:?}\n\n{USAGE}")),
        }
    }
    if address.is_some() && symbol.is_some() {
        return Err("--address and --symbol are mutually exclusive".into());
    }
    if address.is_none() && symbol.is_none() {
        return Err("disasm requires --address 0xPC[/ctxN] or --symbol NAME".into());
    }
    let base_image = image_opts.load()?.ok_or("disasm requires --pe, --elf, --n64, or --real")?;
    let image = match patch_path.as_deref() {
        Some(path) => crate::patch::apply_to_image(base_image, path)?.0,
        None => base_image,
    };
    let selector = match (address, symbol) {
        (Some(sel), None) => sel,
        (None, Some(sym)) => resolve_disasm_symbol(&image, &sym)?,
        _ => unreachable!("checked above"),
    };
    let report = disasm_around(&image, &DisasmRequest { selector, before, after, max_bytes, include_l0 })?;
    write_report(out, &report, format == TextFormat::Json)
}
