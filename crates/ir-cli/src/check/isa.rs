//! CLI adapter and rendering for `custom-ir check --isa-safety`.
use super::{
    ElfRoot, Kind,
    cli::{entry_site, host_size, set_once, size},
    executable,
    parse::{number, positive},
};
use crate::format::TextFormat;
use crate::image_bytes::Image;
use ir_image::ImageBytes;
use ir_sdk::check::check_isa_safety_image;
use ir_workbench::claim::{
    Outcome,
    isa::{CpuEnvAssignment, ISA_REPORT_FORMAT, IsaCheckOptions, IsaSafetyReport, IsaVerdict},
};
use serde_json::json;
use std::{io::Write, path::Path};

#[derive(Default)]
struct IsaArgs<'a> {
    executable: Option<(Kind, &'a Path)>,
    entry: Option<&'a str>,
    symbol: Option<&'a str>,
    base: Option<u64>,
    format: TextFormat,
    emit_ir: bool,
    options: IsaCheckOptions,
}

pub(super) fn run_to<T: AsRef<str>>(args: &[T], out: &mut impl Write) -> Result<Outcome, String> {
    let format_json = crate::wants_json(args.iter().map(|a| Some(a.as_ref())));
    let parsed = match parse_args(args) {
        Ok(p) => p,
        Err(reason) => {
            if !crate::is_help_option_error(&reason) && format_json {
                write_json_error(out, &reason)?;
            }
            return Err(reason);
        }
    };
    let res = execute(&parsed, out);
    if let Err(ref reason) = res
        && parsed.format == TextFormat::Json
    {
        write_json_error(out, reason)?;
    }
    res
}

fn parse_args<T: AsRef<str>>(args: &[T]) -> Result<IsaArgs<'_>, String> {
    let mut iter = args.iter().map(AsRef::as_ref).peekable();
    let mut parsed = IsaArgs::default();
    while let Some(flag) = iter.next() {
        let mut value = || {
            iter.next()
                .filter(|v| crate::image_bytes::is_value(v))
                .ok_or_else(|| format!("{flag} requires a value"))
        };
        match flag {
            "--isa-safety" => {}
            "--elf" | "--pe" => {
                let kind = if flag == "--elf" { Kind::Elf } else { Kind::Pe };
                set_once(&mut parsed.executable, (kind, Path::new(value()?)), "--elf or --pe")?;
            }
            "--symbol" => set_once(&mut parsed.symbol, value()?, flag)?,
            "--entry" => set_once(&mut parsed.entry, value()?, flag)?,
            "--base" => {
                let raw = value()?;
                let digits = raw
                    .strip_prefix("0x")
                    .or_else(|| raw.strip_prefix("0X"))
                    .unwrap_or(raw);
                let addr = u64::from_str_radix(digits, 16)
                    .map_err(|_| format!("--base expects a hexadecimal load address, got {raw:?}"))?;
                set_once(&mut parsed.base, addr, flag)?;
            }
            "--format" => {
                parsed.format = match value()? {
                    "json" => TextFormat::Json,
                    "text" => TextFormat::Text,
                    _ => return Err("--format requires json or text".into()),
                };
            }
            "--emit-ir" => parsed.emit_ir = true,
            "--max-steps" => parsed.options.replay_steps = size(value()?, flag)?,
            "--max-blocks" => parsed.options.limits.max_blocks = size(value()?, flag)?,
            "--max-ops" => parsed.options.limits.max_ops = size(value()?, flag)?,
            "--max-gates" => parsed.options.limits.max_gates = size(value()?, flag)?,
            "--max-calls" => parsed.options.limits.max_calls = size(value()?, flag)?,
            "--max-ticks" => parsed.options.limits.max_ticks = positive(value()?, flag)?,
            "--max-table-bytes" => {
                parsed.options.limits.max_table_cells = host_size(number(value()?, flag)?, flag)?;
                if parsed.options.limits.max_table_cells == 0 {
                    return Err("--max-table-bytes must be positive".into());
                }
            }
            "--help" | "-h" => return Err(format!("unknown option {flag}")),
            _ => {
                return Err(format!(
                    "{flag} cannot be used with --isa-safety (supported: --elf/--pe, --symbol/--entry, --base, --format, --emit-ir, --max-*)"
                ));
            }
        }
    }
    if parsed.executable.is_none() {
        return Err("--isa-safety requires --elf FILE or --pe FILE".into());
    }
    if parsed.symbol.is_some() == parsed.entry.is_some() {
        return Err("--isa-safety requires exactly one of --symbol NAME or --entry ADDR".into());
    }
    Ok(parsed)
}

fn execute(parsed: &IsaArgs<'_>, out: &mut impl Write) -> Result<Outcome, String> {
    let (kind, path) = parsed.executable.expect("validated executable");
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let source = match kind {
        Kind::Elf => ir_image::ImageSource::Elf(&bytes),
        Kind::Pe => ir_image::ImageSource::Pe(&bytes),
    };
    let image = Image::admit(path, source, parsed.base)?;
    let root = match (parsed.symbol, parsed.entry) {
        (Some(sym), None) => ElfRoot::Symbol(sym),
        (None, Some(entry)) => ElfRoot::Entry(entry_site(image.abi(), entry)?),
        _ => unreachable!("validated selector"),
    };
    let entry = match (image.bytes(), root) {
        (ImageBytes::Elf(elf), ElfRoot::Symbol(name)) => executable::elf_symbol(elf, name)?,
        (ImageBytes::Elf(elf), ElfRoot::Entry(pc)) => executable::code_entry(pc.code(), |pc| elf.code_end(pc))?,
        (ImageBytes::Pe(pe), ElfRoot::Symbol(name)) => executable::pe_symbol(pe, name)?,
        (ImageBytes::Pe(pe), ElfRoot::Entry(pc)) => executable::code_entry(pc.code(), |pc| pe.code_end(pc))?,
        (ImageBytes::Gba { .. } | ImageBytes::N64(_), _) => {
            return Err("--isa-safety requires an x86-64 ELF or PE image".into());
        }
    };
    let emit_policy = if parsed.emit_ir {
        ir_sdk::IsaEmitPolicy::EmitIr
    } else {
        ir_sdk::IsaEmitPolicy::OmitIr
    };
    let verdict = check_isa_safety_image(&image, entry, parsed.options, emit_policy)
        .map_err(|e| e.to_string())?;
    let report = verdict.report();
    match parsed.format {
        TextFormat::Json => {
            serde_json::to_writer(&mut *out, report).map_err(|e| e.to_string())?;
            writeln!(out).map_err(|e| e.to_string())?;
        }
        TextFormat::Text => write_text(out, report).map_err(|e| e.to_string())?,
    }
    Ok(verdict.outcome())
}

fn write_json_error(out: &mut impl Write, reason: &str) -> Result<(), String> {
    let doc = json!({
        "format": ISA_REPORT_FORMAT,
        "verdict": "error",
        "error": reason,
    });
    serde_json::to_writer(&mut *out, &doc).map_err(|e| e.to_string())?;
    writeln!(out).map_err(|e| e.to_string())
}

pub(crate) fn write_text(out: &mut impl Write, r: &IsaSafetyReport) -> std::io::Result<()> {
    writeln!(out, "ISA-feature dispatch safety: {} ({})", r.verdict.as_str().to_uppercase(), r.label)?;
    writeln!(out, "Model scope: {}", r.model_scope)?;
    writeln!(out, "Entry: {} ({} blocks)", r.entry_pc, r.blocks)?;
    writeln!(out, "Declared premises:")?;
    for p in &r.declared_premises {
        writeln!(out, "  - {p}")?;
    }
    writeln!(
        out,
        "Sites: {} covered, {} guarded, {} reachable guarded, {} vacuous guarded",
        r.covered_sites.len(),
        r.guarded_sites,
        r.reachable_guarded_sites,
        r.vacuous_guarded_sites
    )?;
    for s in &r.covered_sites {
        write!(
            out,
            "  {:#x} [{}] {} ({}) requires {}",
            s.pc, s.kind, s.mnemonic, s.code, s.requirement
        )?;
        if let Some(reachable) = s.reachable {
            write!(out, " reachable={reachable}")?;
        }
        writeln!(out)?;
        if let Some(ref w) = s.reach_witness {
            write!(out, "    reach witness: ")?;
            write_cpu_env(out, w)?;
            writeln!(out)?;
        }
    }
    if !r.unsupported_sites.is_empty() {
        writeln!(out, "Unsupported feature-bearing encodings:")?;
        for u in &r.unsupported_sites {
            writeln!(out, "  {} {} ({}, features={:?})", u.pc, u.code, u.encoding, u.cpuid_features)?;
        }
    }
    if let Some(reason) = r.refusal_reason {
        writeln!(out, "Refused: {reason}")?;
    }
    if let Some(ref detail) = r.detail {
        writeln!(out, "Detail: {detail}")?;
    }
    for v in &r.violations {
        writeln!(
            out,
            "VIOLATION at {} (bb{}): {} ({}) [replay_verified={}; {}]",
            v.pc, v.block, v.kind, v.requirement, v.replay_verified, v.replay_scope
        )?;
        write!(out, "  cpu_env: ")?;
        write_cpu_env(out, &v.cpu_env)?;
        writeln!(out)?;
    }
    if r.verdict == IsaVerdict::Unknown && r.violations.is_empty() {
        writeln!(out, "Result is UNKNOWN/REFUSED (never reported as safe).")?;
    }
    if let Some(ref ir) = r.lifted_ir {
        write!(out, "{ir}")?;
    }
    writeln!(out, "Solver work: {} call(s), {} tick(s)", r.solver_calls, r.solver_ticks)
}

fn write_cpu_env(out: &mut impl Write, env: &CpuEnvAssignment) -> std::io::Result<()> {
    let mut parts = Vec::new();
    for (name, val) in [
        ("cpuid_0_eax", env.cpuid_0_eax),
        ("cpuid_0_ebx", env.cpuid_0_ebx),
        ("cpuid_0_ecx", env.cpuid_0_ecx),
        ("cpuid_0_edx", env.cpuid_0_edx),
        ("cpuid_1_eax", env.cpuid_1_eax),
        ("cpuid_1_ebx", env.cpuid_1_ebx),
        ("cpuid_1_ecx", env.cpuid_1_ecx),
        ("cpuid_1_edx", env.cpuid_1_edx),
        ("cpuid_7_0_eax", env.cpuid_7_0_eax),
        ("cpuid_7_0_ebx", env.cpuid_7_0_ebx),
        ("cpuid_7_0_ecx", env.cpuid_7_0_ecx),
        ("cpuid_7_0_edx", env.cpuid_7_0_edx),
    ] {
        if let Some(v) = val {
            parts.push(format!("{name}={v:#x}"));
        }
    }
    if let Some(v) = env.xcr0 {
        parts.push(format!("xcr0={v:#x}"));
    }
    if !env.decoded_flags.is_empty() {
        let flags: Vec<_> = env.decoded_flags.iter().map(|(k, v)| format!("{k}={}", u8::from(*v))).collect();
        parts.push(format!("flags={{{}}}", flags.join(",")));
    }
    if !env.entry_registers.is_empty() {
        let regs: Vec<_> = env.entry_registers.iter().map(|(k, v)| format!("{k}={v}")).collect();
        parts.push(format!("entry_regs={{{}}}", regs.join(",")));
    }
    if !env.memory.is_empty() {
        let mem: Vec<_> = env.memory.iter().map(|(k, v)| format!("{k}={v}")).collect();
        parts.push(format!("memory={{{}}}", mem.join(",")));
    }
    if !env.inputs.is_empty() {
        let inputs: Vec<_> = env
            .inputs
            .iter()
            .map(|r| format!("bb{}:{}[src{}]={}", r.block, r.inst, r.source, r.value))
            .collect();
        parts.push(format!("inputs={{{}}}", inputs.join(",")));
    }
    if parts.is_empty() {
        write!(out, "(no constrained env fields needed; path triggers violation unconditionally)")
    } else {
        write!(out, "{}", parts.join(" "))
    }
}
