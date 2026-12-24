//! Standalone `ir-gdb-adapter` binary bridging GDB RSP over TCP to IRPB v8 on stdio.
#![forbid(unsafe_code)]

use std::{
    env,
    io::{BufReader, BufWriter, stdin, stdout},
    path::PathBuf,
    process::ExitCode,
    time::Duration,
};

use ir_gdb_adapter::{
    AttestSpan, CloseMode, GdbConfig, GdbMachine, RegLayout, RspClient,
    attest::{PatchBases, PatchOverlayEdit, RelocSpec, apply_patch_overlays, attest_remote_bytes_with_overlays, read_and_sha1},
    xml::fetch_target_xml,
};
use ir_protocol::{
    AbiId, AddrSpan, BinaryFormat, ImageContract, ImageDigest, Isa, MachineTarget, TargetProfile,
    transport::{
        CAP_ASYNC_INTERRUPT, CAP_HW_WATCHPOINT, CAP_MUTATE, CAP_OBSERVE, CAP_THREADS, Capabilities,
        serve_mutable,
    },
};

const USAGE: &str = "\
Usage: ir-gdb-adapter --connect HOST:PORT --image PATH --exec-span OFF:VADDR:LEN [...]
                      [--map-span VADDR:LEN ...] [--probe-span VADDR:LEN ...]
                      [--reloc-dir64-off OFF[:ORIG_WORD_HEX:BACKED_LEN][,...]]
                      [--patch-overlay STATIC_VA:FILE_OFF:ORIG_HEX:REPL_HEX ...]
                      [--patch-static-base HEX]
                      [--expect-effective-sha1 HEX]
                      [--allow-unverified]
                      [--isa x86_64|mips|gba] [--abi sysv|win64|o32|aapcs]
                      [--format elf|pe|n64|gba|raw] [--static-base HEX] [--runtime-base HEX]
                      [--expect-sha1 HEX] [--timeout-ms N] [--max-events N]
                      [--on-close detach|kill]";

fn parse_u64(s: &str, name: &str) -> Result<u64, String> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hex {name}: {s:?}"))
    } else {
        s.parse().map_err(|_| format!("invalid {name}: {s:?}"))
    }
}

fn parse_span(s: &str) -> Result<AttestSpan, String> {
    let mut parts = s.split(':');
    let (Some(off), Some(va), Some(len), None) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
        return Err(format!("invalid --exec-span {s:?}; expected FILE_OFF:STATIC_VA:LEN"));
    };
    Ok(AttestSpan {
        file_offset: parse_u64(off, "file_offset")?,
        static_va: parse_u64(va, "static_va")?,
        len: parse_u64(len, "len")?,
    })
}

fn parse_map_span(s: &str) -> Result<AddrSpan, String> {
    let Some((va, len)) = s.split_once(':') else {
        return Err(format!("invalid --map-span {s:?}; expected STATIC_VA:LEN"));
    };
    AddrSpan::new(parse_u64(va, "static_va")?, parse_u64(len, "len")?)
        .map_err(|e| format!("invalid --map-span {s:?}: {e}"))
}

fn decode_hex_strict(s: &str, name: &str) -> Result<Vec<u8>, String> {
    let raw = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")).unwrap_or(s);
    if raw.is_empty() || !raw.len().is_multiple_of(2) {
        return Err(format!("invalid hex {name}: expected non-empty even hex string"));
    }
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.as_chunks::<2>().0 {
        let hi = (pair[0] as char).to_digit(16).ok_or_else(|| format!("invalid hex digit in {name}"))? as u8;
        let lo = (pair[1] as char).to_digit(16).ok_or_else(|| format!("invalid hex digit in {name}"))? as u8;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn parse_patch_overlay(s: &str) -> Result<PatchOverlayEdit, String> {
    let mut parts = s.split(':');
    let (Some(va_s), Some(off_s), Some(orig_s), Some(repl_s), None) =
        (parts.next(), parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return Err("invalid --patch-overlay; expected STATIC_VA:FILE_OFF:ORIG_HEX:REPL_HEX".into());
    };
    Ok(PatchOverlayEdit {
        static_va: parse_u64(va_s, "patch static_va")?,
        file_offset: parse_u64(off_s, "patch file_offset")?,
        original: decode_hex_strict(orig_s, "patch original")?,
        replacement: decode_hex_strict(repl_s, "patch replacement")?,
    })
}

fn run() -> Result<(), String> {
    let mut connect = None;
    let mut image = None;
    let mut isa = Isa::X86_64;
    let mut abi = AbiId::SysV;
    let mut format = BinaryFormat::Elf;
    let mut static_base = 0u64;
    let mut runtime_base = None;
    let mut expect_sha1: Option<String> = None;
    let mut expect_effective_sha1: Option<String> = None;
    let mut patch_static_base: Option<u64> = None;
    let mut timeout_ms = 5000u64;
    let mut max_events = 4096usize;
    let mut close_mode = CloseMode::Detach;
    let mut spans = Vec::new();
    let mut map_spans = Vec::new();
    let mut probe_spans = Vec::new();
    let mut reloc_specs = Vec::new();
    let mut patch_overlays = Vec::new();
    let mut allow_unverified = false;

    let mut args = env::args().skip(1);
    while let Some(flag) = args.next() {
        let mut next = || args.next().ok_or_else(|| format!("{flag} requires a value"));
        match flag.as_str() {
            "--help" | "-h" => {
                println!("{USAGE}");
                return Ok(());
            }
            "--connect" => connect = Some(next()?),
            "--image" => image = Some(PathBuf::from(next()?)),
            "--exec-span" => spans.push(parse_span(&next()?)?),
            "--map-span" => map_spans.push(parse_map_span(&next()?)?),
            "--probe-span" => probe_spans.push(parse_map_span(&next()?)?),
            "--reloc-dir64-off" => {
                for tok in next()?.split(',').filter(|s| !s.is_empty()) {
                    let mut parts = tok.split(':');
                    let off_s = parts.next().ok_or("empty --reloc-dir64-off entry")?;
                    let file_offset = parse_u64(off_s, "reloc-dir64-off")?;
                    let orig_word = match (parts.next(), parts.next(), parts.next()) {
                        (None, None, None) => None,
                        (Some(word_s), Some(len_s), None) => {
                            let word = parse_u64(word_s, "reloc-dir64-word")?;
                            let backed = len_s
                                .parse::<u8>()
                                .ok()
                                .filter(|&n| (1..=8).contains(&n))
                                .ok_or_else(|| format!("invalid reloc backed_len {len_s:?}; expected 1..=8"))?;
                            Some((word, backed))
                        }
                        _ => return Err(format!("invalid --reloc-dir64-off entry {tok:?}; expected OFF or OFF:WORD:BACKED_LEN")),
                    };
                    reloc_specs.push(RelocSpec { file_offset, orig_word });
                }
            }
            "--patch-overlay" => patch_overlays.push(parse_patch_overlay(&next()?)?),
            "--patch-static-base" => patch_static_base = Some(parse_u64(&next()?, "patch-static-base")?),
            "--expect-effective-sha1" => expect_effective_sha1 = Some(next()?),
            "--allow-unverified" => allow_unverified = true,
            "--isa" => {
                isa = match next()?.as_str() {
                    "x86_64" | "x86" => Isa::X86_64,
                    "mips" | "mips_o32" => Isa::MipsO32,
                    "gba" | "arm" => Isa::Gba,
                    other => return Err(format!("unsupported --isa {other:?}")),
                };
            }
            "--abi" => {
                abi = match next()?.as_str() {
                    "sysv" => AbiId::SysV,
                    "win64" => AbiId::Win64,
                    "o32" => AbiId::O32,
                    "aapcs" => AbiId::Aapcs,
                    other => return Err(format!("unsupported --abi {other:?}")),
                };
            }
            "--format" => {
                format = match next()?.as_str() {
                    "elf" => BinaryFormat::Elf,
                    "pe" => BinaryFormat::Pe,
                    "n64" => BinaryFormat::N64,
                    "gba" => BinaryFormat::GbaRom,
                    "raw" => BinaryFormat::Raw,
                    other => return Err(format!("unsupported --format {other:?}")),
                };
            }
            "--static-base" => static_base = parse_u64(&next()?, "static-base")?,
            "--runtime-base" => runtime_base = Some(parse_u64(&next()?, "runtime-base")?),
            "--expect-sha1" => expect_sha1 = Some(next()?),
            "--timeout-ms" => {
                let parsed = next()?
                    .parse::<u64>()
                    .map_err(|_| "--timeout-ms expects integer")?;
                if !(100..=60_000).contains(&parsed) {
                    return Err(format!("--timeout-ms must be in 100..=60000 (got {parsed})"));
                }
                timeout_ms = parsed;
            }
            "--max-events" => {
                let parsed = next()?
                    .parse::<usize>()
                    .map_err(|_| "--max-events expects integer")?;
                if !(1..=65_536).contains(&parsed) {
                    return Err(format!("--max-events must be in 1..=65536 (got {parsed})"));
                }
                max_events = parsed;
            }
            "--on-close" => {
                close_mode = match next()?.as_str() {
                    "detach" => CloseMode::Detach,
                    "kill" => CloseMode::Kill,
                    other => return Err(format!("invalid --on-close {other:?}; expected detach or kill")),
                };
            }
            other => return Err(format!("unknown flag {other:?}\n{USAGE}")),
        }
    }

    let connect = connect.ok_or("ir-gdb-adapter requires --connect HOST:PORT")?;
    let image = image.ok_or("ir-gdb-adapter requires --image PATH")?;
    let profile = TargetProfile::for_format(isa, format)
        .ok_or_else(|| format!("unsupported target combination isa={isa:?} format={format:?}"))?;
    let target = MachineTarget::bind(profile, abi).map_err(|e| e.to_string())?;
    let (mut image_bytes, sha1) = read_and_sha1(&image)?;
    if let Some(expected_hex) = expect_sha1 {
        let parsed: ImageDigest = expected_hex
            .parse()
            .map_err(|e: ir_protocol::RuntimeError| e.to_string())?;
        if parsed != sha1 {
            return Err(format!(
                "bound image SHA-1 mismatch: expected {parsed}, actual {sha1}"
            ));
        }
    }
    reloc_specs.sort_by_key(|r| (r.file_offset, r.orig_word));
    reloc_specs.dedup();
    let effective_sha1 = apply_patch_overlays(
        &mut image_bytes,
        sha1,
        target,
        PatchBases { static_base, patch_static_base },
        &spans,
        &reloc_specs,
        &patch_overlays,
    )?;
    if let Some(expected_eff) = expect_effective_sha1 {
        let parsed: ImageDigest = expected_eff
            .parse()
            .map_err(|e: ir_protocol::RuntimeError| e.to_string())?;
        if parsed != effective_sha1 {
            return Err(format!(
                "effective patched image SHA-1 mismatch: expected {parsed}, actual {effective_sha1}"
            ));
        }
    }

    let mut client = RspClient::connect(&connect, Duration::from_millis(timeout_ms))?;
    let setup = (|| -> Result<(RegLayout, ir_gdb_adapter::attest::RemotePlacement, Vec<AddrSpan>), String> {
        let xml_regs = fetch_target_xml(&mut client)?;
        let has_xml = xml_regs.as_ref().is_some_and(|r| !r.is_empty());
        let base_layout = RegLayout::from_target_and_xml(target, xml_regs.as_deref())?;
        let layout = if !has_xml && target.profile().isa() == Isa::MipsO32 {
            let probe_slots = client.read_regs_slots()?;
            base_layout.for_packet_len(false, probe_slots.len())?
        } else {
            base_layout
        };
        // Remote executable-byte attestation against the exact SHA-1-checked (and
        // optionally patch-overlaid) in-memory buffer BEFORE IRPB Hello.
        let remote = attest_remote_bytes_with_overlays(
            &mut client,
            &image_bytes,
            &image,
            effective_sha1,
            static_base,
            runtime_base,
            &spans,
            &map_spans,
            &reloc_specs,
            &patch_overlays,
            patch_static_base,
            allow_unverified,
        )?;
        let slide = remote.placement.runtime_base.wrapping_sub(static_base);
        let probe_spans_runtime = probe_spans
            .into_iter()
            .map(|s| AddrSpan::new(s.start.wrapping_add(slide), s.len).map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((layout, remote, probe_spans_runtime))
    })();
    let (layout, remote, probe_spans_runtime) = match setup {
        Ok(ok) => ok,
        Err(err) => {
            if !client.is_desynced() {
                // Never send `k` before target identity verification succeeds.
                if let Err(cerr) = client.detach_within(Duration::from_millis(500)) {
                    return Err(format!("{err}; cleanup error: {cerr}"));
                }
            } else {
                client.abort_close();
            }
            return Err(err);
        }
    };
    let contract = ImageContract {
        target,
        sha1: effective_sha1,
        placement: remote.placement,
    };
    let mut machine = GdbMachine::new(
        client,
        GdbConfig {
            contract,
            attestation: remote.attestation,
            objects: remote.objects,
            exec_spans: remote.exec_spans_runtime,
            probe_spans: probe_spans_runtime,
            reverify_spans: remote.reverify_spans,
            layout,
            max_events,
            close_mode,
        },
    );
    let caps = Capabilities::from_bits(
        CAP_OBSERVE | CAP_MUTATE | CAP_HW_WATCHPOINT | CAP_ASYNC_INTERRUPT | CAP_THREADS,
    )
    .map_err(|e| ir_protocol::RuntimeError::from(e).to_string())?;
    let reader = BufReader::new(stdin().lock());
    let writer = BufWriter::new(stdout().lock());
    let serve_res = serve_mutable(reader, writer, &mut machine, caps).map_err(|e| e.to_string());
    let close_res = machine.shutdown_report();
    match (serve_res, close_res) {
        (Ok(()), Ok(())) => Ok(()),
        (Err(e), Ok(())) => Err(e),
        (Ok(()), Err(c)) => Err(c),
        (Err(e), Err(c)) => Err(format!("{e}; cleanup error: {c}")),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("ir-gdb-adapter: {err}");
            ExitCode::from(1)
        }
    }
}
