//! Standalone `ir-gdb-adapter` binary bridging GDB RSP over TCP to IRPB on stdio.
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
Connect an IRPB client on stdin/stdout to a GDB remote stub over TCP.
Usage: ir-gdb-adapter --connect HOST:PORT --image PATH --exec-span OFF:VA:LEN [OPTIONS]
Example via the client:
  custom-ir runtime probe --gdb 127.0.0.1:1234 --elf ./app --probe exec:main:break

The client can resume the target, install breakpoints and write registers or memory.
  --connect HOST:PORT   Connect to an existing stub, not a local program.
  --image PATH          Local reference image (regular file, at most 512 MiB).
  --exec-span OFF:VA:LEN  Map file offset OFF to static address VA for LEN bytes.
                          Repeat for 1..64 executable spans. The adapter compares
                          up to 4096 bytes at each end, plus patch bytes.
  --map-span VA:LEN     Repeat for the full image mapping (default: executable spans).
  --probe-span VA:LEN   Repeat to specify allowed code probe ranges instead of the
                        executable spans. Probing outside verified code can lower trust.
  --static-base ADDR    Local address used as the relocation origin (default 0).
  --runtime-base ADDR   Override remote base detection. Supply this for PIE when
                        the stub cannot report placement.
  --isa ISA --abi ABI --format FORMAT
    Defaults: x86_64 sysv elf. Other combinations: x86_64 win64 pe, mips o32 n64,
    gba aapcs gba. Use raw for any matching ISA/ABI pair. ISA aliases: x86 for
    x86_64, mips_o32 for mips, arm for gba.
  --reloc-dir64-off OFF[:WORD:BACKED_LEN][,...]
    Adjust expected DIR64 words for relocation. Supply the original word and 1..8
    file-backed bytes for a partial slot. At most 65536 non-overlapping slots.
  --patch-overlay VA:OFF:ORIG_HEX:REPL_HEX
    Compare against a patch already on the target. Replaces equal-length hex bytes
    only in the local memory copy. Repeat in ascending VA order without overlaps
    or DIR64 slots (4096 edits, 64 KiB total).
  --patch-static-base ADDR  Base of ELF, PE or raw patch addresses (default: static base).
  --expect-sha1 HEX         Check the original file digest before connecting.
  --expect-effective-sha1 HEX  Check the digest after applying local overlays.
  --allow-unverified    Continue after remote byte mismatches or refused reads as
                        unverified. Local checks and transport errors still apply.
  --timeout-ms N        Connection and I/O timeout in ms (100..60000, default 5000).
  --max-events N        Queue 1..65536 events (default 4096; 8 MiB byte limit).
  --on-close detach|kill  Detach by default. Kill requests termination of the target,
                          even if attached with --allow-unverified.
Use decimal or 0x hex for addresses, offsets, span lengths and WORD. Counts and
BACKED_LEN are decimal. Use -h or --help to display this help.";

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

fn parse_map_span(s: &str, flag: &str) -> Result<AddrSpan, String> {
    let Some((va, len)) = s.split_once(':') else {
        return Err(format!("invalid {flag} {s:?}; expected STATIC_VA:LEN"));
    };
    AddrSpan::new(parse_u64(va, "static address")?, parse_u64(len, "span length")?)
        .map_err(|e| format!("invalid {flag} {s:?}: {e}"))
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
            "--map-span" => map_spans.push(parse_map_span(&next()?, &flag)?),
            "--probe-span" => probe_spans.push(parse_map_span(&next()?, &flag)?),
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
                    other => return Err(format!("unsupported --isa {other:?}; expected x86_64, mips or gba")),
                };
            }
            "--abi" => {
                abi = match next()?.as_str() {
                    "sysv" => AbiId::SysV,
                    "win64" => AbiId::Win64,
                    "o32" => AbiId::O32,
                    "aapcs" => AbiId::Aapcs,
                    other => return Err(format!("unsupported --abi {other:?}; expected sysv, win64, o32 or aapcs")),
                };
            }
            "--format" => {
                format = match next()?.as_str() {
                    "elf" => BinaryFormat::Elf,
                    "pe" => BinaryFormat::Pe,
                    "n64" => BinaryFormat::N64,
                    "gba" => BinaryFormat::GbaRom,
                    "raw" => BinaryFormat::Raw,
                    other => return Err(format!("unsupported --format {other:?}; expected elf, pe, n64, gba or raw")),
                };
            }
            "--static-base" => static_base = parse_u64(&next()?, "static-base")?,
            "--runtime-base" => runtime_base = Some(parse_u64(&next()?, "runtime-base")?),
            "--expect-sha1" => expect_sha1 = Some(next()?),
            "--timeout-ms" => {
                let parsed = next()?
                    .parse::<u64>()
                    .map_err(|_| "--timeout-ms expects a decimal number of milliseconds from 100 to 60000")?;
                if !(100..=60_000).contains(&parsed) {
                    return Err(format!("--timeout-ms must be in 100..=60000 (got {parsed})"));
                }
                timeout_ms = parsed;
            }
            "--max-events" => {
                let parsed = next()?
                    .parse::<usize>()
                    .map_err(|_| "--max-events expects a decimal count from 1 to 65536")?;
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
                    return Err(format!("GDB setup failed: {err}; could not confirm detachment from {connect}: {cerr}"));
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
    if ir_protocol::IrpbVersion::controller_offer() == ir_protocol::IrpbVersion::V9 {
        machine.bind_elf_permissions(&image_bytes);
    }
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
        (Ok(()), Err(c)) => Err(format!("GDB cleanup failed for {connect}: {c}; verify the target state before resuming")),
        (Err(e), Err(c)) => Err(format!("IRPB session failed: {e}; GDB cleanup also failed for {connect}: {c}; verify the target state before resuming")),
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
