//! GBA runtime orchestration over the out-of-process `ir-mgba-adapter` (`IRPB v8`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use arch_common::{Lifted, Lifter, Transfer, Window, image_sha1};
use ir_core::ast::{Bits, ContextId, Operand, RegId, Term, Width};
use ir_core::provenance::Address;
use ir_index::WorkspaceSession;
use ir_workbench::ProbePlanOptions;
use ir_runtime::IrEvalMachine;
use ir_runtime::engines::{
    Comparison, DiffConfig, StackWindow, diff_exec,
    find_branch_divergence,
};
use arch_common::MachineTarget;
use ir_protocol::{
    AccessKind, AddrSpan, Completeness, Coord, EventPayload, ImageContract, ImageDigest,
    MemSpanQuery, MemoryMap, MutableMachine, ObservableMachine,
    PRIMARY_INPUT_PORT, Placement, ProbeMode, ProbeSpec, Projection, Recording, ReturnGoal,
    RunUntil, StateDelta, StateQuery, StopReason, TargetAddr, TransferKind, Trigger,
    TruncationReason,
};
use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

use crate::format::Format;

use super::process::{AdapterProcess, locate_named};
use super::{MAX_PROBES, ObserveArgs, bounded};

const GBA_ROM_BASE: u64 = 0x0800_0000;
const GBA_MAX_ROM_BYTES: u64 = 0x0200_0000;
pub(super) const MAX_GBA_SAVE_BYTES: usize = 1024 * 1024;
pub(super) const MAX_GBA_STATE_BYTES: usize = 16 * 1024 * 1024;
pub(super) const MAX_GBA_KEYS_FILE_BYTES: usize = 4 * 1024 * 1024;
const GBA_REG_IME: u64 = 0x0400_0208;
// Unused aligned address completely outside the 32 MiB Game Pak window and
// all GBA mirrors so synthetic `--force-entry` calls never collide with code.
const GBA_FORCE_ENTRY_SENTINEL_LR: u64 = 0x1000_0000;
const DEFAULT_GBA_STEPS: u64 = 200_000;
const DEFAULT_GBA_TIMEOUT_MS: u64 = 15_000;
const MAX_GBA_TIMEOUT_MS: u64 = 60_000;
const MAX_GBA_LIFT_UNITS: usize = 512;

pub(super) struct GbaTarget {
    pub rom_path: PathBuf,
    pub elf_path: Option<PathBuf>,
    pub elf_bytes: Option<Vec<u8>>,
    pub rom_bytes: Vec<u8>,
    pub contract: ImageContract,
}

impl GbaTarget {
    pub(super) fn load(rom: Option<&Path>, real_dir: Option<&Path>) -> Result<Self, String> {
        let (rom_path, elf_path) = match (rom, real_dir) {
            (Some(r), None) => (r.to_owned(), None),
            (None, Some(dir)) => {
                let r = dir.join("pokeemerald.gba");
                let e = dir.join("pokeemerald.elf");
                (r, e.is_file().then_some(e))
            }
            (Some(_), Some(_)) => return Err("pass either --rom or --real, not both".into()),
            (None, None) => return Err("GBA runtime requires --rom FILE or --real DIR".into()),
        };
        let rom_bytes = ir_core::io::read_file(&rom_path, gba_image::MAX_ROM_BYTES)
            .map_err(|e| format!("{}: {e}", rom_path.display()))?;
        if rom_bytes.is_empty() {
            return Err("ROM file is empty".into());
        }
        if rom_bytes.len() >= 4 {
            let head = [rom_bytes[0], rom_bytes[1], rom_bytes[2], rom_bytes[3]];
            let is_pe = head[0] == b'M'
                && head[1] == b'Z'
                && rom_bytes.len() >= 0x40
                && u32::from_le_bytes(rom_bytes[0x3c..0x40].try_into().expect("4 bytes"))
                    .checked_add(4)
                    .is_some_and(|end| {
                        (end as usize) <= rom_bytes.len()
                            && &rom_bytes[(end as usize) - 4..(end as usize)] == b"PE\0\0"
                    });
            let mismatch = if is_pe {
                Some("file looks like a PE executable; use --pe instead of --rom")
            } else {
                match head {
                    [0x7f, b'E', b'L', b'F'] => Some("file looks like an ELF executable; use --elf instead of --rom"),
                    [0x00, b'a', b's', b'm'] => Some("unsupported WebAssembly module; expected a GBA cartridge ROM (--rom)"),
                    [0xfe, 0xed, 0xfa, 0xce | 0xcf]
                    | [0xce | 0xcf, 0xfa, 0xed, 0xfe]
                    | [0xca, 0xfe, 0xba, 0xbe]
                    | [0xbe, 0xba, 0xfe, 0xca] => Some("unsupported Mach-O executable; expected a GBA cartridge ROM (--rom)"),
                    [0x80, 0x37, 0x12, 0x40]
                    | [0x37, 0x80, 0x40, 0x12]
                    | [0x40, 0x12, 0x37, 0x80] => Some("file looks like an N64 ROM; expected a GBA cartridge ROM (--rom)"),
                    _ => None,
                }
            };
            if let Some(msg) = mismatch {
                return Err(format!("{}: {msg}", rom_path.display()));
            }
        }
        let elf_bytes = elf_path
            .as_deref()
            .map(|p| {
                ir_core::io::read_file(p, gba_image::MAX_ELF_BYTES)
                    .map_err(|e| format!("{}: {e}", p.display()))
            })
            .transpose()?;
        if let Some(ref bytes) = elf_bytes {
            let elf = gba_image::parse_elf(bytes)?;
            let _ = gba_image::ExecutableRom::new(&elf, &rom_bytes)?;
        }
        let rom_len = rom_bytes.len() as u64;
        let contract = ImageContract {
            target: MachineTarget::GBA,
            sha1: ImageDigest(image_sha1(&rom_bytes)),
            placement: Placement {
                static_base: GBA_ROM_BASE,
                runtime_base: GBA_ROM_BASE,
                mapping_spans: vec![AddrSpan::new(GBA_ROM_BASE, rom_len).map_err(|e| e.to_string())?],
            },
        };
        Ok(Self { rom_path, elf_path, elf_bytes, rom_bytes, contract })
    }

    fn verify_index(&self, session: &WorkspaceSession) -> Result<(), String> {
        let contract = &session.header().semantic_contract;
        if contract.isa != "gba" {
            return Err(format!(
                "index targets ISA {}, expected gba for GBA runtime",
                contract.isa
            ));
        }
        let expected_sha1 = self.contract.sha1.to_string();
        if !contract.sha1.eq_ignore_ascii_case(&expected_sha1) {
            return Err(format!(
                "index image SHA-1 {} does not match GBA ROM SHA-1 {expected_sha1}",
                contract.sha1
            ));
        }
        let expected_placement = ir_index::ImagePlacement::Cartridge { load_base: GBA_ROM_BASE };
        if contract.placement != expected_placement {
            return Err(format!(
                "index placement {:?} does not match GBA ROM placement {:?}",
                contract.placement, expected_placement
            ));
        }
        Ok(())
    }

    fn symbol_addr(&self, name: &str) -> Result<Coord, String> {
        let elf_bytes = self.elf_bytes.as_deref()
            .ok_or_else(|| format!("GBA symbol {name:?} requires --real DIR with pokeemerald.elf; with --rom use a numeric address, odd for Thumb"))?;
        let elf = gba_image::parse_elf(elf_bytes)?;
        let mut matches = Vec::new();
        for sym in elf.symbols() {
            if sym.name().ok() == Some(name) && sym.is_definition() {
                let raw = sym.address();
                let mode = if (raw & 1) != 0 {
                    arch_common::registers::gba::THUMB
                } else {
                    infer_sym_mode(&elf, raw)
                };
                let pc = raw & if mode == arch_common::registers::gba::THUMB { !1 } else { !3 };
                let coord = Coord { context: mode.0, addr: pc };
                if !matches.contains(&coord) {
                    matches.push(coord);
                }
            }
        }
        match matches.as_slice() {
            [] => Err(format!("symbol {name:?} not found in ELF")),
            [only] => Ok(*only),
            _ => Err(format!("ambiguous symbol {name:?} in ELF ({} distinct addresses)", matches.len())),
        }
    }

    fn data_symbol_addr(&self, name: &str) -> Result<u64, String> {
        let elf_bytes = self.elf_bytes.as_deref()
            .ok_or_else(|| format!("watch symbol {name:?} requires --real DIR with pokeemerald.elf; with --rom use a numeric address"))?;
        let elf = gba_image::parse_elf(elf_bytes)?;
        let mut matches = Vec::new();
        for sym in elf.symbols() {
            if sym.name().ok() == Some(name) && sym.is_definition() {
                let addr = sym.address();
                if !matches.contains(&addr) {
                    matches.push(addr);
                }
            }
        }
        match matches.as_slice() {
            [] => Err(format!("data symbol {name:?} not found in ELF")),
            [only] => Ok(*only),
            _ => Err(format!("ambiguous data symbol {name:?} in ELF ({} distinct addresses)", matches.len())),
        }
    }

    fn symbol_offset(&self, at: Coord) -> Option<(String, u64)> {
        let elf_bytes = self.elf_bytes.as_deref()?;
        let elf = gba_image::parse_elf(elf_bytes).ok()?;
        let target_pc = at.addr;
        let mut best: Option<(u64, bool, bool, String)> = None;
        for sym in elf.symbols() {
            if !sym.is_definition() {
                continue;
            }
            let addr = sym.address() & !1;
            if addr <= target_pc
                && let Ok(name) = sym.name()
                && !name.is_empty()
                && !name.starts_with('$')
                && !name.starts_with('.')
            {
                let off = target_pc - addr;
                if off == 0 || (sym.size() > 0 && off < sym.size()) {
                    let is_global = sym.is_global();
                    let has_size = sym.size() > 0;
                    let key = (off, !is_global, !has_size);
                    if best.as_ref().is_none_or(|(po, pg, ps, _)| key < (*po, *pg, *ps)) {
                        best = Some((off, !is_global, !has_size, name.to_owned()));
                    }
                }
            }
        }
        best.map(|(off, _, _, name)| (name, off))
    }

    fn symbol_name(&self, at: Coord) -> Option<String> {
        self.symbol_offset(at).map(|(name, off)| {
            if off == 0 { name } else { format!("{name}+{off:#x}") }
        })
    }

    fn decode_unit(&self, at: Coord) -> Option<Lifted> {
        let off = usize::try_from(at.addr.checked_sub(GBA_ROM_BASE)?).ok()?;
        let ctx = ContextId(at.context);
        let len = if ctx == arch_common::registers::gba::THUMB {
            // Pass both halves of a Thumb BL pair so `arch-gba` resolves the direct call target.
            let first = u16::from_le_bytes([*self.rom_bytes.get(off)?, *self.rom_bytes.get(off + 1)?]);
            let second_is_suffix = off + 4 <= self.rom_bytes.len()
                && (u16::from_le_bytes([self.rom_bytes[off + 2], self.rom_bytes[off + 3]]) & 0xf800) == 0xf800;
            if (first & 0xf800) == 0xf000 && second_is_suffix { 4 } else { 2 }
        } else if ctx == arch_common::registers::gba::ARM {
            4
        } else {
            return None;
        };
        let bytes = self.rom_bytes.get(off..off + len)?;
        arch_gba::Gba.lift(Window { address: Address { context: ctx, pc: at.addr }, bytes }).ok()
    }

    fn machine_transfer(&self, at: Coord) -> Option<TransferKind> {
        let off = usize::try_from(at.addr.checked_sub(GBA_ROM_BASE)?).ok()?;
        let ctx = ContextId(at.context);
        let len = if ctx == arch_common::registers::gba::THUMB { 2 } else if ctx == arch_common::registers::gba::ARM { 4 } else { return None };
        let bytes = self.rom_bytes.get(off..off + len)?;
        let src = ir_core::provenance::SourceInst {
            address: Address { context: ctx, pc: at.addr },
            bytes: Box::from(bytes),
        };
        if arch_common::registers::gba::return_encoding(&src) == Some(arch_common::registers::gba::ReturnEncoding::Conventional) {
            return None;
        }
        let unit = self.decode_unit(at)?;
        match unit.exits.transfer {
            Transfer::DirectCall(_) => Some(TransferKind::DirectCall),
            Transfer::ComputedCall(_) => Some(TransferKind::IndirectCall),
            Transfer::Jump if unit.function.blocks.iter().any(|b| {
                matches!(b.term, Term::IndirectJump { .. })
            }) => Some(TransferKind::IndirectJump),
            Transfer::Jump | Transfer::Other => None,
        }
    }
}

fn infer_sym_mode(elf: &gba_image::Elf<'_>, addr: u64) -> ContextId {
    // ELF ARM32 uses `$t` / `$a` mapping symbols to mark Thumb vs ARM regions.
    let mut best_dist = u64::MAX;
    let mut best_mode = arch_common::registers::gba::THUMB;
    for sym in elf.symbols() {
        let Ok(name) = sym.name() else { continue };
        let mode = if name == "$t" || name.starts_with("$t.") {
            arch_common::registers::gba::THUMB
        } else if name == "$a" || name.starts_with("$a.") {
            arch_common::registers::gba::ARM
        } else {
            continue;
        };
        let saddr = sym.address();
        if saddr <= addr {
            let dist = addr - saddr;
            if dist < best_dist {
                best_dist = dist;
                best_mode = mode;
            }
        }
    }
    best_mode
}

pub(super) fn validate_no_symlink_regular_file(path: &Path, limit: usize, flag: &str) -> Result<(), String> {
    use std::io::Read as _;
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
    {
        let _ = (limit,);
        return Err(format!(
            "{flag} {}: unsupported platform for race-free no-symlink/non-blocking open",
            path.display()
        ));
    }
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
        const LINUX_O_NOFOLLOW: i32 = 0o400000;
        #[cfg(target_arch = "aarch64")]
        const LINUX_O_NOFOLLOW: i32 = 0o100000;
        let mut opts = std::fs::OpenOptions::new();
        opts.read(true).custom_flags(LINUX_O_NOFOLLOW | 0o4000 | 0o2000000); // O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC
        let mut file = match opts.open(path) {
            Ok(f) => f,
            Err(e) => {
                if std::fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink()) {
                    return Err(format!("{flag} {}: refusing symlink", path.display()));
                }
                return Err(format!("{flag} {}: {e}", path.display()));
            }
        };
        let meta = file.metadata().map_err(|e| format!("{flag} {}: {e}", path.display()))?;
        if !meta.file_type().is_file() {
            return Err(format!("{flag} {}: expected a regular file", path.display()));
        }
        if meta.len() > limit as u64 {
            return Err(format!("{flag} {}: file exceeds {limit}-byte limit", path.display()));
        }
        // Stream into a fixed stack buffer to enforce the byte cap without allocating up to 16 MiB.
        let mut scratch = [0u8; 64 * 1024];
        let mut total = 0u64;
        loop {
            let n = file
                .read(&mut scratch)
                .map_err(|e| format!("{flag} {}: {e}", path.display()))?;
            if n == 0 {
                break;
            }
            total = total.saturating_add(n as u64);
            if total > limit as u64 {
                return Err(format!("{flag} {}: file exceeds {limit}-byte limit", path.display()));
            }
        }
        Ok(())
    }
}

pub(super) struct GbaSessionArgs {
    pub save: Option<PathBuf>,
    pub state: Option<PathBuf>,
    pub boot_frames: u32,
    pub rtc_epoch: Option<i64>,
    pub keys: Option<String>,
    pub keys_file: Option<PathBuf>,
    pub max_steps: Option<u64>,
    pub timeout_ms: Option<u64>,
    pub adapter: Option<PathBuf>,
}

pub(super) fn adapter_command(adapter: &Path, rom: &Path, rtc_epoch: Option<i64>) -> Command {
    let mut cmd = Command::new(adapter);
    cmd.arg("--rom").arg(rom);
    if let Some(epoch) = rtc_epoch {
        // mGBA's GPIO RTC converts Unix seconds using localtime_r.
        cmd.env("TZ", "UTC0").arg("--rtc-epoch").arg(epoch.to_string());
        #[cfg(unix)]
        cmd.env("TZDIR", "/dev/null");
        #[cfg(not(unix))]
        cmd.env_remove("TZDIR");
    }
    cmd
}

fn open_adapter(target: &GbaTarget, args: &GbaSessionArgs) -> Result<(AdapterProcess, u64), String> {
    if args.keys.is_some() && args.keys_file.is_some() {
        return Err("pass either --keys or --keys-file, not both".into());
    }
    let adapter_path = locate_named("ir-mgba-adapter", "CUSTOM_IR_MGBA_ADAPTER", args.adapter.as_deref())?;
    let max_steps = args.max_steps.unwrap_or(DEFAULT_GBA_STEPS);
    if max_steps == 0 {
        return Err("--max-steps must be positive".into());
    }
    let timeout_ms = bounded(args.timeout_ms, DEFAULT_GBA_TIMEOUT_MS, MAX_GBA_TIMEOUT_MS, "timeout_ms")?;
    let deadline = Instant::now() + Duration::from_millis(timeout_ms);

    let mut cmd = adapter_command(&adapter_path, &target.rom_path, args.rtc_epoch);
    // Strictly enforce race-free no-symlink/non-blocking regular-file admission on
    // save, state, and keys-file inputs (matching `ir-mgba-adapter` for CLI/MCP safety).
    if let Some(save) = &args.save {
        validate_no_symlink_regular_file(save, MAX_GBA_SAVE_BYTES, "--save")?;
        cmd.arg("--save").arg(save);
    }
    if let Some(state) = &args.state {
        validate_no_symlink_regular_file(state, MAX_GBA_STATE_BYTES, "--state")?;
        cmd.arg("--state").arg(state);
    }
    if args.boot_frames > 0 {
        cmd.arg("--boot-frames").arg(args.boot_frames.to_string());
    }
    if let Some(keys) = &args.keys {
        cmd.arg("--keys").arg(keys);
    }
    if let Some(keys_file) = &args.keys_file {
        validate_no_symlink_regular_file(keys_file, MAX_GBA_KEYS_FILE_BYTES, "--keys-file")?;
        cmd.arg("--keys-file").arg(keys_file);
    }
    cmd.arg("--max-steps").arg(max_steps.to_string());
    let proc = AdapterProcess::start_command(cmd, deadline, &target.contract)
        .map_err(|e| e.to_string())?;
    Ok((proc, max_steps))
}

fn parse_gba_key_mask(text: &str) -> Result<u64, String> {
    let trimmed = text.trim();
    if trimmed.is_empty() || trimmed.eq_ignore_ascii_case("none") || trimmed == "0" {
        return Ok(0);
    }
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        let val = u64::from_str_radix(hex, 16).map_err(|_| format!("invalid hex key mask `{trimmed}`"))?;
        if val & !0x3ff != 0 {
            return Err(format!("GBA key mask out of range (max 0x3ff): `{trimmed}`"));
        }
        return Ok(val);
    }
    let mut mask = 0u64;
    for part in trimmed.split(['+', '|']) {
        let bit = match part.trim().to_ascii_lowercase().as_str() {
            "" | "none" => 0,
            "a" => 1 << 0,
            "b" => 1 << 1,
            "select" | "sel" => 1 << 2,
            "start" => 1 << 3,
            "right" => 1 << 4,
            "left" => 1 << 5,
            "up" => 1 << 6,
            "down" => 1 << 7,
            "r" => 1 << 8,
            "l" => 1 << 9,
            other => return Err(format!("unknown GBA key `{other}`; use None, a 0x mask up to 0x3ff, or join A, B, Start, Select, Up, Down, Left, Right, L and R with +")),
        };
        mask |= bit;
    }
    Ok(mask)
}

fn parse_gba_reg(name: &str) -> Result<RegId, String> {
    match name.trim().to_ascii_lowercase().as_str() {
        "r0" => Ok(RegId(0)),
        "r1" => Ok(RegId(1)),
        "r2" => Ok(RegId(2)),
        "r3" => Ok(RegId(3)),
        "r4" => Ok(RegId(4)),
        "r5" => Ok(RegId(5)),
        "r6" => Ok(RegId(6)),
        "r7" => Ok(RegId(7)),
        "r8" => Ok(RegId(8)),
        "r9" => Ok(RegId(9)),
        "r10" => Ok(RegId(10)),
        "r11" => Ok(RegId(11)),
        "r12" | "ip" => Ok(RegId(12)),
        "r13" | "sp" => Ok(arch_common::registers::gba::SP),
        "r14" | "lr" => Ok(arch_common::registers::gba::LR),
        "r15" | "pc" => Ok(arch_common::registers::gba::PC),
        "n" => Ok(arch_common::registers::gba::N),
        "z" => Ok(arch_common::registers::gba::Z),
        "c" => Ok(arch_common::registers::gba::C),
        "v" => Ok(arch_common::registers::gba::V),
        "t" => Ok(arch_common::registers::gba::T),
        other => Err(format!("unknown GBA register `{other}`")),
    }
}

fn parse_u64(s: &str) -> Option<u64> {
    let s = s.trim();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        s.parse().ok()
    }
}

fn parse_coord(target: &GbaTarget, selector: &str) -> Result<Coord, String> {
    if let Some((ctx_s, addr_s)) = selector.split_once(':')
        && let Ok(ctx) = ctx_s.parse::<u32>()
        && let Some(addr) = parse_u64(addr_s)
    {
        return Ok(Coord { context: ctx, addr });
    }
    if let Some(addr) = parse_u64(selector) {
        let context = u32::from((addr & 1) != 0);
        let aligned = addr & if context == 1 { !1 } else { !3 };
        return Ok(Coord { context, addr: aligned });
    }
    target.symbol_addr(selector)
}

fn parse_watch(target: &GbaTarget, s: &str) -> Result<ProbeSpec, String> {
    let (s, access) = if let Some(rest) = s.strip_suffix(":rw") {
        (rest, AccessKind::ReadWrite)
    } else {
        (s.strip_suffix(":w").unwrap_or(s), AccessKind::Write)
    };
    let (addr_s, len_s) = s.rsplit_once(':').ok_or_else(|| format!("invalid GBA watch {s:?}; expected ADDR_OR_SYMBOL:LEN[:w|rw]"))?;
    let len = parse_u64(len_s).filter(|&n| n > 0).ok_or_else(|| format!("invalid watch length {len_s:?}; expected a positive byte count before optional :w or :rw"))?;
    let start = if let Some(a) = parse_u64(addr_s) {
        a
    } else {
        target.data_symbol_addr(addr_s)?
    };
    let span = AddrSpan::new(start, len).map_err(|e| e.to_string())?;
    Ok(ProbeSpec { trigger: Trigger::MemAccess { span, access }, projections: vec![Projection::WriteDelta], mode: ProbeMode::Stream })
}

fn parse_probe(target: &GbaTarget, s: &str) -> Result<ProbeSpec, String> {
    let (kind, rest) = s.split_once(':').ok_or_else(|| format!("probe requires KIND:SELECTOR: {s:?}"))?;
    if kind == "watch" {
        return parse_watch(target, rest);
    }
    if kind == "transfer" {
        let mut parts = rest.split(':');
        let selector = parts.next().filter(|p| !p.is_empty()).ok_or_else(|| format!("probe requires KIND:SELECTOR: {s:?}"))?;
        let mut xfer_kind = None;
        for modifier in parts {
            let parsed = match modifier {
                "jump" => TransferKind::IndirectJump,
                "direct" => TransferKind::DirectCall,
                "call" => TransferKind::IndirectCall,
                other => return Err(format!("unsupported modifier ':{other}' on GBA transfer probe {s:?}; use :call, :jump or :direct and an odd address for Thumb")),
            };
            if xfer_kind.replace(parsed).is_some() {
                return Err(format!("duplicate transfer kind modifier ':{modifier}' on probe {s:?}"));
            }
        }
        let at = parse_coord(target, selector)?;
        let xfer_kind = xfer_kind.or_else(|| target.machine_transfer(at)).unwrap_or(TransferKind::IndirectJump);
        return Ok(ProbeSpec::transfer(at, xfer_kind));
    }
    let (selector, regs_part) = if let Some((sel, tail)) = rest.rsplit_once(":regs=") {
        (sel, Some(tail))
    } else {
        (rest, None)
    };
    let at = parse_coord(target, selector)?;
    match kind {
        "exec" | "call" => {
            let mut projections = Vec::new();
            if let Some(regs) = regs_part {
                let parsed = regs.split(',').map(parse_gba_reg).collect::<Result<Vec<_>, _>>()?;
                projections.push(Projection::Regs(parsed));
            }
            let trigger = if kind == "call" { Trigger::CallBoundary(at) } else { Trigger::Exec(at) };
            Ok(ProbeSpec { trigger, projections, mode: ProbeMode::Stream })
        }
        other => Err(format!("unsupported GBA probe kind {other:?}; expected exec, call, transfer or watch")),
    }
}

fn build_gba_specs(
    target: &GbaTarget,
    index: Option<&mut WorkspaceSession>,
    observe: &ObserveArgs,
) -> Result<Vec<ProbeSpec>, String> {
    if let Some(session) = index.as_deref() {
        target.verify_index(session)?;
    }
    let mut specs = Vec::new();
    for p in &observe.probes {
        specs.push(parse_probe(target, p)?);
    }
    for w in &observe.watches {
        specs.push(parse_watch(target, w)?);
    }
    if observe.plan_open || observe.plan_all {
        let session = index.ok_or("probe planning requires --index")?;
        let options = ProbePlanOptions {
            include_corroborated_sites: !observe.plan_open,
            max_probes: MAX_PROBES,
            ..Default::default()
        };
        let mut sites: Vec<_> = options
            .transfer_sites(session.report_snapshot()?)
            .map(|(_, at, _)| at)
            .collect();
        sites.sort_unstable();
        sites.dedup();
        for at in sites {
            if specs.len() >= MAX_PROBES {
                break;
            }
            let Some(kind) = target.machine_transfer(at) else {
                continue;
            };
            let spec = ProbeSpec::transfer(at, kind);
            if !specs.contains(&spec) {
                specs.push(spec);
            }
        }
    }
    for s in &specs {
        s.validate_for_arch(MachineTarget::GBA).map_err(|e| e.to_string())?;
    }
    Ok(specs)
}

pub(super) fn run_probe(
    target: &GbaTarget,
    session_args: &GbaSessionArgs,
    index: Option<&mut WorkspaceSession>,
    observe: ObserveArgs,
    trace_out: Option<&str>,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    let pinned_trace = trace_out
        .map(|path| {
            let mut inputs: Vec<(&str, &Path)> = vec![("--rom", target.rom_path.as_path())];
            if let Some(elf_path) = target.elf_path.as_deref() {
                inputs.push(("input cartridge ELF", elf_path));
            }
            if let Some(save) = session_args.save.as_deref() {
                inputs.push(("--save", Path::new(save)));
            }
            if let Some(state) = session_args.state.as_deref() {
                inputs.push(("--state", Path::new(state)));
            }
            if let Some(keys_file) = session_args.keys_file.as_deref() {
                inputs.push(("--keys-file", keys_file));
            }
            ir_core::io::prepare_outputs(
                &[("--trace-out", Path::new(path), ir_core::io::WritePolicy::CreateNew)],
                &inputs,
            )
            .map(|mut v| v.pop().expect("one output"))
        })
        .transpose()?;
    let specs = build_gba_specs(target, index, &observe)?;
    let (mut proc, max_steps) = open_adapter(target, session_args)?;
    let machine = proc.machine();
    let contract = machine.contract().clone();
    for spec in &specs {
        let trigger = match spec.trigger {
            Trigger::Exec(c) => format!("exec {}:{:#x}", c.context, c.addr),
            Trigger::CallBoundary(c) => format!("call {}:{:#x}", c.context, c.addr),
            Trigger::Transfer { at, kind } => format!("{} {}:{:#x}", fmt_transfer_kind(kind), at.context, at.addr),
            Trigger::MemAccess { span, access } => format!("watch {} {:#x}+{}", fmt_access_kind(access), span.start, span.len),
        };
        machine.install(spec.clone()).map_err(|e| format!("installing {trigger}: {e}"))?;
    }
    let stop = machine.run(RunUntil::Steps(max_steps)).map_err(|e| e.to_string())?;
    let events = machine.drain_events().map_err(|e| e.to_string())?;
    let attestation = machine.attestation();
    let recording = Recording::with_attestation(
        contract,
        attestation,
        Vec::new(),
        events,
        stop,
        TruncationReason::StepLimit,
    );
    if let Some(pinned) = pinned_trace {
        let text = ir_workbench::to_ir_trace_v2_json(&recording).map_err(|e| format!("GBA probe finished but --trace-out was not written: {e}"))?;
        pinned.write_atomic_with(|w| writeln!(w, "{text}"))?;
    }
    write_gba_probe(&recording, target, format, out)
}

fn fmt_target(target: &GbaTarget, dst: TargetAddr) -> String {
    match dst {
        TargetAddr::Module(c) => match target.symbol_name(c) {
            Some(name) => format!("{}:{:#x} ({name})", c.context, c.addr),
            None => format!("{}:{:#x}", c.context, c.addr),
        },
        TargetAddr::External { context, addr } => format!("ext:{context}:{addr:#x}"),
    }
}

fn fmt_transfer_kind(kind: TransferKind) -> &'static str {
    match kind {
        TransferKind::DirectCall => "direct_call",
        TransferKind::IndirectCall => "indirect_call",
        TransferKind::IndirectJump => "indirect_jump",
    }
}

fn fmt_access_kind(kind: AccessKind) -> &'static str {
    match kind {
        AccessKind::Read => "read",
        AccessKind::Write => "write",
        AccessKind::ReadWrite => "read_write",
    }
}

fn fmt_divergence_kind(kind: ir_runtime::engines::DivergenceKind) -> &'static str {
    use ir_runtime::engines::DivergenceKind;
    match kind {
        DivergenceKind::EventKind => "event_kind",
        DivergenceKind::CausalGrouping => "causal_grouping",
        DivergenceKind::Coord => "coord",
        DivergenceKind::ControlTarget => "control_target",
        DivergenceKind::WriteDelta => "write_delta",
        DivergenceKind::RegDelta => "reg_delta",
        DivergenceKind::MissingInA => "missing_in_a",
        DivergenceKind::MissingInB => "missing_in_b",
        DivergenceKind::TerminalOutcome => "terminal_outcome",
        DivergenceKind::ImageIdentity => "image_identity",
    }
}

fn fmt_bytes_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn write_gba_probe(rec: &Recording, target: &GbaTarget, format: Format, out: &mut impl Write) -> Result<(), String> {
    if format == Format::Json {
        let events: Vec<Value> = rec.events.iter().map(|e| {
            let mut p = super::render::payload(MachineTarget::GBA, &e.payload);
            match &e.payload {
                EventPayload::Transfer { src, dst, .. } => {
                    if let Some(sym) = target.symbol_name(*src) {
                        p["src_symbol"] = json!(sym);
                    }
                    if let TargetAddr::Module(c) = dst
                        && let Some(sym) = target.symbol_name(*c)
                    {
                        p["dst_symbol"] = json!(sym);
                    }
                }
                EventPayload::Hit { coord, .. } => {
                    if let Some(sym) = target.symbol_name(*coord) {
                        p["symbol"] = json!(sym);
                    }
                }
                EventPayload::WatchHit { stop_location: TargetAddr::Module(c), .. } => {
                    if let Some(sym) = target.symbol_name(*c) {
                        p["stop_symbol"] = json!(sym);
                    }
                }
                EventPayload::WatchHit { stop_location: TargetAddr::External { .. }, .. }
                | EventPayload::RegCapture { .. }
                | EventPayload::MemAccess { .. }
                | EventPayload::CallSample { .. }
                | EventPayload::VptrSample { .. }
                | EventPayload::Snapshot { .. }
                | EventPayload::Stop { .. }
                | EventPayload::ProjectionOmitted { .. }
                | EventPayload::ObjectMapped { .. } => {}
            }
            json!({ "epoch": e.epoch.0, "probe_id": e.probe_id.0, "payload": p })
        }).collect();
        let obj = json!({
            "arch": "gba",
            "image_sha1": rec.contract.sha1.to_string(),
            "steps": rec.stop.steps,
            "stop_reason": super::render::stop_reason_label(rec.stop.reason),
            "stop_detail": super::render::stop(MachineTarget::GBA, rec.stop.reason),
            "events_truncated": rec.stop.events_truncated,
            "completeness": match rec.completeness {
                Completeness::Complete => "complete",
                Completeness::Truncated(TruncationReason::EventLimit) => "truncated_event_limit",
                Completeness::Truncated(TruncationReason::StepLimit) => "truncated_step_limit",
            },
            "event_count": rec.events.len(),
            "events": events,
        });
        serde_json::to_writer(&mut *out, &obj).map_err(|e| e.to_string())?;
        return writeln!(out).map_err(|e| e.to_string());
    }
    let trunc_suffix = if rec.stop.events_truncated { ", events_truncated=true" } else { "" };
    writeln!(
        out,
        "GBA probe: {} events, {} steps, stop={}{trunc_suffix}",
        rec.events.len(),
        rec.stop.steps,
        super::render::stop_reason_label(rec.stop.reason),
    )
    .map_err(|e| e.to_string())?;
    for e in rec.events.iter().take(32) {
        match &e.payload {
            EventPayload::Transfer { src, dst, kind, .. } => {
                let sname = target.symbol_name(*src).map(|s| format!(" ({s})")).unwrap_or_default();
                let dstr = fmt_target(target, *dst);
                writeln!(out, "  [ep={}] {} {}:{:#x}{sname} -> {dstr}", e.epoch.0, fmt_transfer_kind(*kind), src.context, src.addr)
                    .map_err(|err| err.to_string())?;
            }
            EventPayload::Hit { coord, regs } => {
                let sym = target.symbol_name(*coord).map(|s| format!(" ({s})")).unwrap_or_default();
                let reg_str = if regs.is_empty() {
                    String::new()
                } else {
                    let parts: Vec<_> = regs.iter().map(|(r, v)| {
                        let name = MachineTarget::GBA.bank().name(*r).unwrap_or("?");
                        format!("{name}={v}")
                    }).collect();
                    format!(" [{}]", parts.join(", "))
                };
                writeln!(out, "  [ep={}] hit {}:{:#x}{sym}{reg_str}", e.epoch.0, coord.context, coord.addr)
                    .map_err(|err| err.to_string())?;
            }
            EventPayload::WatchHit { stop_location, watched, trigger, delta } => {
                let delta_str = match delta {
                    Some(d) => format!(" {}->{}", fmt_bytes_hex(&d.old_bytes), fmt_bytes_hex(&d.new_bytes)),
                    None => String::new(),
                };
                writeln!(
                    out,
                    "  [ep={}] watch {} {:#x}+{} at {}{delta_str}",
                    e.epoch.0,
                    fmt_access_kind(*trigger),
                    watched.start,
                    watched.len,
                    fmt_target(target, *stop_location),
                )
                .map_err(|err| err.to_string())?;
            }
            EventPayload::Stop { location, reason } => {
                writeln!(out, "  [ep={}] stop {} at {}", e.epoch.0, super::render::stop_reason_label(*reason), fmt_target(target, *location))
                    .map_err(|err| err.to_string())?;
            }
            EventPayload::RegCapture { location, regs } => {
                let parts: Vec<_> = regs.iter().map(|(r, v)| {
                    let name = MachineTarget::GBA.bank().name(*r).unwrap_or("?");
                    format!("{name}={v}")
                }).collect();
                writeln!(out, "  [ep={}] regs at {} [{}]", e.epoch.0, fmt_target(target, *location), parts.join(", "))
                    .map_err(|err| err.to_string())?;
            }
            EventPayload::MemAccess { coord, addr, width, kind, .. } => {
                let op = match kind {
                    ir_protocol::MemoryOp::Read => "read",
                    ir_protocol::MemoryOp::Write => "write",
                };
                writeln!(out, "  [ep={}] {op} {width} bytes at {addr:#x} from {}:{:#x}", e.epoch.0, coord.context, coord.addr)
                    .map_err(|err| err.to_string())?;
            }
            EventPayload::CallSample { site, callee, .. } => {
                writeln!(out, "  [ep={}] call {}:{:#x} -> {}", e.epoch.0, site.context, site.addr, fmt_target(target, *callee))
                    .map_err(|err| err.to_string())?;
            }
            EventPayload::VptrSample { site, receiver_addr, vptr_offset, .. } => {
                let off = vptr_offset.map_or_else(|| "-".into(), |v| format!("{v:#x}"));
                writeln!(out, "  [ep={}] vptr {}:{:#x} receiver={receiver_addr:#x} off={off}", e.epoch.0, site.context, site.addr)
                    .map_err(|err| err.to_string())?;
            }
            EventPayload::Snapshot { id, state, .. } => {
                writeln!(out, "  [ep={}] snapshot {id} at {}", e.epoch.0, fmt_target(target, state.location))
                    .map_err(|err| err.to_string())?;
            }
            EventPayload::ProjectionOmitted { location, failure } => {
                use ir_protocol::ProjectionFailure;
                let reason = match failure {
                    ProjectionFailure::MissingRegister(r) => {
                        let name = MachineTarget::GBA.bank().name(*r).unwrap_or("?");
                        format!("missing register {name}")
                    }
                    ProjectionFailure::MissingMemorySpan(s) => format!("missing memory {:#x}+{}", s.start, s.len),
                    ProjectionFailure::InvalidAddress(a) => format!("invalid address {a:#x}"),
                    ProjectionFailure::CaptureTooLarge => "capture too large".into(),
                };
                writeln!(out, "  [ep={}] projection omitted at {}: {reason}", e.epoch.0, fmt_target(target, *location))
                    .map_err(|err| err.to_string())?;
            }
            EventPayload::ObjectMapped { object } => {
                let name = object.name.as_deref().unwrap_or("<unnamed>");
                writeln!(out, "  [ep={}] mapped {name} at {:#x}", e.epoch.0, object.runtime_base)
                    .map_err(|err| err.to_string())?;
            }
        }
    }
    if rec.events.len() > 32 {
        writeln!(out, "  ... ({} more events)", rec.events.len() - 32).map_err(|e| e.to_string())?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments, reason = "CLI command arguments")]
pub(super) fn run_diverge(
    target: &GbaTarget,
    session_args: &GbaSessionArgs,
    index: Option<&mut WorkspaceSession>,
    observe: ObserveArgs,
    keys_a: &str,
    keys_b: &str,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    let mask_a = parse_gba_key_mask(keys_a)?;
    let mask_b = parse_gba_key_mask(keys_b)?;
    let specs = build_gba_specs(target, index, &observe)?;

    // Single in-process mGBA session + Checkpoint rewind (zero process respawn).
    let (mut proc, max_steps) = open_adapter(target, session_args)?;
    let machine = proc.machine();
    for spec in &specs {
        let trigger = match spec.trigger {
            Trigger::Exec(c) => format!("exec {}:{:#x}", c.context, c.addr),
            Trigger::CallBoundary(c) => format!("call {}:{:#x}", c.context, c.addr),
            Trigger::Transfer { at, kind } => format!("{} {}:{:#x}", fmt_transfer_kind(kind), at.context, at.addr),
            Trigger::MemAccess { span, access } => format!("watch {} {:#x}+{}", fmt_access_kind(access), span.start, span.len),
        };
        machine.install(spec.clone()).map_err(|e| format!("installing {trigger}: {e}"))?;
    }
    let delta_a = StateDelta {
        inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, mask_a)]),
        ..StateDelta::default()
    };
    let delta_b = StateDelta {
        inputs: BTreeMap::from([(PRIMARY_INPUT_PORT, mask_b)]),
        ..StateDelta::default()
    };
    let outcome = find_branch_divergence(machine, &delta_a, &delta_b, RunUntil::Steps(max_steps))
        .map_err(|e| e.to_string())?;

    if format == Format::Json {
        let val = match outcome {
            Comparison::Equal => json!({ "status": "NoDivergence", "keys_a": mask_a, "keys_b": mask_b, "steps": max_steps }),
            Comparison::Inconclusive(reason) => {
                let reason = match reason {
                    ir_protocol::TruncationReason::StepLimit => "step_limit",
                    ir_protocol::TruncationReason::EventLimit => "event_limit",
                };
                json!({
                    "status": "Inconclusive",
                    "truncated": reason,
                    "keys_a": mask_a,
                    "keys_b": mask_b,
                    "steps": max_steps,
                })
            }
            Comparison::Diverged(d) => {
                let (loc_json, loc_sym) = match d.location {
                    TargetAddr::Module(c) => (
                        json!({"kind":"Module","context":c.context,"addr":c.addr,"addr_hex":format!("{:#x}", c.addr)}),
                        target.symbol_name(c),
                    ),
                    TargetAddr::External { context, addr } => (
                        json!({"kind":"External","context":context,"addr":addr,"addr_hex":format!("{addr:#x}")}),
                        None,
                    ),
                };
                json!({
                    "status": "Divergence",
                    "keys_a": mask_a,
                    "keys_b": mask_b,
                    "kind": fmt_divergence_kind(d.kind),
                    "index": d.index,
                    "epoch_a": d.epoch_a.map(|e| e.0),
                    "epoch_b": d.epoch_b.map(|e| e.0),
                    "location": loc_json,
                    "symbol": loc_sym,
                })
            }
        };
        serde_json::to_writer(&mut *out, &val).map_err(|e| e.to_string())?;
        return writeln!(out).map_err(|e| e.to_string());
    }

    match outcome {
        Comparison::Equal => writeln!(out, "No divergence (keys_a={mask_a:#x} vs keys_b={mask_b:#x}, steps={max_steps})"),
        Comparison::Inconclusive(reason) => {
            let label = match reason {
                ir_protocol::TruncationReason::StepLimit => "step limit",
                ir_protocol::TruncationReason::EventLimit => "event limit",
            };
            writeln!(out, "Inconclusive: {label} reached before a difference was established (step budget={max_steps}; keys_a={mask_a:#x} vs keys_b={mask_b:#x})")
        }
        Comparison::Diverged(d) => {
            let loc = fmt_target(target, d.location);
            let ea = d.epoch_a.map_or_else(|| "-".into(), |e| e.0.to_string());
            let eb = d.epoch_b.map_or_else(|| "-".into(), |e| e.0.to_string());
            writeln!(out, "Divergence [{}] at event #{} ({loc}) ep_a={ea} ep_b={eb}", fmt_divergence_kind(d.kind), d.index)
        }
    }
    .map_err(|e| e.to_string())
}

fn lift_closure(target: &GbaTarget, entry: Coord) -> BTreeMap<Coord, Lifted> {
    let mut out = BTreeMap::new();
    let mut queue = VecDeque::new();
    let mut seen = BTreeSet::new();
    queue.push_back(entry);
    seen.insert(entry);
    while let Some(coord) = queue.pop_front() {
        if out.len() >= MAX_GBA_LIFT_UNITS {
            break;
        }
        let Some(unit) = target.decode_unit(coord) else { continue };
        let mut nexts = Vec::new();
        if let Some(call) = unit.exits.direct_call() {
            nexts.push(Coord::from(call.target));
            nexts.push(Coord::from(call.resume));
        } else if let Some((_, resume)) = unit.exits.call_site() {
            nexts.push(Coord::from(resume));
        }
        for b in &unit.function.blocks {
            if let Term::IndirectJump { target: Operand::Imm(val), .. } = &b.term {
                let raw = val.low_u64();
                let ctx = if raw & 1 != 0 { 1 } else { coord.context };
                let pc = raw & if ctx == 1 { !1 } else { !3 };
                if (GBA_ROM_BASE..GBA_ROM_BASE + GBA_MAX_ROM_BYTES).contains(&pc) {
                    nexts.push(Coord { context: ctx, addr: pc });
                }
            }
        }
        out.insert(coord, unit);
        for n in nexts {
            if seen.insert(n) {
                queue.push_back(n);
            }
        }
    }
    out
}

pub(super) struct GbaDiffArgs {
    pub symbol: Option<String>,
    pub entry: Option<String>,
    pub force_arm: bool,
    pub force_thumb: bool,
    pub force_entry: bool,
    pub mem_span: Vec<String>,
    pub mem_abs: Vec<String>,
    pub regs: Vec<String>,
}

pub(super) fn run_diff(
    target: &GbaTarget,
    session_args: &GbaSessionArgs,
    diff_args: GbaDiffArgs,
    format: Format,
    out: &mut impl Write,
) -> Result<std::process::ExitCode, String> {
    let entry = match (diff_args.symbol.as_deref(), diff_args.entry.as_deref()) {
        (Some(sym), None) => target.symbol_addr(sym)?,
        (None, Some(hex)) => {
            let raw = parse_u64(hex).ok_or_else(|| format!("invalid GBA --entry {hex:?}; use a decimal or 0x address, odd for Thumb unless --arm or --thumb is set"))?;
            let ctx = if diff_args.force_arm {
                0
            } else if diff_args.force_thumb || (raw & 1) != 0 {
                1
            } else {
                0
            };
            Coord { context: ctx, addr: raw & if ctx == 1 { !1 } else { !3 } }
        }
        _ => return Err("GBA diff-exec requires exactly one of --symbol or --entry".into()),
    };

    let (mut proc, max_steps) = open_adapter(target, session_args)?;
    let machine = proc.machine();

    // Optional register overrides (--reg r0=0x10).
    let mut reg_overrides = BTreeMap::new();
    for spec in &diff_args.regs {
        let (name, val_s) = spec.split_once('=').ok_or_else(|| format!("--reg expects REG=VAL: {spec:?}"))?;
        let r = parse_gba_reg(name)?;
        let v = parse_u64(val_s).ok_or_else(|| format!("invalid register value {val_s:?}"))?;
        let width = if (16..=20).contains(&r.0) { Width::B1 } else { Width::B32 };
        reg_overrides.insert(r, Bits::from_u64(width, v));
    }

    if diff_args.force_entry {
        // Synthetic function-entry harness: mask hardware interrupts (IME = 0)
        // so pending VBlank IRQs at frame end cannot preempt the forced call,
        // and install a clean sentinel LR unless the caller explicitly overrode it.
        let mut delta = StateDelta {
            regs: reg_overrides,
            mem: vec![(GBA_REG_IME, vec![0, 0])],
            ..StateDelta::default()
        };
        delta.regs.entry(arch_common::registers::gba::LR).or_insert_with(|| {
            Bits::from_u64(Width::B32, GBA_FORCE_ENTRY_SENTINEL_LR | u64::from(entry.context))
        });
        delta.regs.insert(arch_common::registers::gba::T, Bits::from_u64(Width::B1, u64::from(entry.context)));
        delta.regs.insert(arch_common::registers::gba::PC, Bits::from_u64(Width::B32, entry.addr));
        machine.apply(&delta).map_err(|e| e.to_string())?;
    } else {
        // Wait naturally for mGBA to reach the requested entry point.
        let hit = machine.install(ProbeSpec {
            trigger: Trigger::Exec(entry),
            projections: vec![Projection::Count],
            mode: ProbeMode::Break,
        }).map_err(|e| e.to_string())?;
        let stop = machine.run(RunUntil::Trigger(hit)).map_err(|e| e.to_string())?;
        let _ = machine.remove(hit);
        let _ = machine.drain_events();
        if stop.reason != StopReason::ProbeHit(hit) {
            return Err(format!(
                "GBA entry {}:{:#x} was not reached (stop={}, step budget={max_steps}); check the entry mode and boot inputs",
                entry.context,
                entry.addr,
                super::render::stop_reason_label(stop.reason),
            ));
        }
        if !reg_overrides.is_empty() {
            machine.apply(&StateDelta { regs: reg_overrides, ..StateDelta::default() }).map_err(|e| e.to_string())?;
        }
    }

    let all_regs: Vec<RegId> = (0u16..=20).map(RegId).collect();
    let mut mem_queries = Vec::new();
    for s in &diff_args.mem_span {
        let (base_off, len_s) = s.rsplit_once(':').ok_or_else(|| format!("--mem-span expects REG+OFF:LEN: {s:?}"))?;
        let len = parse_u64(len_s).and_then(|v| u32::try_from(v).ok()).filter(|&n| n > 0)
            .ok_or_else(|| format!("invalid span length {len_s:?}"))?;
        let (rname, off) = if let Some((r, o)) = base_off.split_once('+') {
            (r, parse_u64(o).ok_or_else(|| format!("invalid offset {o:?}"))? as i64)
        } else {
            (base_off, 0)
        };
        mem_queries.push(MemSpanQuery::RegRelative { reg: parse_gba_reg(rname)?, offset: off, len });
    }
    for s in &diff_args.mem_abs {
        let (addr_s, len_s) = s.rsplit_once(':').ok_or_else(|| format!("--mem-abs expects ADDR:LEN: {s:?}"))?;
        let start = parse_u64(addr_s).ok_or_else(|| format!("invalid address {addr_s:?}"))?;
        let len = parse_u64(len_s).filter(|&n| n > 0).ok_or_else(|| format!("invalid length {len_s:?}"))?;
        mem_queries.push(MemSpanQuery::Absolute(AddrSpan::new(start, len).map_err(|e| e.to_string())?));
    }

    let mut read_only_image = MemoryMap::default();
    let rom_len = (target.rom_bytes.len() as u64).min(GBA_MAX_ROM_BYTES) as usize;
    read_only_image.insert(GBA_ROM_BASE, target.rom_bytes[..rom_len].to_vec(), false).map_err(|e| e.to_string())?;

    let config = DiffConfig {
        entry_query: StateQuery { regs: all_regs.clone(), mem_spans: mem_queries },
        final_regs: (0u16..=14).chain(16u16..=20).map(RegId).collect(),
        mem_spans: Vec::new(),
        stack_window: Some(StackWindow { sp: arch_common::registers::gba::SP, below: 256, above: 64 }),
        read_only_image,
    };

    use ir_core::observation::{Addressing, ExecutionPolicy, HostBus, IoPolicy, ObservationContract, ReadPolicy};
    let observation = ObservationContract::instruction(ExecutionPolicy::new(ir_core::MemoryContract::PreciseFaults,
        ReadPolicy::Fallible, Addressing::GbaPhysical, IoPolicy::ExternalBoundary, HostBus::GenericBus))
        .map_err(|error| error.to_string())?;
    let units = lift_closure(target, entry);
    let contract = target.contract.clone();
    let report = diff_exec(
        machine,
        |seed| {
            IrEvalMachine::new(contract, (&units, &observation), seed)
                .map(|m| m.with_fuel(max_steps))
        },
        ReturnGoal::Abi,
        &config,
    )
    .map_err(|e| e.to_string())?;

    super::render::write_diff_with(
        &super::DiffRun { arch: MachineTarget::GBA, report: report.clone() },
        &|at| target.symbol_offset(at),
        format,
        out,
    )?;
    Ok(super::render::diff_exit_code(&report))
}

#[test]
fn adapter_command_isolates_only_pinned_rtc_sessions() {
    use std::ffi::OsStr;
    let command = |epoch| adapter_command(Path::new("ir-mgba-adapter"), Path::new("cart.gba"), epoch);
    let pinned = command(Some(1_710_053_999));
    assert!(pinned.get_envs().any(|(k, v)| k == "TZ" && v == Some(OsStr::new("UTC0"))));
    let tzdir = cfg!(unix).then_some(OsStr::new("/dev/null"));
    assert!(pinned.get_envs().any(|(k, v)| k == "TZDIR" && v == tzdir));
    assert!(!command(None).get_envs().any(|(k, _)| k == "TZ" || k == "TZDIR"));
}
