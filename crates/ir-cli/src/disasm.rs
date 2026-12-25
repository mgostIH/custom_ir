//! Read-only instruction-with-bytes disassembly (`custom-ir disasm` and MCP `disasm_around_pc`).
//!
//! Uses only existing workspace lifters (`iced-x86` Intel formatter, `unarm::Ins::display`,
//! and MIPS big-endian word/delay-slot formatting) with zero new crate dependencies.
use std::io::Write;

use arch_common::{Isa, Lifter, Window};
use ir_core::{ast::ContextId, provenance::Address};
use ir_image::{AdmittedImage, ImageBytes};
use ir_index::overlay::PcSelector;
use serde::Serialize;

use crate::{format::TextFormat, image_bytes::Options as ImageOptions};

pub(crate) const DEFAULT_BEFORE: usize = 5;
pub(crate) const DEFAULT_AFTER: usize = 12;
pub(crate) const DEFAULT_MAX_BYTES: usize = 512;
pub(crate) const MAX_BEFORE: usize = 128;
pub(crate) const MAX_AFTER: usize = 256;
pub(crate) const MAX_BYTES_CAP: usize = 4096;
const MAX_ANCHOR_SWEEP_INSTS: usize = 65_536;

pub(crate) fn resolve_disasm_symbol(image: &AdmittedImage, symbol: &str) -> Result<PcSelector, String> {
    resolve_symbol_address(image, symbol)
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

#[derive(Clone, Debug)]
pub(crate) struct DisasmRequest {
    pub selector: PcSelector,
    pub before: usize,
    pub after: usize,
    pub max_bytes: usize,
    pub include_l0: bool,
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct DisasmInst {
    pub pc: String,
    pub context: u32,
    pub len: usize,
    pub bytes_hex: String,
    pub text: String,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub target: bool,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub delay_slot: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub l0_ops: Option<Vec<String>>,
}

#[derive(Clone, Debug, Serialize)]
pub(crate) struct DisasmReport {
    pub revision_id: String,
    pub patched: bool,
    pub isa: String,
    pub address: String,
    pub context: u32,
    pub sync: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub anchor: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub warning: Option<String>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub truncated: bool,
    pub unavailable_bytes: usize,
    pub instructions: Vec<DisasmInst>,
}

fn hex_lower(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn find_exec_slice(image: &AdmittedImage, addr: u64) -> Option<(u64, &[u8])> {
    match image.bytes() {
        ImageBytes::Elf(elf) => {
            // Restrict to admitted file-backed code mappings (`p_filesz`), never `p_memsz` zero-fill tails.
            let m = elf.mappings().into_iter().find(|m| {
                addr >= m.guest.pc && addr < m.guest.pc.saturating_add(m.len)
            })?;
            let seg_end = m.guest.pc.saturating_add(m.len);
            elf.executable_bytes().find_map(|(start, bytes)| {
                let b_end = start.saturating_add(bytes.len() as u64);
                if addr >= start && addr < b_end && m.guest.pc >= start && seg_end <= b_end {
                    let off = (m.guest.pc - start) as usize;
                    let len = m.len as usize;
                    bytes.get(off..off + len).map(|slice| (m.guest.pc, slice))
                } else {
                    None
                }
            })
        }
        ImageBytes::Pe(pe) => pe.executable_bytes().find(|&(start, bytes)| {
            addr >= start && addr < start.saturating_add(bytes.len() as u64)
        }),
        ImageBytes::Gba { rom, .. } => {
            let base = gba_image::ROM;
            let end = base.saturating_add(rom.len() as u64);
            (addr >= base && addr < end).then_some((base, rom.as_slice()))
        }
        ImageBytes::N64(n64) => {
            let range = n64.kernel_range();
            let base = n64.entry.pc;
            let start = ir_image::n64::BOOT_START;
            let len = (range.end.saturating_sub(range.start) as usize)
                .min(n64.normalized.len().saturating_sub(start));
            let end = base.saturating_add(len as u64);
            (addr >= base && addr < end).then_some((base, &n64.normalized[start..start + len]))
        }
    }
}

fn find_x86_function_start(image: &AdmittedImage, seg_start: u64, seg_end: u64, addr: u64) -> Option<u64> {
    let mut best: Option<u64> = None;
    for (sym_addr, (_name, size)) in image.symbols().functions() {
        if sym_addr.context.0 != 0 || *size == 0 {
            continue;
        }
        let s = sym_addr.pc;
        let e = s.saturating_add(*size);
        if s >= seg_start && e <= seg_end && addr >= s && addr < e {
            best = Some(best.map_or(s, |b| b.max(s)));
        }
    }
    for &(scope_pc, start, end) in image.executable().scopes() {
        if scope_pc.0 != 0 || end <= start {
            continue;
        }
        if start >= seg_start && end <= seg_end && addr >= start && addr < end {
            best = Some(best.map_or(start, |b| b.max(start)));
        }
    }
    // Anchor exact-match PE leaf exports (size == 0, absent from .pdata).
    if best.is_none()
        && let ImageBytes::Pe(pe) = image.bytes()
    {
        for export in &pe.exports {
            if let ir_image::pe::ExportTarget::Address(s) = export.target
                && s == addr
                && s >= seg_start
                && s < seg_end
            {
                best = Some(s);
                break;
            }
        }
    }
    best
}

fn resolve_symbol_address(image: &AdmittedImage, symbol: &str) -> Result<PcSelector, String> {
    let addr = match image.bytes() {
        ImageBytes::Elf(elf) => crate::inspect::executable::elf_symbol(elf, symbol)?,
        ImageBytes::Pe(pe) => crate::inspect::executable::pe_symbol(pe, symbol)?,
        ImageBytes::N64(_) | ImageBytes::Gba { .. } => {
            return Err("--symbol requires an x86-64 ELF or PE image; for GBA or N64 use --address HEX[/ctxN]".into());
        }
    };
    Ok(PcSelector {
        pc: addr.pc,
        context: Some(addr.context.0),
    })
}

fn format_l0_ops(lifter: &dyn Lifter, window: Window<'_>) -> Vec<String> {
    let reg_name = |id: ir_core::ast::RegId| {
        lifter
            .register(id)
            .map_or_else(|| format!("r{}", id.0), |r| r.name.to_owned())
    };
    match lifter.lift(window) {
        Ok(unit) => {
            let mut ops = Vec::new();
            for bb in &unit.function.blocks {
                for inst in &bb.insts {
                    let line = if let ir_core::ast::Op::ReadReg(reg, width) = &inst.op {
                        if let Some(dst) = inst.results.first() {
                            format!("%{}:{} = read_reg {}:{}", dst.id.0, dst.width, reg_name(*reg), width)
                        } else {
                            format!("read_reg {}:{}", reg_name(*reg), width)
                        }
                    } else if let ir_core::ast::Op::WriteReg(reg, width) = &inst.op {
                        if let Some(val) = inst.args.first() {
                            format!("write_reg {}:{}, {val}", reg_name(*reg), width)
                        } else {
                            format!("write_reg {}:{}", reg_name(*reg), width)
                        }
                    } else {
                        inst.to_string()
                    };
                    ops.push(line);
                }
                ops.push(format!("term: {}", bb.term));
            }
            ops
        }
        Err(err) => vec![format!("lift_error: {err}")],
    }
}

pub(crate) fn disasm_around(image: &AdmittedImage, req: &DisasmRequest) -> Result<DisasmReport, String> {
    if req.before > MAX_BEFORE {
        return Err(format!("before must be in 0..={MAX_BEFORE} instructions; requested {}", req.before));
    }
    if req.after > MAX_AFTER {
        return Err(format!("after must be in 0..={MAX_AFTER} instructions; requested {}", req.after));
    }
    if req.max_bytes == 0 || req.max_bytes > MAX_BYTES_CAP {
        return Err(format!("max_bytes must be in 1..={MAX_BYTES_CAP}; requested {} bytes (--max-bytes on the CLI)", req.max_bytes));
    }
    let isa = image.target().profile().isa();
    let default_ctx = u32::from(isa == Isa::Gba);
    let ctx = req.selector.context.unwrap_or(default_ctx);
    let addr = if matches!(image.bytes(), ImageBytes::N64(_)) {
        ir_index::GuestDataAddr::resolve(image.abi(), req.selector.pc)?.get()
    } else {
        req.selector.pc
    };
    match isa {
        Isa::X86_64 if ctx != 0 => {
            return Err(format!("invalid x86-64 context {ctx} (expected 0)"));
        }
        Isa::Gba | Isa::MipsO32 if ctx > 1 => {
            return Err(format!("invalid {isa} context {ctx} (expected 0 or 1)"));
        }
        Isa::X86_64 | Isa::Gba | Isa::MipsO32 => {}
    }
    let (seg_start, seg_bytes) = find_exec_slice(image, addr).ok_or_else(|| {
        format!("address {addr:#x} is outside concrete mapped executable bytes (unavailable); check the loaded guest PC and image base")
    })?;
    let seg_end = seg_start.saturating_add(seg_bytes.len() as u64);
    let lifter: &dyn Lifter = match isa {
        Isa::X86_64 => &arch_x86::X86,
        Isa::Gba => &arch_gba::Gba,
        Isa::MipsO32 => &arch_mips::Vr4300,
    };

    let concrete_allowed = |pc: u64, len: usize| -> Result<(), &'static str> {
        match image.bytes() {
            ImageBytes::Pe(pe) => {
                if pe.overlaps_import_slot(pc, len) {
                    return Err("synthetic PE IAT slot");
                }
            }
            ImageBytes::Elf(elf) => {
                if elf.overlaps_unverified_bytes(pc, len) {
                    return Err("unverified ELF loader/relocation bytes");
                }
            }
            ImageBytes::Gba { .. } => {
                let end = pc.saturating_add(len as u64);
                let ok = image.executable().ranges().iter().any(|r| {
                    r.context == ctx && pc >= r.start && end <= r.end
                });
                if !ok {
                    return Err("outside admitted GBA executable range for requested context");
                }
            }
            ImageBytes::N64(_) => {}
        }
        Ok(())
    };

    let (sync, anchor, mut warning, start_pcs): (&'static str, Option<String>, Option<String>, Vec<u64>) = match isa {
        Isa::X86_64 => {
            if let Some(fn_start) = find_x86_function_start(image, seg_start, seg_end, addr) {
                let fn_off = (fn_start - seg_start) as usize;
                let keep = req.before.saturating_add(1);
                let mut ring = std::collections::VecDeque::with_capacity(keep);
                let mut hit_cap = false;
                let mut hit_hole: Option<u64> = None;
                let mut seen = 0usize;
                let mut prev_ip: Option<u64> = None;
                for ip in arch_x86::instruction_starts(&seg_bytes[fn_off..], fn_start) {
                    if let Some(p) = prev_ip
                        && ip > p
                        && concrete_allowed(p, (ip - p) as usize).is_err()
                    {
                        hit_hole = Some(p);
                        break;
                    }
                    if ip > addr {
                        break;
                    }
                    if ip == addr && concrete_allowed(ip, 1).is_err() {
                        hit_hole = Some(ip);
                        break;
                    }
                    seen += 1;
                    if seen > MAX_ANCHOR_SWEEP_INSTS {
                        hit_cap = true;
                        break;
                    }
                    if ring.len() == keep {
                        ring.pop_front();
                    }
                    ring.push_back(ip);
                    prev_ip = Some(ip);
                    if ip == addr {
                        break;
                    }
                }
                if hit_hole.is_none() && !hit_cap && ring.back().copied() == Some(addr) {
                    (
                        "function_start",
                        Some(format!("{fn_start:#x}")),
                        None,
                        ring.into_iter().collect(),
                    )
                } else if let Some(hole_pc) = hit_hole {
                    (
                        "unanchored_raw",
                        None,
                        Some(format!(
                            "anchor sweep from {fn_start:#x} hit unavailable/synthetic bytes at {hole_pc:#x}; decoding forward from requested address only"
                        )),
                        vec![addr],
                    )
                } else if hit_cap {
                    (
                        "unanchored_raw",
                        None,
                        Some(format!(
                            "anchor sweep from {fn_start:#x} exceeded {MAX_ANCHOR_SWEEP_INSTS} instructions; decoding forward from requested address only"
                        )),
                        vec![addr],
                    )
                } else {
                    (
                        "unanchored_raw",
                        None,
                        Some(format!(
                            "address {addr:#x} does not align with instruction boundaries swept from {fn_start:#x}; decoding forward from requested address only"
                        )),
                        vec![addr],
                    )
                }
            } else {
                (
                    "unanchored_raw",
                    None,
                    Some("no containing function start found; decoding forward from requested address only without guessing backward on variable-length x86-64".into()),
                    vec![addr],
                )
            }
        }
        Isa::Gba => {
            let unit = if ctx == 1 { 2u64 } else { 4u64 };
            if !addr.is_multiple_of(unit) {
                return Err(format!("misaligned {isa} address {addr:#x} for context {ctx}; use a {unit}-byte-aligned instruction address without a Thumb pointer tag"));
            }
            if ctx == 1 {
                let mut cur = addr;
                let mut pre = Vec::with_capacity(req.before);
                for _ in 0..req.before {
                    let Some(prev2) = cur.checked_sub(2) else { break; };
                    if prev2 < seg_start {
                        break;
                    }
                    // Step back to the start of a 4-byte Thumb `BL` pair rather than its suffix.
                    let chosen = if let Some(prev4) = cur.checked_sub(4)
                        && prev4 >= seg_start
                        && concrete_allowed(prev4, 4).is_ok()
                        && lifter
                            .format_instruction(Window {
                                address: Address { context: ContextId(ctx), pc: prev4 },
                                bytes: &seg_bytes[(prev4 - seg_start) as usize..],
                            })
                            .is_some_and(|(l, _)| l == 4)
                    {
                        prev4
                    } else {
                        prev2
                    };
                    if concrete_allowed(chosen, 2).is_err() {
                        break;
                    }
                    pre.push(chosen);
                    cur = chosen;
                }
                pre.reverse();
                pre.push(addr);
                ("fixed_width", None, None, pre)
            } else {
                let back = (req.before as u64).saturating_mul(unit);
                let mut cur = addr.saturating_sub(back).max(seg_start);
                let rem = cur % unit;
                if rem != 0 {
                    cur = cur.saturating_add(unit - rem);
                }
                let mut pcs = Vec::new();
                while cur <= addr {
                    pcs.push(cur);
                    cur = cur.saturating_add(unit);
                }
                ("fixed_width", None, None, pcs)
            }
        }
        Isa::MipsO32 => {
            let unit = 4u64;
            if !addr.is_multiple_of(unit) {
                return Err(format!("misaligned MIPS address {addr:#x}; use a 4-byte-aligned boot instruction address"));
            }
            let back = (req.before as u64).saturating_mul(unit);
            let mut cur = addr.saturating_sub(back).max(seg_start);
            let rem = cur % unit;
            if rem != 0 {
                cur = cur.saturating_add(unit - rem);
            }
            let mut pcs = Vec::new();
            while cur <= addr {
                pcs.push(cur);
                cur = cur.saturating_add(unit);
            }
            ("fixed_width", None, None, pcs)
        }
    };

    let mut instructions = Vec::new();
    let mut bytes_used = 0usize;
    let mut truncated = false;
    let mut unavailable_bytes = 0usize;
    let mut prev_mips_branch = false;

    let mut push_one = |pc: u64, limit_bytes: usize, prev_branch: &mut bool| -> Option<usize> {
        if pc < seg_start || pc >= seg_end {
            unavailable_bytes = unavailable_bytes.saturating_add(1);
            return None;
        }
        if let Err(reason) = concrete_allowed(pc, 1) {
            unavailable_bytes = unavailable_bytes.saturating_add(1);
            if warning.is_none() {
                warning = Some(format!("stopped decoding: {reason} at {pc:#x}"));
            }
            return None;
        }
        let off = (pc - seg_start) as usize;
        let slice = &seg_bytes[off..];
        let win = Window {
            address: Address { context: ContextId(ctx), pc },
            bytes: slice,
        };
        let Some((len, text)) = lifter.format_instruction(win) else {
            unavailable_bytes = unavailable_bytes.saturating_add(slice.len().min(4));
            if warning.is_none() {
                warning = Some(format!("stopped decoding at unavailable/invalid instruction bytes at {pc:#x}"));
            }
            return None;
        };
        if let Err(reason) = concrete_allowed(pc, len) {
            unavailable_bytes = unavailable_bytes.saturating_add(len);
            if warning.is_none() {
                warning = Some(format!("stopped decoding at {reason} overlapping {pc:#x}..{:#x}", pc.saturating_add(len as u64)));
            }
            return None;
        }
        if bytes_used.saturating_add(len) > limit_bytes {
            truncated = true;
            return None;
        }
        bytes_used += len;
        let is_delay_slot = isa == Isa::MipsO32 && *prev_branch;
        if isa == Isa::MipsO32 {
            *prev_branch = arch_mips::Vr4300::delay_slot(
                Address { context: ContextId(ctx), pc },
                &slice[..len],
            )
            .is_some();
        }
        let l0_ops = req.include_l0.then(|| format_l0_ops(lifter, win));
        instructions.push(DisasmInst {
            pc: format!("{pc:#x}"),
            context: ctx,
            len,
            bytes_hex: hex_lower(&slice[..len]),
            text,
            target: pc == addr,
            delay_slot: is_delay_slot,
            l0_ops,
        });
        Some(len)
    };

    // Reserve target instruction bytes so a large `before` window or bad pre-target
    // bytes can never suppress decoding the requested `--address`.
    let target_len_reserve = if addr >= seg_start && addr < seg_end && concrete_allowed(addr, 1).is_ok() {
        let off = (addr - seg_start) as usize;
        let win = Window {
            address: Address { context: ContextId(ctx), pc: addr },
            bytes: &seg_bytes[off..],
        };
        lifter.format_instruction(win).map_or(0, |(l, _)| l)
    } else {
        0
    };
    let mips_prev_is_branch = |pc: u64| -> bool {
        if isa != Isa::MipsO32 || pc < seg_start.saturating_add(4) {
            return false;
        }
        let prev_pc = pc - 4;
        let off = (prev_pc - seg_start) as usize;
        if off + 4 > seg_bytes.len() {
            return false;
        }
        arch_mips::Vr4300::delay_slot(Address { context: ContextId(ctx), pc: prev_pc }, &seg_bytes[off..off + 4])
            .is_some()
    };
    let pre_budget = req.max_bytes.saturating_sub(target_len_reserve);
    let target_idx = start_pcs.iter().position(|&pc| pc == addr);
    let pre_pcs = target_idx.map_or(&start_pcs[..], |idx| &start_pcs[..idx]);
    // Keep the contiguous suffix of predecessors closest to `addr` so tight `--max-bytes`
    // never drops mid-window instructions between `pre_pcs` and `--address`.
    let mut kept_pre: Vec<u64> = Vec::new();
    let mut kept_bytes = 0usize;
    let mut pre_truncated = false;
    let mut ordered_pre: Vec<u64> = Vec::new();
    let mut skip_until = 0u64;
    for &pc in pre_pcs {
        if isa == Isa::Gba && ctx == 1 && pc < skip_until {
            continue;
        }
        if pc < seg_start || pc >= seg_end || concrete_allowed(pc, 1).is_err() {
            break;
        }
        let off = (pc - seg_start) as usize;
        let win = Window {
            address: Address { context: ContextId(ctx), pc },
            bytes: &seg_bytes[off..],
        };
        let Some((len, _)) = lifter.format_instruction(win) else {
            break;
        };
        if concrete_allowed(pc, len).is_err() {
            break;
        }
        ordered_pre.push(pc);
        skip_until = pc.saturating_add(len as u64);
    }
    for &pc in ordered_pre.iter().rev() {
        let off = (pc - seg_start) as usize;
        let win = Window {
            address: Address { context: ContextId(ctx), pc },
            bytes: &seg_bytes[off..],
        };
        let len = lifter.format_instruction(win).map_or(0, |(l, _)| l);
        if kept_bytes.saturating_add(len) > pre_budget {
            pre_truncated = true;
            break;
        }
        kept_bytes = kept_bytes.saturating_add(len);
        kept_pre.push(pc);
    }
    kept_pre.reverse();
    if let Some(&first_pre) = kept_pre.first() {
        prev_mips_branch = mips_prev_is_branch(first_pre);
    }
    let mut last_pre_pc = 0u64;
    let mut pre_end = 0u64;
    let mut pre_ok = true;
    for &pc in &kept_pre {
        let Some(len) = push_one(pc, req.max_bytes, &mut prev_mips_branch) else {
            pre_ok = false;
            break;
        };
        last_pre_pc = pc;
        pre_end = pc.saturating_add(len as u64);
    }
    // Re-evaluate MIPS delay-slot status directly from `addr - 4` if pre-target decoding
    // was omitted (`before == 0`) or stopped before reaching `addr`.
    if !pre_ok || kept_pre.is_empty() || pre_end != addr {
        prev_mips_branch = mips_prev_is_branch(addr);
    }
    let mut next_pc = addr;
    let mut emitted_target = false;
    // Detect whether `addr` is the second halfword of an admitted 4-byte Thumb `BL` pair
    // independently of `--before` or `--max-bytes` display limits.
    let direct_thumb_suffix_owner = if isa == Isa::Gba && ctx == 1 {
        addr.checked_sub(2).filter(|&prev2| {
            prev2 >= seg_start
                && concrete_allowed(prev2, 4).is_ok()
                && lifter
                    .format_instruction(Window {
                        address: Address { context: ContextId(ctx), pc: prev2 },
                        bytes: &seg_bytes[(prev2 - seg_start) as usize..],
                    })
                    .is_some_and(|(l, _)| l == 4)
        })
    } else {
        None
    };
    let mut thumb_overlap_warning = None;
    if isa == Isa::Gba && ctx == 1 && (skip_until > addr || direct_thumb_suffix_owner.is_some()) {
        let owner = direct_thumb_suffix_owner.unwrap_or(last_pre_pc);
        thumb_overlap_warning = Some(format!(
            "requested address {addr:#x} falls inside the 4-byte Thumb instruction decoded at {owner:#x}; skipping overlapping decode"
        ));
        next_pc = if direct_thumb_suffix_owner.is_some() {
            owner.saturating_add(4)
        } else {
            skip_until
        };
        emitted_target = true;
    } else if target_idx.is_some()
        && let Some(last_len) = push_one(addr, req.max_bytes, &mut prev_mips_branch)
    {
        next_pc = addr.saturating_add(last_len as u64);
        emitted_target = true;
    }
    if emitted_target {
        for _ in 0..req.after {
            if next_pc >= seg_end {
                break;
            }
            let Some(last_len) = push_one(next_pc, req.max_bytes, &mut prev_mips_branch) else {
                break;
            };
            if last_len == 0 {
                break;
            }
            next_pc = next_pc.saturating_add(last_len as u64);
        }
    }

    Ok(DisasmReport {
        revision_id: image.revision_id().to_id_string(),
        patched: image.is_patched(),
        isa: isa.as_str().to_string(),
        address: format!("{addr:#x}"),
        context: ctx,
        sync,
        anchor,
        warning: thumb_overlap_warning.or(warning),
        truncated: truncated || pre_truncated,
        unavailable_bytes,
        instructions,
    })
}

pub(crate) fn write_report(out: &mut impl Write, report: &DisasmReport, json: bool) -> Result<(), String> {
    if json {
        let text = serde_json::to_string_pretty(report).map_err(|e| e.to_string())?;
        return writeln!(out, "{text}").map_err(|e| e.to_string());
    }
    writeln!(
        out,
        "disasm {} {} (ctx {}, revision={}, patched={}, sync={}{})",
        report.isa,
        report.address,
        report.context,
        &report.revision_id[..report.revision_id.len().min(12)],
        report.patched,
        report.sync,
        report.anchor.as_deref().map_or_else(String::new, |a| format!(", anchor={a}"))
    )
    .map_err(|e| e.to_string())?;
    if let Some(warn) = &report.warning {
        writeln!(out, "  warning: {warn}").map_err(|e| e.to_string())?;
    }
    for inst in &report.instructions {
        let marker = if inst.target { "=>" } else { "  " };
        let ds = if inst.delay_slot { " [delay-slot]" } else { "" };
        writeln!(out, "{marker} {:>10}  {:<16} {}{ds}", inst.pc, inst.bytes_hex, inst.text)
            .map_err(|e| e.to_string())?;
        if let Some(ops) = &inst.l0_ops {
            for op in ops {
                writeln!(out, "       | {op}").map_err(|e| e.to_string())?;
            }
        }
    }
    if report.truncated {
        writeln!(out, "  (truncated at max_bytes)").map_err(|e| e.to_string())?;
    }
    if report.unavailable_bytes > 0 {
        writeln!(out, "  (unavailable bytes encountered: {})", report.unavailable_bytes)
            .map_err(|e| e.to_string())?;
    }
    Ok(())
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
        (None, Some(sym)) => resolve_symbol_address(&image, &sym)?,
        _ => unreachable!("checked above"),
    };
    let report = disasm_around(&image, &DisasmRequest { selector, before, after, max_bytes, include_l0 })?;
    write_report(out, &report, format == TextFormat::Json)
}
