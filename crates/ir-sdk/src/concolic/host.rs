//! Guest memory/register sandbox host for concolic exploration.

use std::{
    collections::{BTreeMap, BTreeSet},
    ops::RangeInclusive,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use ir_core::{
    ast::{Access, Bits, Endian, RegId, Width},
    provenance::Address,
};
use ir_eval::{Event, MachineEnv, sandbox::SandboxConfig};
use ir_image::{AdmittedImage, ImageBytes};
use ir_sat::concolic::Inputs;

use crate::eval::Guest;

/// Maximum number of callee functions lifted during bounded interprocedural exploration.
pub const MAX_CALLEES: usize = 32;
/// Maximum byte length of a single symbolic RAM region.
pub const MAX_SYM_RAM_REGION: usize = 4096;
/// Maximum combined byte length across all symbolic RAM regions.
pub const MAX_SYM_RAM_TOTAL: usize = 16 * 1024;
/// Synthetic return address sentinel installed on the private stack or link register.
pub const RETURN_SENTINEL: u64 = 0x7ffe_f000;

/// One contiguous guest memory mapping installed into the concolic host.
#[derive(Clone, Debug)]
pub struct MemRegion {
    /// Starting guest virtual address.
    pub start: u64,
    /// Backing bytes for this mapping.
    pub bytes: Vec<u8>,
    /// True when guest stores may mutate this region.
    pub writable: bool,
}

impl MemRegion {
    /// Inclusive end address of this region, or `None` when empty or overflowing.
    pub fn end_inclusive(&self) -> Option<u64> {
        let len = u64::try_from(self.bytes.len()).ok()?;
        if len == 0 {
            return None;
        }
        self.start.checked_add(len - 1)
    }

    fn contains(&self, addr: u64, len: usize) -> Option<usize> {
        let off = usize::try_from(addr.checked_sub(self.start)?).ok()?;
        let end = off.checked_add(len)?;
        (end <= self.bytes.len()).then_some(off)
    }
}

/// One writable RAM span whose initial bytes are symbolized.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SymRamSpec {
    /// Starting guest virtual address.
    pub start: u64,
    /// Length in bytes (`1..=MAX_SYM_RAM_REGION`).
    pub len: usize,
}

/// Precomputed concrete and symbolic layout shared across all runs of one exploration.
pub struct GuestLayout {
    /// Concrete initial registers (including stack pointer and return sentinel).
    pub initial_regs: BTreeMap<RegId, Bits>,
    /// Immutable image byte regions.
    pub immutable: Arc<Vec<MemRegion>>,
    /// Base writable memory regions (stack, initial data, explicit memory, symbolic RAM).
    pub writable_base: Vec<MemRegion>,
    /// Inclusive writable RAM ranges passed to `ir_sat::concolic::Config`.
    pub ram_ranges: Vec<RangeInclusive<u64>>,
    /// Addresses belonging to symbolic RAM regions.
    pub sym_ram_addrs: Vec<u64>,
    /// Seed byte values for explicit and symbolic memory.
    pub seed_memory: BTreeMap<u64, u8>,
    /// True when 32-bit pointers sign-extend to 64 bits (MIPS/N64).
    pub sign_extended_pointers: bool,
    /// Optional ABI link register.
    pub link_reg: Option<RegId>,
    /// Optional architectural PC register.
    pub pc_reg: Option<RegId>,
    /// True when default x86 MXCSR controls (`0x1f80`) were supplied.
    pub assume_default_mxcsr: bool,
    /// True when traps are recorded as completed runs instead of errors.
    pub record_traps: bool,
    /// True when architecturally undefined x86 flag reads are tracked.
    pub x86_undefined_flags: bool,
    /// Counter incremented whenever undefined x86 flags are fixed to zero.
    pub undefined_flags_reads: Arc<AtomicU64>,
    /// Symbolic entry register IDs.
    pub sym_regs: BTreeSet<RegId>,
    /// Bit widths of all symbolic registers.
    pub sym_reg_widths: BTreeMap<RegId, Width>,
}

/// Validate `sym_ram` and `mem_regions` overlap rules shared by guest and standalone modes.
///
/// Rejects overlapping symbolic RAM regions, overlapping explicit memory regions
/// (even inside one symbolic RAM initializer), and partial overlaps between the two.
pub fn validate_memory_inputs(
    sym_ram: &[SymRamSpec],
    mem_regions: &[(u64, Vec<u8>)],
) -> std::result::Result<(), String> {
    let mut sym_spans = Vec::with_capacity(sym_ram.len());
    for spec in sym_ram {
        if spec.len == 0 || spec.len > MAX_SYM_RAM_REGION {
            return Err(format!(
                "symbolic RAM length must be 1..={MAX_SYM_RAM_REGION}"
            ));
        }
        let end = spec
            .start
            .checked_add((spec.len - 1) as u64)
            .ok_or("--sym-ram range overflows address space")?;
        sym_spans.push((spec.start, end));
    }
    sym_spans.sort_unstable_by_key(|&(s, _)| s);
    for pair in sym_spans.windows(2) {
        if pair[0].1 >= pair[1].0 {
            return Err(format!(
                "overlapping --sym-ram regions {:#x}..={:#x} and {:#x}..={:#x}",
                pair[0].0, pair[0].1, pair[1].0, pair[1].1
            ));
        }
    }

    let mut mem_spans: Vec<(u64, u64)> = mem_regions
        .iter()
        .filter(|(_, bytes)| !bytes.is_empty())
        .map(|(start, bytes)| {
            let end = start
                .checked_add((bytes.len() - 1) as u64)
                .ok_or("--mem range overflows address space")?;
            Ok((*start, end))
        })
        .collect::<std::result::Result<_, String>>()?;
    mem_spans.sort_unstable_by_key(|&(s, _)| s);
    for pair in mem_spans.windows(2) {
        if pair[0].1 >= pair[1].0 {
            return Err(format!(
                "overlapping --mem regions {:#x}..={:#x} and {:#x}..={:#x}",
                pair[0].0, pair[0].1, pair[1].0, pair[1].1
            ));
        }
    }

    for &(ms, me) in &mem_spans {
        for &(ss, se) in &sym_spans {
            if ms <= se && me >= ss && !(ss <= ms && me <= se) {
                return Err(format!(
                    "--mem {ms:#x}..={me:#x} partially overlaps --sym-ram {ss:#x}..={se:#x}"
                ));
            }
        }
    }
    Ok(())
}

impl GuestLayout {
    /// Construct and validate a [`GuestLayout`] for `guest` starting at `entry`.
    #[allow(clippy::too_many_arguments)]
    pub fn build(
        guest: &Guest<'_, '_>,
        entry: Address,
        cfg: &SandboxConfig,
        explicit_regs: BTreeMap<RegId, Bits>,
        sym_regs: BTreeSet<RegId>,
        mem_regions: Vec<(u64, Vec<u8>)>,
        sym_ram: Vec<SymRamSpec>,
        record_traps: bool,
    ) -> std::result::Result<Self, String> {
        let word_bytes = usize::from(cfg.addr_bits / 8);
        let addr_width = Width::new(cfg.addr_bits).ok_or("invalid guest pointer width")?;
        let (stack_base, stack_size) = match (cfg.addr_bits, cfg.sign_extended_pointers) {
            (32, false) | (64, true) => (0x7f00_0000u64, cfg.stack_size),
            (64, false) => (0x7fff_0000_0000u64, cfg.stack_size),
            other => return Err(format!("unsupported guest pointer width/mode: {other:?}")),
        };
        let stack_top = stack_base
            .checked_add(stack_size as u64)
            .ok_or("guest stack overflows address space")?;

        let sentinel = Address {
            context: entry.context,
            pc: RETURN_SENTINEL,
        };
        let encoded_sentinel = cfg
            .encode_return_pointer
            .map_or(Some(sentinel.pc), |f| f(sentinel))
            .ok_or("cannot encode guest return sentinel")?;

        let mut initial_regs = explicit_regs;
        if cfg.assume_default_mxcsr
            && let Some(mxcsr) = cfg.mxcsr_reg
        {
            initial_regs
                .entry(mxcsr)
                .or_insert_with(|| Bits::from_u64(Width::B32, 0x1f80));
        }

        let mut immutable = Vec::new();
        let mut writable_base = Vec::new();
        for region in &cfg.regions {
            let mem = MemRegion {
                start: region.start,
                bytes: region.bytes.clone(),
                writable: region.writable,
            };
            if mem.writable {
                writable_base.push(mem);
            } else {
                immutable.push(mem);
            }
        }

        let mut stack_bytes = vec![0u8; stack_size];
        let sp = if let Some(link) = cfg.link_reg {
            initial_regs.insert(link, Bits::from_u64(addr_width, encoded_sentinel));
            stack_top
        } else {
            let sp = stack_top - word_bytes as u64;
            let off = (sp - stack_base) as usize;
            let word = Bits::from_u64(addr_width, encoded_sentinel);
            write_bits_slice(&mut stack_bytes[off..off + word_bytes], &word, cfg.endian);
            sp
        };
        initial_regs.insert(cfg.sp_reg, Bits::from_u64(addr_width, sp));
        writable_base.push(MemRegion {
            start: stack_base,
            bytes: stack_bytes,
            writable: true,
        });
        if cfg.stack_home_size != 0 {
            writable_base.push(MemRegion {
                start: stack_top,
                bytes: vec![0u8; usize::from(cfg.stack_home_size)],
                writable: true,
            });
        }

        validate_memory_inputs(&sym_ram, &mem_regions)?;

        let mut sym_regions: Vec<MemRegion> = Vec::new();
        for spec in &sym_ram {
            let end = spec
                .start
                .checked_add((spec.len - 1) as u64)
                .ok_or("--sym-ram range overflows address space")?;
            if !cfg.contains_address_range(spec.start, end) {
                return Err(format!(
                    "--sym-ram {:#x}:{} outside guest address space",
                    spec.start, spec.len
                ));
            }
            sym_regions.push(MemRegion {
                start: spec.start,
                bytes: vec![0u8; spec.len],
                writable: true,
            });
        }

        let mut seed_memory = BTreeMap::new();
        for (start, bytes) in mem_regions {
            if bytes.is_empty() {
                continue;
            }
            let end = start
                .checked_add((bytes.len() - 1) as u64)
                .ok_or("--mem range overflows address space")?;
            if !cfg.contains_address_range(start, end) {
                return Err(format!("--mem at {start:#x} outside guest address space"));
            }
            let mut inside_sym = false;
            for sym in &mut sym_regions {
                let Some(sym_end) = sym.end_inclusive() else {
                    continue;
                };
                let overlaps = start <= sym_end && end >= sym.start;
                if overlaps {
                    if let Some(off) = sym.contains(start, bytes.len()) {
                        sym.bytes[off..off + bytes.len()].copy_from_slice(&bytes);
                        inside_sym = true;
                        break;
                    }
                    return Err(format!(
                        "--mem {start:#x}..={end:#x} partially overlaps --sym-ram {:#x}..={sym_end:#x}",
                        sym.start
                    ));
                }
            }
            if !inside_sym {
                for (i, &b) in bytes.iter().enumerate() {
                    seed_memory.insert(start + i as u64, b);
                }
                writable_base.push(MemRegion {
                    start,
                    bytes,
                    writable: true,
                });
            }
        }

        let mut sym_ram_addrs = Vec::new();
        for sym in sym_regions {
            for (i, &b) in sym.bytes.iter().enumerate() {
                let addr = sym.start + i as u64;
                sym_ram_addrs.push(addr);
                seed_memory.insert(addr, b);
            }
            writable_base.push(sym);
        }

        let mut all_spans: Vec<(u64, u64, bool)> = immutable
            .iter()
            .chain(&writable_base)
            .filter_map(|r| Some((r.start, r.end_inclusive()?, r.writable)))
            .collect();
        all_spans.sort_unstable_by_key(|&(start, _, _)| start);
        for pair in all_spans.windows(2) {
            if pair[0].1 >= pair[1].0 {
                return Err(format!(
                    "overlapping guest memory mappings {:#x}..={:#x} and {:#x}..={:#x}",
                    pair[0].0, pair[0].1, pair[1].0, pair[1].1
                ));
            }
        }
        if all_spans
            .iter()
            .any(|&(s, e, _)| (s..=e).contains(&sentinel.pc))
        {
            return Err("guest mapping overlaps the return sentinel".into());
        }

        let ram_ranges = writable_base
            .iter()
            .filter_map(|r| Some(r.start..=r.end_inclusive()?))
            .collect();

        let mut sym_reg_widths = BTreeMap::new();
        for &reg_id in &sym_regs {
            if reg_id == cfg.sp_reg || Some(reg_id) == cfg.link_reg || Some(reg_id) == cfg.pc_reg {
                let name = guest.reg_name(reg_id)?;
                return Err(format!("symbolic register {name} is reserved by the ABI"));
            }
            let name = guest.reg_name(reg_id)?;
            let desc = guest.register(name)?;
            sym_reg_widths.insert(reg_id, desc.width);
        }

        Ok(Self {
            initial_regs,
            immutable: Arc::new(immutable),
            writable_base,
            ram_ranges,
            sym_ram_addrs,
            seed_memory,
            sign_extended_pointers: cfg.sign_extended_pointers,
            link_reg: cfg.link_reg,
            pc_reg: cfg.pc_reg,
            assume_default_mxcsr: cfg.assume_default_mxcsr,
            record_traps,
            x86_undefined_flags: guest.x86(),
            undefined_flags_reads: Arc::new(AtomicU64::new(0)),
            sym_regs,
            sym_reg_widths,
        })
    }

    /// Build the initial concrete seed inputs for `ir_sat::concolic::Concolic::explore`.
    pub fn seed_inputs(&self) -> Inputs {
        let mut registers = BTreeMap::new();
        for &id in &self.sym_regs {
            if let Some(val) = self.initial_regs.get(&id) {
                registers.insert(id, val.clone());
            } else if let Some(&width) = self.sym_reg_widths.get(&id) {
                registers.insert(id, Bits::from_u64(width, 0));
            }
        }
        let memory = self
            .sym_ram_addrs
            .iter()
            .filter_map(|&addr| self.seed_memory.get(&addr).map(|&b| (addr, b)))
            .collect();
        Inputs {
            registers,
            memory,
            ..Inputs::default()
        }
    }

    /// Create a fresh concrete [`GuestHost`] seeded with `inputs`.
    pub fn spawn(&self, inputs: &Inputs) -> std::result::Result<GuestHost, String> {
        let mut regs = self.initial_regs.clone();
        for (&id, val) in &inputs.registers {
            regs.insert(id, val.clone());
        }
        let mut writable = self.writable_base.clone();
        for (&addr, &byte) in &inputs.memory {
            let mut placed = false;
            for region in &mut writable {
                if let Some(off) = region.contains(addr, 1) {
                    region.bytes[off] = byte;
                    placed = true;
                    break;
                }
            }
            if !placed {
                return Err(format!(
                    "candidate memory byte {addr:#x} is outside writable RAM"
                ));
            }
        }
        Ok(GuestHost {
            regs,
            immutable: Arc::clone(&self.immutable),
            writable,
            sign_extended_pointers: self.sign_extended_pointers,
            record_traps: self.record_traps,
            x86_undefined_flags: self.x86_undefined_flags,
            undefined_flags_reads: Arc::clone(&self.undefined_flags_reads),
        })
    }

    /// Number of reads of architecturally undefined x86 status flags observed so far.
    pub fn undefined_flags_reads(&self) -> u64 {
        self.undefined_flags_reads.load(Ordering::Relaxed)
    }
}

/// Fresh concrete [`MachineEnv`] executing one candidate input assignment.
pub struct GuestHost {
    regs: BTreeMap<RegId, Bits>,
    immutable: Arc<Vec<MemRegion>>,
    writable: Vec<MemRegion>,
    sign_extended_pointers: bool,
    record_traps: bool,
    x86_undefined_flags: bool,
    undefined_flags_reads: Arc<AtomicU64>,
}

impl GuestHost {
    fn resolve_writable_byte(&self, addr: u64) -> Option<(usize, usize)> {
        for (ri, region) in self.writable.iter().enumerate() {
            if let Some(off) = region.contains(addr, 1) {
                return Some((ri, off));
            }
        }
        None
    }

    fn read_mem(&self, addr: u64, access: Access) -> std::result::Result<Bits, String> {
        let size = usize::from(access.width.bits() / 8);
        if access.align > 1 && !addr.is_multiple_of(u64::from(access.align)) {
            return Err(format!(
                "unaligned memory read at {addr:#x} (align {})",
                access.align
            ));
        }
        for region in self.writable.iter().chain(self.immutable.iter()) {
            if let Some(off) = region.contains(addr, size) {
                return Ok(read_bits_slice(
                    &region.bytes[off..off + size],
                    access.width,
                    access.endian,
                ));
            }
        }
        let mut buf = Vec::with_capacity(size);
        for i in 0..size {
            let byte_addr = addr
                .checked_add(i as u64)
                .ok_or_else(|| format!("memory read overflows at {addr:#x}"))?;
            let (ri, off) = self
                .resolve_writable_byte(byte_addr)
                .ok_or_else(|| format!("unmapped memory read at {addr:#x} ({size} bytes)"))?;
            buf.push(self.writable[ri].bytes[off]);
        }
        Ok(read_bits_slice(&buf, access.width, access.endian))
    }

    fn write_mem(
        &mut self,
        addr: u64,
        access: Access,
        value: &Bits,
    ) -> std::result::Result<(), String> {
        let size = usize::from(access.width.bits() / 8);
        if access.align > 1 && !addr.is_multiple_of(u64::from(access.align)) {
            return Err(format!(
                "unaligned memory write at {addr:#x} (align {})",
                access.align
            ));
        }
        for region in &mut self.writable {
            if let Some(off) = region.contains(addr, size) {
                write_bits_slice(&mut region.bytes[off..off + size], value, access.endian);
                return Ok(());
            }
        }
        let mut slots = Vec::with_capacity(size);
        for i in 0..size {
            let byte_addr = addr
                .checked_add(i as u64)
                .ok_or_else(|| format!("memory write overflows at {addr:#x}"))?;
            let slot = self.resolve_writable_byte(byte_addr).ok_or_else(|| {
                format!("unmapped or read-only memory write at {addr:#x} ({size} bytes)")
            })?;
            slots.push(slot);
        }
        let mut tmp = vec![0u8; size];
        write_bits_slice(&mut tmp, value, access.endian);
        for ((ri, off), byte) in slots.into_iter().zip(tmp) {
            self.writable[ri].bytes[off] = byte;
        }
        Ok(())
    }
}

impl MachineEnv for GuestHost {
    fn memory_address(&self, operand: &Bits) -> u64 {
        if self.sign_extended_pointers {
            operand.low_u64() as i32 as i64 as u64
        } else {
            operand.low_u64()
        }
    }

    fn event(&mut self, event: Event<'_>) -> std::result::Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(id, width) => {
                if let Some(val) = self.regs.get(&id) {
                    if val.width() != width {
                        return Err(format!(
                            "register {} width mismatch: expected {width}, got {}",
                            id.0,
                            val.width()
                        ));
                    }
                    Ok(Some(val.clone()))
                } else {
                    Err(format!("uninitialized register {} ({width})", id.0))
                }
            }
            Event::WriteReg(id, val) => {
                self.regs.insert(id, val.clone());
                Ok(None)
            }
            Event::ReadMem(addr, access) => self.read_mem(addr, access).map(Some),
            Event::WriteMem(addr, access, val) => self.write_mem(addr, access, val).map(|()| None),
            Event::Trap(_) if self.record_traps => Ok(None),
            Event::Trap(reason) => Err(format!("guest trap: {reason}")),
            Event::Barrier(_) => Ok(None),
            Event::ReadInput(id, width)
                if self.x86_undefined_flags && id == arch_x86::UNDEFINED_FLAGS =>
            {
                self.undefined_flags_reads.fetch_add(1, Ordering::Relaxed);
                Ok(Some(Bits::from_u64(width, 0)))
            }
            Event::ReadInput(id, _) => Err(format!("unmodeled ReadInput({id}) on guest host")),
            Event::DeviceRead(id, _) => Err(format!("unmodeled DeviceRead({id}) on guest host")),
            Event::DeviceWrite(id, _) => Err(format!("unmodeled DeviceWrite({id}) on guest host")),
        }
    }
}

fn read_bits_slice(bytes: &[u8], width: Width, endian: Endian) -> Bits {
    match endian {
        Endian::Little => Bits::from_le_bytes(width, bytes),
        Endian::Big => Bits::from_be_bytes(width, bytes),
    }
}

fn write_bits_slice(dst: &mut [u8], value: &Bits, endian: Endian) {
    let raw = value.to_le_bytes();
    let len = dst.len();
    match endian {
        Endian::Little => {
            dst.copy_from_slice(&raw[..len]);
        }
        Endian::Big => {
            for (i, slot) in dst.iter_mut().enumerate() {
                *slot = raw[len - 1 - i];
            }
        }
    }
}

/// Canonical ISA identifier recorded in concolic seeds (`"gba"`, `"mips"`, or `"x86"`).
pub fn isa_name(image: &AdmittedImage) -> &'static str {
    match image.bytes() {
        ImageBytes::Gba { .. } => "gba",
        ImageBytes::N64(_) => "mips",
        ImageBytes::Elf(_) | ImageBytes::Pe(_) => "x86",
    }
}
