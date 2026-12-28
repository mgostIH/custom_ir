//! Bounded execution of verified IR with private ABI state and no host effects.
use crate::{Event, Executable, Exit, MachineEnv, Step};
use ir_core::{
    ast::*,
    provenance::{Address, ExitRole, Provenance, Site, SourceInst},
};
use std::{borrow::Cow, collections::BTreeMap, sync::Arc};

const ALIGN: u64 = 16;
const DELAY_SLOT_OFFSET: u64 = 4;
const MAX_STACK: usize = 1 << 20;
pub const MAX_PRIVATE: usize = 16 << 20;
const MAX_STEPS: usize = 1_000_000;
const MAX_DEPTH: usize = 256;

#[derive(Clone, Debug)]
pub struct MemoryRegion {
    pub start: u64,
    pub bytes: Vec<u8>,
    pub writable: bool,
    pub name: String,
}

#[derive(Clone, Debug)]
pub struct ScratchBufferSpec {
    pub name: String,
    pub initial_bytes: Vec<u8>,
    pub size: usize,
    /// Only `initial_bytes` and subsequent guest stores initialize this buffer.
    pub uninitialized: bool,
}

#[derive(Clone, Debug)]
pub struct ScratchBufferAlias {
    pub name: String,
    /// Register bound to the backing buffer in `SandboxConfig::buffers`.
    pub buffer_reg: RegId,
    pub offset: usize,
}

#[derive(Clone, Debug)]
pub struct BumpAllocatorConfig {
    pub alloc_entries: Vec<Address>,
    pub free_entries: Vec<Address>,
    pub size_arg_reg: RegId,
    pub result_reg: RegId,
    pub heap_base: u64,
    pub heap_size: usize,
}

#[derive(Clone, Debug)]
pub struct SandboxConfig {
    pub replay: Option<ir_core::observation::ReplayLayout>,
    pub addr_bits: u16,
    /// Use sign-extended 32-bit addresses with 64-bit registers and a link register.
    pub sign_extended_pointers: bool,
    pub endian: Endian,
    pub sp_reg: RegId,
    /// Opaque entry values are enabled only for these ABI callee-saved registers.
    pub callee_saved: BTreeMap<RegId, Width>,
    pub result_regs: Vec<RegId>,
    pub observed_regs: Vec<RegId>,
    pub register_name: Option<fn(RegId) -> Option<&'static str>>,
    pub link_reg: Option<RegId>,
    pub initial_regs: BTreeMap<RegId, Bits>,
    /// Boundary of a captured invocation; use its SP and return pointer
    /// instead of preparing a synthetic stack. The caller is never executed.
    pub captured_return: Option<Address>,
    pub inputs: BTreeMap<u32, Bits>,
    pub arguments: Vec<Bits>,
    pub stack_size: usize,
    /// Writable ABI argument home bytes directly above the aligned stack top.
    /// A nonempty home area requires an aligned `stack_size`.
    pub stack_home_size: u16,
    pub buffers: Vec<(RegId, ScratchBufferSpec)>,
    pub buffer_aliases: Vec<(RegId, ScratchBufferAlias)>,
    /// Back this scratch buffer at the aligned stack top, above the return slot.
    /// Its bytes replace the synthetic ABI home mapping and start unknown.
    pub stack_buffer: Option<RegId>,
    pub regions: Vec<MemoryRegion>,
    pub allocator: Option<BumpAllocatorConfig>,
    pub max_steps: usize,
    /// Number of simultaneously active callees, excluding the entry function.
    pub max_call_depth: usize,
    pub assume_default_mxcsr: bool,
    /// Architecture-supplied register ID. An explicit `initial_regs` value takes precedence.
    pub mxcsr_reg: Option<RegId>,
    pub stop_at: Option<Address>,
    /// Enable interpretation of the instruction following a transfer as a delay slot.
    pub has_delay_slots: bool,
    /// If supplied, a stop snapshot reports the observation address in this
    /// register, even before a lifted instruction's synthetic fetch-PC update.
    pub pc_reg: Option<RegId>,
    /// Raw encoding of an ABI return pointer, e.g. one including a mode bit.
    /// The default encoding is the unmodified PC.
    pub encode_return_pointer: Option<fn(Address) -> Option<u64>>,
    /// Lifted calls write their return slot/link before `Term::Call`. Set this only
    /// for hand-authored IR in which the terminator itself must set up the call.
    pub implicit_call_setup: bool,
}

impl Default for SandboxConfig {
    fn default() -> Self {
        Self {
            replay: None,
            addr_bits: 64,
            sign_extended_pointers: false,
            endian: Endian::Little,
            sp_reg: RegId(0),
            link_reg: None,
            initial_regs: BTreeMap::new(),
            captured_return: None,
            callee_saved: BTreeMap::new(),
            result_regs: Vec::new(),
            observed_regs: Vec::new(),
            register_name: None,
            inputs: BTreeMap::new(),
            arguments: Vec::new(),
            stack_size: 64 << 10,
            stack_home_size: 0,
            buffers: Vec::new(),
            buffer_aliases: Vec::new(),
            stack_buffer: None,
            regions: Vec::new(),
            allocator: None,
            max_steps: 100_000,
            max_call_depth: 64,
            assume_default_mxcsr: false,
            mxcsr_reg: None,
            stop_at: None,
            has_delay_slots: false,
            pc_reg: None,
            encode_return_pointer: None,
            implicit_call_setup: false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ResolvedFunction {
    pub function: Arc<Function>,
    pub provenance: Arc<Provenance>,
}

pub trait CalleeResolver {
    /// Return `Ok(None)` for addresses without code. Evaluation also probes the
    /// proposed sentinel and rejects it if this resolver reports code there.
    fn resolve(&mut self, target: Address) -> Result<Option<ResolvedFunction>, String>;
}

impl<F> CalleeResolver for F
where
    F: FnMut(Address) -> Result<Option<ResolvedFunction>, String>,
{
    fn resolve(&mut self, target: Address) -> Result<Option<ResolvedFunction>, String> {
        self(target)
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct NoCallees;

impl CalleeResolver for NoCallees {
    fn resolve(&mut self, _: Address) -> Result<Option<ResolvedFunction>, String> {
        Ok(None)
    }
}

/// `pc` is absent only when the executing IR site has no provenance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    Returned,
    StoppedAtPc,
    Trapped {
        reason: TrapReason,
        pc: Option<Address>,
    },
    StepLimit {
        pc: Option<Address>,
    },
    UnmodeledCall {
        target: Address,
        pc: Option<Address>,
    },
    UnmappedRead {
        addr: u64,
        size: usize,
        pc: Option<Address>,
    },
    UnmappedWrite {
        addr: u64,
        size: usize,
        pc: Option<Address>,
    },
    ReadOnlyWrite {
        addr: u64,
        size: usize,
        pc: Option<Address>,
    },
    UnmodeledEvent {
        detail: String,
        pc: Option<Address>,
    },
    CallDepthLimit {
        depth: usize,
        pc: Option<Address>,
    },
}

#[derive(Clone, Debug)]
struct Mapping<'a> {
    bytes: Cow<'a, [u8]>,
    writable: bool,
    name: &'a str,
    /// One bit per byte, allocated only for mappings that can be uninitialized.
    initialized: Option<Vec<u64>>,
}

impl Mapping<'_> {
    fn is_initialized(&self, offset: usize) -> bool {
        self.initialized.as_ref().is_none_or(|bits| bits[offset / 64] & (1 << (offset % 64)) != 0)
    }

    fn initialized_prefix(&self, offset: usize, len: usize) -> usize {
        if self.initialized.is_none() { return len; }
        (0..len).position(|i| !self.is_initialized(offset + i)).unwrap_or(len)
    }

    fn mark_initialized(&mut self, offset: usize, len: usize) {
        if let Some(bits) = &mut self.initialized {
            for byte in offset..offset + len { bits[byte / 64] |= 1 << (byte % 64); }
        }
    }

    fn mark_opaque(&mut self, offset: usize, len: usize) {
        let initialized = self.initialized.get_or_insert_with(|| vec![u64::MAX; self.bytes.len().div_ceil(64)]);
        for byte in offset..offset + len { initialized[byte / 64] &= !(1 << (byte % 64)); }
    }
}

#[derive(Clone, Copy)]
enum ReadFault {
    Unmapped,
    Uninitialized,
}

/// Error returned when a requested span cannot be extracted as one completely
/// mapped and fully initialized contiguous byte slice.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IncompleteInitialization {
    /// `addr + len` overflows the 64-bit address space.
    AddressOverflow { addr: u64, len: usize },
    /// The requested span is empty (`len == 0`).
    EmptySpan { addr: u64 },
    /// Some or all of `[addr, addr + len)` is not mapped.
    Unmapped {
        addr: u64,
        len: usize,
        missing_at: u64,
    },
    /// Every byte is mapped, but at least one byte (including interior gaps) is
    /// still uninitialized.
    UninitializedByte {
        addr: u64,
        len: usize,
        first_uninitialized: u64,
    },
}

impl std::fmt::Display for IncompleteInitialization {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::AddressOverflow { addr, len } => {
                write!(
                    f,
                    "span at {addr:#x} with length {len} overflows address space"
                )
            }
            Self::EmptySpan { addr } => {
                write!(f, "span at {addr:#x} must not be empty")
            }
            Self::Unmapped {
                addr,
                len,
                missing_at,
            } => write!(f, "span [{addr:#x}, +{len}) is unmapped at {missing_at:#x}"),
            Self::UninitializedByte {
                addr,
                len,
                first_uninitialized,
            } => write!(
                f,
                "span [{addr:#x}, +{len}) has uninitialized byte at {first_uninitialized:#x}"
            ),
        }
    }
}

impl std::error::Error for IncompleteInitialization {}

#[derive(Clone, Debug, Default)]
pub struct MemorySnapshot<'a> {
    mappings: BTreeMap<u64, Mapping<'a>>,
}

impl<'a> MemorySnapshot<'a> {
    fn insert(&mut self, start: u64, mapping: Mapping<'a>, limit: u64) -> Result<(), String> {
        let len = mapping.bytes.len();
        if len == 0 {
            return Ok(());
        }
        let end = start
            .checked_add((len - 1) as u64)
            .filter(|end| *end <= limit)
            .ok_or_else(|| format!("memory region {} exceeds the address space", mapping.name))?;
        let overlap = self
            .mappings
            .range(..=end)
            .next_back()
            .filter(|&(base, other)| start.saturating_sub(*base) < other.bytes.len() as u64);
        if let Some((&base, other)) = overlap {
            return Err(format!(
                "overlapping memory regions {} at {start:#x} and {} at {base:#x}",
                mapping.name, other.name
            ));
        }
        self.mappings.insert(start, mapping);
        Ok(())
    }

    fn locate(&self, addr: u64) -> Option<(u64, usize)> {
        let (&start, m) = self.mappings.range(..=addr).next_back()?;
        let off = usize::try_from(addr - start).ok()?;
        (off < m.bytes.len()).then_some((start, off))
    }

    fn exact(&self, addr: u64, size: usize) -> Result<Option<&[u8]>, ReadFault> {
        let Some((start, off)) = self.locate(addr) else { return Ok(None); };
        let mapping = &self.mappings[&start];
        let Some(bytes) = mapping.bytes[off..].get(..size) else { return Ok(None); };
        if mapping.initialized_prefix(off, size) != size { return Err(ReadFault::Uninitialized); }
        Ok(Some(bytes))
    }

    fn segment(&self, addr: u64, size: usize) -> Option<(u64, usize, usize)> {
        let (base, offset) = self.locate(addr)?;
        Some((
            base,
            offset,
            size.min(self.mappings[&base].bytes.len() - offset),
        ))
    }

    fn copy_span(&self, mut addr: u64, mut dst: &mut [u8]) -> Result<(), ReadFault> {
        while !dst.is_empty() {
            let (base, off, count) = self.segment(addr, dst.len()).ok_or(ReadFault::Unmapped)?;
            let mapping = &self.mappings[&base];
            if mapping.initialized_prefix(off, count) != count { return Err(ReadFault::Uninitialized); }
            let (head, rest) = dst.split_at_mut(count);
            head.copy_from_slice(&mapping.bytes[off..off + count]);
            dst = rest;
            if !dst.is_empty() {
                addr = addr.checked_add(count as u64).ok_or(ReadFault::Unmapped)?;
            }
        }
        Ok(())
    }

    /// The sandbox store permission for the entire span. An unmapped byte
    /// or address overflow takes precedence over a read-only segment.
    pub fn writable_span(&self, addr: u64, size: usize) -> Option<bool> {
        let mut offset = 0;
        let mut writable = true;
        while offset < size {
            let current = addr.checked_add(offset as u64)?;
            let (base, _, count) = self.segment(current, size - offset)?;
            writable &= self.mappings[&base].writable;
            offset += count;
        }
        Some(writable)
    }

    /// A bounded initialized prefix in the single mapped region containing `addr`.
    pub fn read_memory(&self, addr: u64, max_len: usize) -> Option<&[u8]> {
        let (start, off) = self.locate(addr)?;
        let mapping = &self.mappings[&start];
        let len = mapping.initialized_prefix(off, (mapping.bytes.len() - off).min(max_len));
        Some(&mapping.bytes[off..off + len])
    }

    /// Extract the exact byte range `[addr, addr + len)` only when every single
    /// byte is mapped and initialized. Fails closed on empty, overflowing,
    /// unmapped, short, or partially uninitialized spans (including interior
    /// gaps). Never zero-pads or silently truncates.
    pub fn read_fully_initialized_span(
        &self,
        addr: u64,
        len: usize,
    ) -> Result<Vec<u8>, IncompleteInitialization> {
        if len == 0 {
            return Err(IncompleteInitialization::EmptySpan { addr });
        }
        let last_off = u64::try_from(len - 1)
            .map_err(|_| IncompleteInitialization::AddressOverflow { addr, len })?;
        addr.checked_add(last_off)
            .ok_or(IncompleteInitialization::AddressOverflow { addr, len })?;
        // Validate every byte before allocating so oversized unmapped requests
        // never trigger large allocations.
        let mut cursor = addr;
        let mut remaining = len;
        while remaining > 0 {
            let Some((base, off, count)) = self.segment(cursor, remaining) else {
                return Err(IncompleteInitialization::Unmapped {
                    addr,
                    len,
                    missing_at: cursor,
                });
            };
            let mapping = &self.mappings[&base];
            let prefix = mapping.initialized_prefix(off, count);
            if prefix != count {
                return Err(IncompleteInitialization::UninitializedByte {
                    addr,
                    len,
                    first_uninitialized: cursor + prefix as u64,
                });
            }
            remaining -= count;
            if remaining > 0 {
                cursor = cursor
                    .checked_add(count as u64)
                    .ok_or(IncompleteInitialization::AddressOverflow { addr, len })?;
            }
        }
        let mut out = Vec::with_capacity(len);
        let mut cursor = addr;
        let mut remaining = len;
        while remaining > 0 {
            let (base, off, count) = self
                .segment(cursor, remaining)
                .expect("validated mapped segment");
            let mapping = &self.mappings[&base];
            out.extend_from_slice(&mapping.bytes[off..off + count]);
            remaining -= count;
            if remaining > 0 {
                cursor += count as u64;
            }
        }
        Ok(out)
    }

    /// Bytes preceding a NUL in the same region and within `max_len`, or `None`.
    pub fn read_c_string(&self, addr: u64, max_len: usize) -> Option<&[u8]> {
        let bytes = self.read_memory(addr, max_len)?;
        Some(&bytes[..bytes.iter().position(|&b| b == 0)?])
    }

    pub fn regions(&self) -> impl Iterator<Item = (u64, &[u8])> + '_ {
        self.mappings.iter().flat_map(|(&start, mapping)| {
            let mut off = 0;
            std::iter::from_fn(move || {
                let end = mapping.bytes.len();
                while off < end && !mapping.is_initialized(off) { off += 1; }
                if off == end { return None; }
                let begin = off;
                off += mapping.initialized_prefix(off, end - off);
                Some((start + begin as u64, &mapping.bytes[begin..off]))
            })
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScratchBuffer {
    pub addr: u64,
    pub size: usize,
}

#[derive(Clone, Debug)]
pub struct SandboxState<'a> {
    pub observations: crate::ObservationState,
    pub registers: BTreeMap<RegId, Bits>,
    pub buffers: BTreeMap<&'a str, ScratchBuffer>,
    pub memory: MemorySnapshot<'a>,
    pub return_to: Option<Address>,
    pub return_pointer: Option<u64>,
}

#[derive(Clone, Debug)]
pub struct SandboxResult<'a> {
    pub verdict: Verdict,
    /// For `UnmodeledCall`, the executed terminator's role when recorded
    /// by the lifter. A source PC alone cannot distinguish sibling exits.
    pub unmodeled_exit_role: Option<ExitRole>,
    pub steps: usize,
    pub return_values: Vec<Bits>,
    pub state: SandboxState<'a>,
}

impl SandboxState<'_> {
    pub fn buffer(&self, name: &str) -> Option<&[u8]> {
        let buffer = self.buffers.get(name)?;
        self.memory.exact(buffer.addr, buffer.size).ok().flatten()
    }

    /// Extract `[addr, addr + len)` only if every byte is mapped and initialized.
    pub fn read_fully_initialized_span(
        &self,
        addr: u64,
        len: usize,
    ) -> Result<Vec<u8>, IncompleteInitialization> {
        self.memory.read_fully_initialized_span(addr, len)
    }
}

impl SandboxConfig {
    /// Register image for an explicitly selected observation PC, if configured.
    pub fn observation_pc(&self, address: Address) -> Option<(RegId, Bits)> {
        Some((
            self.pc_reg?,
            Bits::from_u64(Width::new(self.addr_bits)?, address.pc),
        ))
    }

    /// Check the full numeric range without crossing the sign-extension gap.
    pub fn contains_address_range(&self, start: u64, end: u64) -> bool {
        start <= end
            && match (self.addr_bits, self.sign_extended_pointers) {
                (64, true) => end <= i32::MAX as u64 || start >= (i32::MIN as i64 as u64),
                (64, false) => true,
                (32, false) => end <= u64::from(u32::MAX),
                _ => false,
            }
    }
}

#[derive(Clone, Copy)]
struct Abi {
    width: Width,
    word: usize,
    limit: u64,
    stack: u64,
    stack_top: u64,
    scratch: u64,
}

impl Abi {
    fn new(config: &SandboxConfig) -> Result<Self, String> {
        let bits = config.addr_bits;
        if config.sign_extended_pointers && (bits != 64 || config.link_reg.is_none()) {
            return Err(
                "sign-extended pointers require 64-bit registers and a link register".into(),
            );
        }
        let (width, limit, stack, scratch) = match (bits, config.sign_extended_pointers) {
            (32, false) => (Width::B32, u64::from(u32::MAX), 0x7f00_0000, 0x7000_0000),
            (64, true) => (Width::B64, u64::MAX, 0x7f00_0000, 0x7000_0000),
            (64, false) => (Width::B64, u64::MAX, 0x7fff_0000_0000, 0x7000_0000_0000),
            _ => return Err("sandbox address width must be 32 or 64".into()),
        };
        if !(ALIGN as usize..=MAX_STACK).contains(&config.stack_size) {
            return Err("sandbox stack size must be between 16 bytes and 1 MiB".into());
        }
        Ok(Self {
            width,
            word: usize::from(bits / 8),
            limit,
            stack,
            stack_top: stack + (config.stack_size as u64 & !(ALIGN - 1)),
            scratch,
        })
    }

    fn pointer(c: &SandboxConfig, address: Address) -> Result<u64, String> {
        if !c.contains_address_range(address.pc, address.pc) {
            return Err("return address exceeds the address space".into());
        }
        c.encode_return_pointer
            .map_or(Some(address.pc), |encode| encode(address))
            .filter(|&value| c.contains_address_range(value, value))
            .ok_or_else(|| "invalid ABI return pointer".into())
    }

    fn slot(self, c: &SandboxConfig) -> Access {
        Access {
            width: self.width,
            endian: c.endian,
            align: self.word as u16,
        }
    }
}

fn owned_mapping(size: usize, name: &str) -> Mapping<'_> {
    Mapping {
        bytes: Cow::Owned(vec![0; size]),
        writable: true,
        name,
        initialized: None,
    }
}

/// Construct the exact initial ABI state, including the reserved return pointer.
/// Its byte regions can also be supplied to a read-only symbolic model.
pub fn initial_state(config: &SandboxConfig, entry: Address) -> Result<SandboxState<'_>, String> {
    prepare_state(config, Some(entry), Abi::new(config)?)
}

fn prepare_state(config: &SandboxConfig, entry: Option<Address>, abi: Abi) -> Result<SandboxState<'_>, String> {
    if entry.is_some_and(|at| !config.contains_address_range(at.pc, at.pc)) {
        return Err("entry exceeds the address space".into());
    }
    if config.max_steps > MAX_STEPS || config.max_call_depth > MAX_DEPTH {
        return Err("sandbox step or call-depth limit exceeds the hard cap".into());
    }
    let mut memory = MemorySnapshot::default();
    for r in &config.regions {
        check_mapping_domain(config, r.start, r.bytes.len())?;
        memory.insert(
            r.start,
            Mapping {
                bytes: Cow::Borrowed(&r.bytes),
                writable: r.writable,
                name: &r.name,
                initialized: None,
            },
            abi.limit,
        )?;
    }
    let boundary = entry.map(|entry| {
        let target = config.captured_return.unwrap_or(Address { context: entry.context, pc: abi.stack - ALIGN });
        if entry == target || config.captured_return.is_none() && memory.locate(target.pc).is_some() {
            return Err("sandbox return boundary overlaps the entry or an image region".into());
        }
        Ok::<_, String>((target, Abi::pointer(config, target)?))
    }).transpose()?;
    let mut registers = config.initial_regs.clone();
    if config.assume_default_mxcsr {
        // The lifter branches on MXCSR bits; seed its actual input, never waive a trap.
        let reg = config
            .mxcsr_reg
            .ok_or("default MXCSR requires a register ID")?;
        if reg == config.sp_reg
            || Some(reg) == config.link_reg
            || config.buffers.iter().any(|(id, _)| *id == reg)
            || config.buffer_aliases.iter().any(|(id, _)| *id == reg)
        {
            return Err("MXCSR register conflicts with a sandbox ABI binding".into());
        }
        registers
            .entry(reg)
            .or_insert_with(|| Bits::from_u64(Width::B32, 0x1f80));
    }
    if config.link_reg == Some(config.sp_reg) {
        return Err("sandbox SP and link register must be different".into());
    }
    if let Some((_, sentinel)) = boundary.filter(|_| config.captured_return.is_some()) {
        if !config.buffers.is_empty() || !config.buffer_aliases.is_empty() || config.allocator.is_some() {
            return Err("captured replay does not allow synthetic scratch or heap mappings".into());
        }
        let word = |reg| registers.get(&reg).filter(|bits| bits.width() == abi.width).map(Bits::low_u64);
        let sp = word(config.sp_reg).filter(|&sp| config.contains_address_range(sp, sp))
            .ok_or("captured snapshot requires a valid stack pointer")?;
        let actual = if let Some(link) = config.link_reg {
            word(link).ok_or("captured snapshot requires a link register")?
        } else {
            let mut slot = [0; 8];
            let bytes = &mut slot[..abi.word];
            memory.copy_span(sp, bytes).map_err(|_| "captured return slot is unmapped")?;
            match config.endian {
                Endian::Little => Bits::from_le_bytes(abi.width, bytes),
                Endian::Big => Bits::from_be_bytes(abi.width, bytes),
            }.low_u64()
        };
        if actual != sentinel {
            return Err("captured return slot or link does not match the return boundary".into());
        }
    } else if let Some((_, sentinel)) = boundary {
        let mut stack = owned_mapping(config.stack_size, "sandbox stack");
        let sp = if let Some(link) = config.link_reg {
            bind_initial(&mut registers, link, Bits::from_u64(abi.width, sentinel))?;
            abi.stack_top
        } else {
            let sp = abi.stack_top - abi.word as u64;
            let off = (sp - abi.stack) as usize;
            store_bytes(
                &mut stack.bytes.to_mut()[off..off + abi.word],
                &Bits::from_u64(abi.width, sentinel),
                config.endian,
            );
            sp
        };
        memory.insert(abi.stack, stack, abi.limit)?;
        if config.stack_home_size != 0 && config.stack_buffer.is_none() {
            let size = usize::from(config.stack_home_size);
            check_mapping_domain(config, abi.stack_top, size)?;
            memory.insert(
                abi.stack_top,
                owned_mapping(size, "ABI register home area"),
                abi.limit,
            )?;
        }
        bind_initial(&mut registers, config.sp_reg, Bits::from_u64(abi.width, sp))?;
    }
    let mut next = abi.scratch;
    let mut buffers = BTreeMap::new();
    let mut backing = BTreeMap::new();
    for (reg, spec) in &config.buffers {
        let on_stack = config.stack_buffer == Some(*reg);
        let addr = if on_stack {
            if boundary.is_none() || config.captured_return.is_some() || !spec.uninitialized
                || spec.size < usize::from(config.stack_home_size) || spec.size > MAX_PRIVATE
            {
                return Err("invalid caller stack buffer".into());
            }
            abi.stack_top
        } else { next };
        if spec.size == 0
            || spec.initial_bytes.len() > spec.size
            || buffers.contains_key(spec.name.as_str())
        {
            return Err(format!(
                "invalid or duplicate scratch buffer {:?}",
                spec.name
            ));
        }
        if !on_stack {
            next = next
                .checked_add(spec.size as u64)
                .and_then(|n| n.checked_add(ALIGN - 1))
                .map(|n| n & !(ALIGN - 1))
                .filter(|n| *n - abi.scratch <= MAX_PRIVATE as u64)
                .ok_or("scratch buffers exceed the sandbox memory cap")?;
        }
        let mut mapping = owned_mapping(spec.size, &spec.name);
        if spec.uninitialized {
            mapping.initialized = Some(vec![0; spec.size.div_ceil(64)]);
            mapping.mark_initialized(0, spec.initial_bytes.len());
        }
        mapping.bytes.to_mut()[..spec.initial_bytes.len()].copy_from_slice(&spec.initial_bytes);
        memory.insert(addr, mapping, abi.limit)?;
        bind_initial(&mut registers, *reg, Bits::from_u64(abi.width, addr))?;
        let buffer = ScratchBuffer { addr, size: spec.size };
        if !config.buffer_aliases.is_empty() { backing.insert(*reg, buffer); }
        buffers.insert(spec.name.as_str(), buffer);
    }
    for (reg, alias) in &config.buffer_aliases {
        let buffer = backing.get(&alias.buffer_reg).ok_or("scratch alias requires a backing buffer")?;
        if alias.offset >= buffer.size || buffers.contains_key(alias.name.as_str()) {
            return Err(format!("invalid or duplicate scratch alias {:?}", alias.name));
        }
        let addr = buffer.addr + alias.offset as u64;
        bind_initial(&mut registers, *reg, Bits::from_u64(abi.width, addr))?;
        buffers.insert(alias.name.as_str(), ScratchBuffer { addr, size: buffer.size - alias.offset });
    }

    if let Some(a) = &config.allocator {
        if !a.heap_base.is_multiple_of(ALIGN) || !(1..=MAX_PRIVATE).contains(&a.heap_size) {
            return Err("invalid sandbox allocator heap alignment or size".into());
        }
        if a.result_reg == config.sp_reg || Some(a.result_reg) == config.link_reg {
            return Err("allocator result register conflicts with a sandbox ABI register".into());
        }
        let mut entries = std::collections::BTreeSet::new();
        if a.alloc_entries.iter().chain(&a.free_entries).any(|&entry| {
            boundary.is_some_and(|(target, _)| entry == target)
                || !config.contains_address_range(entry.pc, entry.pc)
                || !entries.insert(entry)
        }) {
            return Err("invalid or duplicate sandbox allocator entry".into());
        }
        check_mapping_domain(config, a.heap_base, a.heap_size)?;
        memory.insert(
            a.heap_base,
            owned_mapping(a.heap_size, "sandbox heap"),
            abi.limit,
        )?;
        if boundary.is_some_and(|(target, _)| memory.locate(target.pc).is_some()) {
            return Err("sandbox heap overlaps the return sentinel".into());
        }
    }
    Ok(SandboxState {
        observations: crate::ObservationState::default(),
        registers,
        buffers,
        memory,
        return_to: boundary.map(|(at, _)| at),
        return_pointer: boundary.map(|(_, pointer)| pointer),
    })
}

fn bind_initial(
    registers: &mut BTreeMap<RegId, Bits>,
    reg: RegId,
    value: Bits,
) -> Result<(), String> {
    if registers.get(&reg).is_some_and(|fixed| fixed != &value) {
        return Err(format!(
            "initial register {} conflicts with the prepared sandbox binding",
            reg.0
        ));
    }
    registers.entry(reg).or_insert(value);
    Ok(())
}

/// Reject a sentinel that points anywhere into an instruction in the lifted body.
pub fn check_return_provenance(
    provenance: &Provenance,
    sentinel: Address,
    addr_bits: u16,
) -> Result<(), String> {
    if provenance
        .values()
        .flat_map(|bundle| bundle.iter())
        .any(|source| {
            source.address.context == sentinel.context
                && address_word(sentinel.pc.wrapping_sub(source.address.pc), addr_bits)
                    < source.bytes.len().max(1) as u64
        })
    {
        return Err("sandbox return sentinel collides with instruction provenance".into());
    }
    Ok(())
}

fn check_mapping_domain(config: &SandboxConfig, start: u64, len: usize) -> Result<(), String> {
    if len != 0
        && !start
            .checked_add((len - 1) as u64)
            .is_some_and(|end| config.contains_address_range(start, end))
    {
        return Err(format!(
            "memory region at {start:#x} exceeds the pointer domain"
        ));
    }
    Ok(())
}

/// A stop point on a single execution path. Visit source bundles in execution
/// order, before their IR effects. The state survives CFG edges and forks with a path.
#[derive(Clone, Copy, Debug)]
pub struct StopBoundary {
    address: Address,
    delay_slot: Option<Address>,
    saw_slot: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StopMatch {
    Before(Address),
    AfterDelaySlot,
    InsideBundle,
    No,
}

impl StopBoundary {
    pub fn new(address: Address, addr_bits: u16, has_delay_slots: bool) -> Self {
        let delay_slot = has_delay_slots.then(|| Address {
            pc: address_word(address.pc.wrapping_add(DELAY_SLOT_OFFSET), addr_bits),
            ..address
        });
        Self {
            address,
            delay_slot,
            saw_slot: false,
        }
    }

    pub fn visit(&mut self, bundle: &[SourceInst]) -> StopMatch {
        match bundle
            .iter()
            .position(|source| source.address == self.address)
        {
            Some(0) if self.saw_slot && bundle[0].bytes.len() as u64 == DELAY_SLOT_OFFSET => {
                StopMatch::AfterDelaySlot
            }
            Some(0) => StopMatch::Before(self.address),
            Some(_) => StopMatch::InsideBundle,
            None => {
                self.saw_slot |= self.delay_slot.is_some_and(|slot| {
                    bundle.iter().any(|source| source.address == slot)
                });
                StopMatch::No
            }
        }
    }
}

fn address_word(value: u64, addr_bits: u16) -> u64 {
    if addr_bits == 32 {
        u64::from(value as u32)
    } else {
        value
    }
}

/// Execute `function` using one deterministic step budget shared by all transfers.
/// Invalid initial configuration or entry IR is an error, not a guest verdict.
pub fn evaluate<'a>(
    function: &Function,
    provenance: &Provenance,
    entry: Address,
    config: &'a SandboxConfig,
    resolver: &mut impl CalleeResolver,
) -> Result<SandboxResult<'a>, String> {
    evaluate_with_registers(
        function,
        provenance,
        entry,
        config,
        resolver,
        &BTreeMap::new(),
        &BTreeMap::new(),
    )
}

/// Run verified standalone L1 with scratch buffers but no guest stack or return boundary.
/// Only an explicit IR return can finish normally; external transfers are unmodeled.
pub fn evaluate_standalone<'a>(function: &Function, config: &'a SandboxConfig) -> Result<SandboxResult<'a>, String> {
    if !config.regions.is_empty() || config.allocator.is_some() || config.captured_return.is_some() {
        return Err("standalone IR does not admit image regions, a heap, or a captured return".into());
    }
    let executable = Executable::bind(function, config.replay.as_ref())?;
    let machine = executable.start(&config.arguments)?;
    let abi = Abi::new(config)?;
    let state = prepare_state(config, None, abi)?;
    run_prepared(machine, &Provenance::new(), config, abi, state, &mut NoCallees, true)
}

/// Replay supplied L1 under the guest ABI, including normal call/return checks.
/// Unlike trusted machine lifts, caller-selected widths, lanes and edge arity
/// consume the same fuel as standalone inline IR.
pub fn evaluate_inline<'a>(
    function: &Function, provenance: &Provenance, entry: Address, config: &'a SandboxConfig,
    resolver: &mut impl CalleeResolver,
) -> Result<SandboxResult<'a>, String> {
    let executable = Executable::bind(function, config.replay.as_ref())?;
    let machine = executable.start(&config.arguments)?;
    let abi = Abi::new(config)?;
    let state = prepare_state(config, Some(entry), abi)?;
    run_prepared(machine, provenance, config, abi, state, resolver, true)
}

/// Evaluate with supplemental entry registers. `required_prepared` bindings
/// must already exist in the prepared sandbox state, before adding any inputs.
pub fn evaluate_with_registers<'a>(
    function: &Function,
    provenance: &Provenance,
    entry: Address,
    config: &'a SandboxConfig,
    resolver: &mut impl CalleeResolver,
    registers: &BTreeMap<RegId, Bits>,
    required_prepared: &BTreeMap<RegId, Bits>,
) -> Result<SandboxResult<'a>, String> {
    let executable = Executable::bind(function, config.replay.as_ref())?;
    let machine = executable.start(&config.arguments)?;
    let abi = Abi::new(config)?;
    let mut state = prepare_state(config, Some(entry), abi)?;
    for (reg, expected) in required_prepared {
        if state.registers.get(reg) != Some(expected) {
            return Err(format!(
                "replay sandbox does not preserve ABI register {}",
                reg.0
            ));
        }
    }
    for (&reg, bits) in registers {
        if state.registers.get(&reg).is_some_and(|fixed| fixed != bits) {
            return Err(format!(
                "witness conflicts with fixed entry register {}",
                reg.0
            ));
        }
        state.registers.entry(reg).or_insert_with(|| bits.clone());
    }
    run_prepared(machine, provenance, config, abi, state, resolver, false)
}

/// Evaluate `function` with additional writable output spans mapped at explicit
/// guest addresses whose bytes all start uninitialized. Only guest stores flip
/// initialized bits, so [`MemorySnapshot::read_fully_initialized_span`] can
/// prove complete byte coverage across every output byte.
pub fn evaluate_with_uninitialized_spans<'a>(
    function: &Function,
    provenance: &Provenance,
    entry: Address,
    config: &'a SandboxConfig,
    resolver: &mut impl CalleeResolver,
    uninitialized_spans: &[(u64, usize)],
) -> Result<SandboxResult<'a>, String> {
    let executable = Executable::bind(function, config.replay.as_ref())?;
    let machine = executable.start(&config.arguments)?;
    let abi = Abi::new(config)?;
    let mut state = prepare_state(config, Some(entry), abi)?;
    let mut total_bytes = 0usize;
    for &(start, len) in uninitialized_spans {
        if len == 0 || len > MAX_PRIVATE {
            return Err(format!(
                "uninitialized output span length {len} must be in 1..={MAX_PRIVATE}"
            ));
        }
        total_bytes = total_bytes
            .checked_add(len)
            .filter(|&n| n <= MAX_PRIVATE)
            .ok_or_else(|| {
                format!("uninitialized output spans exceed aggregate {MAX_PRIVATE}-byte cap")
            })?;
        check_mapping_domain(config, start, len)?;
        if config.captured_return.is_none()
            && let Some(ret) = state.return_to
        {
            let end = start + (len - 1) as u64;
            if (start..=end).contains(&ret.pc) {
                return Err("uninitialized output span overlaps the return sentinel".into());
            }
        }
        let mapping = Mapping {
            bytes: Cow::Owned(vec![0; len]),
            writable: true,
            name: "uninitialized-output",
            initialized: Some(vec![0; len.div_ceil(64)]),
        };
        state.memory.insert(start, mapping, abi.limit)?;
    }
    run_prepared(machine, provenance, config, abi, state, resolver, false)
}

fn run_prepared<'a>(
    machine: crate::Machine<'_>, provenance: &Provenance, config: &'a SandboxConfig, abi: Abi,
    state: SandboxState<'a>, resolver: &mut impl CalleeResolver, meter_ir: bool,
) -> Result<SandboxResult<'a>, String> {
    let return_to = state.return_to;
    if let Some(boundary) = return_to {
        check_return_provenance(provenance, boundary, config.addr_bits)?;
        if config.captured_return.is_none() && resolver.resolve(boundary)?.is_some() {
            return Err("sandbox return sentinel collides with resolvable code".into());
        }
    }
    let mut host = Host {
        meter_ir,
        in_inline_root: false,
        opaque_regs: config.callee_saved.iter()
            .filter(|(reg, _)| !state.registers.contains_key(reg))
            .map(|(&reg, &width)| (reg, Opaque { reg, width }))
            .collect(),
        opaque_stack: BTreeMap::new(),
        write_token: None,
        read_token: None,
        state,
        config,
        abi,
        steps: 0,
        heap_used: 0,
        pc: None,
        exit_role: None,
        fault: None,
    };
    let outcome = host.run(machine, provenance, return_to, 0, resolver);
    let (verdict, return_values) = match outcome {
        Ok(values) => (Verdict::Returned, values),
        Err(verdict) => (verdict, Vec::new()),
    };
    Ok(SandboxResult {
        unmodeled_exit_role: if matches!(verdict, Verdict::UnmodeledCall { .. }) {
            host.exit_role
        } else {
            None
        },
        verdict,
        steps: host.steps,
        return_values,
        state: host.state,
    })
}

struct Host<'a> {
    meter_ir: bool,
    in_inline_root: bool,
    state: SandboxState<'a>,
    config: &'a SandboxConfig,
    abi: Abi,
    steps: usize,
    heap_used: usize,
    pc: Option<Address>,
    exit_role: Option<ExitRole>,
    fault: Option<Verdict>,
    opaque_regs: BTreeMap<RegId, Opaque>,
    opaque_stack: BTreeMap<u64, OpaqueByte>,
    write_token: Option<Opaque>,
    read_token: Option<Opaque>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct Opaque {
    reg: RegId,
    width: Width,
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct OpaqueByte {
    token: Opaque,
    index: usize,
    endian: Endian,
}

enum Transfer {
    Returned(Vec<Bits>),
    Tail(Address),
}

type Run<T> = Result<T, Verdict>;

// Standalone programs can choose operand widths and edge arity. Charge before
// dispatch so a final oversized operation cannot run on the remaining fuel.
fn standalone_work(machine: &crate::Machine<'_>, site: Site) -> usize {
    let words = |width: Width| usize::from(width.bits().div_ceil(64));
    let operand = |value: &Operand| words(crate::get(&machine.values, value).width());
    match site {
        Site::Inst(block, index) => {
            let inst = &machine.function.blocks[block.0 as usize].insts[index];
            let work = inst.args.iter().map(operand).chain(inst.results.iter().map(|r| words(r.width)))
                .max().unwrap_or(1);
            if let Op::LaneMap { lane, .. } = inst.op {
                work.max(usize::from(inst.results[0].width.bits() / lane.bits()))
            } else { work }
        }
        Site::Term(block) => {
            let term = &machine.function.blocks[block.0 as usize].term;
            let edge_work = |edge: &Edge| edge.args.iter().map(operand).sum::<usize>();
            match term {
                Term::Jump(edge) => edge_work(edge).max(1),
                Term::BranchIf { cond, yes, no } => {
                    let edge = if crate::get(&machine.values, cond).low_u64() == 0 { no } else { yes };
                    edge_work(edge).max(1)
                }
                Term::Return(values) => values.iter().map(operand).sum::<usize>().max(1),
                Term::Call { continuation, .. } => edge_work(continuation).max(1),
                Term::IndirectJump { .. } | Term::TrapExit(_) => 1,
            }
        }
    }
}

impl<'config> Host<'config> {
    fn run(
        &mut self,
        machine: crate::Machine<'_>,
        provenance: &Provenance,
        return_to: Option<Address>,
        depth: usize,
        resolver: &mut impl CalleeResolver,
    ) -> Run<Vec<Bits>> {
        let inline_root = self.meter_ir && depth == 0;
        let mut transfer = self.frame(machine, provenance, return_to, depth, resolver, inline_root)?;
        loop {
            match transfer {
                Transfer::Returned(values) => return Ok(values),
                Transfer::Tail(target) => {
                    if let Some(return_to) = return_to.filter(|_| self.is_allocator_entry(target)) {
                        self.check_return(return_to)?;
                        self.allocator_call(target)?;
                        self.check_outputs(&self.config.result_regs)?;
                        if depth == 0 { self.check_outputs(&self.config.observed_regs)?; }
                        self.finish_return(return_to)?;
                        return Ok(Vec::new());
                    }
                    let callee = self.resolve(target, resolver)?;
                    let machine = self.start(&callee.function)?;
                    transfer =
                        self.frame(machine, &callee.provenance, return_to, depth, resolver, false)?;
                }
            }
        }
    }

    fn frame(
        &mut self,
        mut machine: crate::Machine<'_>,
        provenance: &Provenance,
        return_to: Option<Address>,
        depth: usize,
        resolver: &mut impl CalleeResolver,
        inline_root: bool,
    ) -> Run<Transfer> {
        let mut opaque = BTreeMap::new();
        let mut edge_tokens = Vec::new();
        let mut stop = self
            .config
            .stop_at
            .map(|at| StopBoundary::new(at, self.config.addr_bits, self.config.has_delay_slots));
        while let Some(site) = machine.site() {
            let bundle = provenance.get(&site).map_or([].as_slice(), AsRef::as_ref);
            self.pc = bundle.first().map(|source| source.address);
            if let Some(stop) = &mut stop {
                match stop.visit(bundle) {
                    StopMatch::Before(at) => {
                        if let Some((reg, bits)) = self.config.observation_pc(at) {
                            self.write_concrete_reg(reg, bits);
                        }
                        self.check_outputs(&self.config.observed_regs)?;
                        return Err(Verdict::StoppedAtPc);
                    }
                    StopMatch::AfterDelaySlot => {
                        return Err(self.unmodeled("stop PC is reached after its delay slot"));
                    }
                    StopMatch::InsideBundle => {
                        return Err(self.unmodeled("stop PC is inside a fused provenance bundle"));
                    }
                    StopMatch::No => {}
                }
            }
            let work = if self.meter_ir { standalone_work(&machine, site) } else { 1 };
            if work > self.config.max_steps.saturating_sub(self.steps) {
                return Err(Verdict::StepLimit { pc: self.pc });
            }
            self.steps = self.steps.saturating_add(work);
            let prev_inline_root = std::mem::replace(&mut self.in_inline_root, inline_root);
            let step = self.step(&mut machine, site, &mut opaque, &mut edge_tokens);
            self.in_inline_root = prev_inline_root;
            let step = step?;
            // A call has already advanced the machine to its continuation.
            // Use the pre-step site in this frame, including on tail exits.
            if let (Step::Exit(Exit::Call(_) | Exit::IndirectJump(_)), Site::Term(block)) = (&step, site) {
                self.exit_role = provenance.transfer(block).map(|t| t.exit_role);
            }
            match step {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Return(values)) => {
                    self.check_outputs(&self.config.result_regs)?;
                    if depth == 0 { self.check_outputs(&self.config.observed_regs)?; }
                    if let Some(return_to) = return_to { self.finish_return(return_to)?; }
                    return Ok(Transfer::Returned(values));
                }
                Step::Exit(Exit::Trap(reason)) => {
                    return Err(Verdict::Trapped {
                        reason,
                        pc: self.pc,
                    });
                }
                Step::Exit(Exit::IndirectJump(target)) if Some(target) == return_to => {
                    self.check_outputs(&self.config.result_regs)?;
                    if depth == 0 { self.check_outputs(&self.config.observed_regs)?; }
                    return Ok(Transfer::Returned(Vec::new()));
                }
                Step::Exit(Exit::IndirectJump(target)) => return Ok(Transfer::Tail(target)),
                Step::Exit(Exit::Call(target)) => {
                    if return_to.is_none() { return Err(Verdict::UnmodeledCall { target, pc: self.pc }); }
                    if !self.config.implicit_call_setup && linked_tail(&machine, provenance, site) {
                        return Ok(Transfer::Tail(target));
                    }
                    let next_depth = depth + 1;
                    if next_depth > self.config.max_call_depth {
                        return Err(Verdict::CallDepthLimit {
                            depth: next_depth,
                            pc: self.pc,
                        });
                    }
                    let call_pc = self.pc;
                    let resolved = if self.is_allocator_entry(target) {
                        None
                    } else {
                        Some(self.resolve(target, resolver)?)
                    };
                    let (exact, fallback) =
                        resume_addresses(&machine, provenance, site, self.config.addr_bits, inline_root)
                            .map_err(|detail| self.unmodeled(detail))?;
                    let resume = if self.config.implicit_call_setup {
                        exact
                    } else {
                        let raw = self.return_pointer()?;
                        exact
                            .or(fallback)
                            .filter(|&at| Abi::pointer(self.config, at) == Ok(raw))
                    }
                    .ok_or_else(|| {
                        self.unmodeled(
                            "call return pointer has no matching continuation provenance",
                        )
                    })?;
                    if Some(resume) == self.state.return_to {
                        return Err(self.unmodeled(
                            "call continuation collides with the sandbox return sentinel",
                        ));
                    }
                    if self.config.implicit_call_setup {
                        self.prepare_call(resume)?;
                    }
                    if let Some(callee) = resolved {
                        let child = self.start(&callee.function)?;
                        self.run(child, &callee.provenance, Some(resume), next_depth, resolver)?;
                    } else {
                        self.allocator_call(target)?;
                        self.finish_return(resume)?;
                    }
                    self.pc = call_pc;
                }
            }
        }
        Err(self.unmodeled("IR machine ended without an exit"))
    }
    fn step(
        &mut self,
        machine: &mut crate::Machine<'_>,
        site: Site,
        opaque: &mut BTreeMap<ValueId, Opaque>,
        edge_tokens: &mut Vec<Option<Opaque>>,
    ) -> Run<Step> {
        if opaque.is_empty() && (matches!(site, Site::Term(_)) || (self.opaque_regs.is_empty() && self.opaque_stack.is_empty())) {
            return machine.step(self)
                .map_err(|detail| self.fault.take().unwrap_or_else(|| self.unmodeled(detail)));
        }
        let token = |opaque: &BTreeMap<_, _>, arg: &Operand| match arg {
            Operand::Imm(_) => None,
            Operand::Value(id) => opaque.get(id).copied(),
        };
        let reject = |arg: &Operand| token(opaque, arg).map_or(Ok(()), |t| Err(self.opaque_use(t)));
        let mut write_token = None;
        let mut edge = None;
        let mut result = None;
        match site {
            Site::Inst(block, i) => {
                let inst = &machine.function.blocks[block.0 as usize].insts[i];
                for (i, arg) in inst.args.iter().enumerate() {
                    if matches!(inst.op, Op::WriteReg(..)) || i == 1 && matches!(inst.op, Op::WriteMem(_)) {
                        write_token = token(opaque, arg);
                    } else { reject(arg)?; }
                }
                if matches!(inst.op, Op::ReadReg(..) | Op::ReadMem(_)) {
                    result = inst.results.first().map(|b| b.id);
                } else if !opaque.is_empty() {
                    for binding in &inst.results { opaque.remove(&binding.id); }
                }
            }
            Site::Term(block) => match &machine.function.blocks[block.0 as usize].term {
                Term::Jump(to) => edge = Some(to),
                Term::BranchIf { cond, yes, no } => {
                    reject(cond)?;
                    let bits = match cond {
                        Operand::Imm(bits) => bits,
                        Operand::Value(id) => machine.value(*id).expect("verified branch condition"),
                    };
                    edge = Some(if bits.low_u64() == 0 { no } else { yes });
                }
                Term::Call { context, target, continuation } => {
                    reject(context)?;
                    reject(target)?;
                    edge = Some(continuation);
                }
                Term::IndirectJump { context, target } => {
                    reject(context)?;
                    reject(target)?;
                }
                Term::Return(values) => values.iter().try_for_each(reject)?,
                Term::TrapExit(_) => {}
            },
        }
        if let Some(edge) = edge.filter(|_| !opaque.is_empty()) {
            edge_tokens.extend(edge.args.iter().map(|arg| token(opaque, arg)));
            for (p, taint) in machine.function.blocks[edge.block.0 as usize].params.iter().zip(edge_tokens.drain(..)) {
                if let Some(taint) = taint { opaque.insert(p.id, taint); } else { opaque.remove(&p.id); }
            }
        }
        self.write_token = write_token;
        let step = machine.step(self)
            .map_err(|detail| self.fault.take().unwrap_or_else(|| self.unmodeled(detail)))?;
        if let Some(id) = result {
            if let Some(taint) = self.read_token.take() { opaque.insert(id, taint); } else { opaque.remove(&id); }
        }
        Ok(step)
    }

    fn reg_label(&self, reg: RegId) -> Cow<'static, str> {
        self.config.register_name.and_then(|name| name(reg))
            .map_or_else(|| Cow::Owned(format!("register {}", reg.0)), Cow::Borrowed)
    }

    fn opaque_use(&self, token: Opaque) -> Verdict {
        let name = self.reg_label(token.reg);
        self.unmodeled(format!("uninitialized callee-saved register {name} used in computation or observed output; pass --reg {name}=..."))
    }

    fn check_outputs(&self, regs: &[RegId]) -> Run<()> {
        for reg in regs {
            if let Some(&token) = self.opaque_regs.get(reg) {
                return Err(self.opaque_use(token));
            }
        }
        Ok(())
    }


    fn start<'f>(&self, f: &'f Function) -> Run<crate::Machine<'f>> where 'config: 'f {
        Executable::bind(f, self.config.replay.as_ref())
            .and_then(|exe| exe.start(&[]))
            .map_err(|e| self.unmodeled(e))
    }

    fn resolve(
        &self,
        target: Address,
        resolver: &mut impl CalleeResolver,
    ) -> Run<ResolvedFunction> {
        let unknown = || Verdict::UnmodeledCall {
            target,
            pc: self.pc,
        };
        if !self.config.contains_address_range(target.pc, target.pc)
            || Some(target) == self.state.return_to
        {
            return Err(unknown());
        }
        let callee = resolver
            .resolve(target)
            .map_err(|e| self.unmodeled(e))?
            .ok_or_else(unknown)?;
        if let Some(return_to) = self.state.return_to {
            check_return_provenance(&callee.provenance, return_to, self.config.addr_bits)
                .map_err(|e| self.unmodeled(e))?;
        }
        Ok(callee)
    }

    fn unmodeled(&self, detail: impl Into<String>) -> Verdict {
        Verdict::UnmodeledEvent {
            detail: detail.into(),
            pc: self.pc,
        }
    }

    fn read_reg(&self, reg: RegId, width: Width) -> Run<&Bits> {
        if let Some(&token) = self.opaque_regs.get(&reg) { return Err(self.opaque_use(token)); }
        self.state
            .registers
            .get(&reg)
            .filter(|bits| bits.width() == width)
            .ok_or_else(|| self.unmodeled(format!("undefined or wrong-width {}", self.reg_label(reg))))
    }

    fn write_concrete_reg(&mut self, reg: RegId, value: Bits) {
        self.opaque_regs.remove(&reg);
        self.state.registers.insert(reg, value);
    }

    fn return_pointer(&self) -> Run<u64> {
        if let Some(reg) = self.config.link_reg {
            Ok(self.read_reg(reg, self.abi.width)?.low_u64())
        } else {
            let sp = self.read_reg(self.config.sp_reg, self.abi.width)?.low_u64();
            let slot = self.abi.slot(self.config);
            if let Some(token) = self.stack_token(sp, slot)? { return Err(self.opaque_use(token)); }
            Ok(self.load(sp, slot)?.low_u64())
        }
    }

    fn check_return(&self, resume: Address) -> Run<()> {
        let expected = Abi::pointer(self.config, resume).map_err(|e| self.unmodeled(e))?;
        let raw = self.return_pointer()?;
        if raw != expected {
            return Err(
                self.unmodeled("return slot or link register does not match the continuation")
            );
        }
        Ok(())
    }

    fn finish_return(&mut self, resume: Address) -> Run<()> {
        self.check_return(resume)?;
        if self.config.link_reg.is_none() {
            let reg = self.config.sp_reg;
            let sp = self.read_reg(reg, self.abi.width)?.low_u64();
            let sp = sp
                .checked_add(self.abi.word as u64)
                .filter(|sp| self.config.contains_address_range(*sp, *sp))
                .ok_or_else(|| self.unmodeled("return stack pointer overflow"))?;
            self.write_concrete_reg(reg, Bits::from_u64(self.abi.width, sp));
        }
        Ok(())
    }

    fn prepare_call(&mut self, resume: Address) -> Run<()> {
        let pointer = Abi::pointer(self.config, resume).map_err(|e| self.unmodeled(e))?;
        let word = Bits::from_u64(self.abi.width, pointer);
        if let Some(reg) = self.config.link_reg {
            self.write_concrete_reg(reg, word);
        } else {
            let reg = self.config.sp_reg;
            let sp = self
                .read_reg(reg, self.abi.width)?
                .low_u64()
                .checked_sub(self.abi.word as u64)
                .ok_or_else(|| self.unmodeled("call stack pointer underflow"))?;
            self.store(sp, self.abi.slot(self.config), &word)?;
            self.write_concrete_reg(reg, Bits::from_u64(self.abi.width, sp));
        }
        Ok(())
    }

    fn is_allocator_entry(&self, target: Address) -> bool {
        self.config
            .allocator
            .as_ref()
            .is_some_and(|a| a.alloc_entries.contains(&target) || a.free_entries.contains(&target))
    }

    fn allocator_call(&mut self, target: Address) -> Run<bool> {
        let Some(a) = &self.config.allocator else {
            return Ok(false);
        };
        if a.free_entries.contains(&target) {
            return Ok(true);
        } // Bump storage is never reused.
        if !a.alloc_entries.contains(&target) {
            return Ok(false);
        }
        let size = self.read_reg(a.size_arg_reg, self.abi.width)?.low_u64();
        let size = usize::try_from(size)
            .ok()
            .filter(|&size| size != 0)
            .ok_or_else(|| self.unmodeled("zero or overflowing allocator request"))?;
        let start = self.heap_used.next_multiple_of(ALIGN as usize);
        let end = start
            .checked_add(size)
            .filter(|end| *end <= a.heap_size)
            .ok_or_else(|| self.unmodeled("sandbox allocator out of memory"))?;
        let heap = self
            .state
            .memory
            .mappings
            .get_mut(&a.heap_base)
            .expect("validated heap");

        heap.bytes.to_mut()[start..end].fill(0);
        let base = a.heap_base + start as u64;
        let last = base + (size - 1) as u64;
        while let Some((&at, _)) = self.opaque_stack.range(base..=last).next() {
            heap.mark_initialized((at - a.heap_base) as usize, 1);
            self.opaque_stack.remove(&at);
        }
        self.heap_used = end;
        self.write_concrete_reg(
            a.result_reg,
            Bits::from_u64(self.abi.width, base),
        );
        Ok(true)
    }
    fn stack_token(&self, addr: u64, access: Access) -> Run<Option<Opaque>> {
        if self.opaque_stack.is_empty() { return Ok(None); }
        let size = usize::from(access.width.bits() / 8);
        let end = addr.saturating_add(size.saturating_sub(1) as u64);
        let mut bytes = self.opaque_stack.range(addr..=end);
        let Some((&at, first)) = bytes.next() else { return Ok(None); };
        let token = first.token;
        if token.width != access.width || at != addr || first.index != 0 || first.endian != access.endian
            || (1..size).any(|i| bytes.next() != Some((&(addr + i as u64), &OpaqueByte { token, index: i, endian: access.endian })))
        {
            return Err(self.opaque_use(token));
        }
        Ok(Some(token))
    }

    fn spill(&mut self, addr: u64, access: Access, token: Opaque) -> Run<()> {
        self.check_alignment(addr, access)?;
        let size = usize::from(access.width.bits() / 8);
        if access.width != token.width { return Err(self.opaque_use(token)); }
        self.check_writable(addr, size)?;
        let memory = &mut self.state.memory;
        let mut offset = 0;
        while offset < size {
            let (base, off, count) = memory.segment(addr + offset as u64, size - offset).expect("validated span");
            memory.mappings.get_mut(&base).expect("validated mapping").mark_opaque(off, count);
            offset += count;
        }
        for i in 0..size {
            self.opaque_stack.insert(addr + i as u64, OpaqueByte { token, index: i, endian: access.endian });
        }
        Ok(())
    }

    fn load(&self, addr: u64, access: Access) -> Run<Bits> {
        self.check_alignment(addr, access)?;
        let size = usize::from(access.width.bits() / 8);
        let memory = &self.state.memory;
        let (mut inline, mut wide);
        let fault = |fault| match fault {
            ReadFault::Unmapped => Verdict::UnmappedRead { addr, size, pc: self.pc },
            ReadFault::Uninitialized => self.unmodeled("read of uninitialized caller-frame buffer"),
        };
        let bytes = if let Some(bytes) = memory.exact(addr, size).map_err(fault)? {
            bytes
        } else {
            let dst = if size <= 8 {
                inline = [0; 8];
                &mut inline[..size]
            } else {
                wide = vec![0; size];
                wide.as_mut_slice()
            };
            memory.copy_span(addr, dst).map_err(fault)?;
            dst
        };
        Ok(match access.endian {
            Endian::Little => Bits::from_le_bytes(access.width, bytes),
            Endian::Big => Bits::from_be_bytes(access.width, bytes),
        })
    }

    fn check_writable(&self, addr: u64, size: usize) -> Run<()> {
        match self.state.memory.writable_span(addr, size) {
            Some(true) => Ok(()),
            Some(false) => Err(Verdict::ReadOnlyWrite { addr, size, pc: self.pc }),
            None => Err(Verdict::UnmappedWrite { addr, size, pc: self.pc }),
        }
    }

    fn store(&mut self, addr: u64, access: Access, value: &Bits) -> Run<()> {
        self.check_alignment(addr, access)?;
        let size = usize::from(access.width.bits() / 8);
        self.check_writable(addr, size)?;
        let memory = &mut self.state.memory;
        if !self.opaque_stack.is_empty() {
            for offset in 0..size { self.opaque_stack.remove(&(addr + offset as u64)); }
        }
        let (base, off, count) = memory.segment(addr, size).expect("validated span");
        if count == size {
            let mapping = memory.mappings.get_mut(&base).expect("validated mapping");
            store_bytes(
                &mut mapping.bytes.to_mut()[off..off + size],
                value,
                access.endian,
            );
            mapping.mark_initialized(off, size);
        } else {
            let (mut inline, mut wide);
            let bytes = if size <= 8 {
                inline = [0; 8];
                &mut inline[..size]
            } else {
                wide = vec![0; size];
                wide.as_mut_slice()
            };
            store_bytes(bytes, value, access.endian);
            let mut offset = 0;
            while offset < size {
                let (base, off, count) = memory
                    .segment(addr + offset as u64, size - offset)
                    .expect("validated span");
                let mapping = memory.mappings.get_mut(&base).expect("validated mapping");
                mapping.bytes.to_mut()[off..off + count]
                    .copy_from_slice(&bytes[offset..offset + count]);
                mapping.mark_initialized(off, count);
                offset += count;
            }
        }
        Ok(())
    }

    fn check_alignment(&self, addr: u64, access: Access) -> Run<()> {
        if !addr.is_multiple_of(u64::from(access.align)) {
            return Err(self.unmodeled(format!("misaligned memory access at {addr:#x}")));
        }
        Ok(())
    }
}

impl MachineEnv for Host<'_> {
    fn observations(&mut self) -> Option<&mut crate::ObservationState> { Some(&mut self.state.observations) }
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        let result = match event {
            Event::ReadReg(reg, width) => {
                if let Some(token) = self.opaque_regs.get(&reg).copied().filter(|t| t.width == width) {
                    self.read_token = Some(token);
                    // This carrier stays private to Machine; every consumer is checked before stepping.
                    Ok(Some(Bits::from_u64(width, 0)))
                } else { self.read_reg(reg, width).cloned().map(Some) }
            }
            Event::WriteReg(reg, value) => {
                if let Some(token) = self.write_token.take() {
                    self.state.registers.remove(&reg);
                    self.opaque_regs.insert(reg, token);
                } else {
                    self.write_concrete_reg(reg, value.clone());
                }
                Ok(None)
            }
            Event::ReadMem(addr, access) => self.check_alignment(addr, access)
                .and_then(|()| self.stack_token(addr, access)).and_then(|token| {
                    self.read_token = token;
                    if token.is_some() { Ok(Some(Bits::from_u64(access.width, 0))) }
                    else { self.load(addr, access).map(Some) }
                }),
            Event::WriteMem(addr, access, value) => {
                let token = self.write_token.take();
                match token {
                    Some(token) => self.spill(addr, access, token).map(|()| None),
                    None => self.store(addr, access, value).map(|()| None),
                }
            }
            Event::ReadInput(id, width) => (!self.meter_ir || self.in_inline_root)
                .then(|| self.config.inputs.get(&id))
                .flatten()
                .filter(|v| v.width() == width)
                .cloned()
                .map(Some)
                .ok_or_else(|| self.unmodeled(format!("unconfigured or wrong-width input {id}"))),
            Event::Trap(reason) => Err(Verdict::Trapped {
                reason,
                pc: self.pc,
            }),
            Event::Barrier(BarrierReason::Fence) => Ok(None),
            Event::Barrier(reason) => Err(self.unmodeled(format!("barrier {reason}"))),
            Event::DeviceRead(id, _) => Err(self.unmodeled(format!("device read {id}"))),
            Event::DeviceWrite(id, _) => Err(self.unmodeled(format!("device write {id}"))),
        };
        result.map_err(|verdict| {
            self.fault = Some(verdict);
            "sandbox event rejected".into()
        })
    }
}

fn linked_tail(machine: &crate::Machine<'_>, provenance: &Provenance, call: Site) -> bool {
    let Some(Site::Term(block)) = machine.site() else {
        return false;
    };
    // Discovery represents a tail transfer as Call with a synthetic empty
    // Return block carrying the very same source bundle as the transfer.
    matches!(&machine.function.blocks[block.0 as usize].term, Term::Return(values) if values.is_empty())
        && provenance
            .get(&call)
            .is_some_and(|bundle| provenance.get(&Site::Term(block)) == Some(bundle))
}

fn resume_addresses(
    machine: &crate::Machine<'_>,
    provenance: &Provenance,
    call: Site,
    addr_bits: u16,
    inline_root: bool,
) -> Result<(Option<Address>, Option<Address>), &'static str> {
    let source = provenance.get(&call);
    let fallthrough = source
        .and_then(|b| b.last())
        .filter(|s| !s.bytes.is_empty())
        .and_then(|s| {
            Some(Address {
                pc: s.address.pc.checked_add(s.bytes.len() as u64)?,
                ..s.address
            })
        });
    // Supplied IR can rearrange or remove every instruction between calls.
    // Only the independently decoded call itself identifies its resume PC;
    // a later operation or call at the continuation is not evidence.
    if inline_root { return Ok((fallthrough, None)); }
    let Some(next) = machine.site() else {
        return Ok((None, None));
    };
    let block = match next {
        Site::Inst(block, _) | Site::Term(block) => block,
    };
    // Call-aware linking uses a synthetic continuation labeled with the call's
    // provenance. Its terminal target, if retained, is the architecture's exact
    // resume (including a delay slot), not the PC plus the call's byte length.
    let mut entry = block;
    if matches!(next, Site::Term(_)) && source.is_some() && provenance.get(&next) == source {
        match &machine.function.blocks[block.0 as usize].term {
            Term::IndirectJump {
                context: Operand::Imm(context),
                target: Operand::Imm(target),
            } => {
                let declared = Address {
                    context: ContextId(context.low_u64() as u32),
                    pc: target.low_u64(),
                };
                return Ok((Some(declared), fallthrough));
            }
            Term::Jump(edge) => entry = edge.block,
            Term::BranchIf { .. }
            | Term::IndirectJump { .. }
            | Term::Call { .. }
            | Term::Return(_)
            | Term::TrapExit(_) => {}
        }
    }
    let exact = continuation_source(machine.function, provenance, entry, addr_bits)?.filter(|at| {
        source
            .and_then(|b| b.first())
            .is_none_or(|s| s.address != *at)
    });
    // Where the lifter supplies an encoded return pointer, it can confirm the
    // decoded fallthrough. Never promote later continuation provenance to entry.
    Ok((exact, fallthrough))
}

fn block_entry(function: &Function, block: BlockId) -> Site {
    if function.blocks[block.0 as usize].insts.is_empty() {
        Site::Term(block)
    } else {
        Site::Inst(block, 0)
    }
}

fn continuation_source(
    function: &Function,
    provenance: &Provenance,
    entry: BlockId,
    addr_bits: u16,
) -> Result<Option<Address>, &'static str> {
    let Some(first) = provenance
        .get(&block_entry(function, entry))
        .and_then(|b| b.first())
    else {
        return Ok(None);
    };
    if first.bytes.len() as u64 != DELAY_SLOT_OFFSET {
        return Ok(Some(first.address));
    }

    // A continuation can begin with the effects of another transfer's delay
    // slot. Follow only the prefix attributed to that same machine instruction
    // (or unattributed IR) through any internal CFG splits of those effects.
    let pc = address_word(first.address.pc.wrapping_sub(DELAY_SLOT_OFFSET), addr_bits);
    let branch = Address {
        pc,
        ..first.address
    };
    let mut pending = Vec::new();
    let mut visited = std::collections::BTreeSet::new();
    let (mut delayed, mut other, mut ambiguous) = (false, false, false);
    let mut current = Some(entry);
    while let Some(block) = current {
        let mut sources = provenance
            .range(Site::Inst(block, 0)..=Site::Inst(block, usize::MAX))
            .map(|(_, b)| b)
            .chain(provenance.get(&Site::Term(block)))
            .flat_map(|b| b.iter())
            .peekable();
        let starts_in_slot = sources
            .peek()
            .is_some_and(|src| src.address == first.address);
        if let Some(src) = sources.find(|src| src.address != first.address) {
            if src.address == branch && src.bytes.len() as u64 == DELAY_SLOT_OFFSET {
                delayed = true;
                // A plain jump from the first source PC to the lower PC is
                // indistinguishable from a split with no evidence of slot
                // effects inside the block that carries the branch source.
                ambiguous |= !starts_in_slot;
            } else {
                other = true;
            }
        } else {
            let term = &function.blocks[block.0 as usize].term;
            if matches!(term, Term::Jump(_) | Term::BranchIf { .. }) && visited.insert(block) {
                pending.extend(term.edges().map(|edge| edge.block));
            } else if !matches!(
                term,
                Term::Jump(_) | Term::BranchIf { .. } | Term::TrapExit(_)
            ) {
                other = true;
            }
        }
        current = pending.pop();
    }
    if delayed && (other || ambiguous) {
        return Err("ambiguous machine entry for call continuation");
    }
    Ok(Some(if delayed { branch } else { first.address }))
}

fn store_bytes(dst: &mut [u8], value: &Bits, endian: Endian) {
    let (word, wide);
    let bytes = if value.width().bits() <= 64 {
        word = value.low_u64().to_le_bytes();
        &word[..dst.len()]
    } else {
        wide = value.to_le_bytes();
        wide.as_slice()
    };
    match endian {
        Endian::Little => dst.copy_from_slice(bytes),
        Endian::Big => dst
            .iter_mut()
            .zip(bytes.iter().rev())
            .for_each(|(dest, byte)| *dest = *byte),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BytePreview {
    pub hex: String,
    pub utf8: Option<String>,
    pub utf16le: Option<String>,
}

impl BytePreview {
    /// Preview up to `max_len` bytes, ignoring a single terminal NUL only if
    /// the complete input was included. Hex always preserves every previewed byte.
    pub fn new(bytes: &[u8], max_len: usize) -> Self {
        let complete = bytes.len() <= max_len;
        let bytes = &bytes[..bytes.len().min(max_len)];
        let hex = crate::bytes::encode_hex(bytes);
        let utf8 = if complete {
            bytes.strip_suffix(&[0]).unwrap_or(bytes)
        } else {
            bytes
        };
        let utf8 = std::str::from_utf8(utf8)
            .ok()
            .filter(|s| s.chars().all(crate::bytes::is_eval_printable))
            .map(str::to_owned);
        let utf16 = if complete {
            bytes.strip_suffix(&[0, 0]).unwrap_or(bytes)
        } else {
            bytes
        };
        let (units, remainder) = utf16.as_chunks::<2>();
        let utf16le = remainder
            .is_empty()
            .then(|| {
                char::decode_utf16(units.iter().copied().map(u16::from_le_bytes))
                    .collect::<Result<String, _>>()
                    .ok()
                    .filter(|s| s.chars().all(crate::bytes::is_eval_printable))
            })
            .flatten();
        Self { hex, utf8, utf16le }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_mapping(bytes: Vec<u8>, init_mask: Option<&[bool]>) -> Mapping<'static> {
        let mut initialized = None;
        if let Some(mask) = init_mask {
            assert_eq!(bytes.len(), mask.len());
            let mut bits = vec![0u64; bytes.len().div_ceil(64)];
            for (i, &is_init) in mask.iter().enumerate() {
                if is_init {
                    bits[i / 64] |= 1 << (i % 64);
                }
            }
            initialized = Some(bits);
        }
        Mapping {
            bytes: Cow::Owned(bytes),
            writable: true,
            name: "test",
            initialized,
        }
    }

    #[test]
    fn fully_initialized_span_accepts_complete_and_contiguous_mappings() -> Result<(), String> {
        let mut mem = MemorySnapshot::default();
        mem.insert(
            0x1000,
            test_mapping(vec![1, 2, 3, 4], Some(&[true; 4])),
            u64::MAX,
        )?;
        mem.insert(0x1004, test_mapping(vec![5, 6, 7, 8], None), u64::MAX)?;
        assert_eq!(
            mem.read_fully_initialized_span(0x1000, 4),
            Ok(vec![1, 2, 3, 4])
        );
        assert_eq!(
            mem.read_fully_initialized_span(0x1000, 8),
            Ok(vec![1, 2, 3, 4, 5, 6, 7, 8])
        );
        Ok(())
    }

    #[test]
    fn fully_initialized_span_rejects_empty_overflow_unmapped_and_gaps() -> Result<(), String> {
        let mut mem = MemorySnapshot::default();
        mem.insert(
            0x2000,
            test_mapping(
                vec![0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff],
                Some(&[true, true, true, false, true, true]),
            ),
            u64::MAX,
        )?;
        assert_eq!(
            mem.read_fully_initialized_span(0x2000, 0),
            Err(IncompleteInitialization::EmptySpan { addr: 0x2000 })
        );
        assert_eq!(
            mem.read_fully_initialized_span(u64::MAX - 2, 4),
            Err(IncompleteInitialization::AddressOverflow {
                addr: u64::MAX - 2,
                len: 4,
            })
        );
        assert_eq!(
            mem.read_fully_initialized_span(0x3000, 4),
            Err(IncompleteInitialization::Unmapped {
                addr: 0x3000,
                len: 4,
                missing_at: 0x3000,
            })
        );
        assert_eq!(
            mem.read_fully_initialized_span(0x2000, 8),
            Err(IncompleteInitialization::UninitializedByte {
                addr: 0x2000,
                len: 8,
                first_uninitialized: 0x2003,
            })
        );
        assert_eq!(
            mem.read_fully_initialized_span(0x2000, 6),
            Err(IncompleteInitialization::UninitializedByte {
                addr: 0x2000,
                len: 6,
                first_uninitialized: 0x2003,
            })
        );
        assert_eq!(
            mem.read_fully_initialized_span(0x2004, 4),
            Err(IncompleteInitialization::Unmapped {
                addr: 0x2004,
                len: 4,
                missing_at: 0x2006,
            })
        );
        // Prefix-only `read_memory` still returns 3 bytes, confirming divergence.
        assert_eq!(mem.read_memory(0x2000, 6), Some(&[0xaa, 0xbb, 0xcc][..]));
        // High-end valid span ending at u64::MAX succeeds without false overflow.
        mem.insert(u64::MAX - 1, test_mapping(vec![0x11, 0x22], None), u64::MAX)?;
        assert_eq!(
            mem.read_fully_initialized_span(u64::MAX - 1, 2),
            Ok(vec![0x11, 0x22])
        );
        Ok(())
    }

    #[test]
    fn fully_initialized_span_handles_bitmap_word_boundaries() -> Result<(), String> {
        // 136 bytes spans 3 bitmap u64 words (0..64, 64..128, 128..136).
        let bytes: Vec<u8> = (0..136u8).collect();
        let mut full = MemorySnapshot::default();
        full.insert(
            0x4000,
            test_mapping(bytes.clone(), Some(&[true; 136])),
            u64::MAX,
        )?;
        assert_eq!(full.read_fully_initialized_span(0x4000, 136), Ok(bytes.clone()));
        for hole in [63usize, 64, 65, 127, 128, 129] {
            let mut mask = vec![true; 136];
            mask[hole] = false;
            let mut mem = MemorySnapshot::default();
            mem.insert(0x4000, test_mapping(bytes.clone(), Some(&mask)), u64::MAX)?;
            assert_eq!(
                mem.read_fully_initialized_span(0x4000, 136),
                Err(IncompleteInitialization::UninitializedByte {
                    addr: 0x4000,
                    len: 136,
                    first_uninitialized: 0x4000 + hole as u64,
                })
            );
        }
        Ok(())
    }

    #[test]
    fn evaluate_with_uninitialized_spans_rejects_aggregate_over_max_private() -> Result<(), String> {
        let f = ir_core::text::parse("fn @noop() -> () { entry: ret }")?;
        let cfg = SandboxConfig {
            sp_reg: RegId(4),
            ..Default::default()
        };
        let entry = Address {
            context: ContextId(0),
            pc: 0x400000,
        };
        let err = evaluate_with_uninitialized_spans(
            &f,
            &Provenance::new(),
            entry,
            &cfg,
            &mut NoCallees,
            &[(0x50_0000, MAX_PRIVATE), (0x0200_0000, 1)],
        )
        .expect_err("aggregate uninitialized spans above MAX_PRIVATE must fail");
        assert!(err.contains("aggregate"), "{err}");
        Ok(())
    }

    #[test]
    fn evaluate_with_uninitialized_spans_tracks_interior_holes() -> Result<(), String> {
        let f = ir_core::text::parse(
            "fn @gap() -> () {
              entry:
                write_mem[bv8, le, align=1] 0x500000:bv64, 0x90:bv8
                write_mem[bv8, le, align=1] 0x500002:bv64, 0xc3:bv8
                ret
            }",
        )?;
        let cfg = SandboxConfig {
            sp_reg: RegId(4),
            ..Default::default()
        };
        let entry = Address {
            context: ContextId(0),
            pc: 0x400000,
        };
        let res = evaluate_with_uninitialized_spans(
            &f,
            &Provenance::new(),
            entry,
            &cfg,
            &mut NoCallees,
            &[(0x50_0000, 3)],
        )?;
        assert_eq!(res.verdict, Verdict::Returned);
        assert_eq!(
            res.state.read_fully_initialized_span(0x50_0000, 3),
            Err(IncompleteInitialization::UninitializedByte {
                addr: 0x50_0000,
                len: 3,
                first_uninitialized: 0x50_0001,
            })
        );
        Ok(())
    }
}
