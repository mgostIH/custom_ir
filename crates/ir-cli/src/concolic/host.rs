//! Guest memory/register sandbox host and multi-function lifting for `custom-ir concolic`.
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ops::RangeInclusive;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use ir_core::ast::{Access, Bits, BlockId, ContextId, Endian, Function, Operand, RegId, Term, Width};
use ir_core::provenance::{Address, Provenance, Site};
use ir_eval::sandbox::{ResolvedFunction, SandboxConfig};
use ir_eval::{Event, MachineEnv};
use ir_image::ImageBytes;
use ir_sat::concolic::{Inputs, TargetGoal};

use crate::eval::{self, Guest};
use crate::eval_lift;
use crate::image_bytes::Image;

pub(crate) const MAX_CALLEES: usize = 32;
pub(crate) const MAX_SYM_RAM_REGION: usize = 4096;
pub(crate) const MAX_SYM_RAM_TOTAL: usize = 16 * 1024;
const RETURN_SENTINEL: u64 = 0x7ffe_f000;

#[derive(Clone)]
pub(super) struct MemRegion {
    pub(super) start: u64,
    pub(super) bytes: Vec<u8>,
    pub(super) writable: bool,
}

impl MemRegion {
    fn end_inclusive(&self) -> Option<u64> {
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

pub(super) struct SymRamSpec {
    pub(super) start: u64,
    pub(super) len: usize,
}

pub(super) struct GuestLayout {
    pub(super) initial_regs: BTreeMap<RegId, Bits>,
    pub(super) immutable: Arc<Vec<MemRegion>>,
    pub(super) writable_base: Vec<MemRegion>,
    pub(super) ram_ranges: Vec<RangeInclusive<u64>>,
    pub(super) sym_ram_addrs: Vec<u64>,
    pub(super) seed_memory: BTreeMap<u64, u8>,
    pub(super) sign_extended_pointers: bool,
    pub(super) link_reg: Option<RegId>,
    pub(super) pc_reg: Option<RegId>,
    pub(super) assume_default_mxcsr: bool,
    pub(super) record_traps: bool,
    pub(super) x86_undefined_flags: bool,
    pub(super) undefined_flags_reads: Arc<AtomicU64>,
    pub(super) sym_regs: BTreeSet<RegId>,
    pub(super) sym_reg_widths: BTreeMap<RegId, Width>,
}

impl GuestLayout {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn build(
        guest: &Guest<'_, '_>,
        entry: Address,
        cfg: &SandboxConfig,
        explicit_regs: BTreeMap<RegId, Bits>,
        sym_regs: BTreeSet<RegId>,
        mem_regions: Vec<(u64, Vec<u8>)>,
        sym_ram: Vec<SymRamSpec>,
        record_traps: bool,
    ) -> Result<Self, String> {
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

        // Private stack (with return sentinel for stack-return ABIs).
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

        // Validate and install symbolic RAM regions (default zeroed).
        let mut sym_regions: Vec<MemRegion> = Vec::new();
        for spec in &sym_ram {
            let end = spec
                .start
                .checked_add((spec.len - 1) as u64)
                .ok_or("--sym-ram range overflows address space")?;
            if !cfg.contains_address_range(spec.start, end) {
                return Err(format!("--sym-ram {:#x}:{} outside guest address space", spec.start, spec.len));
            }
            sym_regions.push(MemRegion {
                start: spec.start,
                bytes: vec![0u8; spec.len],
                writable: true,
            });
        }
        sym_regions.sort_unstable_by_key(|r| r.start);
        for pair in sym_regions.windows(2) {
            if pair[0].end_inclusive().is_some_and(|e| e >= pair[1].start) {
                return Err("overlapping --sym-ram regions".into());
            }
        }

        // Apply --mem regions: initializers when completely inside one --sym-ram,
        // otherwise standalone writable regions.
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
                let Some(sym_end) = sym.end_inclusive() else { continue };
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

        // Ensure no overlap across immutable/writable regions (or return sentinel).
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

        // Check none of sym_regs aliases SP / PC / link_reg and capture architectural widths.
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

    pub(super) fn seed_inputs(&self) -> Inputs {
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

    pub(super) fn spawn(&self, inputs: &Inputs) -> Result<GuestHost, String> {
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
                return Err(format!("candidate memory byte {addr:#x} is outside writable RAM"));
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

    pub(super) fn undefined_flags_reads(&self) -> u64 {
        self.undefined_flags_reads.load(Ordering::Relaxed)
    }
}

pub(super) struct GuestHost {
    regs: BTreeMap<RegId, Bits>,
    immutable: Arc<Vec<MemRegion>>,
    writable: Vec<MemRegion>,
    sign_extended_pointers: bool,
    record_traps: bool,
    x86_undefined_flags: bool,
    undefined_flags_reads: Arc<AtomicU64>,
}

impl GuestHost {
    fn read_mem(&self, addr: u64, access: Access) -> Result<Bits, String> {
        let size = usize::from(access.width.bits() / 8);
        if access.align > 1 && !addr.is_multiple_of(u64::from(access.align)) {
            return Err(format!("unaligned memory read at {addr:#x} (align {})", access.align));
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
        Err(format!("unmapped memory read at {addr:#x} ({size} bytes)"))
    }

    fn write_mem(&mut self, addr: u64, access: Access, value: &Bits) -> Result<(), String> {
        let size = usize::from(access.width.bits() / 8);
        if access.align > 1 && !addr.is_multiple_of(u64::from(access.align)) {
            return Err(format!("unaligned memory write at {addr:#x} (align {})", access.align));
        }
        for region in &mut self.writable {
            if let Some(off) = region.contains(addr, size) {
                write_bits_slice(&mut region.bytes[off..off + size], value, access.endian);
                return Ok(());
            }
        }
        Err(format!("unmapped or read-only memory write at {addr:#x} ({size} bytes)"))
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

    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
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
            Event::ReadInput(id, width) if self.x86_undefined_flags && id == arch_x86::UNDEFINED_FLAGS => {
                // Record that architecturally undefined x86 status flags were pinned to 0 so
                // callers downgrade `not_reached` to `unknown` instead of overclaiming exhaustion.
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

pub(super) struct LiftedProgram {
    pub(super) root: ResolvedFunction,
    pub(super) callees: BTreeMap<Address, Function>,
    pub(super) callee_provenance: BTreeMap<Address, Arc<Provenance>>,
    pub(super) call_returns: BTreeMap<(Option<Address>, Site), Address>,
}

fn normalize_zero_idioms(unit: &mut arch_common::Lifted) -> Result<(), String> {
    let Some(bundle) = unit.provenance.values().next().cloned() else {
        return Ok(());
    };
    let input = ir_passes::VerifiedBody::canonical(unit.function.clone(), unit.provenance.clone())?;
    let result = ir_passes::canonicalize(input, &ir_passes::ReadOnlyImage::new(&[])?)?;
    unit.exits.remap_blocks(|id| {
        result
            .terminators
            .iter()
            .position(|&old| old == id)
            .map(|i| BlockId(i as u32))
    });
    (unit.function, unit.provenance) = result.transformed.body.into_parts();
    for (id, block) in unit.function.blocks.iter().enumerate() {
        let id = BlockId(id as u32);
        unit.provenance
            .extend((0..block.insts.len()).map(|i| (Site::Inst(id, i), bundle.clone())));
        unit.provenance.insert(Site::Term(id), bundle.clone());
    }
    Ok(())
}

fn lift_one(image: &Image, guest: &Guest<'_, '_>, entry: Address) -> Result<ResolvedFunction, String> {
    // Lift raw machine IR without replay observers (`Op::Observe`), matching `eval`'s SMT path,
    // while canonicalizing per-instruction zeroing idioms (`xor reg, reg`) without a replay
    // contract so `GuestHost::read_reg` can fail closed on genuinely uninitialized registers.
    let x86 = guest.x86();
    eval_lift::body(entry, guest.abi.pointer_width, false, |at| {
        if at.pc == RETURN_SENTINEL {
            return Ok(None);
        }
        eval::guard_loader_bytes(
            image,
            at,
            || {
                let mut unit = match guest.decode_machine(entry, at)? {
                    Some(unit) => Some(unit),
                    None => guest.decode_machine(at, at)?,
                };
                if x86
                    && let Some(unit) = &mut unit
                    && unit.exits.call_site().is_none()
                {
                    normalize_zero_idioms(unit)?;
                }
                Ok(unit)
            },
            |bundle, len| Ok(Some(eval::unverified_instruction(bundle, len))),
        )
    })?
    .ok_or_else(|| format!("no executable body at {:#x}", entry.pc))
}

fn const_address(context: &Operand, target: &Operand) -> Option<Address> {
    let (Operand::Imm(ctx), Operand::Imm(pc)) = (context, target) else {
        return None;
    };
    Some(Address {
        context: ContextId(ctx.low_u64() as u32),
        pc: pc.low_u64(),
    })
}

fn continuation_address(
    function: &Function,
    provenance: &Provenance,
    start: BlockId,
) -> Option<Address> {
    let mut cur = start;
    for _ in 0..4 {
        let block = function.blocks.get(cur.0 as usize)?;
        if block.insts.is_empty() {
            match &block.term {
                Term::Jump(edge) => {
                    cur = edge.block;
                    continue;
                }
                Term::IndirectJump { context, target } => {
                    if let Some(addr) = const_address(context, target) {
                        return Some(addr);
                    }
                }
                Term::BranchIf { .. } | Term::Return(_) | Term::Call { .. } | Term::TrapExit(_) => {}
            }
        }
        if !block.insts.is_empty()
            && let Some(bundle) = provenance.get(&Site::Inst(cur, 0))
            && let Some(point) = bundle.first()
        {
            return Some(point.address);
        }
        if let Some(bundle) = provenance.get(&Site::Term(cur))
            && let Some(point) = bundle.first()
        {
            return Some(point.address);
        }
        return None;
    }
    None
}

pub(super) fn lift_program(
    image: &Image,
    guest: &Guest<'_, '_>,
    entry: Address,
    inline_depth: usize,
) -> Result<LiftedProgram, String> {
    let root = lift_one(image, guest, entry)?;
    let mut callees = BTreeMap::new();
    let mut callee_provenance = BTreeMap::new();
    let mut call_returns = BTreeMap::new();
    if inline_depth == 0 {
        return Ok(LiftedProgram {
            root,
            callees,
            callee_provenance,
            call_returns,
        });
    }

    struct PendingLift {
        scope: Option<Address>,
        depth: usize,
        function: Arc<Function>,
        provenance: Arc<Provenance>,
    }
    let mut queue = VecDeque::from([PendingLift {
        scope: None,
        depth: 0,
        function: Arc::clone(&root.function),
        provenance: Arc::clone(&root.provenance),
    }]);
    let mut visited_callees = BTreeSet::new();

    while let Some(PendingLift {
        scope,
        depth,
        function,
        provenance,
    }) = queue.pop_front()
    {
        for (idx, block) in function.blocks.iter().enumerate() {
            let Term::Call {
                context,
                target,
                continuation,
            } = &block.term
            else {
                continue;
            };
            let site = Site::Term(BlockId(idx as u32));
            if let Some(ret_addr) = continuation_address(&function, &provenance, continuation.block)
            {
                call_returns.insert((scope, site), ret_addr);
            }
            if depth >= inline_depth {
                continue;
            }
            let Some(callee_addr) = const_address(context, target) else {
                continue;
            };
            if !visited_callees.insert(callee_addr) {
                continue;
            }
            if callees.len() >= MAX_CALLEES {
                return Err(format!("exceeded {MAX_CALLEES} lifted callees"));
            }
            if let Ok(resolved) = lift_one(image, guest, callee_addr) {
                callees.insert(callee_addr, resolved.function.as_ref().clone());
                callee_provenance.insert(callee_addr, Arc::clone(&resolved.provenance));
                queue.push_back(PendingLift {
                    scope: Some(callee_addr),
                    depth: depth + 1,
                    function: resolved.function,
                    provenance: resolved.provenance,
                });
            }
        }
    }

    Ok(LiftedProgram {
        root,
        callees,
        callee_provenance,
        call_returns,
    })
}

impl LiftedProgram {
    pub(super) fn resolve_reach(
        &self,
        guest: &Guest<'_, '_>,
        spec: &str,
    ) -> Result<(TargetGoal, String), String> {
        if let Some(raw) = spec.strip_prefix("bb") {
            let id: u32 = raw
                .parse()
                .map_err(|_| format!("invalid block target {spec:?}"))?;
            if id as usize >= self.root.function.blocks.len() {
                return Err(format!("block bb{id} is out of range"));
            }
            return Ok((
                TargetGoal::Block {
                    function: None,
                    block: BlockId(id),
                },
                format!("bb{id}"),
            ));
        }
        let sel = ir_index::overlay::PcSelector::parse(spec)
            .ok_or_else(|| format!("invalid --reach target {spec:?}; use 0xPC or bbN"))?;
        let target_addr = guest.code_pc(sel.pc, sel.context)?;
        if let Some(site) = find_site_for_pc(&self.root.provenance, target_addr) {
            return Ok((
                TargetGoal::Site {
                    function: None,
                    site,
                },
                format!("{:#x}", target_addr.pc),
            ));
        }
        for (&callee_addr, prov) in &self.callee_provenance {
            if let Some(site) = find_site_for_pc(prov, target_addr) {
                return Ok((
                    TargetGoal::Site {
                        function: Some(callee_addr),
                        site,
                    },
                    format!("{:#x}", target_addr.pc),
                ));
            }
        }
        Err(format!(
            "target PC {:#x} was not found in the lifted root or callees (try increasing --inline-depth)",
            target_addr.pc
        ))
    }

    pub(super) fn pc_of_site(&self, function: Option<Address>, site: Site) -> Option<Address> {
        let prov = match function {
            None => &self.root.provenance,
            Some(addr) => self.callee_provenance.get(&addr)?,
        };
        prov.get(&site)?.first().map(|src| src.address)
    }

    pub(super) fn site_count_branches(&self) -> usize {
        self.root
            .function
            .blocks
            .iter()
            .filter(|b| matches!(b.term, Term::BranchIf { .. }))
            .count()
            * 2
    }
}

fn find_site_for_pc(prov: &Provenance, target: Address) -> Option<Site> {
    let mut best_inst: Option<Site> = None;
    let mut best_term: Option<Site> = None;
    for (&site, bundle) in prov {
        if !bundle.iter().any(|src| src.address == target) {
            continue;
        }
        match site {
            Site::Inst(..) => {
                if best_inst.is_none_or(|cur| site < cur) {
                    best_inst = Some(site);
                }
            }
            Site::Term(_) => {
                if best_term.is_none_or(|cur| site < cur) {
                    best_term = Some(site);
                }
            }
        }
    }
    best_inst.or(best_term)
}

pub(super) fn isa_name(image: &Image) -> &'static str {
    match image.bytes() {
        ImageBytes::Gba { .. } => "gba",
        ImageBytes::N64(_) => "mips",
        ImageBytes::Elf(_) | ImageBytes::Pe(_) => "x86",
    }
}
