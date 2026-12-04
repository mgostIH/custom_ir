//! Measure the shipping L0 → canonical L1 → saturation → cleanup pipeline.
//! Run with `cargo run -p ir-passes --example rewrite_corpus -- [--dump]`.
//! ELF inputs use the exact function symbol extents and ARM mapping symbols; literal pools
//! are not decoded as code. No ROM load folding is applied, just as in `optimize`.
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, VecDeque},
    error::Error,
    fs,
    ops::Bound::Excluded,
    path::PathBuf,
};

use arch_common::{Abi, Lifted, Lifter, ReturnAddress, Window};
use arch_gba::{ARM, Gba, THUMB};
use arch_mips::{MIPS, Vr4300};
use arch_x86::{LONG, X86, assume_canonical_memory_and_control_targets};
use ir_core::{
    ast::{Access, Binary, Endian, Function, Inst, Op, Operand, RegId, Term, TrapReason, ValueId, Width},
    provenance::Address,
    verify::verify,
};
use ir_passes::{canonicalize, cfg, saturate::saturate_profiled, simplify::simplify};
use object::{
    Architecture, LittleEndian, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionIndex,
    SectionKind,
    elf::{STT_FUNC, STT_NOTYPE},
    read::elf::ElfFile32,
};

const FIXTURES: [(&str, Mode, &str); 4] = [
    (
        "recover-arm",
        Mode::Arm,
        include_str!("../../ir-analysis/tests/fixtures/recover-arm.hex"),
    ),
    (
        "recover-thumb",
        Mode::Thumb,
        include_str!("../../ir-analysis/tests/fixtures/recover-thumb.hex"),
    ),
    (
        "recover-x86",
        Mode::X86,
        include_str!("../../ir-analysis/tests/fixtures/recover-x86.hex"),
    ),
    // O32 leaf: lw v0,0(a0); sll v0,v0,8; srl v0,v0,8; jr ra; addiu v0,v0,1.
    (
        "mask-mips",
        Mode::Mips,
        include_str!("../../ir-analysis/tests/fixtures/mask-mips.hex"),
    ),
];
const EMERALD: [&str; 5] = [
    "GetBackgroundEventAtPosition",
    "GetCameraCoords",
    "CalcCRC16",
    "CalcCRC16WithTable",
    "CountTrailingZeroBits",
];
/// The Emerald ELF comes from `--elf PATH`, else `$POKEEMERALD_DIR/pokeemerald.elf`.
const CHECKOUT_ENV: &str = "POKEEMERALD_DIR";

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;
type Windows = BTreeMap<Address, Lifted>;

// Context IDs are local to the lifter: ARM and x86 both use zero.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Arm,
    Thumb,
    X86,
    Mips,
}

impl Mode {
    fn address(self, pc: u64) -> Address {
        let context = match self {
            Self::Arm => ARM,
            Self::Thumb => THUMB,
            Self::X86 => LONG,
            Self::Mips => MIPS,
        };
        Address { context, pc }
    }

    fn abi(self) -> &'static Abi<'static> {
        match self {
            Self::Arm | Self::Thumb => &arch_gba::AAPCS,
            Self::X86 => &arch_x86::SYSV,
            Self::Mips => &arch_mips::O32,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Arm => "ARM",
            Self::Thumb => "Thumb",
            Self::X86 => "x86-64",
            Self::Mips => "VR4300",
        }
    }
}

fn main() -> Result<()> {
    let mut args = std::env::args_os().skip(1);
    let mut elf = None;
    let mut dump = false;
    let mut canonical_addresses = false;
    let mut requested = Vec::new();
    while let Some(arg) = args.next() {
        match arg.to_str() {
            Some("--dump") => dump = true,
            Some("--assume-canonical-addresses") => canonical_addresses = true,
            Some("--elf") if elf.is_none() => {
                elf = Some(PathBuf::from(args.next().ok_or("--elf requires a path")?));
            }
            Some("--case") => {
                let case = args.next().ok_or("--case requires a name")?;
                if !FIXTURES.iter().any(|&(name, _, _)| case == name)
                    && !EMERALD.iter().any(|&name| case == name)
                {
                    return Err(format!("unknown case {case:?}; see --help").into());
                }
                requested.push(case);
            }
            Some("--help" | "-h") => {
                println!(
                    "Usage: rewrite_corpus [--elf PATH] [--case NAME]... [--dump] [--assume-canonical-addresses]\n\
                     Fixtures: {}\nEmerald symbols: {}\nDefault ELF: ${CHECKOUT_ENV}/pokeemerald.elf\n\
                     Without --case, run all cases (skip Emerald only if neither --elf nor ${CHECKOUT_ENV} is set).\n\
                     --dump prints optimized mnemonic IR.\n\
                     --assume-canonical-addresses specializes x86 L1 for canonical memory spans AND control targets.\n\
                     IR instruction counts exclude terminators. Depth counts pure non-constant\n\
                     operations along the longest SSA def-use chain; literals, function and\n\
                     block parameters, and effectful definitions are depth-zero leaves.",
                    FIXTURES.map(|(name, _, _)| name).join(", "),
                    EMERALD.join(", ")
                );
                return Ok(());
            }
            _ => return Err(format!("unknown option {arg:?}; see --help").into()),
        }
    }
    let selected = |name| requested.is_empty() || requested.iter().any(|case| case == name);
    println!("stages: L0 -> canonical L1 -> optimized L1");
    for (name, mode, hex) in FIXTURES.into_iter().filter(|&(name, _, _)| selected(name)) {
        let bytes = hex
            .split_ascii_whitespace()
            .map(|pair| u8::from_str_radix(pair, 16))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let pc = 0x0800_0000;
        let mut units = Windows::new();
        lift_region(&mut units, mode, pc, &bytes)?;
        let view = if canonical_addresses && mode == Mode::X86 {
            let mut view = Windows::new();
            lift_region_as(
                &mut view,
                mode,
                pc,
                &bytes,
                &assume_canonical_memory_and_control_targets(),
            )?;
            Some(view)
        } else {
            None
        };
        measure(
            name,
            mode,
            pc,
            &units,
            view.as_ref(),
            (bytes.len(), bytes.len()),
            dump,
        )?;
    }
    let names: Vec<_> = EMERALD.into_iter().filter(|&name| selected(name)).collect();
    if !names.is_empty() {
        let configured = std::env::var_os(CHECKOUT_ENV).filter(|dir| !dir.is_empty())
            .map(|dir| PathBuf::from(dir).join("pokeemerald.elf"));
        let path = match (elf, configured) {
            (Some(path), _) | (None, Some(path)) => path,
            (None, None) if requested.is_empty() => {
                eprintln!("Skipping Emerald cases: pass --elf PATH or set {CHECKOUT_ENV}");
                return Ok(());
            }
            (None, None) => return Err(format!("Emerald cases need --elf PATH or {CHECKOUT_ENV}").into()),
        };
        let image = fs::read(&path).map_err(|error| format!("{}: {error}", path.display()))?;
        println!("Emerald ELF: {}", path.display());
        measure_emerald(&image, &names, dump).map_err(|error| format!("{}: {error}", path.display()))?;
    }
    Ok(())
}

fn measure_emerald(image: &[u8], names: &[&str], dump: bool) -> Result<()> {
    let elf = ElfFile32::<LittleEndian>::parse(image)?;
    if elf.architecture() != Architecture::Arm || elf.kind() != ObjectKind::Executable {
        return Err("expected a little-endian ARM32 executable ELF".into());
    }
    if elf.symbol_table().is_none() {
        return Err("missing ELF symbol table; use an unstripped Emerald ELF".into());
    }
    let mut functions = HashMap::new();
    let mut mappings: HashMap<SectionIndex, BTreeMap<u64, Option<Mode>>> = HashMap::new();
    for symbol in elf.symbols() {
        let Some(section) = symbol.section_index() else {
            continue;
        };
        let kind = symbol.elf_symbol().st_type();
        if kind == STT_FUNC && symbol.size() != 0 {
            let raw_name = symbol.name_bytes()?;
            if let Some(&name) = names.iter().find(|name| name.as_bytes() == raw_name)
                && functions
                    .insert(name, (section, symbol.address(), symbol.size()))
                    .is_some()
            {
                return Err(format!("multiple defined, sized function symbols for {name}").into());
            }
        } else if kind == STT_NOTYPE {
            let name = symbol.name_bytes()?;
            let mode = match name.split(|&byte| byte == b'.').next() {
                Some(b"$a") => Some(Mode::Arm),
                Some(b"$t") => Some(Mode::Thumb),
                Some(b"$d") => None,
                _ => continue,
            };
            let address = symbol.address();
            if let Some(old) = mappings.entry(section).or_default().insert(address, mode)
                && old != mode
            {
                return Err(format!("conflicting ELF mapping symbols at {address:#x}").into());
            }
        }
    }

    for &name in names {
        let &(section, tagged_pc, size) = functions
            .get(name)
            .ok_or_else(|| format!("missing defined, sized function symbol for {name}"))?;
        let pc = tagged_pc & !1;
        let mode = if tagged_pc & 1 == 0 {
            Mode::Arm
        } else {
            Mode::Thumb
        };
        let end = pc + size;
        let section = elf.section_by_index(section)?;
        let bytes = section
            .data_range(pc, size)?
            .filter(|_| section.kind() == SectionKind::Text)
            .ok_or_else(|| format!("{name} extends outside file-backed executable code"))?;
        let map = mappings
            .get(&section.index())
            .ok_or_else(|| format!("missing ELF mapping symbols for {name}"))?;
        let mut region_mode = map.range(..=pc).next_back().and_then(|(_, &mode)| mode);
        if region_mode != Some(mode) {
            return Err(format!("entry mode and ELF mapping disagree for {name}").into());
        }
        let mut units = Windows::new();
        let mut start = pc;
        let mut code_len = 0;
        for (&boundary, &next) in map
            .range((Excluded(pc), Excluded(end)))
            .chain(std::iter::once((&end, &None)))
        {
            if let Some(region_mode) = region_mode {
                let region = &bytes[(start - pc) as usize..(boundary - pc) as usize];
                lift_region(&mut units, region_mode, start, region)
                    .map_err(|error| format!("{name}: {error}"))?;
                code_len += region.len();
            }
            start = boundary;
            region_mode = next;
        }
        measure(name, mode, pc, &units, None, (bytes.len(), code_len), dump)?;
    }
    Ok(())
}

fn lift_region(units: &mut Windows, mode: Mode, start: u64, bytes: &[u8]) -> Result<()> {
    let lifter: &dyn Lifter = match mode {
        Mode::Arm | Mode::Thumb => &Gba,
        Mode::X86 => &X86,
        Mode::Mips => &Vr4300,
    };
    lift_region_as(units, mode, start, bytes, lifter)
}

fn lift_region_as(
    units: &mut Windows,
    mode: Mode,
    start: u64,
    bytes: &[u8],
    lifter: &dyn Lifter,
) -> Result<()> {
    let mut offset = 0;
    while offset < bytes.len() {
        let address = mode.address(start + offset as u64);
        let unit = lifter
            .lift(Window {
                address,
                bytes: &bytes[offset..],
            })
            .map_err(|error| format!("lifting {:#x}: {error}", address.pc))?;
        if !(1..=bytes.len() - offset).contains(&unit.len) {
            return Err(format!("invalid lift length at {:#x}", address.pc).into());
        }
        // A Thumb BL suffix is also a legal independent entry, separate from the fused BL.
        offset += if mode == Mode::Thumb { 2 } else { unit.len };
        units.insert(address, unit);
    }
    Ok(())
}

fn link_complete(name: &str, mode: Mode, pc: u64, units: &Windows) -> Result<Function> {
    let (mut l0, origins) = cfg::link_with_origins(mode.address(pc), units)?;
    l0.name = name.to_owned();
    for (block, address) in l0.blocks.iter().zip(&origins) {
        if matches!(block.term, Term::TrapExit(TrapReason::Unimplemented)) {
            return Err(format!("{name}: unsupported instruction at {:#x}", address.pc).into());
        }
    }
    let linked: BTreeSet<_> = origins.into_iter().collect();
    // This benchmark measures whole intraprocedural functions. The machine
    // linker treats a call as a jump; it does not schedule its continuation.
    for (address, unit) in units {
        if unit.direct_call.is_some() {
            return Err(format!(
                "{name}: direct call at {:#x} requires call-aware linkage",
                address.pc
            )
            .into());
        }
        if !linked.contains(address) {
            return Err(format!(
                "{name}: unlinked code at {:#x}; refusing partial metrics",
                address.pc
            )
            .into());
        }
    }
    residual_register_branch(&canonicalize(&l0)?, mode.abi()).map_or(Ok(()), |block| {
        Err(format!("{name}: register-targeted branch in canonical bb{block} is not an ABI return; refusing partial metrics"))
    })?;
    Ok(l0)
}

/// The first canonical block whose `indirect_jump` target derives from anything
/// but the ABI entry return address: the entry link register, or a load from an
/// entry-SP slot proved to hold it ([`ReturnSlots`]). Jump tables, tail calls
/// through registers, and computed branches leave the intraprocedural CFG partial.
fn residual_register_branch(f: &Function, abi: &Abi<'_>) -> Option<usize> {
    let slots = ReturnSlots::new(f, abi);
    let derives = |target: &Operand| {
        let mut work = vec![target];
        let mut seen = BTreeSet::new();
        while let Some(operand) = work.pop() {
            let Operand::Value(id) = operand else { continue };
            if !seen.insert(*id) {
                continue;
            }
            if let Some(args) = slots.incoming.get(id) {
                work.extend(args.iter().copied());
                continue;
            }
            let Some(&(block, index)) = slots.defs.get(id) else { return false };
            let inst = &f.blocks[block].insts[index];
            let root = match inst.op {
                Op::ReadReg(reg, _) => Some(reg) == slots.link && slots.entry_read(*id, reg),
                Op::ReadMem(access) => slots.holds_return(block, index, access),
                ref op if op.is_total_pure() => {
                    work.extend(&inst.args);
                    true
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_)
                | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::WriteReg(..)
                | Op::WriteMem(_) | Op::ReadInput(..) | Op::Trap(_) | Op::Barrier(_)
                | Op::DeviceRead(..) | Op::DeviceWrite(..) => false,
            };
            if !root {
                return false;
            }
        }
        true
    };
    f.blocks.iter().position(|block| match &block.term {
        Term::IndirectJump { target, .. } => !derives(target),
        Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } | Term::Return(_) | Term::TrapExit(_) => false,
    })
}

/// An entry-SP-relative slot holding the entry return address: byte offset
/// (modulo the pointer width), byte size, and whether it is big-endian.
type Slot = (u64, u32, bool);

/// A forward must-analysis of the entry-SP slots that hold the entry return
/// address: the entry SP slot of a stack-return ABI, or a word stored there from
/// the entry link register. Under the ABI-private frame contract only addresses
/// derived from SP reach the frame: a store at entry SP plus a constant forgets
/// the slots it may overlap, any other SP-derived store forgets every slot, and
/// a store through a pointer not derived from SP is assumed not to alias the
/// frame. A slot survives a join only if it holds on every incoming path.
struct ReturnSlots<'f> {
    f: &'f Function,
    link: Option<RegId>,
    stack: RegId,
    word: Width,
    defs: HashMap<ValueId, (usize, usize)>,
    incoming: HashMap<ValueId, Vec<&'f Operand>>,
    /// Registers written on some path from the entry to each block.
    written_before: Vec<BTreeSet<RegId>>,
    /// Slots at each block entry; `None` if the block is unreachable.
    entry: Vec<Option<BTreeSet<Slot>>>,
}

impl<'f> ReturnSlots<'f> {
    fn new(f: &'f Function, abi: &Abi<'_>) -> Self {
        let (link, initial) = match abi.return_address {
            ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. } => (Some(reg), BTreeSet::new()),
            ReturnAddress::Stack { endian, .. } => {
                (None, BTreeSet::from([(0, u32::from(abi.pointer_width.bits() / 8), endian == Endian::Big)]))
            }
            ReturnAddress::None => (None, BTreeSet::new()),
        };
        let mut defs = HashMap::new();
        let mut incoming: HashMap<_, Vec<_>> = HashMap::new();
        for (b, block) in f.blocks.iter().enumerate() {
            for (i, inst) in block.insts.iter().enumerate() {
                defs.extend(inst.results.iter().map(|binding| (binding.id, (b, i))));
            }
            for edge in block.term.edges() {
                let params = &f.blocks[edge.block.0 as usize].params;
                for (param, arg) in params.iter().zip(&edge.args) {
                    incoming.entry(param.id).or_default().push(arg);
                }
            }
        }
        let mut written_before = vec![BTreeSet::new(); f.blocks.len()];
        let mut visited = vec![false; f.blocks.len()];
        let mut work = VecDeque::new();
        if !f.blocks.is_empty() {
            visited[0] = true;
            work.push_back(0);
        }
        while let Some(b) = work.pop_front() {
            let mut out = written_before[b].clone();
            out.extend(f.blocks[b].insts.iter().filter_map(|inst| {
                if let Op::WriteReg(reg, _) = inst.op { Some(reg) } else { None }
            }));
            for edge in f.blocks[b].term.edges() {
                let next = edge.block.0 as usize;
                if !visited[next] || !out.is_subset(&written_before[next]) {
                    visited[next] = true;
                    written_before[next].extend(&out);
                    work.push_back(next);
                }
            }
        }
        let mut slots = Self {
            f, link, stack: abi.stack_pointer, word: abi.pointer_width, defs, incoming, written_before,
            entry: vec![None; f.blocks.len()],
        };
        if f.blocks.is_empty() {
            return slots;
        }
        slots.entry[0] = Some(initial);
        let mut work = VecDeque::from([0]);
        while let Some(b) = work.pop_front() {
            let mut state = slots.entry[b].clone().expect("queued blocks are reachable");
            for inst in &f.blocks[b].insts {
                slots.transfer(&mut state, inst);
            }
            for edge in f.blocks[b].term.edges() {
                let next = edge.block.0 as usize;
                let merged = match &slots.entry[next] {
                    Some(old) => old.intersection(&state).copied().collect(),
                    None => state.clone(),
                };
                if slots.entry[next].as_ref() != Some(&merged) {
                    slots.entry[next] = Some(merged);
                    work.push_back(next);
                }
            }
        }
        slots
    }

    /// A read of `reg` that no write to it can precede on any path from the entry.
    fn entry_read(&self, id: ValueId, reg: RegId) -> bool {
        let Some(&(block, index)) = self.defs.get(&id) else { return false };
        let insts = &self.f.blocks[block].insts;
        matches!(insts[index].op, Op::ReadReg(r, _) if r == reg)
            && !self.written_before[block].contains(&reg)
            && !insts[..index].iter().any(|inst| matches!(inst.op, Op::WriteReg(r, _) if r == reg))
    }

    /// Whether any value the address depends on (through pure operations and
    /// block arguments, not memory) is a read of SP.
    fn stack_derived(&self, address: &Operand) -> bool {
        let mut work = vec![address];
        let mut seen = BTreeSet::new();
        while let Some(operand) = work.pop() {
            let Operand::Value(id) = operand else { continue };
            if !seen.insert(*id) {
                continue;
            }
            if let Some(args) = self.incoming.get(id) {
                work.extend(args.iter().copied());
                continue;
            }
            let Some(&(block, index)) = self.defs.get(id) else { continue };
            let inst = &self.f.blocks[block].insts[index];
            if let Op::ReadReg(reg, _) = inst.op && reg == self.stack {
                return true;
            }
            if inst.op.is_total_pure() {
                work.extend(&inst.args);
            }
        }
        false
    }

    /// The offset of an address from the entry SP, through constant adds and subtracts.
    fn offset(&self, address: &Operand) -> Option<u64> {
        let Operand::Value(mut id) = *address else { return None };
        let mut offset = 0u64;
        loop {
            let &(block, index) = self.defs.get(&id)?;
            let inst = &self.f.blocks[block].insts[index];
            let (step, base) = match (&inst.op, inst.args.as_slice()) {
                (Op::ReadReg(reg, width), _) => {
                    let entry_sp = *reg == self.stack && *width == self.word && self.entry_read(id, *reg);
                    return entry_sp.then_some(offset & (u64::MAX >> (64 - self.word.bits())));
                }
                (Op::Binary(Binary::Add), [base, Operand::Imm(k)] | [Operand::Imm(k), base]) => (k.low_u64(), base),
                (Op::Binary(Binary::Sub), [base, Operand::Imm(k)]) => (k.low_u64().wrapping_neg(), base),
                _ => return None,
            };
            if inst.results.first().is_none_or(|r| r.width != self.word) {
                return None;
            }
            offset = offset.wrapping_add(step);
            let Operand::Value(next) = *base else { return None };
            id = next;
        }
    }

    fn disjoint(&self, (at, bytes, _): Slot, (other, size): (u64, u32)) -> bool {
        let shift = 64 - u32::from(self.word.bits());
        let delta = i128::from((other.wrapping_sub(at) << shift) as i64 >> shift);
        delta >= i128::from(bytes) || -delta >= i128::from(size)
    }

    fn transfer(&self, state: &mut BTreeSet<Slot>, inst: &Inst) {
        let Op::WriteMem(access) = inst.op else { return };
        let bytes = u32::from(access.width.bits() / 8);
        let Some(at) = self.offset(&inst.args[0]) else {
            if self.stack_derived(&inst.args[0]) {
                state.clear();
            }
            return;
        };
        state.retain(|&slot| self.disjoint(slot, (at, bytes)));
        let stores_link = matches!(inst.args[1], Operand::Value(id)
            if self.link.is_some_and(|link| self.entry_read(id, link)));
        if stores_link && access.width == self.word {
            state.insert((at, bytes, access.endian == Endian::Big));
        }
    }

    /// Whether the load at `(block, index)` reads a whole slot holding the entry return address.
    fn holds_return(&self, block: usize, index: usize, access: Access) -> bool {
        let Some(mut state) = self.entry[block].clone() else { return false };
        let insts = &self.f.blocks[block].insts;
        for inst in &insts[..index] {
            self.transfer(&mut state, inst);
        }
        let bytes = u32::from(access.width.bits() / 8);
        self.offset(&insts[index].args[0])
            .is_some_and(|at| state.contains(&(at, bytes, access.endian == Endian::Big)))
    }
}

fn measure(
    name: &str,
    mode: Mode,
    pc: u64,
    units: &Windows,
    canonical_view: Option<&Windows>,
    (extent, code): (usize, usize),
    dump: bool,
) -> Result<()> {
    let l0 = link_complete(name, mode, pc, units)?;
    let mut l1 = if let Some(view) = canonical_view {
        println!("  x86 L1 assumption: canonical memory spans and control targets");
        canonicalize(&link_complete(name, mode, pc, view)?)?
    } else {
        canonicalize(&l0)?
    };
    let before = metrics(&l0);
    let canonical = metrics(&l1);
    let stats = saturate_profiled(&mut l1)?;
    simplify(&mut l1)?;
    verify(&l1)?;
    let optimized = metrics(&l1);
    println!(
        "{name}: {} {pc:#010x}, {extent} bytes ({code} code), {} linked windows, {} optimized blocks",
        mode.name(),
        units.len(),
        l1.blocks.len()
    );
    println!(
        "  IR instructions: {} -> {} -> {}; max pure DAG depth: {} -> {} -> {}",
        before.0, canonical.0, optimized.0, before.1, canonical.1, optimized.1
    );
    print!("  matches:");
    for (rule, count) in stats.matches {
        print!(" {rule}={count}");
    }
    println!();
    if dump {
        print!("{l1}");
    }
    Ok(())
}

// Count only explicit SSA def-use edges, never phi predecessors (which can form cycles).
fn metrics(function: &Function) -> (usize, usize) {
    let mut count = 0;
    let mut defs = HashMap::new();
    for inst in function.blocks.iter().flat_map(|block| &block.insts) {
        count += 1;
        if inst.op.is_pure() && !matches!(inst.op, Op::Const(_)) {
            defs.extend(inst.results.iter().map(|binding| (binding.id, inst)));
        }
    }
    let mut memo = HashMap::new();
    let max = defs
        .keys()
        .map(|&id| depth(id, &defs, &mut memo))
        .max()
        .unwrap_or(0);
    (count, max)
}

fn depth(id: ValueId, defs: &HashMap<ValueId, &Inst>, memo: &mut HashMap<ValueId, usize>) -> usize {
    if let Some(&depth) = memo.get(&id) {
        return depth;
    }
    let Some(inst) = defs.get(&id) else { return 0 };
    let result = 1 + inst
        .args
        .iter()
        .filter_map(|arg| match arg {
            Operand::Value(id) => Some(depth(*id, defs, memo)),
            Operand::Imm(_) => None,
        })
        .max()
        .unwrap_or(0);
    memo.insert(id, result);
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn out_of_function_call_does_not_publish_a_prefix_as_the_whole_function() -> Result<()> {
        // Thumb BL to an external helper, followed by MOVS r0,#1; BX lr.
        // The raw machine CFG ends at BL and cannot measure the return path.
        let code = [0x00, 0xf0, 0x7e, 0xf8, 0x01, 0x20, 0x70, 0x47];
        let mut units = Windows::new();
        let pc = 0x0800_0000;
        lift_region(&mut units, Mode::Thumb, pc, &code)?;
        assert!(
            measure(
                "caller",
                Mode::Thumb,
                pc,
                &units,
                None,
                (code.len(), code.len()),
                false
            )
            .is_err()
        );
        Ok(())
    }

    #[test]
    fn residual_register_branch_is_not_a_complete_function() -> Result<()> {
        let pc = 0x0800_0000;
        let link = |halfwords: &[u16]| -> Result<Result<Function>> {
            let code: Vec<u8> = halfwords.iter().flat_map(|h| h.to_le_bytes()).collect();
            let mut units = Windows::new();
            lift_region(&mut units, Mode::Thumb, pc, &code)?;
            Ok(link_complete("case", Mode::Thumb, pc, &units))
        };
        // movs r0,#1; bx lr
        assert!(link(&[0x2001, 0x4770])?.is_ok());
        // push {lr}; movs r0,#1; pop {r1}; bx r1: return token restored from the stack.
        assert!(link(&[0xb500, 0x2001, 0xbc02, 0x4708])?.is_ok());
        // push {r4,lr}; cmp r0,#0; beq L; movs r0,#1; L: pop {r4}; pop {r1}; bx r1:
        // the saved LR slot holds on both paths into the return block.
        assert!(link(&[0xb510, 0x2800, 0xd000, 0x2001, 0xbc10, 0xbc02, 0x4708])?.is_ok());
        for case in [
            // movs r0,#1; bx r1: a register tail call, not a return.
            &[0x2001, 0x4708][..],
            // ldr r1,[r0]; bx r1: a loaded (table) target, not a stack return slot.
            &[0x6801, 0x4708],
            // ldr r1,[sp]; bx r1: an SP-relative slot that never held LR.
            &[0x9900, 0x4708],
            // push {lr}; str r0,[sp]; pop {r1}; bx r1: the saved LR slot was overwritten.
            &[0xb500, 0x9000, 0xbc02, 0x4708],
            // push {r4,lr}; cmp r0,#0; beq L; movs r0,#1; L: pop {r1,r4}; bx r1: the saved r4 slot.
            &[0xb510, 0x2800, 0xd000, 0x2001, 0xbc12, 0x4708],
        ] {
            let error = link(case)?.expect_err("register-targeted branch rejected").to_string();
            assert!(error.contains("register-targeted branch"), "{case:x?}: {error}");
        }
        Ok(())
    }

    #[test]
    fn stack_return_slot_must_still_hold_the_entry_return_address() -> Result<()> {
        let pc = 0x0800_0000;
        let link = |code: &[u8]| -> Result<Result<Function>> {
            let mut units = Windows::new();
            lift_region(&mut units, Mode::X86, pc, code)?;
            Ok(link_complete("case", Mode::X86, pc, &units))
        };
        // ret; push rbx; pop rbx; ret: the entry return slot is untouched.
        assert!(link(&[0xc3])?.is_ok());
        assert!(link(&[0x53, 0x5b, 0xc3])?.is_ok());
        // mov [rsp], rdi; ret: the return slot was overwritten before `ret`.
        let error = link(&[0x48, 0x89, 0x3c, 0x24, 0xc3])?.expect_err("overwritten return slot").to_string();
        assert!(error.contains("register-targeted branch"), "{error}");
        Ok(())
    }
}
