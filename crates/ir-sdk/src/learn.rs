//! Recover a bounded reset machine's persistent tuple and post-tick outputs.
use arch_common::{MachineTarget, ReturnAddress as AbiReturn, call::ReturnStorage};
use ir_core::{
    ast::{Access, Bits, BlockId, ContextId, Endian, Function, Op, Operand, RegId, Term, Width},
    provenance::{Address, Site},
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
pub use ir_sat::machine::learning::State;
use ir_sat::machine::{Domain, Location, ResetPolicy, TickReturn};
use ir_sat::machine::{
    Oracle, Tick,
    learning::{Basis, symbolic, tree},
};
use ir_workbench::evidence::learn::{
    Cell, InputDomain, Program, fits, key, mask, sign_extend_word,
};
pub use ir_workbench::evidence::learn::{CellSpec, Contract, Init, Input, Table, scaffold, wire};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};
mod image;
#[cfg(test)]
mod tests;
#[derive(Default)]
struct Setup {
    layout: Option<&'static ir_core::observation::ReplayLayout>,
    targets: BTreeMap<Address, u64>,
    tails: BTreeMap<Address, u64>,
    continuations: BTreeMap<(u64, BlockId), u64>,
    entry: Option<u64>,
    initial_data: Vec<(u64, Vec<u8>)>,
    protected_code: Vec<(u64, usize)>,
    registers: BTreeMap<RegId, u64>,
    lifted: bool,
}

fn overlaps_span(cell: Cell, end: u64, base: u64, data: &[u8]) -> bool {
    !data.is_empty() && base <= end && cell.address.saturating_sub(base) < data.len() as u64
}

fn overlaps_code(cell: Cell, end: u64, spans: &[(u64, usize)]) -> bool {
    spans
        .iter()
        .any(|&(base, len)| base <= end && cell.address.saturating_sub(base) < len as u64)
}

#[derive(Default)]
struct Host {
    observations: ir_eval::ObservationState,
    regs: BTreeMap<RegId, u64>,
    ram: BTreeMap<u64, u8>,
}
impl Host {
    fn set_cell(
        &mut self,
        (location, width): (Location, Width),
        value: u64,
        endian: Endian,
    ) -> Result<(), String> {
        fits(value, width)?;
        match location {
            Location::Ram(address) => self.store(
                Cell {
                    address,
                    width: width.bits(),
                },
                value,
                endian == Endian::Big,
            ),
            Location::Register(reg) => {
                let word = self.regs.entry(reg).or_default();
                *word = (*word & !mask(width)) | value;
                Ok(())
            }
        }
    }

    fn store(&mut self, c: Cell, v: u64, be: bool) -> Result<(), String> {
        c.end()?;
        if c.width < 64 && v >> c.width != 0 {
            return Err(format!("value {v:#x} exceeds {} bits", c.width));
        }
        for i in 0..c.width / 8 {
            let n = if be { c.width / 8 - 1 - i } else { i };
            self.ram
                .insert(c.address + u64::from(i), (v >> (n * 8)) as u8);
        }
        Ok(())
    }
}
struct Bus<'a> {
    host: &'a mut Host,
    immutable: &'a [(u64, Vec<u8>)],
    initial_data: &'a [(u64, Vec<u8>)],
    protected_code: &'a [(u64, usize)],
}
impl Bus<'_> {
    fn get_cell(
        &self,
        (location, width): (Location, Width),
        endian: Endian,
    ) -> Result<u64, String> {
        match location {
            Location::Ram(address) => self.read(
                Cell {
                    address,
                    width: width.bits(),
                },
                endian,
            ),
            Location::Register(reg) => {
                Ok(self.host.regs.get(&reg).copied().unwrap_or_default() & mask(width))
            }
        }
    }
    fn read(&self, c: Cell, endian: Endian) -> Result<u64, String> {
        c.end()?;
        let mut value = 0;
        for i in 0..c.width / 8 {
            let addr = c.address + u64::from(i);
            let mapped = |spans: &[(u64, Vec<u8>)]| {
                spans.iter().find_map(|(base, data)| {
                    data.get(usize::try_from(addr.checked_sub(*base)?).ok()?)
                        .copied()
                })
            };
            let byte = mapped(self.immutable)
                .or_else(|| self.host.ram.get(&addr).copied())
                .or_else(|| mapped(self.initial_data))
                .unwrap_or_default();
            let shift = 8 * if endian == Endian::Big {
                c.width / 8 - 1 - i
            } else {
                i
            };
            value |= u64::from(byte) << shift;
        }
        Ok(value)
    }
}
impl MachineEnv for Bus<'_> {
    fn observations(&mut self) -> Option<&mut ir_eval::ObservationState> {
        Some(&mut self.host.observations)
    }
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        let cell = |address: u64, a: Access| {
            if !address.is_multiple_of(a.align.into()) {
                return Err(format!("misaligned access at {address:#x}"));
            }
            let c = Cell {
                address,
                width: a.width.bits(),
            };
            c.end()?;
            Ok(c)
        };
        Ok(match e {
            Event::ReadReg(id, w) if w.bits() <= 64 => {
                Some(Bits::from_u64(w, *self.host.regs.get(&id).unwrap_or(&0)))
            }
            Event::WriteReg(id, v) if v.width().bits() <= 64 => {
                self.host.regs.insert(id, v.low_u64());
                None
            }
            Event::ReadMem(a, access) => {
                let c = cell(a, access)?;
                Some(Bits::from_u64(access.width, self.read(c, access.endian)?))
            }
            Event::WriteMem(a, access, v) => {
                let c = cell(a, access)?;
                let end = c.end()?;
                if overlaps_code(c, end, self.protected_code) {
                    return Err("write to decoded boot code".into());
                }
                if self
                    .immutable
                    .iter()
                    .any(|(b, d)| overlaps_span(c, end, *b, d))
                {
                    return Err("write to immutable range".into());
                }
                self.host
                    .store(c, v.low_u64(), access.endian == Endian::Big)?;
                None
            }
            Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadInput(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..)
            | Event::Trap(_)
            | Event::Barrier(_) => return Err(format!("unmodeled machine event {e:?}")),
        })
    }
}

/// Classify every store, not merely the stores recognized by frame recovery.
/// A stack reload used as a pointer is not itself a stack-relative address.
fn classify_at(f: &Function, c: &Contract, states: &[(Location, Width)]) -> Result<Helper, String> {
    use ir_analysis::frame;
    let mut conditional = false;
    let mut frame = None;
    for (n, b) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        for inst in &b.insts {
            if matches!(inst.op, Op::WriteReg(reg, _) if states.iter().any(|s| s.0 == Location::Register(reg)))
            {
                return Ok(Helper::Execute);
            }
            if inst.op.is_pure()
                || matches!(inst.op, Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_))
                || matches!((&inst.op, &b.term), (Op::Trap(r), Term::TrapExit(e))
                    if r == e && *r != ir_core::ast::TrapReason::Unimplemented)
            {
                continue;
            }
            let Op::WriteMem(access) = inst.op else {
                return Ok(Helper::Execute);
            };
            for &(location, width) in states {
                let Location::Ram(address) = location else {
                    continue;
                };
                // Even a local slot can alias state without a caller SP proof.
                let Operand::Imm(p) = &inst.args[0] else {
                    return Ok(Helper::Execute);
                };
                let store = Cell {
                    address: p.low_u64(),
                    width: access.width.bits(),
                };
                let state = Cell {
                    address,
                    width: width.bits(),
                };
                if p.width().bits() > 64 || state.overlaps(store) != Ok(false) {
                    return Ok(Helper::Execute);
                }
            }
        }
        match b.term {
            Term::TrapExit(ir_core::ast::TrapReason::Unimplemented) => return Ok(Helper::Execute),
            Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::TrapExit(_) => {}
            Term::IndirectJump { .. } => {
                let Some(abi) = c.abi.filter(|_| c.private_stack) else {
                    return Ok(Helper::Execute);
                };
                if frame.is_none() {
                    frame = Some(frame::recover(f, abi.frame())?);
                }
                if !frame
                    .as_ref()
                    .is_some_and(|fr| ir_workbench::claim::machine_return(fr, id))
                {
                    return Ok(Helper::Execute);
                }
                conditional = true;
            }
            Term::Call { .. } => return Ok(Helper::Execute),
        }
    }
    Ok(if conditional {
        Helper::Private
    } else {
        Helper::Disjoint
    })
}

#[cfg(test)]
fn classify(f: &Function, c: &Contract) -> Result<Helper, String> {
    classify_at(f, c, &c.resolve_states(c.abi, &c.reset_registers(c.abi)?)?)
}
#[derive(Clone, Copy)]
pub enum Helper {
    Execute,
    Disjoint,
    Private,
    Assumed,
}
struct Machine<'a> {
    contract: &'a Contract,
    program: &'a Program,
    exe: BTreeMap<u64, Executable<'a>>,
    registers: BTreeMap<RegId, u64>,
    return_address: TickReturn,
    result: RegId,
    states: Vec<(Location, Width)>,
    observe: Vec<(Location, Width)>,
    validity: Vec<ir_core::observation::StatusSlot>,
    cells: Vec<Location>,
    memory: Vec<(u64, Width, u64)>,
    calls: BTreeMap<(u64, BlockId), (u64, ContextId)>,
    setup: Setup,
    contexts: BTreeMap<u64, ContextId>,
    mode: BTreeMap<u64, Helper>,
    predicates: BTreeMap<(u64, BlockId), usize>,
    names: Vec<String>,
    axes: Vec<(Width, Domain)>,
}

// ABI entry alignment (SP + 8 is 16-byte aligned) and a canonical return PC
// distinct from the ordinary synthetic stack and any admitted function.
const STACK_SP: u64 = 0x7fff_ff00_fff8;
const STACK_RETURN: u64 = 0x7fff_ff00_0000;

struct StackFrame {
    entry: u64,
    after: u64,
    token: u64,
}

fn call_address(abi: Option<wire::Abi>, mut addr: Address) -> Address {
    if abi == Some(wire::Abi::O32) && u32::try_from(addr.pc).is_ok() {
        addr.pc = sign_extend_word(addr.pc);
    }
    addr
}

fn call_alias(abi: Option<wire::Abi>, addr: Address) -> Option<Address> {
    if abi != Some(wire::Abi::O32) {
        return None;
    }
    let signed = sign_extend_word(addr.pc);
    let unsigned = u64::from(addr.pc as u32);
    let alias = if addr.pc == unsigned {
        signed
    } else if addr.pc == signed {
        unsigned
    } else {
        return None;
    };
    (alias != addr.pc).then_some(Address { pc: alias, ..addr })
}

fn direct_target(context: &Operand, target: &Operand) -> Option<Address> {
    let (Operand::Imm(ctx), Operand::Imm(pc)) = (context, target) else {
        return None;
    };
    Some(Address {
        context: ContextId(ctx.low_u64() as u32),
        pc: pc.low_u64(),
    })
}
impl<'a> Machine<'a> {
    fn finite_axes(&self) -> Option<Vec<(String, Vec<u64>)>> {
        self.names
            .iter()
            .zip(&self.axes)
            .map(|(name, (_, d))| match d {
                Domain::Values(v) => Some((name.clone(), v.clone())),
                Domain::Range(..) => None,
            })
            .collect()
    }
    #[cfg(test)]
    fn new(c: &'a Contract, p: &'a Program) -> Result<Self, String> {
        Self::with_setup(c, p, Setup::default())
    }

    fn with_setup(c: &'a Contract, p: &'a Program, mut setup: Setup) -> Result<Self, String> {
        if c.private_stack && c.abi.is_none() {
            return Err("private_stack requires a known ABI".into());
        }
        let abi = c.abi.map(wire::Abi::frame);
        let link = c
            .link_register
            .as_ref()
            .map(|r| r.resolve(c.abi).map(RegId))
            .transpose()?;
        let result = c
            .result_register
            .as_ref()
            .map(|r| r.resolve(c.abi).map(RegId))
            .transpose()?
            .or_else(|| abi.and_then(|a| a.results.first().copied()))
            .ok_or("result_register or an ABI is required")?;
        let mut registers = c.reset_registers(c.abi)?;
        let states = c.resolve_states(c.abi, &registers)?;
        let observe = c.resolve_observe(c.abi, &registers)?;
        if setup.entry.is_none() {
            setup.entry = c.entry.as_ref().map(wire::Entry::address).transpose()?;
        }
        if setup.targets.is_empty() {
            // Supplied IR uses exact body and helper keys; image-backed
            // setups already bound their helpers before discovering bodies.
            for &pc in p.bodies.keys().chain(&c.assume_disjoint) {
                setup.targets.insert(
                    Address {
                        pc,
                        context: ContextId(0),
                    },
                    pc,
                );
            }
            if setup.entry.is_some() {
                setup.tails.extend(p.handlers.iter().map(|&pc| {
                    (
                        Address {
                            pc,
                            context: ContextId(0),
                        },
                        pc,
                    )
                }));
            }
        }
        let contexts: BTreeMap<_, _> = setup
            .targets
            .iter()
            .map(|(a, &pc)| (pc, a.context))
            .collect();
        if p.handlers.len() > 64
            || (setup.entry.is_none() && p.handlers.is_empty())
            || !setup
                .entry
                .iter()
                .chain(&p.handlers)
                .all(|pc| p.bodies.contains_key(pc))
        {
            return Err("provide an entry or 1 to 64 handlers; every selected address needs a function body".into());
        }
        let root = setup.entry.unwrap_or_else(|| p.handlers[0]);
        let context = contexts[&root];
        let return_address = match abi.map(|a| a.return_address) {
            Some(AbiReturn::Link { reg, .. } | AbiReturn::Interwork { reg }) if !setup.lifted => {
                TickReturn::SyntheticLink {
                    reg: link.unwrap_or(reg),
                    context,
                }
            }
            None | Some(AbiReturn::None) => TickReturn::SyntheticLink {
                reg: link.ok_or("link_register or a return ABI is required")?,
                context,
            },
            Some(
                AbiReturn::Stack { .. } | AbiReturn::Link { .. } | AbiReturn::Interwork { .. },
            ) => {
                let model = c.abi.ok_or("missing machine ABI")?;
                let image = match model {
                    wire::Abi::O32 => MachineTarget::MIPS_O32,
                    wire::Abi::Aapcs => MachineTarget::GBA,
                    wire::Abi::Sysv => MachineTarget::X86_SYSV,
                    wire::Abi::Win64 => MachineTarget::X86_WIN64,
                };
                let target = if setup.lifted {
                    image
                } else {
                    let profile = arch_common::TargetProfile::for_format(
                        image.profile().isa(),
                        arch_common::BinaryFormat::Raw,
                    )
                    .ok_or("invalid raw image")?;
                    MachineTarget::bind(profile, image.abi_id()).map_err(|e| e.to_string())?
                };
                let pc = target.pc(context, 0).map_err(|e| e.to_string())?;
                let boundary = target.return_boundary(pc).map_err(|e| e.to_string())?;
                match boundary.storage() {
                    ReturnStorage::Stack { endian, .. } => {
                        if link.is_some() {
                            return Err("link_register does not apply to a stack return ABI".into());
                        }
                        if c.big_endian != (endian == Endian::Big) {
                            return Err("contract endianness conflicts with stack ABI".into());
                        }
                    }
                    ReturnStorage::Link { reg } => {
                        if link.is_some_and(|r| r != reg) {
                            return Err("link_register conflicts with image ABI".into());
                        }
                    }
                }
                let reset = ResetPolicy {
                    sentinel: STACK_RETURN,
                    alignment: target.abi().entry_stack_congruence().modulus,
                };
                TickReturn::Machine { boundary, reset }
            }
        };
        let mut cells = Vec::new();
        let mut locations = Vec::new();
        let mut axes = Vec::new();
        let mut axis_names = Vec::new();
        let mut names = BTreeSet::new();
        for i in &c.inputs {
            if i.name.is_empty() || !names.insert(&i.name) || i.name.starts_with("call_ret@") {
                return Err("input names must be nonempty and unique; the call_ret@ prefix is reserved for helper results".into());
            }
            let cell = i.resolve(c.abi, &registers)?;
            let width = cell.1;
            let set = match i.domain(width)? {
                InputDomain::Values(values) => {
                    let mut values = values.to_vec();
                    values.sort_unstable();
                    values.dedup();
                    Domain::Values(values)
                }
                InputDomain::Range(lo, hi) => Domain::Range(lo, hi),
            };
            axes.push((width, set));
            axis_names.push(i.name.clone());
            cells.push(cell.0);
            locations.push(cell);
        }
        let mut memory = Vec::new();
        for i in &c.memory {
            let width = Width::new(i.width)
                .filter(|w| w.bits() <= 64)
                .ok_or("invalid reset width")?;
            fits(i.value, width)?;
            memory.push((i.address, width, i.value));
            locations.push((Location::Ram(i.address), width));
        }
        if let Some((sp, width, _, adjust, reset)) = return_address.stack() {
            let start = *registers.entry(sp).or_insert(STACK_SP);
            reset.after(start, adjust)?;
            if p.bodies.contains_key(&STACK_RETURN)
                || setup.targets.keys().any(|at| at.pc == STACK_RETURN)
                || p.immutable.iter().chain(&setup.initial_data).any(|(b, d)| {
                    overlaps_span(
                        Cell {
                            address: STACK_RETURN,
                            width: 8,
                        },
                        STACK_RETURN,
                        *b,
                        d,
                    )
                })
            {
                return Err("stack return sentinel overlaps the image or admitted code".into());
            }
            memory.push((start, width, reset.sentinel));
            locations.push((Location::Ram(start), width));
        }
        // Explicit reset bindings win over initial image data and default registers.
        setup.registers.append(&mut registers);
        let registers = std::mem::take(&mut setup.registers);
        let mut ram = Vec::<Cell>::new();
        let mut reg_cells = BTreeSet::new();
        for (loc, width) in states.iter().copied().chain(locations) {
            let address = match loc {
                Location::Ram(address) => address,
                Location::Register(reg) => {
                    if !reg_cells.insert(reg) {
                        return Err("overlapping register state or input cells".into());
                    }
                    continue;
                }
            };
            let cell = Cell {
                address,
                width: width.bits(),
            };
            let end = cell.end()?;
            for &prior in &ram {
                if cell.overlaps(prior)? {
                    return Err("overlapping reset, state, input or ABI return cells".into());
                }
            }
            if p.immutable
                .iter()
                .any(|(b, d)| overlaps_span(cell, end, *b, d))
            {
                return Err("declared mutable cell overlaps immutable bytes".into());
            }
            if overlaps_code(cell, end, &setup.protected_code) {
                return Err("declared mutable cell overlaps decoded boot code".into());
            }
            ram.push(cell);
        }
        return_address.validate_reset(
            &registers,
            &states,
            &cells,
            contexts[&root],
            &p.bodies,
            &setup.tails,
        )?;
        let exe = p
            .bodies
            .iter()
            .map(|(&pc, f)| Ok((pc, Executable::bind(f, setup.layout)?)))
            .collect::<Result<_, String>>()?;
        let mut mode = BTreeMap::new();
        let mut calls = BTreeMap::new();
        let result_is_state = states.iter().any(|s| s.0 == Location::Register(result));
        let mut predicates = BTreeMap::new();
        let mut dims = BTreeMap::new();
        let mut pending = p.handlers.clone();
        pending.extend(setup.entry);
        pending.extend(setup.tails.values().copied());
        let mut seen = BTreeSet::new();
        let mut open = BTreeSet::new();
        while let Some(pc) = pending.pop() {
            if !seen.insert(pc) {
                continue;
            }
            let f = &p.bodies[&pc];
            for (n, b) in f.blocks.iter().enumerate() {
                let Term::Call {
                    context, target, ..
                } = &b.term
                else {
                    continue;
                };
                let Some(addr) = direct_target(context, target) else {
                    open.insert(format!("indirect at {pc:#x} bb{n}"));
                    continue;
                };
                let Some(&dest) = setup.targets.get(&addr).or_else(|| {
                    call_alias(c.abi, addr).and_then(|alias| setup.targets.get(&alias))
                }) else {
                    open.insert(format!("{:#x}", key(c.abi, addr)));
                    continue;
                };
                let kind = if let Some(body) = p.bodies.get(&dest) {
                    if setup.lifted
                        || result_is_state
                        || !observe.is_empty()
                        || return_address.stack().is_some()
                    {
                        Helper::Execute
                    } else if let Some(&known) = mode.get(&dest) {
                        known
                    } else {
                        classify_at(body, c, &states)?
                    }
                } else if c.assume_disjoint.contains(&dest) {
                    if result_is_state {
                        return Err(
                            "an abstract helper result cannot overwrite the state register".into(),
                        );
                    }
                    if matches!(return_address.storage(), ReturnStorage::Stack { sp, .. } if sp == result)
                    {
                        return Err(
                            "an abstract helper result cannot overwrite the ABI stack pointer"
                                .into(),
                        );
                    }
                    Helper::Assumed
                } else {
                    open.insert(format!("{dest:#x}"));
                    continue;
                };
                calls.insert((pc, BlockId(n as u32)), (dest, addr.context));
                mode.insert(dest, kind);
                if matches!(kind, Helper::Execute) {
                    pending.push(dest);
                } else {
                    // Executed callees may read the result even if the caller never does.
                    let j = *dims.entry(dest).or_insert_with(|| {
                        let j = axes.len();
                        axis_names.push(format!("call_ret@{dest:#x}"));
                        axes.push((Width::B1, Domain::Values(vec![0, 1])));
                        j
                    });
                    predicates.insert((pc, BlockId(n as u32)), j);
                }
            }
        }
        if !open.is_empty() {
            return Err(format!(
                "open helpers: {}; supply bodies or explicitly assume_disjoint for direct targets",
                open.into_iter().collect::<Vec<_>>().join(", ")
            ));
        }
        Ok(Self {
            contract: c,
            program: p,
            registers,
            result,
            return_address,
            validity: states
                .iter()
                .chain(&observe)
                .filter_map(|&(location, _)| match location {
                    Location::Register(reg) => setup.layout.and_then(|layout| layout.slot(reg)),
                    Location::Ram(_) => None,
                })
                .collect(),
            states,
            observe,
            cells,
            memory,
            calls,
            setup,
            contexts,
            exe,
            mode,
            predicates,
            names: axis_names,
            axes,
        })
    }

    fn entry(&self, state: State) -> Result<u64, String> {
        self.setup
            .entry
            .or_else(|| match self.program.handlers.as_slice() {
                [only] if self.contract.table.is_none() => Some(*only),
                handlers => usize::try_from(state.cells()[0])
                    .ok()
                    .and_then(|i| handlers.get(i))
                    .copied(),
            })
            .ok_or_else(|| {
                format!(
                    "open state {state}: first cell must index one of {} handlers (zero-based)",
                    self.program.handlers.len()
                )
            })
    }

    fn endian(&self) -> Endian {
        if self.contract.big_endian {
            Endian::Big
        } else {
            Endian::Little
        }
    }

    fn context(&self, pc: u64) -> ContextId {
        self.contexts.get(&pc).copied().unwrap_or(ContextId(0))
    }

    fn stack_frame(
        &self,
        bus: &Bus<'_>,
        token: u64,
        parent: Option<&StackFrame>,
    ) -> Result<Option<StackFrame>, String> {
        let Some((sp, width, endian, adjust, reset)) = self.return_address.stack() else {
            return Ok(None);
        };
        let entry = bus.host.regs.get(&sp).copied().unwrap_or_default();
        let after = reset.after(entry, adjust)?;
        if parent.is_some_and(|p| after > p.entry || token == reset.sentinel)
            || bus.read(
                Cell {
                    address: entry,
                    width: width.bits(),
                },
                endian,
            )? != token
        {
            return Err("ABI stack slot does not hold a pushed continuation return PC".into());
        }
        Ok(Some(StackFrame {
            entry,
            after,
            token,
        }))
    }
    fn invoke(
        &self,
        (mut pc, stack): (u64, Option<StackFrame>),
        bus: &mut Bus<'_>,
        letter: &[u64],
        events: &mut Vec<String>,
        fuel: &mut usize,
        depth: usize,
    ) -> Result<(), String> {
        if depth > 6 {
            return Err(format!(
                "handler {pc:#x}: exceeded the limit of 6 nested calls in one tick"
            ));
        }
        let read_reg = |bus: &Bus<'_>, reg| bus.host.regs.get(&reg).copied().unwrap_or(0);
        let token = match self.return_address.storage() {
            ReturnStorage::Link { reg } => read_reg(bus, reg),
            ReturnStorage::Stack { .. } => stack.as_ref().ok_or("missing stack boundary")?.token,
        };
        let returned = self.return_address.target(token)?;
        let check_sp = |bus: &Bus<'_>, tail: bool| {
            if let (ReturnStorage::Stack { sp, .. }, Some(frame)) =
                (self.return_address.storage(), &stack)
                && read_reg(bus, sp) != if tail { frame.entry } else { frame.after }
            {
                return Err("ABI stack pointer mismatch at return or tail transfer".into());
            }
            Ok(())
        };
        let mut m = self.exe[&pc].start(&[])?;
        loop {
            *fuel = fuel
                .checked_sub(1)
                .ok_or_else(|| format!("handler {pc:#x}: machine tick exceeded 10000 IR steps"))?;
            let site = m.site().ok_or("stopped before return")?;
            match m.step(bus)? {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Return(_)) => return check_sp(bus, false),
                Step::Exit(Exit::IndirectJump(addr)) if addr == returned => {
                    if self.setup.tails.contains_key(&addr) {
                        return Err("return token collides with admitted handler".into());
                    }
                    return check_sp(bus, false);
                }
                Step::Exit(Exit::IndirectJump(addr)) if self.setup.tails.contains_key(&addr) => {
                    check_sp(bus, true)?;
                    pc = self.setup.tails[&addr];
                    m = self.exe[&pc].start(&[])?;
                }
                Step::Exit(Exit::Call(_)) => {
                    let Site::Term(at) = site else {
                        return Err("non-terminator call".into());
                    };
                    let &(dest, _) = self.calls.get(&(pc, at)).ok_or("unclassified helper")?;
                    let callee_stack = if self.return_address.stack().is_some() {
                        let resume = *self
                            .setup
                            .continuations
                            .get(&(pc, at))
                            .ok_or("stack call requires continuation PC provenance")?;
                        self.stack_frame(bus, resume, stack.as_ref())?
                    } else {
                        None
                    };
                    events.push(format!("call {dest:#x}"));
                    match self.mode.get(&dest).ok_or("unclassified helper")? {
                        Helper::Execute => {
                            self.invoke((dest, callee_stack), bus, letter, events, fuel, depth + 1)?
                        }
                        Helper::Disjoint | Helper::Private | Helper::Assumed => {
                            if let (ReturnStorage::Stack { sp, .. }, Some(frame)) =
                                (self.return_address.storage(), callee_stack)
                            {
                                bus.host.regs.insert(sp, frame.after);
                            }
                            bus.host
                                .regs
                                .insert(self.result, letter[self.predicates[&(pc, at)]]);
                        }
                    }
                }
                Step::Exit(other @ (Exit::IndirectJump(_) | Exit::Trap(_))) => {
                    return Err(format!("open handler {pc:#x} transfer: {other:?}"));
                }
            }
        }
    }
    fn step(&self, state: State, letter: &[u64]) -> Result<tree::Observation, String> {
        let pc = self.entry(state)?;
        let endian = self.endian();
        let mut host = Host {
            regs: self.registers.clone(),
            ..Default::default()
        };
        for &(addr, width, value) in &self.memory {
            host.set_cell((Location::Ram(addr), width), value, endian)?;
        }
        for ((&loc, &(width, _)), &v) in self.cells.iter().zip(&self.axes).zip(letter) {
            host.set_cell((loc, width), v, endian)?;
        }
        for (&cell, &value) in self.states.iter().zip(state.cells()) {
            host.set_cell(cell, value, endian)?;
        }
        let mut emits = Vec::new();
        let mut bus = Bus {
            host: &mut host,
            immutable: &self.program.immutable,
            initial_data: &self.setup.initial_data,
            protected_code: &self.setup.protected_code,
        };
        let stack = self.stack_frame(&bus, STACK_RETURN, None)?;
        self.invoke((pc, stack), &mut bus, letter, &mut emits, &mut 10000, 0)?;
        if self
            .validity
            .iter()
            .any(|&slot| !bus.host.observations.valid(slot))
        {
            return Err("undefined architectural state at tick return".into());
        }
        let mut next = state;
        for (slot, &cell) in next.cells_mut().iter_mut().zip(&self.states) {
            *slot = bus.get_cell(cell, endian)?;
        }
        let observed = self
            .observe
            .iter()
            .map(|&cell| bus.get_cell(cell, endian))
            .collect::<Result<_, _>>()?;
        Ok(tree::Observation {
            next,
            observed,
            emits,
        })
    }
}

fn basis(c: &Contract, axes: &[(Width, Domain)]) -> Basis {
    let widths = axes.iter().map(|(width, _)| *width).collect::<Vec<_>>();
    Basis {
        initial: c.initial,
        max_states: c.state_limit(),
        observations: c.observe.as_ref().map_or(0, Vec::len),
        max_refinements: c.refinement_limit(&widths),
    }
}
fn symbolic_model(m: &Machine<'_>) -> Result<symbolic::Learned, String> {
    let abstract_calls = m
        .mode
        .iter()
        .filter_map(|(&pc, k)| (!matches!(k, Helper::Execute)).then_some(pc))
        .collect();
    let alphabet = symbolic::Alphabet {
        axes: &m.axes,
        names: &m.names,
    };
    symbolic::learn(
        basis(m.contract, &m.axes),
        alphabet,
        |state| {
            let entry = m.entry(state)?;
            Oracle::encode(&Tick {
                entry,
                bodies: &m.program.bodies,
                abstract_calls: &abstract_calls,
                results: &m.predicates,
                return_address: m.return_address,
                entry_context: m.context(entry),
                calls: &m.calls,
                continuations: &m.setup.continuations,
                tails: &m.setup.tails,
                result: m.result,
                registers: &m.registers,
                states: &m.states,
                observe: &m.observe,
                layout: m.setup.layout,
                initial_state: state.cells(),
                endian: m.endian(),
                memory: &m.memory,
                cells: &m.cells,
                initial_data: &m.setup.initial_data,
                axes: &m.axes,
                immutable: &m.program.immutable,
                protected_code: &m.setup.protected_code,
            })
            .map_err(|e| format!("state {state} handler {entry:#x}: {e}"))
        },
        |s, l| m.step(s, l),
    )
}
/// A finite alphabet is exhaustive only over its explicitly enumerated letters.
/// A symbolic result covers the declared ranges, not arbitrary firmware executions.
pub enum Model {
    Finite {
        axes: Vec<(String, Vec<u64>)>,
        tree: tree::ResultTree,
    },
    Symbolic {
        axis_order: Vec<String>,
        tree: symbolic::Learned,
    },
}
/// Checked concrete access-word replays and their proved, reset-scoped model.
pub struct Learned {
    contract: Contract,
    helpers: BTreeMap<u64, Helper>,
    model: Model,
}
impl Learned {
    pub fn contract(&self) -> &Contract {
        &self.contract
    }
    pub fn model(&self) -> &Model {
        &self.model
    }
    pub fn helpers(&self) -> &BTreeMap<u64, Helper> {
        &self.helpers
    }
}
fn train(m: &Machine<'_>) -> Result<Model, String> {
    match m.finite_axes() {
        Some(axes) => Ok(Model::Finite {
            tree: tree::learn(basis(m.contract, &m.axes), &axes, |s, l| m.step(s, l))?,
            axes,
        }),
        None => Ok(Model::Symbolic {
            tree: symbolic_model(m)?,
            axis_order: m.names.clone(),
        }),
    }
}
fn replay(contract: Contract, program: Program, setup: Setup) -> Result<Learned, String> {
    let m = Machine::with_setup(&contract, &program, setup)?;
    let model = train(&m)?;
    let helpers = m.mode;
    Ok(Learned {
        contract,
        helpers,
        model,
    })
}
/// Load a reset contract as data. Relative body paths are resolved only by `from_file`.
pub fn read_contract(path: &Path) -> Result<Contract, String> {
    let bytes =
        ir_core::io::read_file(path, 1 << 20).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))
}
pub fn from_file(path: &Path) -> Result<Learned, String> {
    let c = read_contract(path)?;
    let mut bodies = BTreeMap::new();
    for (&pc, file) in &c.bodies {
        let path = path.parent().unwrap_or(Path::new(".")).join(file);
        bodies.insert(pc, crate::standalone::load(&path)?.0);
    }
    from_ir(c, bodies)
}
pub fn from_ir(contract: Contract, bodies: BTreeMap<u64, Function>) -> Result<Learned, String> {
    if contract.table.is_some() {
        return Err("a handler table requires an admitted image".into());
    }
    let p = Program {
        handlers: contract.handlers.clone(),
        bodies,
        ..Default::default()
    };
    replay(contract, p, Setup::default())
}
#[derive(Default)]
pub struct ImageOptions<'a> {
    pub project: Option<&'a Path>,
    pub mxcsr: crate::MxcsrPolicy,
    pub include_initial_data: bool,
}
/// Image bytes are never selected by a path in the reset document.
pub fn from_image(
    image: &ir_image::AdmittedImage,
    mut contract: Contract,
    options: ImageOptions<'_>,
) -> Result<Learned, String> {
    let mxcsr = matches!(options.mxcsr, crate::MxcsrPolicy::DefaultControlsAtOpSites);
    let (program, setup) = if let Some(dir) = options.project {
        if mxcsr
            || options.include_initial_data
            || !contract.handlers.is_empty()
            || !contract.bodies.is_empty()
            || contract.entry.is_some()
        {
            return Err("a project table cannot be combined with explicit handlers, entry, bodies or initial-data overrides".into());
        }
        if !contract.big_endian || contract.abi.is_some_and(|abi| abi != wire::Abi::O32) {
            return Err("N64 project table requires big_endian and O32 ABI".into());
        }
        contract.abi = Some(wire::Abi::O32);
        let mut setup = Setup {
            lifted: true,
            ..Default::default()
        };
        image::bind_coordinates(&mut contract, &arch_common::abi::O32, &mut setup)?;
        let table = contract
            .table
            .as_ref()
            .ok_or("an N64 project requires a table address and count")?;
        let project = ir_workbench::evidence::learn::from_project(
            image,
            dir,
            table,
            &contract.assume_disjoint,
        )?;
        image::protect_boot_code(&mut setup, project.decoded);
        let p = project.program;
        setup.targets.extend(p.bodies.keys().map(|&pc| {
            (
                Address {
                    pc,
                    context: arch_common::registers::mips::MIPS,
                },
                pc,
            )
        }));
        (p, setup)
    } else {
        if matches!(
            image.bytes(),
            ir_image::ImageBytes::Gba { symbols: None, .. }
        ) {
            return Err("learning requires matched cartridge symbols".into());
        }
        image::lift(image, &mut contract, mxcsr, options.include_initial_data)?
    };
    replay(contract, program, setup)
}

fn state_value(s: &State) -> Value {
    if s.tuple_len() == 0 {
        json!(s.cells()[0])
    } else {
        json!(s.cells())
    }
}
fn observation_value(o: &tree::Observation) -> Value {
    let mut v = json!({"next":state_value(&o.next),"emits":o.emits});
    if !o.observed.is_empty() {
        v["observed"] = json!(o.observed);
    }
    v
}
fn model_value(model: &Model) -> Value {
    match model {
        Model::Finite { axes, tree } => {
            let rows:Vec<_>=tree.transitions.iter().map(|r|json!({"state":state_value(&r.state),"guard":r.guard,"output":observation_value(&r.output)})).collect();
            json!({"format":"custom-ir-machine-v1", "scope":"Finite reset alphabet only; only state cells persist. SAT equivalence against enumerated ir-eval transitions, including calls and post-tick observations. Not unrestricted firmware equivalence.","axes":axes,"machine":{"states":tree.states.iter().map(state_value).collect::<Vec<_>>(),"transitions":rows,"membership_queries":tree.membership_queries,"equivalence_queries":tree.equivalence_queries,"replayed_counterexamples":tree.replayed_counterexamples}})
        }
        Model::Symbolic { axis_order, tree } => {
            let rows:Vec<_>=tree.transitions.iter().map(|r|{
            let guard:Vec<_>=r.guard.iter().map(|g|{let mut term=json!({"input":axis_order[g.axis],"operator":g.operator,"value":g.value,"signed":g.signed}); if let Some(mask)=g.mask {term["mask"]=json!(mask);} term}).collect();
            json!({"state":state_value(&r.state),"guard":guard,"output":observation_value(&r.output)})
        }).collect();
            let replays:Vec<_>=tree.replayed_counterexamples.iter().map(|r|json!({"state":state_value(&r.state),"word":r.word,"observed":observation_value(&r.observed),"hypothesis":observation_value(&r.hypothesis)})).collect();
            json!({"format":"custom-ir-machine-v2","scope":"Proved only under the declared reset and helper assumptions; ordered calls and post-tick observations are observable. Not unrestricted firmware equivalence.", "equivalence":"unsat-lifted-ir","axis_order":axis_order,"machine":{"states":tree.states.iter().map(state_value).collect::<Vec<_>>(),"transitions":rows,"membership_queries":tree.membership_queries,"equivalence_queries":tree.equivalence_queries,"replayed_counterexamples":replays}})
        }
    }
}
impl Learned {
    /// Presentation only. This projection has no evidence-import path.
    pub fn report(&self) -> Value {
        let mut report = model_value(&self.model);
        let m = &self.helpers;
        let helpers: BTreeMap<_, _> = m
            .iter()
            .map(|(pc, k)| {
                (
                    format!("{pc:#x}"),
                    match k {
                        Helper::Execute => "execute body (possible state writer)",
                        Helper::Disjoint => "proved state-disjoint leaf",
                        Helper::Private => "contract-proved state-disjoint leaf (ABI return)",
                        Helper::Assumed => "assumed state-disjoint (explicit contract)",
                    },
                )
            })
            .collect();
        report["contract"] = json!(self.contract);
        report["helpers"] = json!(helpers);
        report
    }
}
