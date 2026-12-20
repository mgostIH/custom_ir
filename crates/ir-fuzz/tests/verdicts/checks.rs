//! Sampled falsification of check proofs, independent replay of their witnesses,
//! and a may-effects coverage check over concrete execution traces.

use std::{borrow::Cow, cmp::Ordering, collections::{BTreeMap, BTreeSet}};

use arch_common::abi::AAPCS;
use ir_analysis::{
    effects::{self, Effects, MemoryRegion, RegionBase},
    stride::AddressArithmetic,
    view::PreparedFunction,
};
use ir_core::{
    ast::{Access, Bits, BlockId, ContextId, Endian, Function, Op, Operand, RegId, Term, TrapReason, Width},
    provenance::{Address, Site},
};
use ir_eval::{Event, Executable, Exit, Machine, MachineEnv, Step, trace::Request};
use ir_fuzz::{Case, FAST_BASE, Input, SLOW_BASE, Shape, generate, input_word};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    check::{self, Cmp, Rhs, Scope, Witness},
    dep, path::Limits, sink, symabs,
};

#[path = "controls.rs"]
mod controls;
#[path = "interprocedural.rs"]
mod interprocedural;

use super::{DEEP_SEED, EVAL_FUEL, MAX_CALLS, env_number, peripheral};

const ROOT: Address = Address { context: ContextId(0), pc: 0 };

#[derive(Clone, Debug, Default)]
struct Entry {
    args: Vec<Bits>,
    regs: BTreeMap<RegId, Bits>,
    ram: BTreeMap<u64, u8>,
}

impl From<&Input> for Entry {
    fn from(input: &Input) -> Self {
        let ram = [(FAST_BASE, &input.fast), (SLOW_BASE, &input.slow)].into_iter()
            .flat_map(|(base, bytes)| bytes.iter().enumerate().map(move |(i, &b)| (base + i as u64, b)))
            .collect();
        Self { args: input.args.clone(), regs: input.registers.clone(), ram }
    }
}

impl From<&Witness> for Entry {
    fn from(witness: &Witness) -> Self {
        Self { args: witness.params.clone(), regs: witness.registers.clone(), ram: witness.memory.clone() }
    }
}

struct Host<'a> {
    state: Entry,
    /// A witness uses site-indexed replies (unlisted input reads may return zero).
    /// Ordinary sampled runs use an ordered input stream without solver help.
    replies: Option<BTreeMap<(BlockId, usize), &'a check::InputReply>>,
    site: Site,
    input_index: u64,
    peripheral_index: usize,
    effects: Vec<(Site, Effect)>,
}

#[derive(Debug)]
enum Effect {
    Request(Request),
    Call(Address),
    /// The word a completed read returned: the base of loaded-pointer regions.
    Loaded(Load),
}

/// One completed load, with the result of its instruction's ARM word rotation
/// if that also executed. The rotation is not a second load in a pointer chain.
#[derive(Clone, Copy, Debug)]
struct Load {
    address: u64,
    width: Width,
    raw: u64,
    rotated: Option<u64>,
}

impl Load {
    fn new(address: u64, width: Width, raw: u64) -> Self {
        Self { address, width, raw, rotated: None }
    }
}

impl Host<'_> {
    fn memory(&mut self, address: u64, access: Access, value: Option<&Bits>) -> Result<Option<Bits>, String> {
        let size = usize::from(access.width.bits() / 8);
        if !address.is_multiple_of(u64::from(access.align)) || address.checked_add((size - 1) as u64).is_none() {
            return Err(format!("memory fault at {address:#x}"));
        }
        if let Some(value) = value {
            let mut bytes = value.to_le_bytes();
            if access.endian == Endian::Big { bytes.reverse(); }
            for (i, byte) in bytes.into_iter().enumerate() {
                self.state.ram.insert(address + i as u64, byte);
            }
            return Ok(None);
        }
        // Flat, initially zero-filled outside the chosen bytes. Only IR alignment
        // and the physical u64 span can fault; no hidden RAM mapping promise.
        let bytes: Vec<_> = (0..size).map(|i| self.state.ram.get(&(address + i as u64)).copied().unwrap_or(0)).collect();
        Ok(Some(match access.endian {
            Endian::Little => Bits::from_le_bytes(access.width, &bytes),
            Endian::Big => Bits::from_be_bytes(access.width, &bytes),
        }))
    }
}

impl MachineEnv for Host<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        // Record even the attempt when the host rejects a faulting access.
        self.effects.push((self.site, Effect::Request(event.into())));
        let zero = |width| Bits::from_u64(width, 0);
        Ok(match event {
            Event::ReadReg(reg, width) => {
                let value = self.state.regs.get(&reg).cloned().unwrap_or_else(|| zero(width));
                if value.width() != width { return Err(format!("wrong width for register {reg:?}")); }
                Some(value)
            }
            Event::WriteReg(reg, value) => { self.state.regs.insert(reg, value.clone()); None }
            Event::ReadMem(addr, access) => {
                let value = self.memory(addr, access, None)?;
                if let Some(bits) = value.as_ref().filter(|bits| bits.width().bits() <= 64) {
                    self.effects.push((self.site, Effect::Loaded(Load::new(addr, access.width, bits.low_u64()))));
                }
                value
            }
            Event::WriteMem(addr, access, value) => self.memory(addr, access, Some(value))?,
            Event::ReadInput(source, width) => {
                let value = if let Some(replies) = &self.replies {
                    let Site::Inst(block, index) = self.site else { return Err("input callback outside instruction".into()); };
                    if let Some(reply) = replies.get(&(block, index)) {
                        if reply.source != source || reply.value.width() != width {
                            return Err(format!("reply {reply:?} disagrees with request ({source}, {width})"));
                        }
                        reply.value.clone()
                    } else { zero(width) }
                } else { input_word(self.input_index, source, width) };
                self.input_index += 1;
                Some(value)
            }
            Event::Trap(_) => None,
            Event::DeviceRead(..) | Event::DeviceWrite(..) | Event::Barrier(_) => {
                let reply = peripheral(&mut self.state.regs, self.peripheral_index, event);
                self.peripheral_index += 1;
                reply
            }
        })
    }
}

/// The query/sink observations occur immediately before the indicated operation
/// but are retained only if that operation actually executes without error.
type Points = BTreeMap<Site, Vec<Operand>>;

#[derive(Debug, Default)]
struct Trace {
    seen: BTreeMap<Site, Vec<Vec<Bits>>>,
    effects: Vec<(Site, Effect)>,
    fault: Option<(Site, String)>,
    returned: bool,
}

impl Trace {
    fn at(&self, site: Site) -> &[Vec<Bits>] {
        self.seen.get(&site).map_or(&[], Vec::as_slice)
    }
}

fn operand(machine: &Machine<'_>, value: &Operand) -> Result<Bits, String> {
    match value {
        Operand::Imm(bits) => Ok(bits.clone()),
        Operand::Value(id) => machine.value(*id).cloned().ok_or_else(|| format!("missing concrete value {id:?}")),
    }
}

fn execute(exe: &Executable<'_>, entry: Entry, points: &Points, witness: Option<&Witness>) -> Result<Trace, String> {
    let mut machine = exe.start(&entry.args)?;
    let replies = witness.map(|w| {
        let map: BTreeMap<_, _> = w.inputs.iter().map(|reply| (reply.site, reply)).collect();
        if map.len() != w.inputs.len() { return Err("duplicate reply site in witness"); }
        Ok(map)
    }).transpose()?;
    let mut host = Host { state: entry, replies, site: Site::Term(BlockId(0)), input_index: 0, peripheral_index: 0, effects: Vec::new() };
    let mut trace = Trace::default();
    let mut calls = 0;
    for _ in 0..EVAL_FUEL {
        let site = machine.site().ok_or("unexpected stopped machine")?;
        host.site = site;
        let values = points.get(&site).map(|ops| ops.iter().map(|op| operand(&machine, op)).collect::<Result<Vec<_>, _>>()).transpose()?;
        let step = match machine.step(&mut host) {
            Ok(step) => step,
            Err(error) => { trace.fault = Some((site, error)); break; }
        };
        let observed = values.is_some();
        if let Some(values) = values { trace.seen.entry(site).or_default().push(values); }
        match step {
            Step::Exit(Exit::Call(address)) => {
                host.effects.push((site, Effect::Call(address)));
                if witness.is_some() { break; }
                calls += 1;
                if calls > MAX_CALLS { return Err("generated case exhausted call budget".into()); }
                host.state.regs.insert(RegId(0), Bits::from_u64(Width::B32, address.pc ^ calls as u64));
                host.state.regs.insert(RegId(1), Bits::from_u64(Width::B8, calls as u64 * 0x35));
            }
            Step::Exit(Exit::Trap(reason)) => {
                if matches!(site, Site::Term(_)) { host.effects.push((site, Effect::Request(Request::Trap(reason)))); }
                break;
            }
            Step::Exit(Exit::Return(_)) => { trace.returned = true; break; }
            Step::Exit(_) => break,
            Step::Advanced(_) => {}
        }
        if witness.is_some() && observed { break; }
    }
    if witness.is_none() && trace.fault.is_none() && machine.site().is_some() {
        return Err("generated run exhausted execution fuel".into());
    }
    trace.effects = host.effects;
    Ok(trace)
}

fn replay(exe: &Executable<'_>, site: Site, ops: &[Operand], witness: &Witness) -> Result<Vec<Bits>, String> {
    let trace = execute(exe, witness.into(), &BTreeMap::from([(site, ops.to_vec())]), Some(witness))?;
    let [values] = trace.at(site) else { return Err(format!("witness did not execute {site:?}; fault={:?}", trace.fault)); };
    if matches!(site, Site::Inst(..)) && !trace.effects.iter().any(|(s, _)| *s == site) {
        return Err(format!("witness never observed the sink event at {site:?}"));
    }
    if values != &witness.values { return Err(format!("witness values {:?}, executed {values:?}", witness.values)); }
    Ok(values.clone())
}

fn unsigned(left: &Bits, right: &Bits) -> Ordering {
    left.to_le_bytes().iter().rev().cmp(right.to_le_bytes().iter().rev())
}

fn compare(cmp: Cmp, left: &Bits, right: &Bits) -> bool {
    let sign = |bits: &Bits| {
        bits.to_le_bytes().last().expect("a bitvector has nonzero width") >> ((bits.width().bits() - 1) % 8) != 0
    };
    let u = unsigned(left, right);
    let s = sign(right).cmp(&sign(left)).then(u);
    match cmp {
        Cmp::Eq => u.is_eq(), Cmp::Ne => u.is_ne(),
        Cmp::Ult => u.is_lt(), Cmp::Ule => u.is_le(), Cmp::Ugt => u.is_gt(), Cmp::Uge => u.is_ge(),
        Cmp::Slt => s.is_lt(), Cmp::Sle => s.is_le(), Cmp::Sgt => s.is_gt(), Cmp::Sge => s.is_ge(),
    }
}

fn check_reach(exe: &Executable<'_>, site: Site, concrete: &[&Vec<Bits>], verdict: &check::Verdict) -> Result<&'static str, String> {
    match verdict {
        check::Verdict::Witnessed(w) => { replay(exe, site, &[], w)?; Ok("witness") }
        check::Verdict::Proved if concrete.is_empty() => Ok("unreachable"),
        check::Verdict::Proved => Err(format!("reachable {site:?} declared unreachable")),
        check::Verdict::Unknown(_) => Ok("unknown"),
    }
}

/// Assert against a second operand (including immediates), or a numeric constant.
/// The CLI's constant form records only its LHS in the counterexample.
struct Assertion<'a> {
    cmp: Cmp,
    rhs: &'a Operand,
    constant: bool,
}

impl Assertion<'_> {
    fn rhs_bits<'a>(&'a self, observed: &'a [Bits]) -> &'a Bits {
        if self.constant {
            let Operand::Imm(bits) = self.rhs else { unreachable!("assertion constant") };
            bits
        } else { &observed[1] }
    }

    fn counterexample(&self, exe: &Executable<'_>, site: Site, lhs: &Operand, w: &Witness) -> Result<&'static str,String> {
        let mut ops = vec![lhs.clone()];
        if !self.constant { ops.push(self.rhs.clone()); }
        let actual = replay(exe, site, &ops, w)?;
        if compare(self.cmp,&actual[0],self.rhs_bits(&actual)) { return Err(format!("counterexample satisfies assertion: {actual:?}")); }
        Ok("witness")
    }

    fn validate(
        &self, exe: &Executable<'_>, site: Site, lhs: &Operand, concrete: &[&Vec<Bits>], verdict: &check::Verdict,
    ) -> Result<&'static str, String> {
        let holds = |v: &[Bits]| compare(self.cmp, &v[0], self.rhs_bits(v));
        match verdict {
            check::Verdict::Witnessed(w) => self.counterexample(exe,site,lhs,w),
            check::Verdict::Proved if concrete.iter().all(|v| holds(v)) => Ok("proved"),
            check::Verdict::Proved => Err(format!("assertion proved despite sampled violation at {site:?}: {concrete:?}")),
            check::Verdict::Unknown(_) => Ok("unknown"),
        }
    }
}

fn check_bounds(
    scope: &Scope<'_, '_>, exe: &Executable<'_>, at: BlockId, op: &Operand, concrete: &[&Vec<Bits>], report: &symabs::Report,
) -> Result<&'static str, String> {
    if (report.status == symabs::Status::Unreachable) != report.outer.is_none() {
        return Err(format!("bounds disagree with their reachability status: {report:?}"));
    }
    if report.status == symabs::Status::OuterOnly && (report.projection_exact || !report.witnesses.is_empty()) {
        return Err(format!("outer-only bounds claim exactness or concrete witnesses: {report:?}"));
    }
    for values in concrete {
        let value = &values[0];
        let word = value.low_u64();
        let outer = report.outer.filter(|outer| outer.width() == value.width())
            .ok_or_else(|| format!("bounds miss concrete value {value} at {at:?}: {report:?}"))?;
        if let Some((zero, one)) = outer.known_bits()
            && (word & zero != 0 || word & one != one)
        {
            return Err(format!("known bits exclude concrete value {value} at {at:?}: {report:?}"));
        }
        if !outer.contains(word) {
            return Err(format!("bounds exclude concrete value {value} at {at:?}: {report:?}"));
        }
    }
    for &value in &report.witnesses {
        // Bounds publish scalar witnesses rather than states. Independently ask
        // for an entry assignment reaching each scalar, then replay it ourselves.
        let outer = report.outer.filter(|outer| outer.contains(value)).ok_or_else(|| format!("bounds exclude their own witness {value}: {report:?}"))?;
        let rhs = Operand::Imm(Bits::from_u64(outer.width(), value));
        let verdict = check::assert(scope, at, op, Cmp::Ne, Rhs::constant(value))?;
        let assertion = Assertion { cmp: Cmp::Ne, rhs: &rhs, constant: true };
        match assertion.validate(exe, Site::Term(at), op, &[], &verdict)? {
            "witness" => {}
            "unknown" if matches!(verdict, check::Verdict::Unknown(ir_sat::path::Unknown::Budget(_))) => {}
            _ => return Err(format!("could not reproduce bounds witness {value} at {at:?}: {verdict:?}")),
        }
    }
    Ok(match (report.status, report.witnesses.is_empty()) {
        (symabs::Status::Unreachable, _) => "unreachable",
        (symabs::Status::NotProjected, _) => "not-projected",
        (_, false) => "witness",
        (symabs::Status::OuterOnly, true) => "inductive outer-only",
        (symabs::Status::Complete, true) => "proved",
        _ => "outer-only",
    })
}

#[derive(Clone, Copy)]
enum Vary {
    Param(usize, u16),
    Register(RegId, u16),
    Byte(u64),
}

impl Vary {
    fn query(self, f: &Function) -> dep::Input {
        match self {
            Self::Param(i, bit) => dep::Input::Parameter(f.params[i].id, Some((bit, 1))),
            Self::Register(reg, bit) => dep::Input::Register(reg, Some((bit, 1))),
            Self::Byte(address) => dep::Input::Memory { address, bytes: 1 },
        }
    }

    fn flip(self, entry: &mut Entry) -> Result<(), String> {
        let flip = |bits: &mut Bits, bit: u16| {
            let mut bytes = bits.to_le_bytes();
            bytes[usize::from(bit / 8)] ^= 1 << (bit % 8);
            *bits = Bits::from_le_bytes(bits.width(), &bytes);
        };
        match self {
            Self::Param(i, bit) => flip(&mut entry.args[i], bit),
            Self::Register(reg, bit) => flip(entry.regs.get_mut(&reg).ok_or("selected register missing")?, bit),
            Self::Byte(address) => *entry.ram.entry(address).or_default() ^= 0xff,
        }
        Ok(())
    }

    fn only_varies(self, first: &Witness, second: &Witness) -> Result<bool, String> {
        let mut a = Entry::from(first);
        let mut b = Entry::from(second);
        match self {
            Self::Byte(address) => {
                if a.ram.remove(&address).unwrap_or(0) == b.ram.remove(&address).unwrap_or(0) { return Ok(false); }
            }
            Self::Param(..) | Self::Register(..) => self.flip(&mut a)?,
        }
        Ok(a.args == b.args && a.regs == b.regs && a.ram == b.ram && first.inputs == second.inputs)
    }
}

fn check_dep(
    exe: &Executable<'_>, at: Site, output: &Operand, vary: Vary, pairs: &[(Trace, Trace)], verdict: &dep::Verdict,
) -> Result<&'static str, String> {
    match verdict {
        dep::Verdict::ValueDependent { first, second } => {
            if !vary.only_varies(first, second)? { return Err("dependence witnesses do not vary only the selected entry input".into()); }
            let ops = std::slice::from_ref(output);
            let a = replay(exe, at, ops, first)?;
            let b = replay(exe, at, ops, second)?;
            if a == b { return Err("dependence witnesses agree on the output".into()); }
            Ok("witness")
        }
        dep::Verdict::ExecutionDependent { reaches, exits } => {
            if !vary.only_varies(reaches, exits)? { return Err("dependence witnesses do not vary only the selected entry input".into()); }
            replay(exe, at, std::slice::from_ref(output), reaches)?;
            let points = BTreeMap::from([(at, vec![output.clone()])]);
            let trace = execute(exe, Entry::from(exits.candidate()), &points, Some(exits.as_ref()))?;
            if !trace.returned || !trace.at(at).is_empty() || !exits.values.is_empty() {
                return Err("execution dependence witness did not return without visiting the observation".into());
            }
            Ok("witness")
        }
        dep::Verdict::Unreachable => {
            if pairs.iter().any(|(a, b)| !a.at(at).is_empty() || !b.at(at).is_empty()) {
                return Err(format!("dependence observation falsely called unreachable at {at:?}"));
            }
            Ok("unreachable")
        }
        dep::Verdict::Independent | dep::Verdict::UnreadRegister => {
            // If either run visits the site repeatedly, compare all observations
            // across the two executions, not a zip of equal iteration counts.
            for (a, b) in pairs {
                if (a.at(at).is_empty() && a.returned && !b.at(at).is_empty())
                    || (b.at(at).is_empty() && b.returned && !a.at(at).is_empty())
                {
                    return Err(format!("execution independence refuted by paired executions at {at:?}"));
                }
                if a.at(at).iter().any(|x| b.at(at).iter().any(|y| x[0] != y[0])) {
                    return Err(format!("independence refuted by paired executions at {at:?}"));
                }
            }
            Ok("proved")
        }
        dep::Verdict::Unknown(_) => Ok("unknown"),
    }
}

fn sink_sites(f: &Function, selector: sink::Selector) -> Vec<Site> {
    if let sink::Selector::Block(block) = selector {
        return vec![Site::Term(block)];
    }
    let mut sites = Vec::new();
    for (number, block) in f.blocks.iter().enumerate() {
        let id = BlockId(number as u32);
        for (index, inst) in block.insts.iter().enumerate() {
            if matches!((selector, &inst.op),
                (sink::Selector::Device, Op::DeviceRead(..) | Op::DeviceWrite(..)) | (sink::Selector::Trap, Op::Trap(_)))
            {
                sites.push(Site::Inst(id, index));
            }
        }
        if matches!((selector, &block.term),
            (sink::Selector::Trap, Term::TrapExit(_))
            | (sink::Selector::Indirect, Term::IndirectJump { .. }
                | Term::Call { target: Operand::Value(_), .. } | Term::Call { context: Operand::Value(_), .. }))
        {
            sites.push(Site::Term(id));
        }
    }
    sites
}

fn sink_ops(f: &Function, site: Site) -> Vec<Operand> {
    let code = |n| Operand::Imm(Bits::from_u64(Width::B32, u64::from(n)));
    let trap = |reason| match reason {
        TrapReason::Arch(n) => vec![code(n)],
        TrapReason::Unimplemented | TrapReason::FpSubnormal | TrapReason::FpRoundingMode | TrapReason::FpControlState => Vec::new(),
    };
    match site {
        Site::Inst(block, index) => {
            let inst = &f.blocks[block.0 as usize].insts[index];
            match inst.op {
                Op::DeviceRead(id, _) => vec![code(id)],
                Op::DeviceWrite(id, _) => vec![code(id), inst.args[0].clone()],
                Op::Trap(reason) => trap(reason),
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..)
                | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Barrier(_) => {
                    panic!("unexpected sink instruction {:?}", inst.op)
                }
            }
        }
        Site::Term(at) => {
            let term = &f.blocks[at.0 as usize].term;
            let mut values = match term {
                Term::Return(values) => values.clone(),
                Term::Call { target, context, .. } | Term::IndirectJump { target, context } => vec![target.clone(), context.clone()],
                Term::BranchIf { cond, .. } => vec![cond.clone()],
                Term::TrapExit(reason) => trap(*reason),
                Term::Jump(_) => Vec::new(),
            };
            values.extend(term.edges().flat_map(|e| e.args.iter().cloned()));
            values
        }
    }
}

fn check_sink(
    exe: &Executable<'_>, site: Site, ops: &[Operand], traces: &[Trace], verdict: &sink::Verdict,
) -> Result<&'static str, String> {
    match verdict {
        sink::Verdict::Reachable { witness, operands } => {
            let actual = replay(exe, site, ops, witness)?;
            if operands.len() != actual.len() { return Err("sink operand arity does not agree with replay".into()); }
            for values in std::iter::once(&actual).chain(traces.iter().flat_map(|trace| trace.at(site))) {
                for ((name, range), value) in operands.iter().zip(values) {
                    let covered = match range {
                        sink::Values::Constants(constants) => constants.contains(value),
                        sink::Values::Unsigned { min, max } => value.width() == min.width() && value.width() == max.width()
                            && unsigned(min, value).is_le() && unsigned(value, max).is_le(),
                        sink::Values::Unknown(_) => true,
                    };
                    if !covered { return Err(format!("sink {name} range {range:?} excludes {value}")); }
                }
            }
            Ok("witness")
        }
        sink::Verdict::Unreachable if traces.iter().all(|trace| trace.at(site).is_empty()) => Ok("unreachable"),
        sink::Verdict::Unreachable => Err(format!("executed sink {site:?} declared unreachable")),
        sink::Verdict::Unknown(_) => Ok("unknown"),
    }
}

fn mask(width: u16) -> u64 { u64::MAX.checked_shr(u32::from(64 - width)).unwrap_or(0) }

/// Does a region cover this concrete access start, under the generated entry
/// state? Solve `step * index = delta (mod 2^width)` without enumerating indexes.
fn covers(region: &MemoryRegion, entry: &Entry, stack_pointer: RegId, loads: &[Load], address: u64, width: Width) -> bool {
    if region.width != width { return false; }
    let base = match region.base {
        RegionBase::Global(base) => base,
        RegionBase::Parameter(i) => match entry.args.get(i) { Some(bits) => bits.low_u64(), None => return false },
        RegionBase::Register(reg) => entry.regs.get(&reg).map_or(0, Bits::low_u64),
        RegionBase::Stack => entry.regs.get(&stack_pointer).map_or(0, Bits::low_u64),
        RegionBase::Fresh(_) => return false, // These executions do not opt in to allocator contracts.
        // Any word an earlier load read from the cell, sign-extended to the address width.
        RegionBase::Loaded(cell) => return loads.iter().any(|load| {
            load.address == cell.address && load.width == cell.width && covers_from(region, pointer(region, load.width, load.raw), address)
        }),
        // A through-root can be the rotated word as well. Walk the trace as
        // an automaton: each bit records which link a load can finish. A +
        // link can start at its predecessor, or finish another iteration of
        // itself, but may not be skipped. Edges only use strictly prior loads.
        RegionBase::LoadedFrom(slot) => {
            let mut finished = Vec::<u8>::with_capacity(loads.len());
            let final_bit = 1 << (slot.links().len() - 1);
            for (i, load) in loads.iter().enumerate() {
                let mut links = 0;
                for (n, &link) in slot.links().iter().enumerate() {
                    if load.width != link.width { continue; }
                    let bit = 1 << n;
                    let starts = n == 0 && covers(&link.at(slot.root()), entry, stack_pointer, &loads[..i], load.address, load.width);
                    let prior = (bit >> 1) | if link.repeated { bit } else { 0 };
                    let cell = link.at(slot.root());
                    if starts || finished.iter().zip(loads).any(|(&ends, prev)| ends & prior != 0
                        && std::iter::once(prev.raw).chain(prev.rotated).any(|value| {
                            covers_from(&cell, pointer(&cell, prev.width, value), load.address)
                        }))
                    {
                        links |= bit;
                    }
                }
                if links & final_bit != 0 && std::iter::once(load.raw).chain(load.rotated).any(|value| {
                    covers_from(region, pointer(region, load.width, value), address)
                }) {
                    return true;
                }
                finished.push(links);
            }
            return false;
        }
    };
    covers_from(region, base, address)
}

/// Does a region cover this concrete access? Exactly as [`covers`], or by a
/// wider element starting where the access starts (a merged hull's elements
/// start at every byte, at its widest member's width). A load that roots a
/// pointer chain is matched exactly.
fn covers_bytes(region: &MemoryRegion, entry: &Entry, stack_pointer: RegId, loads: &[Load], address: u64, width: Width) -> bool {
    covers(region, entry, stack_pointer, loads, address, width)
        || region.width.bits() > width.bits() && covers(&MemoryRegion { width, ..*region }, entry, stack_pointer, loads, address, width)
}

/// The word a load read, sign-extended to the address width of `region`.
fn pointer(region: &MemoryRegion, read: Width, value: u64) -> u64 {
    let shift = 64 - read.bits();
    (((value << shift) as i64) >> shift) as u64 & mask(region.address_width.bits().min(64))
}

fn covers_from(region: &MemoryRegion, base: u64, address: u64) -> bool {
    let width = region.address_width.bits().min(64);
    if address & !mask(width) != 0 { return false; }
    let (observed, width) = match region.arithmetic {
        AddressArithmetic::Native => (address, width),
        AddressArithmetic::SignExtended { word, outer_offset } => {
            let word = word.bits();
            let before_outer = address.wrapping_sub_signed(outer_offset) & mask(width);
            let sign_extension = (((before_outer << (64 - word)) as i64) >> (64 - word)) as u64 & mask(width);
            if sign_extension != before_outer { return false; }
            (before_outer, word)
        }
    };
    let delta = observed.wrapping_sub(base.wrapping_add_signed(region.offset)) & mask(width);
    let Some(stride) = region.stride else { return delta == 0; };
    let step = stride.step as u64;
    let low = (step.trailing_zeros() as u16).min(width);
    if low == width { return delta == 0; }
    if delta & mask(low) != 0 { return false; }
    let odd = step >> low;
    let mut inverse = 1u64;
    for _ in 0..6 { inverse = inverse.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inverse))); }
    let bits = width - low;
    let residue = (delta >> low).wrapping_mul(inverse) & mask(bits);
    if let Some((min, max)) = stride.index_bounds {
        let distance = residue.wrapping_sub(min) & mask(bits);
        min.checked_add(distance).is_some_and(|first| first <= max)
    } else { true }
}

fn check_effects(
    f: &Function, entry: &Entry, effects: &Effects, trace: &Trace, tally: &mut Tally,
) -> Result<(), String> {
    let mut defined = BTreeSet::new();
    let mut loads = Vec::new();
    for (site, effect) in &trace.effects {
        let (kind, covered, unknown) = match effect {
            Effect::Loaded(load) => {
                loads.push(*load);
                continue;
            }
            Effect::Request(Request::ReadMem(address, access)) => ("read", effects.memory_reads.iter().any(|r| covers_bytes(r, entry, AAPCS.stack_pointer, &loads, *address, access.width)), effects.unknown_memory_read),
            Effect::Request(Request::WriteMem(address, access, _)) => ("write", effects.memory_writes.iter().any(|r| covers_bytes(r, entry, AAPCS.stack_pointer, &loads, *address, access.width)), effects.unknown_memory_write),
            Effect::Call(address) => {
                let Site::Term(block) = *site else { unreachable!("call outside terminator") };
                let literal = matches!(&f.blocks[block.0 as usize].term, Term::Call { context: Operand::Imm(_), target: Operand::Imm(_), .. });
                ("call", effects.direct_callees.contains(address) && effects.transitive_callees.contains(address), !literal && effects.unknown_call)
            }
            Effect::Request(Request::Trap(_)) => ("trap", effects.trap, false),
            Effect::Request(Request::ReadInput(..)) => ("input", effects.read_input, false),
            Effect::Request(Request::DeviceRead(..)) => ("device read", effects.device_read, false),
            Effect::Request(Request::DeviceWrite(..)) => ("device write", effects.device_write, false),
            Effect::Request(Request::Barrier(_)) => ("barrier", effects.barrier, false),
            Effect::Request(Request::ReadReg(reg, _)) => {
                if defined.contains(reg) { continue; } // not an entry-value use
                ("register input", effects.raw_register_inputs.contains(reg), effects.register_observer || effects.unknown_call)
            }
            Effect::Request(Request::WriteReg(reg, _)) => {
                defined.insert(*reg);
                ("register write", effects.register_outputs.contains(reg) || effects.restored_outputs.contains(reg), false)
            }
        };
        if !covered && !unknown {
            return Err(format!("summary omits executed {effect:?} at {site:?}\nentry: {entry:?}\nsummary: {effects:?}"));
        }
        tally.add(kind, if covered { "covered" } else { "flagged unknown" });
    }
    Ok(())
}

#[derive(Default)]
struct Tally(BTreeMap<(&'static str, &'static str), usize>);

impl Tally {
    fn add(&mut self, query: &'static str, result: &'static str) {
        *self.0.entry((query, result)).or_default() += 1;
    }
}

fn observations(f: &Function, case: &Case) -> (BlockId, Operand, Vary) {
    let random = case.index.wrapping_add(case.seed as usize) % f.blocks.len();
    let at = BlockId(if case.shape == Shape::Loop {
        f.blocks.iter().position(|b| matches!(b.term, Term::Return(_))).unwrap_or(random)
    } else { random } as u32);
    let block = &f.blocks[at.0 as usize];
    let param = Operand::Value(f.params[0].id);
    let op = if case.shape == Shape::Fault {
        param
    } else if case.shape == Shape::Loop && let Term::Return(words) = &block.term && let Some(value) = words.first() {
        value.clone()
    } else if let Term::BranchIf { cond, .. } = &block.term {
        // Exercise some actual expressions, not only free input bounds.
        cond.clone()
    } else {
        block.insts.iter().rev().find(|i| matches!(i.op, Op::ReadInput(..) | Op::ReadReg(..) | Op::ReadMem(_)) && i.results[0].width.bits() <= 64)
            .map(|i| Operand::Value(i.results[0].id))
            .or_else(|| block.params.first().map(|p| Operand::Value(p.id)))
            .unwrap_or(param)
    };
    let vary = if case.shape == Shape::Registers {
        block.insts.iter().find_map(|i| {
            let (Op::ReadReg(reg, width) | Op::WriteReg(reg, width)) = i.op else { return None };
            Some(Vary::Register(reg, (case.index as u16) % width.bits()))
        })
    } else if case.shape == Shape::Memory {
        Some(Vary::Byte(FAST_BASE + (case.index as u64 % 8)))
    } else { None }.unwrap_or_else(|| Vary::Param(0, (case.index as u16) % f.params[0].width.bits()));
    (at, op, vary)
}

fn crosscheck(case: &Case, tally: &mut Tally) -> Result<(), String> {
    let functions = BTreeMap::from([(ROOT, case.function.clone())]);
    let analysis = ir_analysis::analyze(&functions, &AAPCS)?;
    let effects = effects::summarize(&functions, &analysis, &AAPCS)?;
    let f = &case.function;
    let exe = Executable::new(f)?;
    let image = ReadOnlyImage::new(&[])?;
    let prepared = PreparedFunction::new(Cow::Borrowed(f), &image, None, case.index.is_multiple_of(2) || case.shape == Shape::Memory)?;
    let scope = Scope::new(&prepared, Limits::default());
    let (at, op, vary) = observations(f, case);
    let site = Site::Term(at);
    let width = ir_core::verify::width_at_terminator(f, &op, at)?.ok_or("generated observation out of scope")?;
    let rhs = Operand::Imm(Bits::from_u64(width, 0));
    let constant = case.index.is_multiple_of(2);
    let cmp = [Cmp::Eq, Cmp::Ule, Cmp::Sge][case.index % 3];
    let assertion = Assertion { cmp, rhs: &rhs, constant };
    let rhs_query = if constant { Rhs::constant(0) } else { Rhs::Value(&rhs) };
    let mut ops = vec![op.clone()];
    if !constant { ops.push(rhs.clone()); }
    let mut observations = BTreeMap::from([(site, ops)]);
    // At a loop cut, include *every* concrete visit, not just the final one.
    let loop_cut = (case.shape == Shape::Loop).then(|| {
        f.blocks.iter().enumerate().find_map(|(n, block)| {
            if !matches!(block.term, Term::BranchIf { .. }) { return None; }
            block.params.first().map(|p| (BlockId(n as u32), Operand::Value(p.id)))
        }).expect("generated loop has a header counter")
    });
    if let Some((cut, counter)) = &loop_cut {
        observations.insert(Site::Term(*cut), vec![counter.clone()]);
    }

    let mut pairs = Vec::new();
    for input in &case.inputs {
        let entry = Entry::from(input);
        let mut different = entry.clone();
        vary.flip(&mut different)?;
        let trace = execute(&exe, entry.clone(), &observations, None)?;
        let paired = execute(&exe, different.clone(), &observations, None)?;
        for (start, run) in [(&entry, &trace), (&different, &paired)] {
            if let Some((site, error)) = &run.fault {
                if case.shape != Shape::Fault || !error.starts_with("memory fault") { return Err(format!("unexpected fault at {site:?}: {error}")); }
                tally.add("concrete", "memory fault");
            }
            check_effects(f, start, &effects[&ROOT], run, tally)?;
        }
        pairs.push((trace, paired));
    }
    let concrete: Vec<_> = pairs.iter().flat_map(|(a, b)| a.at(site).iter().chain(b.at(site))).collect();
    tally.add("reach", check_reach(&exe, site, &concrete, &check::reach(&scope, at)?)?);
    tally.add("assert", assertion.validate(&exe, site, &op, &concrete, &check::assert(&scope, at, &op, cmp, rhs_query)?)?);
    tally.add("bounds", check_bounds(&scope, &exe, at, &op, &concrete, &symabs::tighten(&scope, at, &op)?)?);
    if let Some((cut, counter)) = loop_cut {
        let site = Site::Term(cut);
        let concrete: Vec<_> = pairs.iter().flat_map(|(a, b)| a.at(site).iter().chain(b.at(site))).collect();
        if concrete.is_empty() { return Err("generated loop cut was never visited".into()); }
        tally.add("loop bounds", check_bounds(&scope, &exe, cut, &counter, &concrete, &symabs::tighten(&scope, cut, &counter)?)?);
    }
    tally.add("depends-on", check_dep(&exe, site, &op, vary, &pairs, &dep::analyze(&scope, at, &op, vary.query(f))?)?);

    let selector = match case.shape {
        Shape::Device => sink::Selector::Device,
        Shape::Trap => sink::Selector::Trap,
        Shape::Call if case.index.is_multiple_of(2) => sink::Selector::Indirect,
        Shape::Straight | Shape::Diamond | Shape::Loop | Shape::Memory | Shape::Registers | Shape::Call
        | Shape::Input | Shape::Float | Shape::Fault => sink::Selector::Block(at),
    };
    let reports = sink::analyze(&scope, selector, &BTreeMap::new(), |_| false)?;
    let expected = sink_sites(f, selector);
    if !reports.iter().map(|report| report.site).eq(expected.iter().copied()) {
        return Err(format!("sink selection for {selector:?} disagrees with IR sites {expected:?}: {reports:?}"));
    }
    let points: Points = expected.into_iter().map(|site| (site, sink_ops(f, site))).collect();
    if !points.is_empty() {
        let traces = case.inputs.iter().map(|input| execute(&exe, input.into(), &points, None)).collect::<Result<Vec<_>, _>>()?;
        for report in reports {
            tally.add("sink", check_sink(&exe, report.site, &points[&report.site], &traces, &report.result)?);
        }
    }
    Ok(())
}

#[test]
fn verdict_and_effects_fuzz() {
    let seed = env_number("IR_FUZZ_SEED", DEEP_SEED);
    let count = usize::try_from(env_number("IR_FUZZ_CASES", 22)).expect("case count fits usize");
    assert!(count > 0);
    let mut tally = Tally::default();
    for index in 0..count {
        let case = generate(seed, index);
        crosscheck(&case, &mut tally).unwrap_or_else(|error| panic!("{error}\n{}", case.describe()));
    }
    eprintln!("verdict/effects seed={seed:#x} cases={count}: {:?}", tally.0);
    if count >= Shape::ALL.len() {
        for family in ["reach", "assert", "bounds", "depends-on", "sink"] {
            assert!(tally.0.keys().any(|&(query, result)| query == family && !matches!(result, "unknown" | "outer-only" | "not-projected")),
                "no conclusive {family} checks");
        }
    }
}
