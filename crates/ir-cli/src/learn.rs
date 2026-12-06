//! Contract-bound active recovery of a finite, observable state register in RAM.
use ir_core::{
    ast::{Access, Bits, BlockId, Endian, Function, Op, Operand, RegId, Term},
    provenance::Site,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs,
    io::Write,
    path::{Path, PathBuf},
};
#[cfg(test)]
mod tests;
mod tree;

pub(super) const USAGE: &str = "Usage: custom-ir learn MACHINE.json [--rom IMAGE --project DIR] [--format text|json]\n\nLearn reachable state-field transitions under a finite reset-input contract.\nMACHINE declares initial (numeric state), state {address,width}, optional memory\n[{address,width,value}], inputs [{name,address,width,values}], registers {id:value},\nresult_register and link_register. Addresses are unsigned numeric byte addresses.\nSupply handlers [pc,...] and bodies {pc:IR_file} (relative to MACHINE), or an N64\ntable {address,count} in admitted immutable-boot-ranges. assume_disjoint [pc,...]\npermits specific unavailable/open helpers to return with other state unchanged.\nMemory not specified is initially zero. Only the state field persists between ticks.\nHelper predicates are 0/1 per target per tick, not full-width unrestricted returns.";

#[derive(Clone, Copy, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Cell {
    address: u64,
    width: u16,
}
impl Cell {
    fn end(self) -> Result<u64, String> {
        if !matches!(self.width, 8 | 16 | 32 | 64) {
            return Err("cell width must be 8, 16, 32 or 64".into());
        }
        self.address
            .checked_add(u64::from(self.width / 8) - 1)
            .ok_or_else(|| "cell wraps".into())
    }
    fn overlaps(self, other: Self) -> Result<bool, String> {
        Ok(self.address <= other.end()? && other.address <= self.end()?)
    }
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Init {
    address: u64,
    width: u16,
    value: u64,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Input {
    name: String,
    address: u64,
    width: u16,
    values: Vec<u64>,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Table {
    pub address: u64,
    pub count: usize,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Contract {
    initial: u64,
    state: Cell,
    #[serde(default)]
    memory: Vec<Init>,
    #[serde(default)]
    inputs: Vec<Input>,
    #[serde(default)]
    registers: BTreeMap<u16, u64>,
    result_register: u16,
    link_register: u16,
    #[serde(default)]
    handlers: Vec<u64>,
    #[serde(default)]
    bodies: BTreeMap<u64, PathBuf>,
    #[serde(default)]
    table: Option<Table>,
    #[serde(default)]
    assume_disjoint: BTreeSet<u64>,
    #[serde(default)]
    big_endian: bool,
}
#[derive(Default)]
pub(crate) struct Program {
    pub bodies: BTreeMap<u64, Function>,
    pub handlers: Vec<u64>,
    pub immutable: Vec<(u64, Vec<u8>)>,
}

#[derive(Default)]
struct Host {
    regs: BTreeMap<RegId, u64>,
    ram: BTreeMap<u64, u8>,
}
impl Host {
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
    fn load(&self, c: Cell, be: bool) -> Result<u64, String> {
        c.end()?;
        let mut v = 0;
        for i in 0..c.width / 8 {
            let n = if be { c.width / 8 - 1 - i } else { i };
            v |= u64::from(*self.ram.get(&(c.address + u64::from(i))).unwrap_or(&0)) << (n * 8);
        }
        Ok(v)
    }
}
struct Bus<'a> {
    host: &'a mut Host,
    immutable: &'a [(u64, Vec<u8>)],
}
impl MachineEnv for Bus<'_> {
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
                let mut value = self.host.load(c, access.endian == Endian::Big)?;
                for i in 0..access.width.bits() / 8 {
                    let addr = a + u64::from(i);
                    if let Some(&v) = self.immutable.iter().find_map(|(base, data)| {
                        data.get(usize::try_from(addr.checked_sub(*base)?).ok()?)
                    }) {
                        let shift = 8 * if access.endian == Endian::Big {
                            access.width.bits() / 8 - 1 - i
                        } else {
                            i
                        };
                        value = (value & !(255u64 << shift)) | (u64::from(v) << shift);
                    }
                }
                Some(Bits::from_u64(access.width, value))
            }
            Event::WriteMem(a, access, v) => {
                let c = cell(a, access)?;
                let end = c.end()?;
                if self
                    .immutable
                    .iter()
                    .any(|(b, d)| *b <= end && a.saturating_sub(*b) < d.len() as u64)
                {
                    return Err("write to immutable range".into());
                }
                self.host
                    .store(c, v.low_u64(), access.endian == Endian::Big)?;
                None
            }
            Event::ReadReg(..) | Event::WriteReg(..) | Event::ReadInput(..) | Event::DeviceRead(..) |
            Event::DeviceWrite(..) | Event::Trap(_) | Event::Barrier(_) => return Err(format!("unmodeled machine event {e:?}")),
        })
    }
}

/// A leaf with explicit exits and only non-overlapping constant writes proves
/// state disjointness. A computed store or nested call is not a negative fact.
fn disjoint(f: &Function, state: Cell) -> bool {
    f.blocks.iter().all(|block| {
        matches!(block.term, Term::Return(_) | Term::Jump(_) | Term::BranchIf { .. })
            && block.insts.iter().all(|inst| {
                if inst.op.is_pure() { return true; }
                if let Op::WriteMem(a) = inst.op {
                    return matches!(&inst.args[0], Operand::Imm(p) if p.width().bits() <= 64 &&
                        state.overlaps(Cell { address: p.low_u64(), width: a.width.bits() }) == Ok(false));
                }
                matches!(inst.op, Op::ReadMem(_) | Op::ReadReg(..) | Op::WriteReg(..))
            })
    })
}
fn read_result(f: &Function, entry: BlockId, reg: u16) -> bool {
    let mut pending = vec![entry];
    let mut seen = BTreeSet::new();
    while let Some(at) = pending.pop() {
        if !seen.insert(at) {
            continue;
        }
        let b = &f.blocks[at.0 as usize];
        match b.insts.iter().find_map(|i| {
            if matches!(i.op, Op::ReadReg(r, _) if r.0 == reg) { Some(true) }
            else if matches!(i.op, Op::WriteReg(r, _) if r.0 == reg) { Some(false) }
            else { None }
        }) {
            Some(true) => return true,
            Some(false) => {}
            None => pending.extend(b.term.edges().map(|e| e.block)),
        }
    }
    false
}
#[derive(Clone, Copy)]
enum Helper {
    Execute,
    Disjoint,
    Assumed,
}
struct Machine<'a> {
    contract: &'a Contract,
    program: &'a Program,
    exe: BTreeMap<u64, Executable<'a>>,
    mode: BTreeMap<u64, Helper>,
    predicates: BTreeMap<(u64, BlockId), usize>,
    axes: Vec<(String, Vec<u64>)>,
}
impl<'a> Machine<'a> {
    fn new(c: &'a Contract, p: &'a Program) -> Result<Self, String> {
        if p.handlers.is_empty()
            || p.handlers.len() > 64
            || !p.handlers.iter().all(|pc| p.bodies.contains_key(pc))
        {
            return Err("expected 1..64 admitted handlers".into());
        }
        let mut cells = vec![c.state];
        let mut axes = Vec::new();
        let mut names = BTreeSet::new();
        for i in &c.inputs {
            if i.name.is_empty()
                || !names.insert(&i.name)
                || i.name.starts_with("call_ret@")
                || i.values.is_empty()
            {
                return Err("empty or duplicate input dimension".into());
            }
            let mut vs = i.values.clone();
            vs.sort_unstable();
            vs.dedup();
            axes.push((i.name.clone(), vs));
            cells.push(Cell {
                address: i.address,
                width: i.width,
            });
        }
        cells.extend(c.memory.iter().map(|i| Cell {
            address: i.address,
            width: i.width,
        }));
        for (i, &a) in cells.iter().enumerate() {
            let end = a.end()?;
            for &b in &cells[..i] {
                if a.overlaps(b)? {
                    return Err("overlapping reset, state or input cells".into());
                }
            }
            if p.immutable
                .iter()
                .any(|(b, d)| *b <= end && a.address.saturating_sub(*b) < d.len() as u64)
            {
                return Err("declared mutable cell overlaps immutable bytes".into());
            }
        }
        let exe = p
            .bodies
            .iter()
            .map(|(&pc, f)| Ok((pc, Executable::new(f)?)))
            .collect::<Result<_, String>>()?;
        let mut mode = BTreeMap::new();
        let mut predicates = BTreeMap::new();
        let mut dims = BTreeMap::new();
        let mut pending = p.handlers.clone();
        let mut seen = BTreeSet::new();
        while let Some(pc) = pending.pop() {
            if !seen.insert(pc) {
                continue;
            }
            let f = &p.bodies[&pc];
            for (n, b) in f.blocks.iter().enumerate() {
                let Term::Call {
                    context,
                    target,
                    continuation,
                } = &b.term
                else {
                    continue;
                };
                let (Operand::Imm(ctx), Operand::Imm(target)) = (context, target) else {
                    return Err(format!("open indirect helper at {pc:#x} bb{n}"));
                };
                if ctx.low_u64() != 0 {
                    return Err("nonzero call context outside machine contract".into());
                }
                let dest = target.low_u64();
                let kind = if let Some(body) = p.bodies.get(&dest) {
                    if disjoint(body, c.state) {
                        Helper::Disjoint
                    } else {
                        Helper::Execute
                    }
                } else if c.assume_disjoint.contains(&dest) {
                    Helper::Assumed
                } else {
                    return Err(format!(
                        "open helper {dest:#x}: supply body or explicitly assume_disjoint"
                    ));
                };
                mode.insert(dest, kind);
                if matches!(kind, Helper::Execute) {
                    pending.push(dest);
                } else if read_result(f, continuation.block, c.result_register) {
                    let j = *dims.entry(dest).or_insert_with(|| {
                        let j = axes.len();
                        axes.push((format!("call_ret@{dest:#x}"), vec![0, 1]));
                        j
                    });
                    predicates.insert((pc, BlockId(n as u32)), j);
                }
            }
        }
        Ok(Self {
            contract: c,
            program: p,
            exe,
            mode,
            predicates,
            axes,
        })
    }
    fn invoke(
        &self,
        pc: u64,
        bus: &mut Bus<'_>,
        letter: &[u64],
        events: &mut Vec<String>,
        fuel: &mut usize,
        depth: usize,
    ) -> Result<(), String> {
        if depth > 6 {
            return Err("state-mutating call depth exceeded".into());
        }
        let c = self.contract;
        let link = *bus.host.regs.get(&RegId(c.link_register)).unwrap_or(&0);
        let mut m = self.exe[&pc].start(&[])?;
        loop {
            *fuel = fuel
                .checked_sub(1)
                .ok_or("machine tick instruction budget exceeded")?;
            let site = m.site().ok_or("stopped before return")?;
            match m.step(bus)? {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Return(_)) => return Ok(()),
                Step::Exit(Exit::IndirectJump(addr)) if addr.context.0 == 0 && addr.pc == link => {
                    return Ok(());
                }
                Step::Exit(Exit::Call(addr)) => {
                    let Site::Term(at) = site else {
                        return Err("non-terminator call".into());
                    };
                    let dest = addr.pc;
                    events.push(format!("call {dest:#x}"));
                    match self.mode.get(&dest).ok_or("unclassified helper")? {
                        Helper::Execute => {
                            self.invoke(dest, bus, letter, events, fuel, depth + 1)?
                        }
                        Helper::Disjoint | Helper::Assumed => {
                            if let Some(&j) = self.predicates.get(&(pc, at)) {
                                bus.host.regs.insert(RegId(c.result_register), letter[j]);
                            }
                        }
                    }
                }
                Step::Exit(other @ (Exit::IndirectJump(_) | Exit::Trap(_))) => {
                    return Err(format!("open handler {pc:#x} transfer: {other:?}"));
                }
            }
        }
    }
    fn step(&self, state: u64, letter: &[u64]) -> Result<tree::Observation, String> {
        let c = self.contract;
        let pc = *self
            .program
            .handlers
            .get(usize::try_from(state).map_err(|_| "state overflow")?)
            .ok_or_else(|| format!("open state {state}: outside declared table"))?;
        let mut host = Host::default();
        host.regs
            .extend(c.registers.iter().map(|(&r, &v)| (RegId(r), v)));
        for i in &c.memory {
            host.store(
                Cell {
                    address: i.address,
                    width: i.width,
                },
                i.value,
                c.big_endian,
            )?;
        }
        for (i, &v) in c.inputs.iter().zip(letter) {
            host.store(
                Cell {
                    address: i.address,
                    width: i.width,
                },
                v,
                c.big_endian,
            )?;
        }
        host.store(c.state, state, c.big_endian)?;
        let mut emits = Vec::new();
        self.invoke(
            pc,
            &mut Bus {
                host: &mut host,
                immutable: &self.program.immutable,
            },
            letter,
            &mut emits,
            &mut 10000,
            0,
        )?;
        Ok(tree::Observation {
            next: host.load(c.state, c.big_endian)?,
            emits,
        })
    }
}

pub(super) fn run(args: &[OsString], out: &mut impl Write) -> Result<(), String> {
    let (path, options) = args.split_first().ok_or(USAGE)?;
    let path = Path::new(path);
    let mut rom = None;
    let mut project = None;
    let mut format = "text";
    for kv in options.chunks(2) {
        let [key, value] = kv else {
            return Err(USAGE.into());
        };
        match key.to_str() {
            Some("--rom") => rom = Some(Path::new(value)),
            Some("--project") => project = Some(Path::new(value)),
            Some("--format") => format = value.to_str().ok_or(USAGE)?,
            _ => return Err(USAGE.into()),
        }
    }
    let c: Contract =
        serde_json::from_slice(&ir_core::io::read_file(path, 1 << 20).map_err(|e| e.to_string())?)
            .map_err(|e| format!("{}: {e}", path.display()))?;
    let p = match (rom, project, &c.table) {
        (Some(r), Some(dir), Some(t))
            if c.handlers.is_empty() && c.bodies.is_empty() && c.big_endian =>
        {
            crate::n64::learning::load(r, dir, t)?
        }
        (None, None, None) => {
            let mut p = Program {
                handlers: c.handlers.clone(),
                ..Program::default()
            };
            for (&pc, file) in &c.bodies {
                let file = path.parent().unwrap_or(Path::new(".")).join(file);
                let text =
                    fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
                p.bodies.insert(pc, ir_core::text::parse(&text)?);
            }
            p
        }
        _ => return Err(
            "use IR handlers/bodies, or a big-endian admitted ROM table with --rom and --project"
                .into(),
        ),
    };
    let m = Machine::new(&c, &p)?;
    let tree = tree::learn(c.initial, &m.axes, |s, l| m.step(s, l))?;
    let helpers: BTreeMap<_, _> = m
        .mode
        .iter()
        .map(|(pc, k)| {
            (
                format!("{pc:#x}"),
                match k {
                    Helper::Execute => "execute body (possible state writer)",
                    Helper::Disjoint => "proved state-disjoint leaf",
                    Helper::Assumed => "assumed state-disjoint (unavailable body)",
                },
            )
        })
        .collect();
    let scope = "finite reset alphabet: only the state field persists; uninitialized RAM/registers zero; abstract helpers return normally, preserve all other memory/registers, and emit the call label; predicate returns are per-target 0/1 per tick. SAT equivalence against the enumerated ir-eval transition relation, not unrestricted firmware equivalence";
    match format{"json"=>{serde_json::to_writer_pretty(&mut *out,&json!({"format":"custom-ir-machine-v1","scope":scope,"contract":c,"axes":m.axes,"helpers":helpers,"machine":tree})).map_err(|e|e.to_string())?;writeln!(out)},"text"=>{writeln!(out,"{scope}\n{} membership queries; {} SAT equivalence queries; {} replayed counterexamples",tree.membership_queries,tree.equivalence_queries,tree.replayed_counterexamples.len()).map_err(|e|e.to_string())?;
        for (pc,kind) in helpers{writeln!(out,"helper {pc}: {kind}").map_err(|e|e.to_string())?;}for row in tree.transitions{writeln!(out,"{} -- {:?} --> {}; emits: {}",row.state,row.guard,row.output.next,row.output.emits.join(", ")).map_err(|e|e.to_string())?;}Ok(())},_=>return Err("expected --format text or json".into())}.map_err(|e:std::io::Error|e.to_string())
}
