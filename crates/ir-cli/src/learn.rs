//! Recover the reachable projection of a reset machine onto one observable state cell.
use arch_common::ReturnAddress as AbiReturn;
use ir_core::{
    ast::{Access, Bits, BlockId, ContextId, Endian, Function, Op, Operand, RegId, Term, Width},
    provenance::{Address, Site},
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
use ir_sat::machine::{Domain, Location, ReturnAddress, StackReturn};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    io::Write,
    path::{Path, PathBuf},
};
mod image;
mod symbolic;
#[cfg(test)]
mod tests;
mod tree;
pub(super) mod wire;

pub(super) const USAGE: &str = "\
Usage: custom-ir learn MACHINE.json [--elf PATH | --pe PATH | --real [--checkout DIR] | --n64 PATH | --rom IMAGE --project DIR] [--format text|json]
       [--base HEX] [--assume-default-mxcsr] [--include-initial-data]

Declare initial, state, inputs, optional reset memory [{address,width,value}], and registers.
State and inputs are cells: {address,width}, {reg,offset,width} (relative to a declared initial
register), or {register,width} (low bits, preserving the other reset bits). Each input also has
name and exactly one of values, inclusive range [lo,hi], or domain \"full\". Range/full selects
symbolic equivalence; values-only uses finite equivalence. Numeric values accept decimal or
hex; negative offsets must fit i64. Named registers need abi (o32, aapcs, sysv, win64); an image flag
infers it. result_register and link_register default to the image ABI's registers if available.
Stack ABIs seed a return pointer at entry SP. Each call needs a lifted continuation PC, and
each return must consume its frame's return slot.

Use entry (an address, or symbol where available), a single dispatcher in handlers, or an
ordered handlers list or immutable table {address,count} indexed by state. With entry, a
handlers list or table admits destinations of indirect dispatches. Without an image, supply
bodies {pc:IR_file}. --rom still requires a big-endian admitted table and --project.
Only the state cell persists; other RAM/registers reset to zero unless declared. For ELF/PE,
--include-initial-data seeds writable loader bytes before explicit resets and
--assume-default-mxcsr uses the default x86 MXCSR control contract. assume_disjoint explicitly
abstracts listed open helpers. private_stack enables ABI frame analysis for helper returns;
computed writes still execute when they may alias RAM state.";

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct CellSpec {
    #[serde(default, deserialize_with = "wire::optional_scalar", skip_serializing_if = "Option::is_none")]
    address: Option<u64>,
    #[serde(default, deserialize_with = "wire::optional_register", skip_serializing_if = "Option::is_none")]
    reg: Option<wire::Register>,
    #[serde(default, deserialize_with = "wire::optional_offset", skip_serializing_if = "Option::is_none")]
    offset: Option<i128>,
    #[serde(default, deserialize_with = "wire::optional_register", skip_serializing_if = "Option::is_none")]
    register: Option<wire::Register>,
    width: u16,
}

impl CellSpec {
    fn resolve(&self, abi: Option<wire::Abi>, regs: &BTreeMap<RegId, u64>) -> Result<(Location, Width), String> {
        resolve_cell((self.address, self.reg.as_ref(), self.offset, self.register.as_ref()), self.width, abi, regs)
    }
}

type Coordinates<'a> = (Option<u64>, Option<&'a wire::Register>, Option<i128>, Option<&'a wire::Register>);

fn resolve_cell(coords: Coordinates<'_>, width: u16, abi: Option<wire::Abi>, regs: &BTreeMap<RegId, u64>)
    -> Result<(Location, Width), String>
{
    let w = Width::new(width).filter(|w| w.bits() <= 64).ok_or("cell width must be in 1..=64")?;
    let address = match coords {
        (Some(addr), None, None, None) => addr,
        (None, Some(reg), Some(offset), None) => {
            let last_byte = Cell::last_byte_offset(width)?;
            let id = RegId(reg.resolve(abi)?);
            let base = *regs.get(&id).ok_or("relative cell requires an explicit initial value in registers")?;
            let a = abi.map(wire::Abi::frame);
            let word = a.map_or(Width::B64, |a| a.pointer_displacement.word_width(a.pointer_width));
            let o32 = abi == Some(wire::Abi::O32);
            if base > mask(word) && !(o32 && sign_extend_word(base) == base) {
                return Err("relative cell base exceeds the ABI pointer width".into());
            }
            let start = u64::try_from(i128::from(base) + offset)
                .map_err(|_| "relative cell address overflows the ABI address space")?;
            let end = start.checked_add(last_byte).ok_or("relative cell extent overflows the ABI address space")?;
            if o32 {
                // The lifter adds the displacement to the actual 64-bit GPR.
                // Keep its zero- or sign-extended representation unchanged.
                if base >> 31 != start >> 31 || start >> 31 != end >> 31 {
                    return Err("relative cell crosses the ABI address gap or exceeds the ABI pointer width".into());
                }
            } else if matches!(abi, Some(wire::Abi::Sysv | wire::Abi::Win64)) {
                if ![base, start, end].into_iter().all(arch_x86::canonical)
                    || base >> 47 != start >> 47 || start >> 47 != end >> 47
                {
                    return Err("relative cell exceeds the ABI canonical address range".into());
                }
            } else if end > mask(word) {
                return Err("relative cell exceeds the ABI pointer width".into());
            }
            start
        }
        (None, None, None, Some(reg)) => {
            let id = RegId(reg.resolve(abi)?);
            if let Some(abi) = abi {
                let desc = abi.lifter().register(id).ok_or("unknown architectural register ID")?;
                if w.bits() > desc.width.bits() {
                    return Err("cell width exceeds architectural register width".into());
                }
            }
            return Ok((Location::Register(id), w));
        }
        _ => return Err("cell must specify exactly one of address, reg with offset, or register".into()),
    };
    Cell { address, width }.end()?;
    Ok((Location::Ram(address), w))
}

#[derive(Clone, Copy, Debug)]
struct Cell {
    address: u64,
    width: u16,
}
impl Cell {
    fn last_byte_offset(width: u16) -> Result<u64, String> {
        if !matches!(width, 8 | 16 | 32 | 64) {
            return Err("cell width must be 8, 16, 32 or 64".into());
        }
        Ok(u64::from(width / 8) - 1)
    }

    fn end(self) -> Result<u64, String> {
        self.address.checked_add(Self::last_byte_offset(self.width)?).ok_or_else(|| "cell wraps".into())
    }
    fn overlaps(self, other: Self) -> Result<bool, String> {
        Ok(self.address <= other.end()? && other.address <= self.end()?)
    }
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Init {
    #[serde(deserialize_with = "wire::scalar")]
    address: u64,
    width: u16,
    #[serde(deserialize_with = "wire::scalar")]
    value: u64,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Input {
    name: String,
    // Keep these keys explicit: serde flatten does not support deny_unknown_fields.
    #[serde(default, deserialize_with = "wire::optional_scalar", skip_serializing_if = "Option::is_none")]
    address: Option<u64>,
    #[serde(default, deserialize_with = "wire::optional_register", skip_serializing_if = "Option::is_none")]
    reg: Option<wire::Register>,
    #[serde(default, deserialize_with = "wire::optional_offset", skip_serializing_if = "Option::is_none")]
    offset: Option<i128>,
    #[serde(default, deserialize_with = "wire::optional_register", skip_serializing_if = "Option::is_none")]
    register: Option<wire::Register>,
    width: u16,
    #[serde(
        default,
        deserialize_with = "wire::optional_numbers",
        skip_serializing_if = "Option::is_none"
    )]
    values: Option<Vec<u64>>,
    #[serde(
        default,
        deserialize_with = "wire::optional_numbers",
        skip_serializing_if = "Option::is_none"
    )]
    range: Option<Vec<u64>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    domain: Option<String>,
}

enum InputDomain<'a> {
    Values(&'a [u64]),
    Range(u64, u64),
}

impl Input {
    fn resolve(&self, abi: Option<wire::Abi>, regs: &BTreeMap<RegId, u64>) -> Result<(Location, Width), String> {
        resolve_cell((self.address, self.reg.as_ref(), self.offset, self.register.as_ref()), self.width, abi, regs)
            .map_err(|e| format!("input {}: {e}", self.name))
    }

    fn domain(&self, width: Width) -> Result<InputDomain<'_>, String> {
        let max = mask(width);
        match (&self.values, self.range.as_deref(), self.domain.as_deref()) {
            (Some(v), None, None) if !v.is_empty() && v.iter().all(|n| *n <= max) => Ok(InputDomain::Values(v)),
            (None, Some([lo, hi]), None) if lo <= hi && *hi <= max => Ok(InputDomain::Range(*lo, *hi)),
            (None, None, Some("full")) => Ok(InputDomain::Range(0, max)),
            _ => Err(format!("{}: specify exactly one nonempty in-width values, inclusive range, or domain \"full\"", self.name)),
        }
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Table {
    #[serde(deserialize_with = "wire::scalar")]
    pub address: u64,
    pub count: usize,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Contract {
    #[serde(default)]
    abi: Option<wire::Abi>,
    #[serde(default)]
    private_stack: bool,
    #[serde(deserialize_with = "wire::scalar")]
    initial: u64,
    state: CellSpec,
    #[serde(default)]
    memory: Vec<Init>,
    #[serde(default)]
    inputs: Vec<Input>,
    #[serde(default, deserialize_with = "wire::registers")]
    registers: BTreeMap<String, u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    result_register: Option<wire::Register>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    link_register: Option<wire::Register>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    entry: Option<wire::Entry>,
    #[serde(default, deserialize_with = "wire::numbers")]
    handlers: Vec<u64>,
    #[serde(default, deserialize_with = "wire::bodies")]
    bodies: BTreeMap<u64, PathBuf>,
    #[serde(default)]
    table: Option<Table>,
    #[serde(default, deserialize_with = "wire::addresses")]
    assume_disjoint: BTreeSet<u64>,
    #[serde(default)]
    big_endian: bool,
}

pub(super) const MAX_INPUTS: usize = 8;
pub(super) const MAX_VALUES: usize = 1024;
pub(super) const MAX_RESETS: usize = 256;
pub(super) const MAX_HANDLERS: usize = 64;
pub(super) const MAX_HELPERS: usize = 128;
pub(super) const MAX_INPUT_NAME_BYTES: usize = 128;
const MAX_INLINE_TICK_CALLS: usize = 128;

impl Contract {
    pub(super) fn inline(value: serde_json::Value, guest: Option<&crate::image_bytes::Image>) -> Result<Self, String> {
        let fields = value.as_object().ok_or("contract must be an object")?;
        if fields.contains_key("bodies") {
            return Err("inline contracts do not accept bodies or filesystem paths".into());
        }
        for field in ["abi", "result_register", "link_register", "entry", "table"] {
            if fields.get(field).is_some_and(serde_json::Value::is_null) {
                return Err(format!("contract {field} must not be null"));
            }
        }
        if fields.get("assume_disjoint").and_then(serde_json::Value::as_array).is_some_and(|items| items.len() > MAX_HELPERS) {
            return Err(format!("assume_disjoint accepts at most {MAX_HELPERS} items"));
        }
        if fields.get("inputs").and_then(serde_json::Value::as_array)
            .is_some_and(|inputs| inputs.iter().any(|i| i.get("domain").is_some_and(serde_json::Value::is_null)))
        {
            return Err("input domain must not be null".into());
        }
        let contract: Self = serde_json::from_value(value).map_err(|e| e.to_string())?;
        if contract.inputs.len() > MAX_INPUTS || contract.inputs.iter().any(|i| {
            i.values.as_ref().is_some_and(|v| v.len() > MAX_VALUES)
                || i.range.as_ref().is_some_and(|v| v.len() > 2)
        }) {
            return Err(format!("contract accepts at most {MAX_INPUTS} inputs and {MAX_VALUES} values per input"));
        }
        if contract.inputs.iter().any(|i| i.name.len() > MAX_INPUT_NAME_BYTES) {
            return Err(format!("input names must be at most {MAX_INPUT_NAME_BYTES} UTF-8 bytes"));
        }
        if contract.memory.len() > MAX_RESETS || contract.registers.len() > crate::eval::MAX_REGS
            || contract.handlers.len() > MAX_HANDLERS
            || contract.table.as_ref().is_some_and(|table| !(1..=MAX_HANDLERS).contains(&table.count))
        {
            return Err("contract exceeds reset, register, handler, table or helper bounds".into());
        }
        contract.validate_inline_cells(guest)?;
        Ok(contract)
    }

    fn reset_registers(&self, abi: Option<wire::Abi>) -> Result<BTreeMap<RegId, u64>, String> {
        let mut registers = BTreeMap::new();
        for (name, &value) in &self.registers {
            if registers.insert(RegId(wire::register(name, abi)?), value).is_some() {
                return Err("duplicate reset register".into());
            }
        }
        Ok(registers)
    }

    fn validate_inline_cells(&self, guest: Option<&crate::image_bytes::Image>) -> Result<(), String> {
        if self.table.is_some() && !self.handlers.is_empty() {
            return Err("image contracts use either handlers or table, not both".into());
        }
        if self.state.register.is_none() {
            Cell::last_byte_offset(self.state.width).map_err(|e| format!("state: {e}"))?;
        }
        let state_width = Width::new(self.state.width).filter(|w| w.bits() <= 64).ok_or("state width must be in 1..=64")?;
        fits(self.initial, state_width)?;
        let mut names = BTreeSet::new();
        for input in &self.inputs {
            if input.name.is_empty() || input.name.starts_with("call_ret@") || !names.insert(&input.name) {
                return Err("empty or duplicate input dimension".into());
            }
            let width = Width::new(input.width).filter(|w| w.bits() <= 64).ok_or("input width must be in 1..=64")?;
            if input.register.is_none() { Cell::last_byte_offset(input.width)?; }
            input.domain(width)?;
        }
        for reset in &self.memory {
            Cell { address: reset.address, width: reset.width }.end()?;
            fits(reset.value, Width::new(reset.width).ok_or("invalid reset width")?)?;
        }
        let inferred = guest.map(image::abi);
        if let (Some(declared), Some(inferred)) = (self.abi, inferred) && declared != inferred {
            return Err(format!("image requires ABI {}", inferred.frame().name));
        }
        if let Some(abi) = inferred.or(self.abi) {
            let regs = self.reset_registers(Some(abi))?;
            self.state.resolve(Some(abi), &regs).map_err(|e| format!("state: {e}"))?;
            for input in &self.inputs { input.resolve(Some(abi), &regs)?; }
        }
        Ok(())
    }

    pub(super) fn write_bound(mut self, out: &mut impl Write, image: &crate::image_bytes::Image,
        assume_default_mxcsr: bool, include_initial_data: bool, format: crate::format::TextFormat,
    ) -> Result<(), String> {
        let (program, mut setup) = image::lift(image, &mut self, assume_default_mxcsr, include_initial_data)?;
        setup.max_tick_calls = Some(MAX_INLINE_TICK_CALLS);
        write(out, &self, &program, setup, format.name())
    }
}
#[derive(Default)]
pub(crate) struct Program {
    pub bodies: BTreeMap<u64, Function>,
    pub handlers: Vec<u64>,
    pub immutable: Vec<(u64, Vec<u8>)>,
}

#[derive(Default)]
struct Setup {
    targets: BTreeMap<Address, u64>,
    tails: BTreeMap<Address, u64>,
    continuations: BTreeMap<(u64, BlockId), u64>,
    entry: Option<u64>,
    initial_data: Vec<(u64, Vec<u8>)>,
    protected_code: Vec<(u64, usize)>,
    registers: BTreeMap<RegId, u64>,
    lifted: bool,
    max_tick_calls: Option<usize>,
}

fn overlaps_span(cell: Cell, end: u64, base: u64, data: &[u8]) -> bool {
    !data.is_empty() && base <= end && cell.address.saturating_sub(base) < data.len() as u64
}

fn overlaps_code(cell: Cell, end: u64, spans: &[(u64, usize)]) -> bool {
    spans.iter().any(|&(base, len)| base <= end && cell.address.saturating_sub(base) < len as u64)
}

fn mask(width: Width) -> u64 { u64::MAX >> (64 - width.bits()) }

fn fits(value: u64, width: Width) -> Result<(), String> {
    if value > mask(width) { return Err(format!("value {value:#x} exceeds {} bits", width.bits())); }
    Ok(())
}

#[derive(Default)]
struct Host {
    regs: BTreeMap<RegId, u64>,
    ram: BTreeMap<u64, u8>,
}
impl Host {
    fn set_cell(&mut self, (location, width): (Location, Width), value: u64, endian: Endian) -> Result<(), String> {
        fits(value, width)?;
        match location {
            Location::Ram(address) => self.store(Cell { address, width: width.bits() }, value, endian == Endian::Big),
            Location::Register(reg) => {
                let word = self.regs.entry(reg).or_default();
                *word = (*word & !mask(width)) | value;
                Ok(())
            }
        }
    }

    fn get_cell(&self, (location, width): (Location, Width), endian: Endian) -> Result<u64, String> {
        match location {
            Location::Ram(address) => self.load(Cell { address, width: width.bits() }, endian == Endian::Big),
            Location::Register(reg) => Ok(self.regs.get(&reg).copied().unwrap_or_default() & mask(width)),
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
    initial_data: &'a [(u64, Vec<u8>)],
    protected_code: &'a [(u64, usize)],
}
impl Bus<'_> {
    fn read(&self, c: Cell, endian: Endian) -> Result<u64, String> {
        c.end()?;
        let mut value = 0;
        for i in 0..c.width / 8 {
            let addr = c.address + u64::from(i);
            let mapped = |spans: &[(u64, Vec<u8>)]| spans.iter().find_map(|(base, data)| {
                data.get(usize::try_from(addr.checked_sub(*base)?).ok()?).copied()
            });
            let byte = mapped(self.immutable).or_else(|| self.host.ram.get(&addr).copied())
                .or_else(|| mapped(self.initial_data)).unwrap_or_default();
            let shift = 8 * if endian == Endian::Big { c.width / 8 - 1 - i } else { i };
            value |= u64::from(byte) << shift;
        }
        Ok(value)
    }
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
fn classify_at(f: &Function, c: &Contract, state: (Location, Width)) -> Result<Helper, String> {
    use ir_analysis::frame;
    let mut conditional = false;
    let mut frame = None;
    for (n, b) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        for inst in &b.insts {
            if matches!(inst.op, Op::WriteReg(reg, _) if state.0 == Location::Register(reg)) {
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
            let Location::Ram(address) = state.0 else { continue; };
            let state = Cell { address, width: state.1.bits() };
            if let Operand::Imm(p) = &inst.args[0] {
                if p.width().bits() <= 64
                    && state.overlaps(Cell {
                        address: p.low_u64(),
                        width: access.width.bits(),
                    }) == Ok(false)
                {
                    continue;
                }
                return Ok(Helper::Execute);
            }
            // A local slot is relative to the callee SP, not the reset SP.
            // Without a caller SP proof it can alias the resolved RAM state.
            return Ok(Helper::Execute);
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
                    .is_some_and(|fr| fr.machine_returns.contains_key(&id))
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
    classify_at(f, c, c.state.resolve(c.abi, &BTreeMap::new())?)
}
#[derive(Clone, Copy)]
enum Helper {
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
    return_address: ReturnAddress,
    result: RegId,
    state: (Location, Width),
    state_validity: Option<RegId>,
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

fn sign_extend_word(pc: u64) -> u64 { i64::from(pc as u32 as i32) as u64 }

fn call_address(abi: Option<wire::Abi>, mut addr: Address) -> Address {
    if abi == Some(wire::Abi::O32) && u32::try_from(addr.pc).is_ok() {
        addr.pc = sign_extend_word(addr.pc);
    }
    addr
}

fn call_alias(abi: Option<wire::Abi>, addr: Address) -> Option<Address> {
    if abi != Some(wire::Abi::O32) { return None; }
    let signed = sign_extend_word(addr.pc);
    let unsigned = u64::from(addr.pc as u32);
    let alias = if addr.pc == unsigned { signed } else if addr.pc == signed { unsigned } else { return None; };
    (alias != addr.pc).then_some(Address { pc: alias, ..addr })
}

fn key(abi: Option<wire::Abi>, addr: Address) -> u64 {
    if abi == Some(wire::Abi::Aapcs) {
        addr.pc | u64::from(addr.context == arch_gba::THUMB)
    } else {
        addr.pc
    }
}

fn direct_target(context: &Operand, target: &Operand) -> Option<Address> {
    let (Operand::Imm(ctx), Operand::Imm(pc)) = (context, target) else { return None; };
    Some(Address { context: ContextId(ctx.low_u64() as u32), pc: pc.low_u64() })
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
        let link = c.link_register.as_ref().map(|r| r.resolve(c.abi).map(RegId)).transpose()?;
        let return_address = match abi.map(|a| a.return_address) {
            Some(AbiReturn::Stack { context, endian }) => {
                if link.is_some() { return Err("link_register does not apply to a stack return ABI".into()); }
                if c.big_endian != (endian == Endian::Big) { return Err("contract endianness conflicts with stack ABI".into()); }
                let a = abi.ok_or("stack return requires ABI")?;
                ReturnAddress::Stack(StackReturn {
                    sp: a.stack_pointer, width: a.pointer_width, endian, context,
                    adjust: a.call_return_stack_adjust, alignment: 16, sentinel: STACK_RETURN,
                })
            }
            Some(AbiReturn::Link { reg, .. }) => ReturnAddress::Link(link.unwrap_or(reg)),
            Some(AbiReturn::Interwork { reg }) if setup.lifted => ReturnAddress::Interwork {
                reg: link.unwrap_or(reg), arm: arch_gba::ARM, thumb: arch_gba::THUMB,
            },
            Some(AbiReturn::Interwork { reg }) => ReturnAddress::Link(link.unwrap_or(reg)),
            None | Some(AbiReturn::None) => ReturnAddress::Link(link.ok_or("link_register or a return ABI is required")?),
        };
        let result = c.result_register.as_ref().map(|r| r.resolve(c.abi).map(RegId)).transpose()?
            .or_else(|| abi.and_then(|a| a.results.first().copied())).ok_or("result_register or an ABI is required")?;
        let mut registers = c.reset_registers(c.abi)?;
        let state = c.state.resolve(c.abi, &registers).map_err(|e| format!("state: {e}"))?;
        fits(c.initial, state.1)?;
        if setup.entry.is_none() {
            setup.entry = c.entry.as_ref().map(wire::Entry::address).transpose()?;
        }
        if setup.targets.is_empty() {
            for &pc in p.bodies.keys() {
                setup.targets.insert(Address { pc, context: ContextId(0) }, pc);
            }
            if setup.entry.is_some() {
                setup.tails.extend(p.handlers.iter().map(|&pc| (Address { pc, context: ContextId(0) }, pc)));
            }
        }
        for &pc in &c.assume_disjoint {
            let addr = if setup.lifted {
                c.abi.and_then(|a| (a.frame().code_pointer)(pc)).unwrap_or(Address { pc, context: ContextId(0) })
            } else {
                Address { pc, context: ContextId(0) }
            };
            setup.targets.entry(addr).or_insert(pc);
        }
        let contexts: BTreeMap<_, _> = setup.targets.iter().map(|(a, &pc)| (pc, a.context)).collect();
        if p.handlers.len() > 64
            || (setup.entry.is_none() && p.handlers.is_empty())
            || !setup.entry.iter().chain(&p.handlers).all(|pc| p.bodies.contains_key(pc))
        {
            return Err("expected an admitted entry or 1..64 admitted handlers".into());
        }
        let mut cells = Vec::new();
        let mut locations = vec![state];
        let mut axes = Vec::new();
        let mut axis_names = Vec::new();
        let mut names = BTreeSet::new();
        for i in &c.inputs {
            if i.name.is_empty() || !names.insert(&i.name) || i.name.starts_with("call_ret@") {
                return Err("empty or duplicate input dimension".into());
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
            let width = Width::new(i.width).filter(|w| w.bits() <= 64).ok_or("invalid reset width")?;
            fits(i.value, width)?;
            memory.push((i.address, width, i.value));
            locations.push((Location::Ram(i.address), width));
        }
        if let ReturnAddress::Stack(stack) = return_address {
            if locations.iter().any(|&(loc, _)| loc == Location::Register(stack.sp)) {
                return Err("state or input register overlaps the ABI stack pointer".into());
            }
            let start = *registers.entry(stack.sp).or_insert(STACK_SP);
            stack.after(start)?;
            if p.bodies.contains_key(&STACK_RETURN) || setup.targets.keys().any(|at| at.pc == STACK_RETURN)
                || p.immutable.iter().chain(&setup.initial_data)
                    .any(|(b, d)| overlaps_span(Cell { address: STACK_RETURN, width: 8 }, STACK_RETURN, *b, d))
            {
                return Err("stack return sentinel overlaps the image or admitted code".into());
            }
            memory.push((start, stack.width, STACK_RETURN));
            locations.push((Location::Ram(start), stack.width));
        }
        // Explicit reset bindings win over initial image data and default registers.
        setup.registers.append(&mut registers);
        let registers = std::mem::take(&mut setup.registers);
        let mut ram = Vec::<Cell>::new();
        let mut reg_cells = BTreeSet::new();
        for (loc, width) in locations {
            let address = match loc {
                Location::Ram(address) => address,
                Location::Register(reg) => {
                    if !reg_cells.insert(reg) { return Err("overlapping register state or input cells".into()); }
                    continue;
                }
            };
            let cell = Cell { address, width: width.bits() };
            let end = cell.end()?;
            for &prior in &ram {
                if cell.overlaps(prior)? { return Err("overlapping reset, state, input or ABI return cells".into()); }
            }
            if p.immutable.iter().any(|(b, d)| overlaps_span(cell, end, *b, d)) {
                return Err("declared mutable cell overlaps immutable bytes".into());
            }
            if overlaps_code(cell, end, &setup.protected_code) {
                return Err("declared mutable cell overlaps decoded boot code".into());
            }
            ram.push(cell);
        }
        let exe = p
            .bodies
            .iter()
            .map(|(&pc, f)| Ok((pc, Executable::new(f)?)))
            .collect::<Result<_, String>>()?;
        let mut mode = BTreeMap::new();
        let mut calls = BTreeMap::new();
        let result_is_state = state.0 == Location::Register(result);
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
                    context,
                    target,
                    ..
                } = &b.term
                else {
                    continue;
                };
                let Some(addr) = direct_target(context, target) else {
                    open.insert(format!("indirect at {pc:#x} bb{n}"));
                    continue;
                };
                let Some(&dest) = setup.targets.get(&addr)
                    .or_else(|| call_alias(c.abi, addr).and_then(|alias| setup.targets.get(&alias))) else {
                    open.insert(format!("{:#x}", key(c.abi, addr)));
                    continue;
                };
                let kind = if let Some(body) = p.bodies.get(&dest) {
                    if setup.lifted || result_is_state || matches!(return_address, ReturnAddress::Stack(_)) {
                        Helper::Execute
                    } else if let Some(&known) = mode.get(&dest) {
                        known
                    } else {
                        classify_at(body, c, state)?
                    }
                } else if c.assume_disjoint.contains(&dest) {
                    if result_is_state {
                        return Err("an abstract helper result cannot overwrite the state register".into());
                    }
                    if matches!(return_address, ReturnAddress::Stack(stack) if stack.sp == result) {
                        return Err("an abstract helper result cannot overwrite the ABI stack pointer".into());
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
            state,
            state_validity: match state.0 {
                Location::Register(reg) if setup.lifted && matches!(c.abi, Some(wire::Abi::Sysv | wire::Abi::Win64)) =>
                    crate::eval_status::validity(reg),
                Location::Ram(_) | Location::Register(_) => None,
            },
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

    fn entry(&self, state: u64) -> Result<u64, String> {
        self.setup.entry.or_else(|| match self.program.handlers.as_slice() {
            [only] if self.contract.table.is_none() => Some(*only),
            handlers => usize::try_from(state).ok().and_then(|i| handlers.get(i)).copied(),
        }).ok_or_else(|| format!("open state {state}: outside declared table"))
    }

    fn endian(&self) -> Endian {
        if self.contract.big_endian { Endian::Big } else { Endian::Little }
    }

    fn context(&self, pc: u64) -> ContextId {
        self.contexts.get(&pc).copied().unwrap_or(ContextId(0))
    }

    fn stack_frame(&self, bus: &Bus<'_>, token: u64, parent: Option<&StackFrame>) -> Result<Option<StackFrame>, String> {
        let ReturnAddress::Stack(stack) = self.return_address else { return Ok(None); };
        let entry = bus.host.regs.get(&stack.sp).copied().unwrap_or_default();
        let after = stack.after(entry)?;
        if parent.is_some_and(|p| after > p.entry || token == stack.sentinel)
            || bus.read(Cell { address: entry, width: stack.width.bits() }, stack.endian)? != token
        {
            return Err("ABI stack slot does not hold a pushed continuation return PC".into());
        }
        Ok(Some(StackFrame { entry, after, token }))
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
            return Err("state-mutating call depth exceeded".into());
        }
        let read_reg = |bus: &Bus<'_>, reg| bus.host.regs.get(&reg).copied().unwrap_or(0);
        let token = match self.return_address {
            ReturnAddress::Link(reg) | ReturnAddress::Interwork { reg, .. } => read_reg(bus, reg),
            ReturnAddress::Stack(_) => stack.as_ref().ok_or("missing stack boundary")?.token,
        };
        let returned = self.return_address.target(token, self.context(pc));
        let check_sp = |bus: &Bus<'_>, tail: bool| {
            if let (ReturnAddress::Stack(abi), Some(frame)) = (self.return_address, &stack)
                && read_reg(bus, abi.sp) != if tail { frame.entry } else { frame.after }
            {
                return Err("ABI stack pointer mismatch at return or tail transfer".into());
            }
            Ok(())
        };
        let mut m = self.exe[&pc].start(&[])?;
        loop {
            *fuel = fuel
                .checked_sub(1)
                .ok_or("machine tick instruction budget exceeded")?;
            let site = m.site().ok_or("stopped before return")?;
            match m.step(bus)? {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Return(_)) => return check_sp(bus, false),
                Step::Exit(Exit::IndirectJump(addr)) if addr == returned => return check_sp(bus, false),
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
                    let callee_stack = if matches!(self.return_address, ReturnAddress::Stack(_)) {
                        let resume = *self.setup.continuations.get(&(pc, at)).ok_or("stack call requires continuation PC provenance")?;
                        self.stack_frame(bus, resume, stack.as_ref())?
                    } else {
                        None
                    };
                    if self.setup.max_tick_calls.is_some_and(|max| events.len() >= max) {
                        return Err("inline contract tick call budget exceeded".into());
                    }
                    events.push(format!("call {dest:#x}"));
                    match self.mode.get(&dest).ok_or("unclassified helper")? {
                        Helper::Execute => {
                            self.invoke((dest, callee_stack), bus, letter, events, fuel, depth + 1)?
                        }
                        Helper::Disjoint | Helper::Private | Helper::Assumed => {
                            if let (ReturnAddress::Stack(abi), Some(frame)) = (self.return_address, callee_stack) {
                                bus.host.regs.insert(abi.sp, frame.after);
                            }
                            bus.host.regs.insert(self.result, letter[self.predicates[&(pc, at)]]);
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
        let pc = self.entry(state)?;
        let endian = self.endian();
        let mut host = Host { regs: self.registers.clone(), ram: BTreeMap::new() };
        for &(addr, width, value) in &self.memory {
            host.set_cell((Location::Ram(addr), width), value, endian)?;
        }
        for ((&loc, &(width, _)), &v) in self.cells.iter().zip(&self.axes).zip(letter) {
            host.set_cell((loc, width), v, endian)?;
        }
        host.set_cell(self.state, state, endian)?;
        let mut emits = Vec::new();
        let mut bus = Bus {
            host: &mut host,
            immutable: &self.program.immutable,
            initial_data: &self.setup.initial_data,
            protected_code: &self.setup.protected_code,
        };
        let stack = self.stack_frame(&bus, STACK_RETURN, None)?;
        self.invoke(
            (pc, stack),
            &mut bus,
            letter,
            &mut emits,
            &mut 10000,
            0,
        )?;
        if self.state_validity.is_some_and(|id| host.regs.get(&id).copied().unwrap_or_default() & 1 == 0) {
            return Err("undefined architectural state at tick return".into());
        }
        Ok(tree::Observation {
            next: host.get_cell(self.state, endian)?,
            emits,
        })
    }
}

pub(super) fn run(args: &[OsString], out: &mut impl Write) -> Result<(), String> {
    let (path, options) = args.split_first().ok_or(USAGE)?;
    let path = Path::new(path);
    let mut c: Contract =
        serde_json::from_slice(&ir_core::io::read_file(path, 1 << 20).map_err(|e| e.to_string())?)
            .map_err(|e| format!("{}: {e}", path.display()))?;
    let (program, setup, format) = image::load(path, options, &mut c)?;
    write(out, &c, &program, setup, format)
}

fn write(out: &mut impl Write, c: &Contract, program: &Program, setup: Setup, format: &str) -> Result<(), String> {
    let m = Machine::with_setup(c, program, setup)?;
    let helpers: BTreeMap<_, _> = m
        .mode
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
    let Some(axes) = m.finite_axes() else {
        return symbolic::run(&m, helpers, format, out);
    };
    let tree = tree::learn(c.initial, &axes, |s, l| m.step(s, l))?;
    let scope = "finite reset alphabet: only the state field persists; uninitialized RAM/registers zero; abstract helpers return normally, preserve all other memory/registers, and emit the call label; predicate returns are per-target 0/1 per tick. SAT equivalence against the enumerated ir-eval transition relation, not unrestricted firmware equivalence";
    match format{"json"=>{serde_json::to_writer_pretty(&mut *out,&json!({"format":"custom-ir-machine-v1","scope":scope,"contract":c,"axes":axes,"helpers":helpers,"machine":tree})).map_err(|e|e.to_string())?;writeln!(out)},"text"=>{writeln!(out,"{scope}\n{} membership queries; {} SAT equivalence queries; {} replayed counterexamples",tree.membership_queries,tree.equivalence_queries,tree.replayed_counterexamples.len()).map_err(|e|e.to_string())?;
        for (pc,kind) in helpers{writeln!(out,"helper {pc}: {kind}").map_err(|e|e.to_string())?;}for row in tree.transitions{writeln!(out,"{} -- {:?} --> {}; emits: {}",row.state,row.guard,row.output.next,row.output.emits.join(", ")).map_err(|e|e.to_string())?;}Ok(())},_=>return Err("expected --format text or json".into())}.map_err(|e:std::io::Error|e.to_string())
}
