//! Recover a bounded reset machine's persistent tuple and post-tick outputs.
use arch_common::{MachineTarget, ReturnAddress as AbiReturn, call::ReturnStorage};
use ir_core::{
    ast::{Access, Bits, BlockId, ContextId, Endian, Function, Op, Operand, RegId, Term, Width},
    provenance::{Address, Site},
};
use ir_eval::{Event, Executable, Exit, MachineEnv, Step};
use ir_sat::machine::{Domain, Location, ResetPolicy, TickReturn};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    io::Write,
    path::{Path, PathBuf},
};
mod image;
pub(super) mod scaffold;
mod symbolic;
#[cfg(test)]
mod tests;
mod tree;
pub(super) mod wire;

pub(super) const USAGE: &str = r#"Usage: custom-ir learn [--] MACHINE.json [IMAGE] [--assume-default-mxcsr]
           [--include-initial-data] [--format text|json]
       custom-ir learn --scaffold --index INDEX
           (--entry SEL | --handlers SEL,... | --handler SEL ...) [--format json]

Recover transitions, ordered calls and post-tick observations under a reset
contract. Only the declared state persists. This is not a whole-program proof.
Example: custom-ir learn machine.json --elf app.elf --format json

  --scaffold prints a starter JSON contract from indexed reads, writes and calls.
  Choose a dispatcher with --entry or 1 to 64 ordered handlers by name or PC.
  Use repeated --handler for names containing commas. Do not pass MACHINE.json.
  Review the suggested cells, bases, initial values, domains and helper assumptions
  before using the output. The command does not write a contract file.

  For learning, put MACHINE.json first (up to 1 MiB; use -- before a path
  starting with --). Output defaults to text. --format json includes the
  contract, helper classifications, transitions and replayed counterexamples.
  IMAGE: --elf FILE [--base HEX] | --pe FILE [--base HEX] | --real [DIR] |
         --real --checkout DIR | --n64 ROM [--project DIR]
  --base sets the load address for PIE or PE (defaults: 0x555555554000 or PE
  preferred base). --real requires a matched GBA ELF and ROM directory; omit
  DIR for the configured checkout. Images infer the ABI.
  --assume-default-mxcsr seeds default x86 floating-point controls.
  --include-initial-data seeds writable ELF/PE data before explicit resets
  or maps the N64 boot payload read-only. Both options are off by default.
  --project selects an N64 table declared with big_endian=true, immutable
  boot ranges and code ranges. Do not combine with entry, handlers, bodies
  or either initialization flag.

MACHINE.json:
  Select entry (address or available symbol), one dispatcher in handlers, or
  1 to 64 ordered handler addresses or an immutable table {address,count}.
  With entry, handlers or table admit indirect destinations. Otherwise the
  first state cell indexes multiple handlers or a table. Without an image,
  supply bodies mapping addresses to L1 files relative to MACHINE.json, not a table.
  Set abi to o32, aapcs, sysv or win64 for named registers. Without an ABI,
  supply numeric result_register and link_register. With an ABI, result_register
  defaults to its first result register. Stack ABIs seed a return slot at entry SP;
  stack calls require lifted continuation PCs. For link returns, keep the reset
  target distinct from admitted code.

  Use state (one unnamed cell) and scalar initial, or states (1 to 4 named
  cells) and a matching initial array. Optional observe adds 1 to 4 named
  output cells in declaration order. max_states limits reachable states
  (default 64, or 256 with states or observe; maximum 2048).
  RAM cells: {address,width} or {reg,offset,width} relative to an explicit
  reset register. Width is 8, 16, 32 or 64 bits; offset is signed bytes.
  Register cells: {register,width} for 1 to 64 low bits within the register.
  Use decimal values or quoted 0x hex for addresses and values.
  Optional registers (name to value) and memory [{address,width,value}]
  set reset values. Other uninitialized RAM and registers start at zero.
  Keep state, inputs, reset RAM and the ABI return location disjoint.

  Each item in inputs needs a unique name, a cell and exactly one of values
  (nonempty list), range [lo,hi] inclusive or domain "full". Values-only
  contracts enumerate up to 1024 combinations including abstract helper returns.
  Any range or full domain selects symbolic equivalence. A concrete tick
  can execute up to 10000 IR steps with at most 6 nested calls.
  assume_disjoint lists direct helper addresses to abstract: assume normal
  return, preserve other state and use one Boolean result per target per tick.
  private_stack enables ABI frame checks for helper returns in supplied IR;
  writes that may alias RAM state still execute."#;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct CellSpec {
    #[serde(default, deserialize_with = "present", skip_serializing_if = "Option::is_none")]
    name: Option<String>,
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
                if ![base, start, end].into_iter().all(arch_common::registers::x86::canonical)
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
            _ => Err(format!("input {:?}: specify exactly one of a nonempty values list, an inclusive range [lo,hi], or domain \"full\"; values must fit {} bits", self.name, width.bits())),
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
fn present<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(d: D) -> Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

pub(super) const MAX_CELLS: usize = 4;
pub(super) const MAX_STATES: usize = 2048;

// A basis key is copied frequently during replay. Keep even four-cell keys
// inline, and distinguish a one-element tuple from the legacy scalar wire form.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct State {
    values: [u64; MAX_CELLS],
    tuple_len: usize,
}

impl State {
    fn scalar(value: u64) -> Self {
        let mut values = [0; MAX_CELLS];
        values[0] = value;
        Self { values, tuple_len: 0 }
    }

    fn cells(&self) -> &[u64] { &self.values[..self.tuple_len.max(1)] }

    fn with_cells(mut self, cells: &[u64]) -> Self {
        self.values[..self.tuple_len.max(1)].copy_from_slice(cells);
        self
    }
}

impl<'de> Deserialize<'de> for State {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        #[serde(untagged)]
        enum Initial {
            Scalar(#[serde(deserialize_with = "wire::scalar")] u64),
            Tuple(#[serde(deserialize_with = "wire::numbers")] Vec<u64>),
        }
        match Initial::deserialize(d)? {
            Initial::Scalar(value) => Ok(Self::scalar(value)),
            Initial::Tuple(v) if (1..=MAX_CELLS).contains(&v.len()) =>
                Ok(Self { values: [0; MAX_CELLS], tuple_len: v.len() }.with_cells(&v)),
            Initial::Tuple(_) => Err(serde::de::Error::custom("initial must contain 1..=4 values")),
        }
    }
}

impl Serialize for State {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        if self.tuple_len == 0 { self.values[0].serialize(s) } else { self.cells().serialize(s) }
    }
}

impl std::fmt::Display for State {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.tuple_len == 0 { write!(f, "{}", self.values[0]) } else { write!(f, "{:?}", self.cells()) }
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Contract {
    #[serde(default)]
    abi: Option<wire::Abi>,
    #[serde(default)]
    private_stack: bool,
    initial: State,
    #[serde(default, deserialize_with = "present", skip_serializing_if = "Option::is_none")]
    state: Option<CellSpec>,
    #[serde(default, deserialize_with = "present", skip_serializing_if = "Option::is_none")]
    states: Option<Vec<CellSpec>>,
    #[serde(default, deserialize_with = "present", skip_serializing_if = "Option::is_none")]
    observe: Option<Vec<CellSpec>>,
    #[serde(default, deserialize_with = "present", skip_serializing_if = "Option::is_none")]
    max_states: Option<usize>,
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

// Charge retained history and output before cloning words or expanding
// decision trees. A state count alone does not bound the sum of word lengths.
struct HistoryBudget(usize);

impl HistoryBudget {
    fn new() -> Self { Self(1 << 20) }

    fn charge(&mut self, units: usize) -> Result<(), String> {
        self.0 = self.0.checked_sub(units)
            .ok_or("incomplete equivalence: aggregate replay and transition output budget exceeded")?;
        Ok(())
    }

    fn replay(&mut self, prefix: usize, letter_units: usize) -> Result<(), String> {
        self.charge(32 + (prefix + 1) * letter_units)
    }
}

impl Contract {
    fn extended(&self) -> bool {
        self.states.is_some() || self.observe.is_some() || self.max_states.is_some()
    }

    fn state_limit(&self) -> usize { self.max_states.unwrap_or(if self.extended() { 256 } else { 64 }) }

    fn refinement_limit(&self, widths: &[Width]) -> usize {
        if self.extended() && matches!(widths, [Width::B8]) { 256 } else { 64 }
    }

    fn state_specs(&self) -> Result<&[CellSpec], String> {
        if !(1..=MAX_STATES).contains(&self.state_limit()) {
            return Err(format!("max_states must be in 1..={MAX_STATES}"));
        }
        let states = match (&self.state, &self.states) {
            (Some(cell), None) if cell.name.is_none() && self.initial.tuple_len == 0 => std::slice::from_ref(cell),
            (None, Some(cells)) if !cells.is_empty() && cells.len() == self.initial.tuple_len => cells,
            _ => return Err("specify exactly one of state with scalar initial or states (1..=4 named cells) with matching initial array".into()),
        };
        let mut names = BTreeSet::new();
        for cells in self.states.iter().chain(&self.observe) {
            if !(1..=MAX_CELLS).contains(&cells.len()) { return Err("states and observe require 1..=4 cells".into()); }
            for cell in cells {
                let name = cell.name.as_deref().ok_or("each cell in states or observe requires a name")?;
                if name.trim().is_empty() || name.len() > MAX_INPUT_NAME_BYTES || name.starts_with("call_ret@")
                    || !names.insert(name) || self.inputs.iter().any(|i| i.name == name)
                {
                    return Err(format!("invalid state or observation name {name:?}; choose a distinct, nonempty name of at most {MAX_INPUT_NAME_BYTES} bytes without the reserved call_ret@ prefix"));
                }
            }
        }
        Ok(states)
    }

    fn resolve_states(&self, abi: Option<wire::Abi>, regs: &BTreeMap<RegId, u64>) -> Result<Vec<(Location, Width)>, String> {
        self.state_specs()?.iter().zip(self.initial.cells()).map(|(spec, &value)| {
            let cell = spec.resolve(abi, regs).map_err(|e| format!("state: {e}"))?;
            fits(value, cell.1)?;
            // Legacy low-bit register cells can explicitly seed their upper bits.
            if self.states.is_some() && matches!(cell.0, Location::Register(id) if regs.contains_key(&id)) {
                return Err("overlapping state and reset register".into());
            }
            Ok(cell)
        }).collect()
    }

    fn resolve_observe(&self, abi: Option<wire::Abi>, regs: &BTreeMap<RegId, u64>) -> Result<Vec<(Location, Width)>, String> {
        self.observe.iter().flatten().map(|spec| spec.resolve(abi, regs).map_err(|e| format!("observe: {e}"))).collect()
    }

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
        self.state_specs()?;
        let mut names = BTreeSet::new();
        for input in &self.inputs {
            if input.name.is_empty() || input.name.starts_with("call_ret@") || !names.insert(&input.name) {
                return Err("input names must be nonempty and unique; the call_ret@ prefix is reserved for helper results".into());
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
            self.resolve_states(Some(abi), &regs)?;
            self.resolve_observe(Some(abi), &regs)?;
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
    layout: Option<&'static ir_core::observation::ReplayLayout>,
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
    observations: ir_eval::ObservationState,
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
    fn get_cell(&self, (location, width): (Location, Width), endian: Endian) -> Result<u64, String> {
        match location {
            Location::Ram(address) => self.read(Cell { address, width: width.bits() }, endian),
            Location::Register(reg) => Ok(self.host.regs.get(&reg).copied().unwrap_or_default() & mask(width)),
        }
    }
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
    fn observations(&mut self) -> Option<&mut ir_eval::ObservationState> { Some(&mut self.host.observations) }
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
            if matches!(inst.op, Op::WriteReg(reg, _) if states.iter().any(|s| s.0 == Location::Register(reg))) {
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
                let Location::Ram(address) = location else { continue };
                // Even a local slot can alias state without a caller SP proof.
                let Operand::Imm(p) = &inst.args[0] else { return Ok(Helper::Execute) };
                let store = Cell { address: p.low_u64(), width: access.width.bits() };
                let state = Cell { address, width: width.bits() };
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
        addr.pc | u64::from(addr.context == arch_common::registers::gba::THUMB)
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
        let result = c.result_register.as_ref().map(|r| r.resolve(c.abi).map(RegId)).transpose()?
            .or_else(|| abi.and_then(|a| a.results.first().copied())).ok_or("result_register or an ABI is required")?;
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
                setup.targets.insert(Address { pc, context: ContextId(0) }, pc);
            }
            if setup.entry.is_some() {
                setup.tails.extend(p.handlers.iter().map(|&pc| (Address { pc, context: ContextId(0) }, pc)));
            }
        }
        let contexts: BTreeMap<_, _> = setup.targets.iter().map(|(a, &pc)| (pc, a.context)).collect();
        if p.handlers.len() > 64
            || (setup.entry.is_none() && p.handlers.is_empty())
            || !setup.entry.iter().chain(&p.handlers).all(|pc| p.bodies.contains_key(pc))
        {
            return Err("provide an entry or 1 to 64 handlers; every selected address needs a function body".into());
        }
        let root = setup.entry.unwrap_or_else(|| p.handlers[0]);
        let context = contexts[&root];
        let return_address = match abi.map(|a| a.return_address) {
            Some(AbiReturn::Link { reg, .. } | AbiReturn::Interwork { reg }) if !setup.lifted =>
                TickReturn::SyntheticLink { reg: link.unwrap_or(reg), context },
            None | Some(AbiReturn::None) => TickReturn::SyntheticLink {
                reg: link.ok_or("link_register or a return ABI is required")?, context,
            },
            Some(AbiReturn::Stack { .. } | AbiReturn::Link { .. } | AbiReturn::Interwork { .. }) => {
                let model = c.abi.ok_or("missing machine ABI")?;
                let image = match model {
                    wire::Abi::O32 => MachineTarget::MIPS_O32,
                    wire::Abi::Aapcs => MachineTarget::GBA,
                    wire::Abi::Sysv => MachineTarget::X86_SYSV,
                    wire::Abi::Win64 => MachineTarget::X86_WIN64,
                };
                let target = if setup.lifted { image } else {
                    let profile = arch_common::TargetProfile::for_format(image.profile().isa(), arch_common::BinaryFormat::Raw)
                        .ok_or("invalid raw image")?;
                    MachineTarget::bind(profile, image.abi_id()).map_err(|e| e.to_string())?
                };
                let pc = target.pc(context, 0).map_err(|e| e.to_string())?;
                let boundary = target.return_boundary(pc).map_err(|e| e.to_string())?;
                match boundary.storage() {
                    ReturnStorage::Stack { endian, .. } => {
                        if link.is_some() { return Err("link_register does not apply to a stack return ABI".into()); }
                        if c.big_endian != (endian == Endian::Big) { return Err("contract endianness conflicts with stack ABI".into()); }
                    }
                    ReturnStorage::Link { reg } => {
                        if link.is_some_and(|r| r != reg) { return Err("link_register conflicts with image ABI".into()); }
                    }
                }
                let reset = ResetPolicy { sentinel: STACK_RETURN, alignment: target.abi().entry_stack_congruence().modulus };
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
            let width = Width::new(i.width).filter(|w| w.bits() <= 64).ok_or("invalid reset width")?;
            fits(i.value, width)?;
            memory.push((i.address, width, i.value));
            locations.push((Location::Ram(i.address), width));
        }
        if let Some((sp, width, _, adjust, reset)) = return_address.stack() {
            let start = *registers.entry(sp).or_insert(STACK_SP);
            reset.after(start, adjust)?;
            if p.bodies.contains_key(&STACK_RETURN) || setup.targets.keys().any(|at| at.pc == STACK_RETURN)
                || p.immutable.iter().chain(&setup.initial_data)
                    .any(|(b, d)| overlaps_span(Cell { address: STACK_RETURN, width: 8 }, STACK_RETURN, *b, d))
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
        return_address.validate_reset(&registers, &states, &cells, contexts[&root], &p.bodies, &setup.tails)?;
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
                    if setup.lifted || result_is_state || !observe.is_empty() || return_address.stack().is_some() {
                        Helper::Execute
                    } else if let Some(&known) = mode.get(&dest) {
                        known
                    } else {
                        classify_at(body, c, &states)?
                    }
                } else if c.assume_disjoint.contains(&dest) {
                    if result_is_state {
                        return Err("an abstract helper result cannot overwrite the state register".into());
                    }
                    if matches!(return_address.storage(), ReturnStorage::Stack { sp, .. } if sp == result) {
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
            validity: states.iter().chain(&observe).filter_map(|&(location, _)| match location {
                Location::Register(reg) => setup.layout.and_then(|layout| layout.slot(reg)),
                Location::Ram(_) => None,
            }).collect(),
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
        self.setup.entry.or_else(|| match self.program.handlers.as_slice() {
            [only] if self.contract.table.is_none() => Some(*only),
            handlers => usize::try_from(state.values[0]).ok().and_then(|i| handlers.get(i)).copied(),
        }).ok_or_else(|| format!("open state {state}: first cell must index one of {} handlers (zero-based)", self.program.handlers.len()))
    }

    fn endian(&self) -> Endian {
        if self.contract.big_endian { Endian::Big } else { Endian::Little }
    }

    fn context(&self, pc: u64) -> ContextId {
        self.contexts.get(&pc).copied().unwrap_or(ContextId(0))
    }

    fn stack_frame(&self, bus: &Bus<'_>, token: u64, parent: Option<&StackFrame>) -> Result<Option<StackFrame>, String> {
        let Some((sp, width, endian, adjust, reset)) = self.return_address.stack() else { return Ok(None); };
        let entry = bus.host.regs.get(&sp).copied().unwrap_or_default();
        let after = reset.after(entry, adjust)?;
        if parent.is_some_and(|p| after > p.entry || token == reset.sentinel)
            || bus.read(Cell { address: entry, width: width.bits() }, endian)? != token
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
            return Err(format!("handler {pc:#x}: exceeded the limit of 6 nested calls in one tick"));
        }
        let read_reg = |bus: &Bus<'_>, reg| bus.host.regs.get(&reg).copied().unwrap_or(0);
        let token = match self.return_address.storage() {
            ReturnStorage::Link { reg } => read_reg(bus, reg),
            ReturnStorage::Stack { .. } => stack.as_ref().ok_or("missing stack boundary")?.token,
        };
        let returned = self.return_address.target(token)?;
        let check_sp = |bus: &Bus<'_>, tail: bool| {
            if let (ReturnStorage::Stack { sp, .. }, Some(frame)) = (self.return_address.storage(), &stack)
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
                            if let (ReturnStorage::Stack { sp, .. }, Some(frame)) = (self.return_address.storage(), callee_stack) {
                                bus.host.regs.insert(sp, frame.after);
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
    fn step(&self, state: State, letter: &[u64]) -> Result<tree::Observation, String> {
        let pc = self.entry(state)?;
        let endian = self.endian();
        let mut host = Host { regs: self.registers.clone(), ..Default::default() };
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
        self.invoke(
            (pc, stack),
            &mut bus,
            letter,
            &mut emits,
            &mut 10000,
            0,
        )?;
        if self.validity.iter().any(|&slot| !bus.host.observations.valid(slot)) {
            return Err("undefined architectural state at tick return".into());
        }
        let mut next = state;
        for (slot, &cell) in next.values.iter_mut().zip(&self.states) {
            *slot = bus.get_cell(cell, endian)?;
        }
        let observed = self.observe.iter().map(|&cell| bus.get_cell(cell, endian)).collect::<Result<_, _>>()?;
        Ok(tree::Observation { next, observed, emits })
    }
}

enum Invocation<'a> {
    Contract { path: &'a Path, options: &'a [OsString] },
    Scaffold { before: &'a [OsString], after: &'a [OsString] },
}

fn invocation(args: &[OsString]) -> Result<Invocation<'_>, String> {
    let (first, rest) = args.split_first().ok_or(USAGE)?;
    if first == "--" {
        let (path, options) = rest.split_first().ok_or(USAGE)?;
        return Ok(Invocation::Contract { path: Path::new(path), options });
    }
    let starts_with_option = first.as_encoded_bytes().starts_with(b"--");
    let mut flags = args.iter().enumerate();
    while let Some((index, flag)) = flags.next() {
        if flag == "--" { break; }
        if flag == "--scaffold" {
            if !starts_with_option {
                return Err(format!("--scaffold does not take a MACHINE.json path\n{USAGE}"));
            }
            return Ok(Invocation::Scaffold { before: &args[..index], after: &args[index + 1..] });
        }
        // Selector operands may themselves look like flags.
        if matches!(flag.to_str(), Some("--entry" | "--handlers" | "--handler")) { flags.next(); }
    }
    if starts_with_option {
        return Err(format!("unknown option {}\n{USAGE}", first.to_string_lossy()));
    }
    Ok(Invocation::Contract { path: Path::new(first), options: rest })
}

pub(super) fn run(args: &[OsString], out: &mut impl Write) -> Result<(), String> {
    let (path, options) = match invocation(args)? {
        Invocation::Contract { path, options } => (path, options),
        Invocation::Scaffold { before, after } => return scaffold::run(before.iter().chain(after), out),
    };
    let mut c: Contract =
        serde_json::from_slice(&ir_core::io::read_file(path, 1 << 20).map_err(|e| format!("{}: {e}", path.display()))?)
            .map_err(|e| format!("{}: {e}", path.display()))?;
    let (program, setup, format) = image::load(path, options, &mut c)?;
    write(out, &c, &program, setup, format)
}

// Preserve legacy formatting. Compact tuple machines can have long access
// words even on byte-sized alphabets, especially with a payload counter.
fn write_json(out: &mut impl Write, c: &Contract, value: &serde_json::Value) -> Result<(), String> {
    if c.states.is_some() {
        serde_json::to_writer(out, value)
    } else {
        serde_json::to_writer_pretty(out, value)
    }.map_err(|e| e.to_string())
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
    let tree = tree::learn(c, &axes, |s, l| m.step(s, l))?;
    let scope = "finite reset alphabet: only the state field persists; uninitialized RAM/registers zero; abstract helpers return normally, preserve all other memory/registers, and emit the call label; predicate returns are per-target 0/1 per tick. SAT equivalence against the enumerated ir-eval transition relation, not unrestricted firmware equivalence";
    let scope = if c.states.is_some() || c.observe.is_some() {
        "PROVED for the finite reset alphabet against enumerated ir-eval transitions, including the complete next state, ordered calls and observations. Only state cells persist. Abstract helpers preserve other memory/registers and return a per-target per-tick Boolean. Not unrestricted firmware equivalence."
    } else { scope };
    match format {
        "json" => {
            write_json(out, c, &json!({"format":"custom-ir-machine-v1","scope":scope,
                "contract":c,"axes":axes,"helpers":helpers,"machine":tree}))?;
            writeln!(out)
        }
        "text" => {
            writeln!(out, "{scope}\n{} membership queries; {} SAT equivalence queries; {} replayed counterexamples",
                tree.membership_queries, tree.equivalence_queries, tree.replayed_counterexamples.len()).map_err(|e|e.to_string())?;
            for (pc, kind) in helpers { writeln!(out, "helper {pc}: {kind}").map_err(|e|e.to_string())?; }
            for row in tree.transitions {
                writeln!(out, "{} -- {:?} --> {}", row.state, row.guard, row.output).map_err(|e| e.to_string())?;
            }
            Ok(())
        }
        _ => return Err("expected --format text or json".into()),
    }.map_err(|e: std::io::Error| e.to_string())
}
