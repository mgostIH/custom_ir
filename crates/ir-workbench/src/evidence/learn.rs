//! Reset contracts and checked guest coordinates for bounded machine learning.
use ir_core::{
    ast::{Function, RegId, Width},
    provenance::Address,
};
use ir_sat::machine::Location;
pub use ir_sat::machine::learning::{MAX_CELLS, MAX_STATES, State};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
};
mod n64;
pub mod scaffold;
pub mod wire;
pub use n64::{ProjectProgram, from_project};
fn read_initial<'de, D: serde::Deserializer<'de>>(d: D) -> Result<State, D::Error> {
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum Initial {
        Scalar(#[serde(deserialize_with = "wire::scalar")] u64),
        Tuple(#[serde(deserialize_with = "wire::numbers")] Vec<u64>),
    }
    match Initial::deserialize(d)? {
        Initial::Scalar(value) => Ok(State::scalar(value)),
        Initial::Tuple(v) => State::tuple(&v).map_err(serde::de::Error::custom),
    }
}
fn save_initial<S: serde::Serializer>(initial: &State, s: S) -> Result<S::Ok, S::Error> {
    if initial.tuple_len() == 0 {
        initial.cells()[0].serialize(s)
    } else {
        initial.cells().serialize(s)
    }
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CellSpec {
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub name: Option<String>,
    #[serde(
        default,
        deserialize_with = "wire::optional_scalar",
        skip_serializing_if = "Option::is_none"
    )]
    pub address: Option<u64>,
    #[serde(
        default,
        deserialize_with = "wire::optional_register",
        skip_serializing_if = "Option::is_none"
    )]
    pub reg: Option<wire::Register>,
    #[serde(
        default,
        deserialize_with = "wire::optional_offset",
        skip_serializing_if = "Option::is_none"
    )]
    pub offset: Option<i128>,
    #[serde(
        default,
        deserialize_with = "wire::optional_register",
        skip_serializing_if = "Option::is_none"
    )]
    pub register: Option<wire::Register>,
    pub width: u16,
}

impl CellSpec {
    pub fn resolve(
        &self,
        abi: Option<wire::Abi>,
        regs: &BTreeMap<RegId, u64>,
    ) -> Result<(Location, Width), String> {
        resolve_cell(
            (
                self.address,
                self.reg.as_ref(),
                self.offset,
                self.register.as_ref(),
            ),
            self.width,
            abi,
            regs,
        )
    }
}

pub type Coordinates<'a> = (
    Option<u64>,
    Option<&'a wire::Register>,
    Option<i128>,
    Option<&'a wire::Register>,
);

pub fn resolve_cell(
    coords: Coordinates<'_>,
    width: u16,
    abi: Option<wire::Abi>,
    regs: &BTreeMap<RegId, u64>,
) -> Result<(Location, Width), String> {
    let w = Width::new(width)
        .filter(|w| w.bits() <= 64)
        .ok_or("cell width must be in 1..=64")?;
    let address = match coords {
        (Some(addr), None, None, None) => addr,
        (None, Some(reg), Some(offset), None) => {
            let last_byte = Cell::last_byte_offset(width)?;
            let id = RegId(reg.resolve(abi)?);
            let base = *regs
                .get(&id)
                .ok_or("relative cell requires an explicit initial value in registers")?;
            let a = abi.map(wire::Abi::frame);
            let word = a.map_or(Width::B64, |a| {
                a.pointer_displacement.word_width(a.pointer_width)
            });
            let o32 = abi == Some(wire::Abi::O32);
            if base > mask(word) && !(o32 && sign_extend_word(base) == base) {
                return Err("relative cell base exceeds the ABI pointer width".into());
            }
            let start = u64::try_from(i128::from(base) + offset)
                .map_err(|_| "relative cell address overflows the ABI address space")?;
            let end = start
                .checked_add(last_byte)
                .ok_or("relative cell extent overflows the ABI address space")?;
            if o32 {
                // The lifter adds the displacement to the actual 64-bit GPR.
                // Keep its zero- or sign-extended representation unchanged.
                if base >> 31 != start >> 31 || start >> 31 != end >> 31 {
                    return Err("relative cell crosses the ABI address gap or exceeds the ABI pointer width".into());
                }
            } else if matches!(abi, Some(wire::Abi::Sysv | wire::Abi::Win64)) {
                if ![base, start, end]
                    .into_iter()
                    .all(arch_common::registers::x86::canonical)
                    || base >> 47 != start >> 47
                    || start >> 47 != end >> 47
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
                let desc = abi
                    .lifter()
                    .register(id)
                    .ok_or("unknown architectural register ID")?;
                if w.bits() > desc.width.bits() {
                    return Err("cell width exceeds architectural register width".into());
                }
            }
            return Ok((Location::Register(id), w));
        }
        _ => {
            return Err(
                "cell must specify exactly one of address, reg with offset, or register".into(),
            );
        }
    };
    Cell { address, width }.end()?;
    Ok((Location::Ram(address), w))
}

#[derive(Clone, Copy, Debug)]
pub struct Cell {
    pub address: u64,
    pub width: u16,
}
impl Cell {
    pub fn last_byte_offset(width: u16) -> Result<u64, String> {
        if !matches!(width, 8 | 16 | 32 | 64) {
            return Err("cell width must be 8, 16, 32 or 64".into());
        }
        Ok(u64::from(width / 8) - 1)
    }

    pub fn end(self) -> Result<u64, String> {
        self.address
            .checked_add(Self::last_byte_offset(self.width)?)
            .ok_or_else(|| "cell wraps".into())
    }
    pub fn overlaps(self, other: Self) -> Result<bool, String> {
        Ok(self.address <= other.end()? && other.address <= self.end()?)
    }
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Init {
    #[serde(deserialize_with = "wire::scalar")]
    pub address: u64,
    pub width: u16,
    #[serde(deserialize_with = "wire::scalar")]
    pub value: u64,
}
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Input {
    pub name: String,
    // Keep these keys explicit: serde flatten does not support deny_unknown_fields.
    #[serde(
        default,
        deserialize_with = "wire::optional_scalar",
        skip_serializing_if = "Option::is_none"
    )]
    pub address: Option<u64>,
    #[serde(
        default,
        deserialize_with = "wire::optional_register",
        skip_serializing_if = "Option::is_none"
    )]
    pub reg: Option<wire::Register>,
    #[serde(
        default,
        deserialize_with = "wire::optional_offset",
        skip_serializing_if = "Option::is_none"
    )]
    pub offset: Option<i128>,
    #[serde(
        default,
        deserialize_with = "wire::optional_register",
        skip_serializing_if = "Option::is_none"
    )]
    pub register: Option<wire::Register>,
    pub width: u16,
    #[serde(
        default,
        deserialize_with = "wire::optional_numbers",
        skip_serializing_if = "Option::is_none"
    )]
    pub values: Option<Vec<u64>>,
    #[serde(
        default,
        deserialize_with = "wire::optional_numbers",
        skip_serializing_if = "Option::is_none"
    )]
    pub range: Option<Vec<u64>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub domain: Option<String>,
}

pub enum InputDomain<'a> {
    Values(&'a [u64]),
    Range(u64, u64),
}

impl Input {
    pub fn resolve(
        &self,
        abi: Option<wire::Abi>,
        regs: &BTreeMap<RegId, u64>,
    ) -> Result<(Location, Width), String> {
        resolve_cell(
            (
                self.address,
                self.reg.as_ref(),
                self.offset,
                self.register.as_ref(),
            ),
            self.width,
            abi,
            regs,
        )
        .map_err(|e| format!("input {}: {e}", self.name))
    }

    pub fn domain(&self, width: Width) -> Result<InputDomain<'_>, String> {
        let max = mask(width);
        match (&self.values, self.range.as_deref(), self.domain.as_deref()) {
            (Some(v), None, None) if !v.is_empty() && v.iter().all(|n| *n <= max) => {
                Ok(InputDomain::Values(v))
            }
            (None, Some([lo, hi]), None) if lo <= hi && *hi <= max => {
                Ok(InputDomain::Range(*lo, *hi))
            }
            (None, None, Some("full")) => Ok(InputDomain::Range(0, max)),
            _ => Err(format!(
                "input {:?}: specify exactly one of a nonempty values list, an inclusive range [lo,hi], or domain \"full\"; values must fit {} bits",
                self.name,
                width.bits()
            )),
        }
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Table {
    #[serde(deserialize_with = "wire::scalar")]
    pub address: u64,
    pub count: usize,
}
fn present<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(
    d: D,
) -> Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Contract {
    #[serde(default)]
    pub abi: Option<wire::Abi>,
    #[serde(default)]
    pub private_stack: bool,
    #[serde(serialize_with = "save_initial", deserialize_with = "read_initial")]
    pub initial: State,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub state: Option<CellSpec>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub states: Option<Vec<CellSpec>>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub observe: Option<Vec<CellSpec>>,
    #[serde(
        default,
        deserialize_with = "present",
        skip_serializing_if = "Option::is_none"
    )]
    pub max_states: Option<usize>,
    #[serde(default)]
    pub memory: Vec<Init>,
    #[serde(default)]
    pub inputs: Vec<Input>,
    #[serde(default, deserialize_with = "wire::registers")]
    pub registers: BTreeMap<String, u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub result_register: Option<wire::Register>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub link_register: Option<wire::Register>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub entry: Option<wire::Entry>,
    #[serde(default, deserialize_with = "wire::numbers")]
    pub handlers: Vec<u64>,
    #[serde(default, deserialize_with = "wire::bodies")]
    pub bodies: BTreeMap<u64, PathBuf>,
    #[serde(default)]
    pub table: Option<Table>,
    #[serde(default, deserialize_with = "wire::addresses")]
    pub assume_disjoint: BTreeSet<u64>,
    #[serde(default)]
    pub big_endian: bool,
}

pub const MAX_INPUTS: usize = 8;
pub const MAX_HANDLERS: usize = 64;
pub const MAX_HELPERS: usize = 128;
pub const MAX_INPUT_NAME_BYTES: usize = 128;

impl Contract {
    fn extended(&self) -> bool {
        self.states.is_some() || self.observe.is_some() || self.max_states.is_some()
    }

    pub fn state_limit(&self) -> usize {
        self.max_states
            .unwrap_or(if self.extended() { 256 } else { 64 })
    }

    pub fn refinement_limit(&self, widths: &[Width]) -> usize {
        if self.extended() && matches!(widths, [Width::B8]) {
            256
        } else {
            64
        }
    }

    pub fn state_specs(&self) -> Result<&[CellSpec], String> {
        if !(1..=MAX_STATES).contains(&self.state_limit()) {
            return Err(format!("max_states must be in 1..={MAX_STATES}"));
        }
        let states = match (&self.state, &self.states) {
            (Some(cell), None) if cell.name.is_none() && self.initial.tuple_len() == 0 => std::slice::from_ref(cell),
            (None, Some(cells)) if !cells.is_empty() && cells.len() == self.initial.tuple_len() => cells,
            _ => return Err("specify exactly one of state with scalar initial or states (1..=4 named cells) with matching initial array".into()),
        };
        let mut names = BTreeSet::new();
        for cells in self.states.iter().chain(&self.observe) {
            if !(1..=MAX_CELLS).contains(&cells.len()) {
                return Err("states and observe require 1..=4 cells".into());
            }
            for cell in cells {
                let name = cell
                    .name
                    .as_deref()
                    .ok_or("each cell in states or observe requires a name")?;
                if name.trim().is_empty()
                    || name.len() > MAX_INPUT_NAME_BYTES
                    || name.starts_with("call_ret@")
                    || !names.insert(name)
                    || self.inputs.iter().any(|i| i.name == name)
                {
                    return Err(format!(
                        "invalid state or observation name {name:?}; choose a distinct, nonempty name of at most {MAX_INPUT_NAME_BYTES} bytes without the reserved call_ret@ prefix"
                    ));
                }
            }
        }
        Ok(states)
    }

    pub fn resolve_states(
        &self,
        abi: Option<wire::Abi>,
        regs: &BTreeMap<RegId, u64>,
    ) -> Result<Vec<(Location, Width)>, String> {
        self.state_specs()?
            .iter()
            .zip(self.initial.cells())
            .map(|(spec, &value)| {
                let cell = spec.resolve(abi, regs).map_err(|e| format!("state: {e}"))?;
                fits(value, cell.1)?;
                // Legacy low-bit register cells can explicitly seed their upper bits.
                if self.states.is_some()
                    && matches!(cell.0, Location::Register(id) if regs.contains_key(&id))
                {
                    return Err("overlapping state and reset register".into());
                }
                Ok(cell)
            })
            .collect()
    }

    pub fn resolve_observe(
        &self,
        abi: Option<wire::Abi>,
        regs: &BTreeMap<RegId, u64>,
    ) -> Result<Vec<(Location, Width)>, String> {
        self.observe
            .iter()
            .flatten()
            .map(|spec| spec.resolve(abi, regs).map_err(|e| format!("observe: {e}")))
            .collect()
    }

    pub fn reset_registers(&self, abi: Option<wire::Abi>) -> Result<BTreeMap<RegId, u64>, String> {
        let mut registers = BTreeMap::new();
        for (name, &value) in &self.registers {
            if registers
                .insert(RegId(wire::register(name, abi)?), value)
                .is_some()
            {
                return Err("duplicate reset register".into());
            }
        }
        Ok(registers)
    }
}
#[derive(Default)]
pub struct Program {
    pub bodies: BTreeMap<u64, Function>,
    pub handlers: Vec<u64>,
    pub immutable: Vec<(u64, Vec<u8>)>,
}

pub fn mask(width: Width) -> u64 {
    u64::MAX >> (64 - width.bits().min(64))
}

pub fn fits(value: u64, width: Width) -> Result<(), String> {
    if value > mask(width) {
        return Err(format!("value {value:#x} exceeds {} bits", width.bits()));
    }
    Ok(())
}
pub fn sign_extend_word(pc: u64) -> u64 {
    i64::from(pc as u32 as i32) as u64
}
pub fn key(abi: Option<wire::Abi>, addr: Address) -> u64 {
    if abi == Some(wire::Abi::Aapcs) {
        addr.pc | u64::from(addr.context == arch_common::registers::gba::THUMB)
    } else {
        addr.pc
    }
}
