//! Execute a startup-bound guest image with explicit inputs and no host effects.
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
};

use arch_common::{Abi, Lifted, Lifter, PointerDisplacement, RegDesc, ReturnAddress};
use ir_analysis::Pc;
use ir_core::{
    ast::{Bits, BlockId, Endian, RegId, Term},
    provenance::{Address, Site as IrSite},
};
use ir_eval::sandbox::{
    self, BumpAllocatorConfig, BytePreview, CalleeResolver, MemoryRegion, ResolvedFunction, SandboxConfig,
    SandboxResult, ScratchBufferAlias, ScratchBufferSpec, Verdict,
};
use ir_index::{CallArgValue, CallSiteArg, PublishedSummary, WorkspaceSession};
use ir_sat::deobf::{self, ConcretizeConfig, ConcretizeVerdict};
use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};

use crate::{
    eval_lift, eval_status as status,
    image_bytes::{self, Image, Options},
    inspect::executable,
};
pub(super) mod standalone_eval;

pub(super) const MAX_STEPS: usize = 1_000_000;
pub(super) const MAX_TOTAL_STEPS: usize = 10_000_000;
pub(super) const MAX_SITES: usize = 256;
pub(super) const MAX_BUFFER: usize = 64 << 10;
pub(super) const MAX_BUFFERS: usize = 8;
pub(super) const MAX_INSPECTIONS: usize = 8;
pub(super) const MAX_REGS: usize = 64;
const MAX_MAPPED_BYTES: usize = 128 << 20;
pub(super) const MAX_MEMORY_REGIONS: usize = 256;
pub(super) const MAX_MEMORY_BYTES: usize = 1 << 20;
const ANALYST_MEM: &str = "analyst_mem";
const MAX_INDEX_QUERY_BYTES: usize = 16 << 20;
const MAX_NAME: usize = 1024;
const MAX_FUNCTIONS: usize = 64;
const MAX_PREDECESSOR_LIFTS: usize = 8;
const RESERVED_EXECUTION_LIFTS: usize = 8;
const FRAME_BUFFER: usize = 256;
const FRAME_BACKING: RegId = RegId(u16::MAX);
const FRAME_BACKING_NAME: &str = "caller_frame_backing";
const IMMUTABLE: &str = "immutable-image-bytes";
const INITIAL: &str = "initial-data-bytes";
const INITIAL_CODE: &str = "initial-code-bytes";

const fn default_steps() -> usize {
    100_000
}
const fn default_total_steps() -> usize {
    2_000_000
}
const fn default_sites() -> usize {
    MAX_SITES
}

fn present<'de, D: Deserializer<'de>, T: Deserialize<'de>>(d: D) -> Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(untagged)]
pub(crate) enum Literal {
    Number(u64),
    Text(String),
}

impl Literal {
    fn validate(&self) -> Result<(), String> {
        if let Self::Text(text) = self {
            name(text)?;
        }
        Ok(())
    }

    pub(super) fn into_spelling(self) -> String {
        match self {
            Self::Number(value) => value.to_string(),
            Self::Text(value) => value,
        }
    }
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Buffer {
    Size(usize),
    Hex(String),
}

fn hex_size(hex: &str, label: &str) -> Result<usize, String> {
    if !hex.len().is_multiple_of(2) || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("{label} must contain complete hexadecimal byte pairs"));
    }
    Ok(hex.len() / 2)
}

fn decode_hex(hex: &str) -> Vec<u8> {
    hex.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&[hi, lo]| {
            let nibble = |b: u8| char::from(b).to_digit(16).expect("validated hex") as u8;
            nibble(hi) << 4 | nibble(lo)
        })
        .collect()
}

impl Buffer {
    fn size(&self) -> Result<usize, String> {
        let size = match self {
            Self::Size(size) => *size,
            Self::Hex(hex) => hex_size(hex, "buffer hex")?,
        };
        bounded("buffer size", size, MAX_BUFFER)?;
        Ok(size)
    }

    fn spec(&self, name: &str) -> Result<ScratchBufferSpec, String> {
        let size = self.size()?;
        let initial_bytes = match self {
            Self::Size(_) => Vec::new(),
            Self::Hex(hex) => decode_hex(hex),
        };
        Ok(ScratchBufferSpec { name: name.into(), initial_bytes, size, uninitialized: false })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SingleOptions {
    entry: Literal,
    #[serde(default)]
    regs: BTreeMap<String, Literal>,
    #[serde(default)]
    buffers: BTreeMap<String, Buffer>,
    #[serde(default)]
    memory: Vec<String>,
    #[serde(default, deserialize_with = "present")]
    alloc: Option<Literal>,
    #[serde(default, deserialize_with = "present")]
    free: Option<Literal>,
    #[serde(default = "default_steps")]
    max_steps: usize,
    #[serde(default)]
    assume_default_mxcsr: bool,
    #[serde(default, deserialize_with = "present")]
    stop_at: Option<Literal>,
    #[serde(default)]
    inspect_mem: Vec<String>,
    #[serde(default, deserialize_with = "present")]
    smt_concretize: Option<String>,
    #[serde(default)]
    include_initial_data: bool,
}

fn check_region_count(n: usize) -> Result<(), String> {
    if n > MAX_MEMORY_REGIONS {
        return Err(format!("at most {MAX_MEMORY_REGIONS} --mem regions are allowed"));
    }
    Ok(())
}

impl Default for SingleOptions {
    fn default() -> Self {
        Self {
            entry: Literal::Number(0),
            regs: BTreeMap::new(),
            buffers: BTreeMap::new(),
            memory: Vec::new(),
            alloc: None,
            free: None,
            max_steps: default_steps(),
            assume_default_mxcsr: false,
            stop_at: None,
            inspect_mem: Vec::new(),
            smt_concretize: None,
            include_initial_data: false,
        }
    }
}

struct AnalystMemory {
    start: u64,
    bytes: Vec<u8>,
}

/// Validated input options. The sandbox still checks image-dependent contracts.
pub(crate) struct ValidatedSingle {
    options: SingleOptions,
    memory: Vec<AnalystMemory>,
}

impl SingleOptions {
    pub(crate) fn validate(mut self) -> Result<ValidatedSingle, String> {
        self.entry.validate()?;
        bounded("max_steps", self.max_steps, MAX_STEPS)?;
        if self.regs.len() > MAX_REGS || self.buffers.len() > MAX_BUFFERS || self.inspect_mem.len() > MAX_INSPECTIONS {
            return Err(format!(
                "at most {MAX_REGS} registers, {MAX_BUFFERS} buffers, and {MAX_INSPECTIONS} memory inspections are allowed"
            ));
        }
        check_region_count(self.memory.len())?;
        if self.free.is_some() && self.alloc.is_none() {
            return Err("--free requires --alloc".into());
        }
        for value in self.alloc.iter().chain(&self.free) {
            value.validate()?;
        }
        for (reg, value) in &self.regs {
            name(reg)?;
            value.validate()?;
        }
        for (reg, buffer) in &self.buffers {
            name(reg)?;
            buffer.size()?;
        }
        for inspection in &self.inspect_mem {
            inspect_spec(inspection)?;
        }
        if let Some(reg) = &self.smt_concretize {
            name(reg)?;
        }
        if let Some(stop) = &self.stop_at {
            coordinate(stop)?;
        }
        let mut remaining = MAX_MEMORY_BYTES;
        let memory = std::mem::take(&mut self.memory)
            .into_iter()
            .map(|pair| {
                let (start, hex, len) = single::inline_memory(&pair)?;
                remaining = remaining.checked_sub(len).ok_or("--mem exceeds the 1 MiB memory cap")?;
                Ok(AnalystMemory { start, bytes: decode_hex(hex) })
            })
            .collect::<Result<_, String>>()?;
        Ok(ValidatedSingle { options: self, memory })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct SnapshotOptions {
    snapshot_id: String,
    #[serde(default, deserialize_with = "present")]
    entry: Option<Literal>,
    #[serde(default)]
    assume_default_mxcsr: bool,
    #[serde(default)]
    regs: BTreeMap<String, Literal>,
    #[serde(default = "default_steps")]
    max_steps: usize,
    #[serde(default, deserialize_with = "present")]
    stop_at: Option<Literal>,
    #[serde(default)]
    inspect_mem: Vec<String>,
}

pub(crate) struct ValidatedSnapshot {
    id: String,
    entry_override: bool,
    single: ValidatedSingle,
}

impl SnapshotOptions {
    pub(crate) fn validate(self) -> Result<ValidatedSnapshot, String> {
        name(&self.snapshot_id)?;
        let entry_override = self.entry.is_some();
        let single = SingleOptions {
            entry: self.entry.unwrap_or(Literal::Number(0)),
            regs: self.regs,
            max_steps: self.max_steps,
            assume_default_mxcsr: self.assume_default_mxcsr,
            stop_at: self.stop_at,
            inspect_mem: self.inspect_mem,
            ..SingleOptions::default()
        }
        .validate()?;
        Ok(ValidatedSnapshot { id: self.snapshot_id, entry_override, single })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct BatchOptions {
    #[serde(alias = "selector")]
    target: String,
    #[serde(default)]
    force: bool,
    #[serde(default = "default_steps")]
    max_steps: usize,
    #[serde(default = "default_total_steps")]
    max_total_steps: usize,
    #[serde(default = "default_sites")]
    max_sites: usize,
    #[serde(default)]
    assume_default_mxcsr: bool,
    #[serde(default)]
    include_initial_data: bool,
}

impl Default for BatchOptions {
    fn default() -> Self {
        Self {
            target: String::new(),
            force: false,
            max_steps: default_steps(),
            max_total_steps: default_total_steps(),
            max_sites: default_sites(),
            assume_default_mxcsr: false,
            include_initial_data: false,
        }
    }
}

pub(crate) struct ValidatedBatch(BatchOptions);

impl BatchOptions {
    pub(crate) fn validate(self) -> Result<ValidatedBatch, String> {
        name(&self.target)?;
        bounded("max_steps", self.max_steps, MAX_STEPS)?;
        bounded("max_total_steps", self.max_total_steps, MAX_TOTAL_STEPS)?;
        bounded("max_sites", self.max_sites, MAX_SITES)?;
        Ok(ValidatedBatch(self))
    }
}

fn bounded(what: &str, value: usize, limit: usize) -> Result<(), String> {
    if !(1..=limit).contains(&value) {
        return Err(format!("{what} must be in 1..={limit}"));
    }
    Ok(())
}

fn name(text: &str) -> Result<(), String> {
    if text.trim().is_empty() || text.len() > MAX_NAME || !text.chars().all(image_bytes::printable) {
        return Err(format!("expected a printable, nonempty name or literal of at most {MAX_NAME} bytes"));
    }
    Ok(())
}

fn inspect_spec(text: &str) -> Result<(&str, usize), String> {
    let (reg, len) = text.split_once(':').map_or((text, None), |(reg, len)| (reg, Some(len)));
    name(reg)?;
    let len = len.map_or(Ok(image_bytes::DEFAULT_LENGTH), str::parse)
        .map_err(|_| "invalid inspection length; use REG:LEN with a decimal byte count, such as rdi:32")?;
    image_bytes::check_length(len)?;
    Ok((reg, len))
}

fn coordinate(value: &Literal) -> Result<(u64, Option<u32>), String> {
    match value {
        Literal::Number(value) => Ok((*value, None)),
        Literal::Text(value) => {
            name(value)?;
            let s = ir_index::overlay::PcSelector::parse(value).ok_or("expected a hexadecimal PC[/ctxN]")?;
            Ok((s.pc, s.context))
        }
    }
}

mod batch;
mod caller;
mod cli;
mod guest;
mod loader;
mod render;
mod resolver;
mod seed;
mod single;
mod snapshot;
#[cfg(test)]
mod tests;

pub(crate) use cli::{USAGE, run};
pub(crate) use guest::Guest;
pub(crate) use loader::{
    cartridge_elf, concrete_readonly, guard_loader_bytes, unverified_instruction,
};
pub(crate) use render::{write_json, write_text};
pub(crate) use single::inline_memory_size;

use batch::Site;
use caller::{CallerFacts, site_inputs};
use guest::interwork_return;
#[cfg(test)]
use render::record_overlay;
use render::{bits_text, buffers, contracts, declared_verdict, memory, record_overlay_ops, registrations};
use resolver::Resolver;
pub(crate) use seed::validate_seed_json;
use seed::replay_seed;
use single::{RunOptions, number, single_run};
use snapshot::{check_boot_code, check_captured_code, check_image_code, prepare_capture};
