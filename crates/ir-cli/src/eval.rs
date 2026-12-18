//! Execute a startup-bound guest image with explicit inputs and no host effects.
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}};

use arch_common::{Abi, Lifted, Lifter, PointerDisplacement, RegDesc, ReturnAddress, Window};
use ir_analysis::Pc;
use ir_core::{ast::{Bits, BlockId, Endian, RegId, Term}, provenance::{Address, Site as IrSite}};
use ir_eval::sandbox::{self, BumpAllocatorConfig, BytePreview, CalleeResolver, MemoryRegion, ResolvedFunction, SandboxConfig, SandboxResult, ScratchBufferAlias, ScratchBufferSpec, Verdict};
use ir_index::{CallArgValue, CallSiteArg, FunctionSummary, WorkspaceSession};
use ir_sat::deobf::{self, ConcretizeConfig, ConcretizeVerdict};
use serde::{Deserialize, Deserializer, Serialize, de::DeserializeOwned};
use serde_json::{Value, json};

use crate::{eval_lift, eval_status as status, image_bytes::{self, Image, Options, ReadonlyPurpose}, inspect::executable};
pub(super) mod standalone_eval;

pub(super) const USAGE: &str = "\
Usage: custom-ir eval ((--pe|--elf|--n64) PATH | --real [PATH]) [--base HEX] [--index INDEX]
    (--entry TARGET | --symbol TARGET) [--reg NAME=VALUE]... [--mem ADDR=HEX]...
    [--buf NAME=SIZE | --buf-hex NAME=HEX]...
    [--stop-at PC] [--inspect-mem REG[:LEN]]... [--smt-concretize REG]
    [--alloc TARGET [--free TARGET]] [common options]
  or: custom-ir eval ((--pe|--elf|--n64) PATH | --real [PATH]) --seed FILE [--base HEX] [--entry ADDR]
    [--max-steps N] [--format text|json]   replay a check witness up to its precise L1 target
  or: custom-ir eval ((--pe|--elf|--n64) PATH | --real [PATH]) [--base HEX|auto] [--index INDEX]
    --snapshot FILE --snapshot-id ID [--entry TARGET] [--reg NAME=VALUE]... [--max-steps N]
  or: custom-ir eval ((--pe|--elf|--n64) PATH | --real [PATH]) [--base HEX] --index INDEX
    --eval-call-sites TARGET [--force] [--max-total-steps N] [--max-sites N] [common options]
  or: custom-ir eval --ir FILE.ir [--abi o32|aapcs|sysv|win64]
    [--arg NAME=VALUE]... [--reg NAME=VALUE]... [--buf NAME=SIZE | --buf-hex NAME=HEX]...
    [--inspect-mem REG[:LEN]]... [--max-steps N] [--format text|json]
  or: custom-ir eval --ir FILE.ir ((--pe|--elf|--n64) PATH | --real [PATH]) [--base HEX] --entry TARGET
    [--input ID=VALUE]... [--reg NAME=VALUE]... [--buf NAME=SIZE | --buf-hex NAME=HEX]...
    [--inspect-mem REG[:LEN]]... [--assume-default-mxcsr] [--include-initial-data]
    [--max-steps N] [--format text|json]
    Replay machine L1 with image mappings, stack, call-site provenance and explicit root read_input values.
    Status checks apply to reads present in L1, not dead reads removed before export.

--real DIR accepts a matched cartridge pair (also --real --checkout DIR; omit DIR to use the configured checkout).
For standalone IR, use name, %name or %N for SSA names or IDs, and N or pN for positions.
Positions take precedence over bare SSA names. Registers use numeric IDs (N or rN), or
architectural names with --abi. Only scratch buffers are mapped; they bind registers, not SSA parameters.

Common machine options (without --ir): --max-steps N --assume-default-mxcsr --include-initial-data --format text|json --write-overlay PATH
Default: 100000 IR steps/run, 2000000 steps/batch, at most 256 sites. Buffers: 64 KiB each.
Only immutable image data is mapped by default. Initial writable data and allocation are opt-in.
--symbol is an alias for --entry. --mem maps writable bytes at a hexadecimal guest address
(single machine runs only, up to 256 disjoint regions, 1 MiB total). Gaps remain unmapped.
--write-overlay saves observed bytes and decoded text from successful runs as presentation-only site notes.
With --snapshot, omit --base or use --base auto to load PIE/relocatable PE at the recorded module_base.
An explicit base and any supplied index must agree with the snapshot.
A raw cartridge PC uses the ARM/Thumb pointer convention (set bit zero for Thumb).";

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

const fn default_steps() -> usize { 100_000 }
const fn default_total_steps() -> usize { 2_000_000 }
const fn default_sites() -> usize { MAX_SITES }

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
        if let Self::Text(text) = self { name(text)?; }
        Ok(())
    }

    pub(super) fn into_spelling(self) -> String {
        match self { Self::Number(value) => value.to_string(), Self::Text(value) => value }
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
    hex.as_bytes().as_chunks::<2>().0.iter().map(|&[hi, lo]| {
        let nibble = |b: u8| char::from(b).to_digit(16).expect("validated hex") as u8;
        nibble(hi) << 4 | nibble(lo)
    }).collect()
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
    if n > MAX_MEMORY_REGIONS { return Err(format!("at most {MAX_MEMORY_REGIONS} --mem regions are allowed")); }
    Ok(())
}

impl SingleOptions {
    pub(super) fn validate(&self) -> Result<(), String> {
        self.entry.validate()?;
        bounded("max_steps", self.max_steps, MAX_STEPS)?;
        if self.regs.len() > MAX_REGS || self.buffers.len() > MAX_BUFFERS || self.inspect_mem.len() > MAX_INSPECTIONS {
            return Err(format!("at most {MAX_REGS} registers, {MAX_BUFFERS} buffers, and {MAX_INSPECTIONS} memory inspections are allowed"));
        }
        check_region_count(self.memory.len())?;
        if self.free.is_some() && self.alloc.is_none() { return Err("--free requires --alloc".into()); }
        for value in self.alloc.iter().chain(&self.free) { value.validate()?; }
        for (reg, value) in &self.regs { name(reg)?; value.validate()?; }
        for (reg, buffer) in &self.buffers { name(reg)?; buffer.size()?; }
        for inspection in &self.inspect_mem { inspect_spec(inspection)?; }
        if let Some(reg) = &self.smt_concretize { name(reg)?; }
        if let Some(stop) = &self.stop_at { coordinate(stop)?; }
        Ok(())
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

impl SnapshotOptions {
    pub(super) fn evaluate(self, image: &Image, index: Option<&mut WorkspaceSession>,
        trace: &ir_index::trace::Trace,
    ) -> Result<Value, String> {
        let explicit = self.entry.is_some();
        let opts = SingleOptions { entry: self.entry.unwrap_or(Literal::Number(0)), regs: self.regs, buffers: BTreeMap::new(),
            memory: Vec::new(), alloc: None, free: None,
            max_steps: self.max_steps, assume_default_mxcsr: self.assume_default_mxcsr, stop_at: self.stop_at,
            inspect_mem: self.inspect_mem, smt_concretize: None, include_initial_data: false };
        opts.validate()?;
        snapshot(image, index, trace, &self.snapshot_id, &opts, explicit)
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct BatchOptions {
    #[serde(default, alias = "selector", deserialize_with = "present")]
    target: Option<String>,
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

impl BatchOptions {
    fn target(&self) -> Result<&str, String> {
        self.target.as_deref().ok_or_else(|| "expected exactly one of target or selector".into())
    }

    pub(super) fn validate(&self) -> Result<(), String> {
        name(self.target()?)?;
        bounded("max_steps", self.max_steps, MAX_STEPS)?;
        bounded("max_total_steps", self.max_total_steps, MAX_TOTAL_STEPS)?;
        bounded("max_sites", self.max_sites, MAX_SITES)
    }
}

fn bounded(what: &str, value: usize, limit: usize) -> Result<(), String> {
    if !(1..=limit).contains(&value) { return Err(format!("{what} must be in 1..={limit}")); }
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
    let len = len.map_or(Ok(image_bytes::DEFAULT_LENGTH), str::parse).map_err(|_| "invalid inspection length")?;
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

pub(crate) struct Guest<'a, 'e> {
    image: &'a Image,
    pub(crate) cartridge: Option<gba_image::ExecutableRom<'e, 'a>>,
    pub(crate) lifter: &'static dyn Lifter,
    pub(crate) abi: &'static Abi<'static>,
}

impl<'a, 'e> Guest<'a, 'e> {
    pub(crate) fn new(image: &'a Image, elf: Option<&'e gba_image::Elf<'e>>) -> Result<Self, String> {
        let (lifter, abi): (&dyn Lifter, _) = match image {
            Image::Pe(_) => (&arch_x86::X86, &arch_x86::WIN64),
            Image::Elf(_) => (&arch_x86::X86, &arch_x86::SYSV),
            Image::Real { .. } => (&arch_gba::Gba, &arch_gba::AAPCS),
            Image::N64 { .. } => (&arch_mips::Vr4300, &arch_mips::O32),
        };
        let cartridge = match (image, elf) {
            (Image::Real { bytes, .. }, Some(elf)) => Some(gba_image::ExecutableRom::new(elf, bytes)?),
            _ => None,
        };
        Ok(Self { image, cartridge, lifter, abi })
    }

    fn register(&self, text: &str) -> Result<RegDesc, String> {
        (0..=u16::from(u8::MAX)).filter_map(|id| self.lifter.register(RegId(id)))
            .find(|r| r.name.trim_start_matches('$').eq_ignore_ascii_case(text.trim_start_matches('$')))
            .ok_or_else(|| format!("unknown architectural register {text:?}"))
    }

    fn reg_name(&self, id: RegId) -> Result<&'static str, String> {
        self.lifter.register(id).map(|reg| reg.name).ok_or_else(|| format!("unknown register ID {}", id.0))
    }

    fn code_pc(&self, raw: u64, context: Option<u32>) -> Result<Address, String> {
        ir_index::GuestCodePc::resolve(self.abi, ir_index::overlay::PcSelector { pc: raw, context })
            .map(ir_index::GuestCodePc::address)
    }

    // A placed capture contains machine bits, not an analyst's abbreviation.
    // Only the ARM interworking tag is decoded separately from the PC.
    fn captured_pc(&self, raw: u64) -> Result<Address, String> {
        let at = self.code_pc(raw, None)?;
        if !matches!(self.image, Image::Real { .. }) && at.pc != raw {
            return Err(format!("non-canonical captured instruction address {raw:#x}"));
        }
        Ok(at)
    }

    pub(crate) fn symbol(&self, text: &str) -> Result<Address, String> {
        match self.image {
            Image::Elf(image) => executable::elf_symbol(image, text),
            Image::Pe(image) => executable::pe_symbol(image, text),
            Image::Real { .. } => {
                let rom = self.cartridge.as_ref().ok_or("cartridge symbols require a matched image directory or index")?;
                let selected = rom.select(&[text.to_owned()], &[], None)?;
                let &[entry] = selected.roots.as_slice() else { return Err(format!("ambiguous cartridge symbol {text:?}")); };
                Ok(entry)
            }
            Image::N64 { .. } => Err(format!("symbol {text:?} needs a matching index")),
        }
    }

    pub(crate) fn select(&self, value: &Literal, index: Option<&mut WorkspaceSession>) -> Result<Address, String> {
        self.select_with_names(value, index, None, None).map(ir_index::GuestCodePc::address)
    }

    pub(crate) fn select_with_names(&self, value: &Literal, index: Option<&mut WorkspaceSession>,
        project: Option<&ir_analysis::project::Project>, overlay: Option<&ir_index::overlay::Overlay>,
    ) -> Result<ir_index::GuestCodePc, String> {
        let at = self.lookup(value, index, project, overlay)?;
        ir_index::GuestCodePc::resolve(self.abi, ir_index::overlay::PcSelector { pc: at.pc, context: Some(at.context.0) })
    }

    fn lookup(&self, value: &Literal, index: Option<&mut WorkspaceSession>,
        project: Option<&ir_analysis::project::Project>, overlay: Option<&ir_index::overlay::Overlay>,
    ) -> Result<Address, String> {
        let text = match value {
            Literal::Number(raw) => return self.select_pc((*raw, None), index),
            Literal::Text(text) => text,
        };
        name(text)?;
        let symbols: Vec<(&str, Address)> = if text.contains('@') || index.is_some() || project.is_some() || overlay.is_some() {
            index.as_deref().map(WorkspaceSession::presentation_symbols).transpose()?.into_iter().flatten()
                .map(|(name, pc)| (name, pc.into()))
                .chain(project.into_iter().flat_map(|p| p.entries.iter().map(|(&at, name)| (name.as_str(), at))))
                .chain(overlay.into_iter().flat_map(|o| o.functions.iter().filter_map(|(key, note)|
                    Some((note.name.as_deref()?, ir_index::overlay::parse_pc(key)?.into())))))
                .collect()
        } else {
            Vec::new()
        };
        let image_matches = |query: &str, coord: Option<ir_index::overlay::PcSelector>| match self.image {
            Image::Pe(image) => executable::symbol_matches(query, coord, symbols.iter().copied().chain(executable::pe_symbols(image))),
            Image::Elf(image) => executable::symbol_matches(query, coord, symbols.iter().copied().chain(executable::elf_symbols(image))),
            Image::Real { .. } | Image::N64 { .. } => executable::symbol_matches(query, coord,
                symbols.iter().copied().chain(self.cartridge.iter().flat_map(|c| c.executable_symbols()))),
        };
        // Prioritize an exact decorated name before coordinate parsing so an
        // exact alias with a non-coordinate @suffix is never rejected early.
        if let Some((_, suffix)) = text.rsplit_once('@')
            && !ir_index::overlay::PcSelector::explicit_coordinate(suffix)
        {
            let mut exact = image_matches(text, None);
            exact.retain(|_, names| names.contains(text.as_str()));
            match exact.len() {
                1 => return Ok(*exact.keys().next().expect("one candidate")),
                0 => (),
                _ => return Err(format!("ambiguous function {text:?}: {:?}; use PC/context", exact.keys().take(12).collect::<Vec<_>>())),
            }
        }
        let mut wanted = text.as_str();
        let mut coordinate = None;
        let mut bare_coordinate = None;
        if let Some(pc) = ir_index::overlay::PcSelector::function(text)? {
            let Some((prefix, suffix)) = text.rsplit_once('@') else {
                return self.select_pc((pc.pc, pc.context), index);
            };
            let normalized = ir_index::GuestSite::resolve(self.abi, pc)?.selector();
            if ir_index::overlay::PcSelector::explicit_coordinate(suffix) {
                wanted = prefix;
                coordinate = Some(normalized);
            } else {
                bare_coordinate = Some((prefix, normalized));
            }
        }
        // Rank all names together. A partial index may have a weaker
        // substring match, or an exact alias but no body for that address.
        if coordinate.is_some() || bare_coordinate.is_some() || index.is_some() || project.is_some() || overlay.is_some() {
            let matches = if let Some((prefix, coord)) = bare_coordinate {
                image_matches(prefix, Some(coord))
            } else {
                image_matches(wanted, coordinate)
            };
            match matches.len() {
                1 => return Ok(*matches.keys().next().expect("one candidate")),
                0 => (),
                _ => return Err(format!("ambiguous function {text:?}: {:?}; use PC/context", matches.keys().take(12).collect::<Vec<_>>())),
            }
            if text.contains('@') && let Some(index) = index {
                return index.select_entry(text, overlay).map(Into::into);
            }
            if coordinate.is_some() || bare_coordinate.is_some() {
                return Err(format!("no matching function at {text:?}"));
            }
        }
        self.symbol(text).or_else(|error| match ir_index::overlay::PcSelector::parse(text) {
            Some(pc) => self.code_pc(pc.pc, pc.context),
            None => Err(error),
        })
    }

    fn select_pc(&self, (pc, context): (u64, Option<u32>), index: Option<&mut WorkspaceSession>) -> Result<Address, String> {
        if context.is_none() && matches!(self.image, Image::Real { .. }) {
            ir_index::GuestSite::resolve(self.abi, ir_index::overlay::PcSelector { pc, context })?;
            if let Some(cartridge) = &self.cartridge {
                let selected = cartridge.select(&[], &[pc], None)?;
                return selected.roots.first().copied().ok_or_else(|| "no executable cartridge entry".into());
            }
            if pc & 1 == 0 && let Some(index) = index {
                match index.select_entry(&format!("{pc:#x}"), None) {
                    Ok(entry) => return Ok(entry.into()),
                    Err(error) if !error.starts_with("no indexed function or target matching") => return Err(error),
                    Err(_) => (),
                }
            }
        }
        self.code_pc(pc, context)
    }

    fn x86(&self) -> bool { matches!(self.image, Image::Elf(_) | Image::Pe(_)) }

    pub(super) fn decode(&self, root: Address, at: Address) -> Result<Option<Lifted>, String> {
        let mut unit = self.decode_machine(root, at)?;
        if self.x86() && let Some(unit) = &mut unit { eval_lift::prepare_x86(unit)?; }
        Ok(unit)
    }

    pub(crate) fn decode_machine(&self, root: Address, at: Address) -> Result<Option<Lifted>, String> {
        match self.image {
            Image::Pe(image) => image.decode_scoped(root, at, self.lifter),
            Image::Elf(image) => executable::elf_decode(image, root, at, self.lifter),
            Image::N64 { image, .. } => image.decode(at, None),
            Image::Real { bytes, .. } => {
                if let Some(rom) = &self.cartridge { return rom.decode(at, self.lifter); }
                let Some(offset) = at.pc.checked_sub(gba_image::ROM).and_then(|off| usize::try_from(off).ok()) else { return Ok(None); };
                let end = if at.pc < gba_image::OVERLAY_START && at.context == arch_gba::ARM {
                    bytes.len().min(gba_image::OVERLAY_START as usize - gba_image::ROM as usize)
                } else if at.pc >= gba_image::HEADER_END { bytes.len() } else { return Ok(None); };
                let Some(window) = bytes.get(offset..end).filter(|bytes| !bytes.is_empty()) else { return Ok(None); };
                self.lifter.lift(Window { address: at, bytes: window }).map(Some)
            }
        }
    }

    pub(super) fn config(&self, max_steps: usize, assume_mxcsr: bool, initial_data: bool) -> Result<SandboxConfig, String> {
        let (endian, link_reg, encode_return_pointer) = match self.abi.return_address {
            ReturnAddress::Stack { endian, .. } => (endian, None, None),
            ReturnAddress::Interwork { reg } => (Endian::Little, Some(reg), Some(interwork_return as fn(Address) -> Option<u64>)),
            ReturnAddress::Link { reg, .. } => (Endian::Big, Some(reg), None),
            ReturnAddress::None => return Err("guest ABI has no return address model".into()),
        };
        if assume_mxcsr && !self.x86() { return Err("default MXCSR applies only to x86 guests".into()); }
        let mut config = SandboxConfig {
            addr_bits: self.abi.pointer_width.bits(), sign_extended_pointers: matches!(self.abi.pointer_displacement, PointerDisplacement::SignExtended(_)),
            endian, sp_reg: self.abi.stack_pointer, link_reg, encode_return_pointer, pc_reg: self.abi.program_counter,
            stack_home_size: self.abi.call_stack_home,
            has_delay_slots: matches!(self.image, Image::N64 { .. }),
            max_steps, assume_default_mxcsr: assume_mxcsr, mxcsr_reg: self.x86().then_some(arch_x86::MXCSR), ..Default::default()
        };
        config.callee_saved = self.abi.callee_saved.iter()
            .filter_map(|&id| self.lifter.register(id).map(|reg| (id, reg.width))).collect();
        config.result_regs = self.abi.all_result_registers().collect();
        config.register_name = Some(match self.image {
            Image::Pe(_) | Image::Elf(_) => |id| arch_x86::X86.register(id).map(|r| r.name),
            Image::Real { .. } => |id| arch_gba::Gba.register(id).map(|r| r.name),
            Image::N64 { .. } => |id| arch_mips::Vr4300.register(id).map(|r| r.name),
        });
        if self.x86() {
            for id in status::FLAGS.into_iter().filter_map(status::validity) {
                config.initial_regs.insert(id, Bits::from_u64(ir_core::ast::Width::B1, 1));
            }
        }
        let (immutable, initial) = match self.image {
            Image::Pe(image) => (concrete_readonly(self.image), if initial_data { image.initial_data_spans() } else { Vec::new() }),
            Image::Elf(image) => (concrete_readonly(self.image), if initial_data { image.initial_data_spans() } else { Vec::new() }),
            Image::Real { .. } => (concrete_readonly(self.image), Vec::new()),
            Image::N64 { image, .. } => {
                if initial_data {
                    // This entire boot span is decodable. Writes would invalidate
                    // the image-backed instruction fetch and cached lifts.
                    let range = image.kernel_range();
                    let start = crate::n64::image::BOOT_START;
                    let bytes = &image.normalized[start..start + (range.end - range.start) as usize];
                    config.regions.push(MemoryRegion { start: range.start, bytes: bytes.to_vec(),
                        writable: false, name: INITIAL_CODE.into() });
                }
                (Vec::new(), Vec::new())
            }
        };
        let mut remaining = MAX_MAPPED_BYTES;
        for (spans, writable, label) in [(immutable, false, IMMUTABLE), (initial, true, INITIAL)] {
            for (start, bytes) in spans {
                remaining = remaining.checked_sub(bytes.len()).ok_or("guest image mappings exceed the 128 MiB eval cap")?;
                config.regions.push(MemoryRegion { start, bytes: bytes.to_vec(), writable, name: label.into() });
            }
        }
        Ok(config)
    }

    fn verdict(&self, verdict: &Verdict, can_opt_in: bool) -> Value {
        let mut result = declared_verdict(verdict);
        if can_opt_in
            && let Verdict::UnmappedRead { addr, size, .. } = verdict
            && let Image::Elf(image) = self.image
            && image.has_initial_data(*addr, *size)
        {
            result["detail"] = json!("initial writable image data (including RELRO not admitted as immutable) is unmapped by default; use --include-initial-data to map a private copy");
        }
        result
    }
}

fn interwork_return(at: Address) -> Option<u64> {
    match at.context {
        arch_gba::ARM => Some(at.pc),
        arch_gba::THUMB => Some(at.pc | 1),
        _ => None,
    }
}

pub(crate) fn cartridge_elf(image: &Image) -> Result<Option<gba_image::Elf<'_>>, String> {
    match image {
        Image::Real { elf: Some(elf), .. } => gba_image::parse_elf(elf).map(Some),
        Image::Pe(_) | Image::Elf(_) | Image::Real { elf: None, .. } | Image::N64 { .. } => Ok(None),
    }
}

pub(super) fn concrete_readonly(image: &Image) -> Vec<(u64, &[u8])> {
    match image {
        Image::Elf(image) => image.readonly(ReadonlyPurpose::EvalNumeric),
        Image::Pe(image) => image.readonly(ReadonlyPurpose::EvalNumeric),
        Image::Real { bytes, .. } => bytes.get((gba_image::FOLDABLE_START - gba_image::ROM) as usize..)
            .filter(|data| !data.is_empty()).map_or_else(Vec::new, |data| vec![(gba_image::FOLDABLE_START, data)]),
        Image::N64 { .. } => Vec::new(),
    }
}

fn overlaps_unverified_loader_bytes(image: &Image, at: Address, len: usize) -> bool {
    match image {
        Image::Elf(image) => image.overlaps_unverified_bytes(at.pc, len),
        Image::Pe(image) => image.overlaps_import_slot(at.pc, len),
        Image::Real { .. } | Image::N64 { .. } => false,
    }
}

/// Do not ask the lifter to decode an unknown first byte, and do not accept a
/// decoded instruction that consumed any unverified loader byte.
pub(super) fn guard_loader_bytes(
    image: &Image, at: Address, decode: impl FnOnce() -> Result<Option<Lifted>, String>,
    unverified: impl FnOnce(ir_core::provenance::Bundle, usize) -> Result<Option<Lifted>, String>,
) -> Result<Option<Lifted>, String> {
    guard_instruction(|len| overlaps_unverified_loader_bytes(image, at, len), decode, |unit| {
        if let Some(unit) = unit {
            let bundle = unit.provenance.values().next().cloned().ok_or("relocated instruction has no provenance")?;
            return unverified(bundle, unit.len);
        }
        let span = match image {
            Image::Elf(image) => image.byte_span(at.pc),
            Image::Pe(image) => image.byte_span(at.pc),
            Image::Real { .. } | Image::N64 { .. } => None,
        }.ok_or("unverified instruction has no backing byte")?;
        let point = ir_core::provenance::SourceInst { address: at, bytes: span.bytes[..1].into() };
        unverified([point].into(), 1)
    })
}

pub(super) fn guard_instruction(
    overlaps: impl Fn(usize) -> bool,
    decode: impl FnOnce() -> Result<Option<Lifted>, String>,
    reject: impl FnOnce(Option<&Lifted>) -> Result<Option<Lifted>, String>,
) -> Result<Option<Lifted>, String> {
    if overlaps(1) { return reject(None); }
    let unit = decode()?;
    if let Some(unit) = &unit && overlaps(unit.len) { return reject(Some(unit)); }
    Ok(unit)
}

pub(super) fn unverified_instruction(bundle: ir_core::provenance::Bundle, len: usize) -> Lifted {
    use ir_core::ast::{Block, Function, Inst, Op, TrapReason};
    Lifted::new(Function { name: String::new(), params: Vec::new(), returns: Vec::new(), blocks: vec![Block {
        params: Vec::new(), insts: vec![Inst { results: Vec::new(), op: Op::Trap(TrapReason::Unimplemented), args: Vec::new() }],
        term: Term::TrapExit(TrapReason::Unimplemented),
    }] }, BTreeMap::from([(IrSite::Inst(BlockId(0), 0), bundle.clone()), (IrSite::Term(BlockId(0)), bundle)]), len)
}

fn verified_instruction(image: &Image, at: Address, unit: &Lifted) -> bool {
    match image {
        Image::Elf(image) => image.immutable_bytes(at.pc, unit.len),
        Image::Pe(image) => image.immutable_bytes(at.pc, unit.len),
        Image::Real { .. } | Image::N64 { .. } => true,
    }
}

struct Resolver<'g, 'a, 'e> {
    guest: &'g Guest<'a, 'e>,
    captured_code: &'g [MemoryRegion],
    mapping_error: Option<String>,
    functions: BTreeMap<Address, Option<ResolvedFunction>>,
    analysis: BTreeMap<Address, Option<ResolvedFunction>>,
}

impl<'g, 'a, 'e> Resolver<'g, 'a, 'e> {
    fn new(guest: &'g Guest<'a, 'e>, captured_code: &'g [MemoryRegion]) -> Self {
        Self { guest, captured_code, mapping_error: None, functions: BTreeMap::new(), analysis: BTreeMap::new() }
    }

    fn lift_count(&self) -> usize { self.functions.len() + self.analysis.len() }

    fn analysis_body(&mut self, entry: Address) -> Option<ResolvedFunction> {
        use ir_analysis::discover::{DiagnosticKind, Limits, Tails, discover_scoped};
        use std::sync::Arc;
        if let Some(body) = self.analysis.get(&entry) { return body.clone(); }
        if self.lift_count() >= MAX_FUNCTIONS { return None; }
        let readonly = concrete_readonly(self.guest.image);
        let limits = Limits { max_functions: 1, ..Limits::default() };
        let mut native_calls = BTreeMap::new();
        let body = discover_scoped(&[entry], self.guest.abi, &readonly, limits, |root, at| {
            // This reservation is for one body, not speculative callee probes.
            if root != entry { return Ok(None); }
            let unit = match self.guest.image {
                Image::Elf(image) => image.decode(at, None, self.guest.lifter),
                Image::Pe(image) => image.decode(at, None, self.guest.lifter),
                Image::Real { .. } | Image::N64 { .. } => self.guest.decode_machine(root, at),
            }?;
            if unit.as_ref().is_some_and(|unit| !verified_instruction(self.guest.image, at, unit)) { return Ok(None); }
            if let Some(unit) = &unit
                && let Some(block) = unit.direct_call.map(|call| call.block).or(unit.computed_call.map(|call| call.block))
                && let Some(bundle) = unit.provenance.get(&IrSite::Term(block))
                && let Some(point) = bundle.last()
                && let Some(end) = at.pc.checked_add(unit.len as u64)
                && point.address.context == at.context
                && (at.pc..end).contains(&point.address.pc)
            {
                native_calls.insert(point.address, Arc::clone(bundle));
            }
            Ok(unit)
        }, None, Tails::REFUSED).ok().and_then(|mut found| {
            if found.diagnostics.iter().any(|d| d.function == entry
                && !matches!(d.kind, DiagnosticKind::MachineReturn | DiagnosticKind::FunctionLimit | DiagnosticKind::MxcsrControlGuard))
            {
                return None;
            }
            let function = found.functions.remove(&entry)?;
            let provenance = found.provenance.remove(&entry)?;
            if function.blocks.iter().enumerate().any(|(id, block)| {
                matches!(block.term, Term::Call { .. })
                    && (ir_analysis::extract::destination(&block.term).is_none()
                        || !provenance.get(&IrSite::Term(BlockId(id as u32)))
                            .is_some_and(|bundle| bundle.last().is_some_and(|point| native_calls.get(&point.address) == Some(bundle))))
            }) { return None; }
            Some(ResolvedFunction { function: Arc::new(function), provenance: Arc::new(provenance) })
        });
        self.analysis.insert(entry, body.clone());
        body
    }
}

impl CalleeResolver for Resolver<'_, '_, '_> {
    fn resolve(&mut self, entry: Address) -> Result<Option<ResolvedFunction>, String> {
        if let Some(body) = self.functions.get(&entry) { return Ok(body.clone()); }
        if self.lift_count() >= MAX_FUNCTIONS { return Ok(None); }
        // Do not fold memory: the sandbox must check every access against its own mappings.
        let resolved = eval_lift::body(entry, self.guest.abi.pointer_width, self.guest.x86(),
            |at| {
                let unit = guard_loader_bytes(self.guest.image, at, || self.guest.decode(entry, at),
                    |bundle, len| Ok(Some(unverified_instruction(bundle, len))))?;
                if !self.captured_code.is_empty() && let (Image::N64 { image, .. }, Some(unit)) = (self.guest.image, &unit) {
                    let boot = crate::n64::image::BOOT_START + (at.pc - image.kernel_range().start) as usize;
                    // Sandbox resolver failures normally become runtime verdicts.
                    // An invalid input mapping is instead a command error.
                    check_captured_code(self.captured_code, at.pc, &image.normalized[boot..boot + unit.len], "N64 ")
                        .inspect_err(|error| self.mapping_error = Some(error.clone()))?;
                }
                Ok(unit)
            })?;
        self.functions.insert(entry, resolved.clone());
        Ok(resolved)
    }
}

fn registrations(guest: &Guest<'_, '_>, regs: &BTreeMap<RegId, Bits>) -> BTreeMap<&'static str, String> {
    regs.iter().filter_map(|(&id, bits)| {
        if guest.x86() && status::validity(id).and_then(|shadow| regs.get(&shadow)).is_some_and(|valid| valid.low_u64() == 0) {
            return None;
        }
        Some((guest.reg_name(id).ok()?, bits_text(bits)))
    }).collect()
}

fn bits_text(bits: &Bits) -> String {
    match bits.as_biguint() {
        None => format!("{:#x}", bits.low_u64()),
        Some(value) => format!("{value:#x}"),
    }
}

fn declared_verdict(v: &Verdict) -> Value {
    let memory = |kind, addr, size, pc: Option<Address>| json!({"kind":kind, "address":addr, "size":size, "pc":pc.map(Pc::from)});
    match v {
        Verdict::Returned => json!({"kind":"Returned"}),
        Verdict::StoppedAtPc => json!({"kind":"StoppedAtPc"}),
        Verdict::Trapped { reason, pc } => json!({"kind":"Trapped", "reason":format!("{reason:?}"), "pc":pc.map(Pc::from)}),
        Verdict::UnmodeledCall { target, pc } => json!({"kind":"UnmodeledCall", "target":Pc::from(*target), "pc":pc.map(Pc::from)}),
        Verdict::UnmodeledEvent { detail, pc } => json!({"kind":"UnmodeledEvent", "detail":detail, "pc":pc.map(Pc::from)}),
        Verdict::CallDepthLimit { depth, pc } => json!({"kind":"CallDepthLimit", "depth":depth, "pc":pc.map(Pc::from)}),
        Verdict::StepLimit { pc } => json!({"kind":"StepLimit", "pc":pc.map(Pc::from)}),
        Verdict::UnmappedRead { addr, size, pc } => memory("UnmappedRead", addr, size, *pc),
        Verdict::UnmappedWrite { addr, size, pc } => memory("UnmappedWrite", addr, size, *pc),
        Verdict::ReadOnlyWrite { addr, size, pc } => memory("ReadOnlyWrite", addr, size, *pc),
    }
}

fn preview(bytes: &[u8], limit: usize) -> Value {
    let prefix = &bytes[..bytes.len().min(limit)];
    let BytePreview { hex, utf8, utf16le } = BytePreview::new(prefix, limit);
    let safe = |text: &str| !text.is_empty() && text.chars().all(image_bytes::printable);
    let nul = prefix.iter().position(|&b| b == 0);
    let utf8 = match nul {
        Some(end) => std::str::from_utf8(&prefix[..end]).ok().filter(|s| safe(s)).map(str::to_owned),
        None => utf8.filter(|s| safe(s)),
    };
    let words = prefix.as_chunks::<2>().0;
    let utf16le = match words.iter().position(|word| *word == [0, 0]) {
        Some(end) => char::decode_utf16(words[..end].iter().copied().map(u16::from_le_bytes))
            .collect::<Result<String, _>>().ok().filter(|s| safe(s)),
        None => utf16le.filter(|s| safe(s)),
    };
    json!({"hex":hex, "utf8":utf8, "utf16le":utf16le})
}

fn buffers<'a>(run: &SandboxResult<'a>) -> BTreeMap<&'a str, Value> {
    run.state.buffers.iter().filter_map(|(&name, buffer)| {
        if name == FRAME_BACKING_NAME { return None; }
        let bytes = run.state.memory.read_memory(buffer.addr, buffer.size.min(image_bytes::MAX_LENGTH + 1))?;
        let truncated = bytes.len() > image_bytes::MAX_LENGTH;
        Some((name, json!({"address":buffer.addr, "size":buffer.size,
            "length":bytes.len().min(image_bytes::MAX_LENGTH), "truncated":truncated,
            "stopped_at_uninitialized_byte": !truncated && bytes.len() < buffer.size,
            "preview":preview(bytes, image_bytes::MAX_LENGTH)})))
    }).collect()
}

fn memory(run: &SandboxResult<'_>, reg: RegId, name: &str, len: usize, addr_bits: u16) -> Value {
    let Some(address) = run.state.registers.get(&reg).filter(|bits| bits.width().bits() == addr_bits).map(Bits::low_u64) else {
        return json!({"register":name, "requested_length":len, "error":"register has no known pointer-width value"});
    };
    let Some(first) = run.state.memory.read_memory(address, len) else {
        return json!({"register":name, "address":address, "requested_length":len, "error":"unmapped guest address"});
    };
    let mut additional = Vec::new();
    let mut read = first.len();
    // A mapped but empty prefix means the next byte is unknown, not zero.
    let mut stopped_at_uninitialized_byte = first.is_empty();
    while read < len && !stopped_at_uninitialized_byte {
        let Some(next) = address.checked_add(read as u64)
            .and_then(|at| run.state.memory.read_memory(at, len - read)) else { break; };
        if next.is_empty() {
            stopped_at_uninitialized_byte = true;
            break;
        }
        if additional.is_empty() {
            additional = Vec::with_capacity(len);
            additional.extend_from_slice(first);
        }
        additional.extend_from_slice(next);
        read += next.len();
    }
    let bytes = if additional.is_empty() { first } else { &additional };
    json!({"register":name, "address":address, "requested_length":len, "length":bytes.len(),
        "truncated":bytes.len() < len, "stopped_at_uninitialized_byte":stopped_at_uninitialized_byte,
        "preview":preview(bytes, len)})
}

fn contracts(guest: &Guest<'_, '_>, config: &SandboxConfig, initial_data: bool) -> Value {
    json!({"abi":guest.abi.name, "immutable_image_bytes":IMMUTABLE,
        "relro":matches!(guest.image, Image::Elf(image) if image.eval_relro.is_some())
            .then_some("assumes dynamic linker enforces eager PT_GNU_RELRO"),
        "initial_code_bytes":(initial_data && config.has_delay_slots).then_some(INITIAL_CODE),
        "initial_data_bytes":(initial_data && guest.x86()).then_some(INITIAL),
        "initial_data_copy_on_write":initial_data && guest.x86(),
        "assume_default_mxcsr":config.assume_default_mxcsr,
        "stack_bytes":if config.captured_return.is_some() { 0 } else { config.stack_size },
        "register_home_bytes":if config.captured_return.is_some() { 0 } else { guest.abi.call_stack_home },
        "max_call_depth":config.max_call_depth,
        "undefined_status_is_not_observed":guest.x86(),
        "max_lifted_functions":MAX_FUNCTIONS, "stop_at":config.stop_at.map(Pc::from),
        "allocator":config.allocator.as_ref().map(|alloc| json!({"kind":"private-bump", "heap_base":alloc.heap_base,
            "heap_size":alloc.heap_size, "alloc_entries":alloc.alloc_entries.iter().copied().map(Pc::from).collect::<Vec<_>>(),
            "free_entries":alloc.free_entries.iter().copied().map(Pc::from).collect::<Vec<_>>()}))})
}

fn smt(guest: &Guest<'_, '_>, body: &ResolvedFunction, entry: Address, cfg: &SandboxConfig, reg: RegDesc,
    resolver: &mut impl CalleeResolver) -> Value {
    if guest.x86() && status::may_be_undefined(&body.function, reg.id) {
        return json!({"register":reg.name, "verdict":{"kind":"Unknown", "reason":"output status bit may be undefined", "solver_calls":0}});
    }
    let mut observation = ConcretizeConfig { abi: Some((cfg, entry)), addr_bits: cfg.addr_bits, stop_at: cfg.stop_at,
        output_reg: reg.id, output_width: Some(reg.width), ..Default::default() };
    observation.limits.max_steps = observation.limits.max_steps.min(cfg.max_steps);
    let result = deobf::concretize_output(&body.function, &body.provenance, &observation);
    let mut witness = |inputs: &deobf::WitnessInputs, value: &Bits| {
        deobf::verify_witness(&body.function, &body.provenance, entry, cfg.clone(), resolver, &observation, (inputs, value))?;
        Ok::<_, String>(json!({"inputs":registrations(guest, inputs), "value":bits_text(value)}))
    };
    let report = match result {
        ConcretizeVerdict::Unique { value, witness_inputs, solver_calls } => match witness(&witness_inputs, &value) {
            Ok(witness) => json!({"kind":"Unique", "value":bits_text(&value), "witness":witness, "solver_calls":solver_calls}),
            Err(reason) => unknown_witness(&reason, solver_calls),
        },
        ConcretizeVerdict::Ambiguous { witness_a: (a, av), witness_b: (b, bv), solver_calls } => {
            match witness(&a, &av).and_then(|a| witness(&b, &bv).map(|b| (a, b))) {
                Ok((a, b)) => json!({"kind":"Ambiguous", "witness_a":a, "witness_b":b, "solver_calls":solver_calls}),
                Err(reason) => unknown_witness(&reason, solver_calls),
            }
        }
        ConcretizeVerdict::Unfeasible { solver_calls } => json!({"kind":"Unfeasible", "solver_calls":solver_calls}),
        ConcretizeVerdict::Unknown { reason, solver_calls } => json!({"kind":"Unknown", "reason":reason, "solver_calls":solver_calls}),
    };
    json!({"register":reg.name, "verdict":report})
}

fn unknown_witness(reason: &str, solver_calls: usize) -> Value {
    json!({"kind":"Unknown", "reason":format!("witness replay failed: {reason}"), "solver_calls":solver_calls})
}

#[derive(Default)]
struct RunOptions<'a> {
    captured: Option<(&'a ir_index::trace::Snapshot, bool)>,
    inline: Option<standalone_eval::ImageIr<'a>>,
}

fn inline_memory(pair: &str) -> Result<(u64, &str, usize), String> {
    let (addr, hex) = pair.split_once('=').ok_or("--mem expects ADDR=HEX")?;
    let start = image_bytes::parse_address(addr).ok_or("--mem expects a hexadecimal guest address")?;
    let len = hex_size(hex, "--mem bytes")?;
    if len == 0 { return Err("--mem requires nonempty hex bytes".into()); }
    Ok((start, hex, len))
}

pub(super) fn inline_memory_size(pair: &str) -> Result<usize, String> {
    inline_memory(pair).map(|(_, _, len)| len)
}

fn analyst_memory(abi: &Abi<'_>, pair: &str, remaining: &mut usize) -> Result<MemoryRegion, String> {
    let (start, hex, len) = inline_memory(pair)?;
    let start = ir_index::GuestDataAddr::span(abi, start, len as u64)?.get();
    start.checked_add(len as u64).ok_or("--mem address range overflows")?;
    *remaining = remaining.checked_sub(len).ok_or("--mem exceeds the 1 MiB memory cap")?;
    Ok(MemoryRegion { start, bytes: decode_hex(hex), writable: true, name: ANALYST_MEM.into() })
}

pub(super) fn single(image: &Image, index: Option<&mut WorkspaceSession>, opts: &SingleOptions) -> Result<Value, String> {
    single_run(image, index, opts, RunOptions::default())
}

fn single_run(image: &Image, mut index: Option<&mut WorkspaceSession>, opts: &SingleOptions,
    options: RunOptions<'_>,
) -> Result<Value, String> {
    let RunOptions { captured, inline } = options;
    let mappings = &opts.memory;
    if let Some(index) = &index { image.check_index(index.header())?; }
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let mut cfg = guest.config(opts.max_steps, opts.assume_default_mxcsr, opts.include_initial_data)?;
    let supplied_start = if let Some((snapshot, _)) = captured {
        prepare_capture(&guest, &mut cfg, snapshot)?
    } else {
        let first = cfg.regions.len();
        if !mappings.is_empty() {
            let mut remaining = MAX_MEMORY_BYTES;
            cfg.regions.reserve(mappings.len());
            for pair in mappings { cfg.regions.push(analyst_memory(guest.abi, pair, &mut remaining)?); }
            let supplied = &mut cfg.regions[first..];
            supplied.sort_unstable_by_key(|r| r.start);
            if supplied.windows(2).any(|w| w[0].start + w[0].bytes.len() as u64 > w[1].start) {
                return Err("overlapping --mem regions".into());
            }
            // The sandbox inserts all regions, synthetic stack, scratch and
            // heap into one checked address map; none may shadow another.
            if cfg.regions.iter().map(|r| r.bytes.len()).sum::<usize>() > MAX_MAPPED_BYTES {
                return Err("--mem and image exceed the 128 MiB eval cap".into());
            }
        }
        first
    };
    if supplied_start < cfg.regions.len() { check_image_code(image, &cfg.regions[supplied_start..])?; }
    let mut used = BTreeSet::new();
    for (name, value) in &opts.regs {
        let reg = guest.register(name)?;
        bind(&cfg, &mut used, reg)?;
        let bits = match value {
            Literal::Text(text) => Bits::parse(reg.width, text)?,
            Literal::Number(word) => number(reg, *word)?,
        };
        cfg.initial_regs.insert(reg.id, bits);
    }
    let entry = if let Some((snapshot, explicit)) = captured {
        let raw = if matches!(image, Image::Real { .. }) {
            cfg.initial_regs.get(&arch_gba::T).map_or(snapshot.entry,
                |t| (snapshot.entry & !1) | t.low_u64())
        } else { snapshot.entry };
        let entry = guest.captured_pc(raw)?;
        if explicit && guest.select(&opts.entry, index.as_deref_mut())? != entry {
            return Err("--entry does not match the captured snapshot entry".into());
        }
        entry
    } else { guest.select(&opts.entry, index.as_deref_mut())? };
    if captured.is_none() && supplied_start < cfg.regions.len() && let Image::N64 { image, .. } = image {
        check_boot_code(image, entry, index.as_deref_mut(), &cfg.regions[supplied_start..])?;
    }
    if let Some(stop) = &opts.stop_at {
        let (pc, context) = coordinate(stop)?;
        // An untagged cartridge stop PC uses the entry's instruction mode.
        cfg.stop_at = Some(if matches!(image, Image::Real { .. }) && pc & 1 == 0 && context.is_none() {
            let raw = if entry.context == arch_gba::THUMB { pc | 1 } else { pc };
            guest.code_pc(raw, None)?
        } else { guest.code_pc(pc, context)? });
    }
    if let Some(alloc) = &opts.alloc {
        let alloc = guest.select(alloc, index.as_deref_mut())?;
        let free = opts.free.as_ref().map(|free| guest.select(free, index)).transpose()?;
        cfg.allocator = Some(BumpAllocatorConfig { alloc_entries: vec![alloc], free_entries: free.into_iter().collect(),
            size_arg_reg: guest.abi.args[0], result_reg: guest.abi.results[0], heap_base: if cfg.addr_bits == 64 && !cfg.sign_extended_pointers {
                0x7100_0000_0000
            } else { 0x7100_0000 }, heap_size: 1 << 20 });
    }
    for (name, buffer) in &opts.buffers {
        let reg = guest.register(name)?;
        bind(&cfg, &mut used, reg)?;
        if !guest.abi.args.contains(&reg.id) { return Err(format!("{} is not an ABI integer argument register", reg.name)); }
        cfg.buffers.push((reg.id, buffer.spec(reg.name)?));
    }
    cfg.buffers.sort_unstable_by_key(|(reg, _)| *reg);
    let inspections = opts.inspect_mem.iter().map(|text| {
        let (reg, len) = inspect_spec(text)?;
        Ok((guest.register(reg)?, len))
    }).collect::<Result<Vec<_>, String>>()?;
    let concretize = opts.smt_concretize.as_deref().map(|reg| guest.register(reg)).transpose()?;
    cfg.observed_regs.extend(inspections.iter().map(|(reg, _)| reg.id));
    cfg.observed_regs.extend(concretize.iter().map(|reg| reg.id));
    let inline = inline.map(|ir| ir.prepare(&guest, entry, &mut cfg)).transpose()?;
    let supplied_memory = &cfg.regions[supplied_start..];
    let mut resolver = Resolver::new(&guest, supplied_memory);
    let supplied = inline.is_some();
    let body = if let Some(body) = inline {
        body
    } else {
        resolver.resolve(entry)?.ok_or_else(|| format!("no executable body at {}", Pc::from(entry)))?
    };
    let run = if supplied {
        sandbox::evaluate_inline(&body.function, &body.provenance, entry, &cfg, &mut resolver)?
    } else {
        sandbox::evaluate(&body.function, &body.provenance, entry, &cfg, &mut resolver)?
    };
    if let Some(error) = resolver.mapping_error.take() { return Err(error); }
    let checked = concretize.map(|reg| smt(&guest, &body, entry, &cfg, reg, &mut resolver));
    if let Some(error) = resolver.mapping_error { return Err(error); }
    let inputs = json!({"registers":registrations(&guest, &cfg.initial_regs), "buffers":cfg.buffers.iter().map(|(_, buffer)| {
        json!({"name":buffer.name, "size":buffer.size, "initial":preview(&buffer.initial_bytes, image_bytes::MAX_LENGTH),
            "initial_length":buffer.initial_bytes.len()})
    }).collect::<Vec<_>>()});
    let inspected: Vec<_> = inspections.into_iter().map(|(reg, len)| memory(&run, reg.id, reg.name, len, cfg.addr_bits)).collect();
    let mut result = json!({"image_sha1":image.digest(), "entry":Pc::from(entry), "inputs":inputs, "steps":run.steps,
        "verdict":guest.verdict(&run.verdict, captured.is_none() && !opts.include_initial_data), "final_regs":registrations(&guest, &run.state.registers), "buffers":buffers(&run),
        "inspected_memory":inspected, "contracts":contracts(&guest, &cfg, opts.include_initial_data), "smt_concretization":checked});
    if captured.is_none() && !supplied_memory.is_empty() {
        result["provenance"] = json!(ANALYST_MEM);
        result["inputs"]["memory"] = json!(supplied_memory.iter().map(|r| json!({
            "address":r.start, "size":r.bytes.len(), "writable":r.writable,
            "initial":preview(&r.bytes, image_bytes::MAX_LENGTH)
        })).collect::<Vec<_>>());
    }
    if supplied {
        result["source"] = json!("image-backed-ir");
        result["inputs"]["read_input"] = json!(cfg.inputs.iter().map(|(id, bits)| (id, bits_text(bits))).collect::<BTreeMap<_, _>>());
    }
    // The stopping address is reported only when execution reached it.
    if run.verdict == Verdict::StoppedAtPc { result["stop_pc"] = json!(cfg.stop_at.map(Pc::from)); }
    Ok(result)
}

fn snapshot(image: &Image, index: Option<&mut WorkspaceSession>, trace: &ir_index::trace::Trace,
    id: &str, opts: &SingleOptions, explicit_entry: bool,
) -> Result<Value, String> {
    name(id)?;
    trace.check_image(image.digest())?;
    if let Some(index) = &index { trace.check_image(&index.header().semantic_contract.sha1)?; }
    if trace.image_base != crate::trace_audit::image_base(image) || trace.module_base != trace.image_base {
        return Err(format!("snapshot runtime base {:#x} does not match guest image base {:#x}",
            trace.module_base, crate::trace_audit::image_base(image)));
    }
    if !opts.buffers.is_empty() || opts.include_initial_data {
        return Err("snapshot replay cannot map synthetic buffers or initial writable image data".into());
    }
    let capture = trace.snapshots.get(id).ok_or_else(|| format!("unknown trace snapshot id {id:?}"))?;
    let mut result = single_run(image, index, opts, RunOptions { captured: Some((capture, explicit_entry)), ..Default::default() })?;
    result["snapshot_id"] = json!(id);
    result["provenance"] = json!(ir_index::trace::PROVENANCE);
    Ok(result)
}

fn check_captured_code(regions: &[MemoryRegion], pc: u64, code: &[u8], label: &str) -> Result<(), String> {
    let end = pc.checked_add(code.len() as u64).ok_or("executable code range overflows")?;
    let first = regions.partition_point(|r| r.start + r.bytes.len() as u64 <= pc);
    for region in regions[first..].iter().take_while(|r| r.start < end) {
        let start = region.start.max(pc);
        let stop = (region.start + region.bytes.len() as u64).min(end);
        let offset = (start - region.start) as usize;
        let code_offset = (start - pc) as usize;
        let len = (stop - start) as usize;
        if region.writable || region.bytes[offset..offset + len] != code[code_offset..code_offset + len] {
            let source = if region.name == ANALYST_MEM { "--mem" } else { "snapshot memory" };
            return Err(format!("{source} overlaps {label}executable code at {start:#x} with writable or modified bytes"));
        }
    }
    Ok(())
}

fn check_image_code(image: &Image, regions: &[MemoryRegion]) -> Result<(), String> {
    let check = |pc, bytes| check_captured_code(regions, pc, bytes, "");
    match image {
        Image::Elf(image) => {
            for (pc, bytes) in image.executable_bytes() { check(pc, bytes)?; }
        }
        Image::Pe(image) => {
            for (pc, bytes) in image.executable_bytes() { check(pc, bytes)?; }
        }
        Image::Real { bytes, .. } => check(gba_image::ROM, bytes)?,
        // Mutable boot RAM is checked against admitted and resolved windows.
        Image::N64 { .. } => {}
    }
    Ok(())
}

// The boot payload is mutable and can contain data between functions. Walk
// only admitted roots and static transfers, including call continuations and
// delay slots. The resolver checks dynamically discovered windows separately.
fn check_boot_code(image: &crate::n64::image::Image, entry: Address, index: Option<&mut WorkspaceSession>,
    regions: &[MemoryRegion],
) -> Result<(), String> {
    let payload = image.kernel_range();
    let overlap = |start, end| {
        let first = regions.partition_point(|r| r.start + r.bytes.len() as u64 <= start);
        regions.get(first).filter(|r| r.start < end).map(|r| r.start.max(start))
    };
    if overlap(payload.start, payload.end).is_none() { return Ok(()); }
    let mut pending = vec![image.entry, entry];
    if let Some(index) = index {
        let contract = &index.header().semantic_contract;
        for &(start, end) in &contract.code_ranges {
            if let Some(pc) = overlap(start, end) { return Err(format!("--mem overlaps N64 executable code at {pc:#x}")); }
        }
        for &(start, end) in &contract.boot_rodata {
            if let Some(pc) = overlap(start, end) { return Err(format!("--mem overlaps immutable boot data at {pc:#x}")); }
        }
        for row in &index.report_snapshot()?.functions {
            pending.push(row.entry.into());
            pending.extend(row.calls.iter().map(|edge| Address::from(edge.target)));
            pending.extend(row.indirect_sites.iter().flatten().flat_map(|site| site.targets.iter().copied().map(Address::from)));
        }
    }
    let mut visited = vec![false; ((payload.end - payload.start) as usize).div_ceil(4)];
    while let Some(at) = pending.pop() {
        if at.context != image.entry.context || !payload.contains(&at.pc) || !at.pc.is_multiple_of(4) { continue; }
        if std::mem::replace(&mut visited[((at.pc - payload.start) / 4) as usize], true) { continue; }
        let unit = image.decode(at, None).ok().flatten();
        let end = at.pc + unit.as_ref().map_or(4, |u| u.len as u64);
        if let Some(pc) = overlap(at.pc, end) { return Err(format!("--mem overlaps N64 executable code at {pc:#x}")); }
        let Some(unit) = unit else { continue; };
        if let Some(call) = unit.direct_call { pending.extend([call.target, call.resume]); }
        if let Some(call) = unit.computed_call { pending.push(call.resume); }
        let (_, exits) = ir_passes::cfg::window_exits(at, &unit)?;
        pending.extend(exits.into_iter().map(|(_, target)| target));
    }
    Ok(())
}

fn prepare_capture(guest: &Guest<'_, '_>, cfg: &mut SandboxConfig, capture: &ir_index::trace::Snapshot) -> Result<usize, String> {
    let mut regs = BTreeSet::new();
    for (name, value) in &capture.regs {
        let reg = guest.register(name)?;
        if !regs.insert(reg.id) { return Err(format!("duplicate architectural capture register {}", reg.name)); }
        if Some(reg.id) != cfg.pc_reg {
            cfg.initial_regs.insert(reg.id, Bits::parse(reg.width, value)?);
        }
    }
    let word = |reg| cfg.initial_regs.get(&reg).ok_or("missing captured stack pointer or link register").map(Bits::low_u64);
    let sp = word(cfg.sp_reg)?;
    let raw = if let Some(link) = cfg.link_reg {
        word(link)?
    } else {
        let mut bytes = [0; 8];
        let width = usize::from(cfg.addr_bits / 8);
        let mut addr = sp;
        // The native return slot must come from the snapshot, not an image span.
        for byte in &mut bytes[..width] {
            let i = capture.memory.partition_point(|r| r.addr <= addr);
            *byte = i.checked_sub(1).and_then(|i| {
                let region = &capture.memory[i];
                region.bytes.get(usize::try_from(addr - region.addr).ok()?)
            }).copied().ok_or("captured return slot is unmapped")?;
            addr = addr.checked_add(1).ok_or("captured return slot overflows")?;
        }
        match cfg.endian {
            Endian::Little => u64::from_le_bytes(bytes),
            Endian::Big => u64::from_be_bytes(bytes) >> (64 - cfg.addr_bits),
        }
    };
    cfg.captured_return = Some(guest.captured_pc(raw)?);
    let mut image_only = Vec::new();
    for mut image in std::mem::take(&mut cfg.regions) {
        let base = image.start;
        let end = base + image.bytes.len() as u64;
        let first = capture.memory.partition_point(|r| r.addr + r.bytes.len() as u64 <= base);
        let mut cursor = base;
        for region in capture.memory[first..].iter().take_while(|r| r.addr < end) {
            let start = region.addr.max(base);
            let past = end.min(region.addr + region.bytes.len() as u64);
            if region.writable || region.bytes[(start - region.addr) as usize..(past - region.addr) as usize]
                != image.bytes[(start - base) as usize..(past - base) as usize]
            {
                return Err(format!("snapshot memory overlaps immutable image at {start:#x} with writable or modified bytes"));
            }
            if cursor < start {
                image_only.push(MemoryRegion { start: cursor,
                    bytes: image.bytes[(cursor - base) as usize..(start - base) as usize].to_vec(),
                    writable: image.writable, name: image.name.clone() });
            }
            cursor = past;
        }
        if cursor < end {
            if cursor != base {
                image.bytes.drain(..(cursor - base) as usize);
                image.start = cursor;
            }
            image_only.push(image);
        }
    }
    cfg.regions = image_only;
    let first = cfg.regions.len();
    let mut remaining = MAX_MAPPED_BYTES - cfg.regions.iter().map(|r| r.bytes.len()).sum::<usize>();
    for region in &capture.memory {
        remaining = remaining.checked_sub(region.bytes.len()).ok_or("snapshot and image exceed the 128 MiB eval cap")?;
        // Matching immutable bytes were removed above, not overridden.
        cfg.regions.push(MemoryRegion { start: region.addr, bytes: region.bytes.clone(), writable: region.writable,
            name: "captured-memory".into() });
    }
    Ok(first)
}

fn bind(cfg: &SandboxConfig, used: &mut BTreeSet<RegId>, reg: RegDesc) -> Result<(), String> {
    if reg.id == cfg.sp_reg || Some(reg.id) == cfg.link_reg || Some(reg.id) == cfg.pc_reg || !used.insert(reg.id) {
        return Err(format!("conflicting or reserved input register {}", reg.name));
    }
    Ok(())
}

fn number(reg: RegDesc, word: u64) -> Result<Bits, String> {
    if word.checked_shr(u32::from(reg.width.bits())).is_some_and(|high| high != 0) {
        return Err(format!("value {word:#x} does not fit {} ({})", reg.name, reg.width));
    }
    Ok(Bits::from_u64(reg.width, word))
}

#[derive(Deserialize)]
struct IndexedFunction { function: FunctionSummary }

fn indexed_function(index: &mut WorkspaceSession, selector: &str) -> Result<IndexedFunction, String> {
    index_query(index, "--function", selector)
}

fn index_query<T: DeserializeOwned>(index: &mut WorkspaceSession, query: &str, selector: &str) -> Result<T, String> {
    struct Capped(Vec<u8>);
    impl Write for Capped {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            if bytes.len() > MAX_INDEX_QUERY_BYTES - self.0.len() {
                return Err(io::Error::other("index query exceeds the eval evidence byte cap"));
            }
            self.0.extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> { Ok(()) }
    }
    let mut out = Capped(Vec::new());
    index.query_json(query, Some(selector), &mut out)?;
    serde_json::from_slice(&out.0).map_err(|err| format!("cannot decode indexed evaluation evidence: {err}"))
}

#[derive(Deserialize)]
struct Sites { target: Pc, call_sites: Vec<Site>, call_args_truncated: bool }

#[derive(Deserialize)]
struct Site { caller: Pc, caller_name: String, call_pc: Pc, args: Vec<CallSiteArg>, #[serde(default)] call_args_truncated: bool }

#[derive(Clone, Copy, Serialize)]
struct EvidenceProvenance { declared: bool, proved_receipt: bool, linked_library: bool }

impl From<&FunctionSummary> for EvidenceProvenance {
    fn from(row: &FunctionSummary) -> Self {
        Self { declared: row.declared, proved_receipt: row.proved_receipt, linked_library: row.linked_library }
    }
}

fn lifted_inputs(guest: &Guest<'_, '_>, entry: Address, body: &ResolvedFunction) -> Result<Vec<u16>, String> {
    let analysis = ir_analysis::analyze_bounded(&BTreeMap::from([(entry, (*body.function).clone())]), guest.abi, 100_000)?;
    let signature = analysis.signatures.get(&entry).ok_or("no lifted entry signature")?;
    Ok(signature.inputs.keys().filter(|&&id| guest.abi.is_arg_register(id)).map(|id| id.0).collect())
}

pub(super) fn batch(image: &Image, index: &mut WorkspaceSession, opts: &BatchOptions) -> Result<Value, String> {
    let requested = opts.target()?;
    image.check_index(index.header())?;
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let selected = guest.select(&Literal::Text(requested.to_owned()), Some(index))?;
    let selector = Pc::from(selected).to_string();
    // Name resolution establishes an address, never eligibility for batch
    // evaluation. Still require the summary and call-site evidence by PC.
    let target = match indexed_function(index, &selector) {
        Ok(row) => Some(row),
        Err(error) if error.ends_with(": no indexed body") => None,
        Err(error) => return Err(error),
    };
    let mut blockers = Vec::new();
    if let Some(IndexedFunction { function: f }) = &target {
        for (set, flag) in [(f.unmodeled, "unmodeled"), (f.effects.device_read, "device_read"),
            (f.effects.device_write, "device_write"), (f.effects.barrier, "barrier"),
            (f.effects.unknown_call, "unknown_call"), (f.failure.is_some(), "failure"), (f.declared, "declared")] {
            if set { blockers.push(flag); }
        }
    } else {
        blockers.push("missing_function_summary");
    }
    if !opts.force && !blockers.is_empty() {
        return Err(format!("target {requested:?} is not eligible: {}; use --force to override indexed eligibility only",
            blockers.join(", ")));
    }
    let mut sites: Sites = index_query(index, "--call-sites", &selector)?;
    if Pc::from(selected) != sites.target { return Err("indexed call-site target changed".into()); }
    let entry: Address = sites.target.into();
    let mut cfg = guest.config(opts.max_steps, opts.assume_default_mxcsr, opts.include_initial_data)?;
    let mut contracts = contracts(&guest, &cfg, opts.include_initial_data);
    contracts["caller_frame"] = json!({"initial_contents":"unknown", "bytes_after_last_pointer":FRAME_BUFFER,
        "max_bytes":MAX_BUFFER, "relative_offsets":"preserved", "coordinates":"re-lifted caller under the ABI frame contract"});
    contracts["declared_index_evidence"] = json!("conditional on indexed declarations; execution uses guest bytes");
    contracts["call_site_arguments"] = json!("constants and frame offsets re-verified from guest code and concrete immutable bytes");
    let target_provenance = target.as_ref().map(|row| EvidenceProvenance::from(&row.function));
    let mut resolver = Resolver::new(&guest, &[]);
    let mut body = None;
    let lifted_inputs = if target.is_none() && !sites.call_sites.is_empty() {
        body = Some(resolver.resolve(entry)?);
        body.as_ref().and_then(Option::as_ref).map(|body| lifted_inputs(&guest, entry, body))
    } else { None };
    contracts["required_inputs_source"] = json!(if target.is_some() { Some("indexed-summary") }
        else if lifted_inputs.is_some() { Some("lifted-register-live-ins") } else { None });
    let mut callers = BTreeMap::new();
    let mut rows = Vec::new();
    let (mut steps, mut returned, mut skipped) = (0, 0, 0);
    sites.call_sites.sort_by_key(|s| (s.caller, s.call_pc));
    let omitted = sites.call_sites.len().saturating_sub(opts.max_sites);
    let mut caller_layout = None;
    let mut predecessor_budget = MAX_PREDECESSOR_LIFTS;
    for site in sites.call_sites.into_iter().take(opts.max_sites) {
        cfg.initial_regs.retain(|id, _| guest.lifter.register(*id).is_none());
        cfg.buffers.clear();
        cfg.buffer_aliases.clear();
        cfg.stack_buffer = None;
        cfg.max_steps = opts.max_steps.min(opts.max_total_steps - steps);
        let proof = if cfg.max_steps != 0 && site.args.iter().any(|arg| matches!(arg.value, CallArgValue::Frame { .. } | CallArgValue::Const { .. })) {
            if caller_layout.as_ref().is_none_or(|(caller, _)| *caller != site.caller) {
                if body.is_none() { body = Some(resolver.resolve(entry)?); }
                caller_layout = Some((site.caller, CallerFacts::new(&mut resolver, site.caller.into()).ok()));
            }
            caller_layout.as_mut().and_then(|(_, caller)| caller.as_mut()?.prove(&mut resolver, entry, &site, &mut predecessor_budget))
        } else { None };
        let provenance = match callers.entry(site.caller) {
            std::collections::btree_map::Entry::Occupied(slot) => *slot.get(),
            std::collections::btree_map::Entry::Vacant(slot) => {
                let caller = indexed_function(index, &site.caller.to_string())?;
                *slot.insert(EvidenceProvenance::from(&caller.function))
            }
        };
        let mut row = json!({"caller":site.caller, "caller_name":site.caller_name, "call_pc":site.call_pc,
            "inputs":site.args, "call_args_truncated":site.call_args_truncated, "caller_provenance":provenance,
            "steps":0, "output_regs":{}, "buffers":{}, "preview":null});
        let eligibility = if cfg.max_steps == 0 {
            Err("total step budget exhausted".into())
        } else if let Some(target) = &target {
            site_inputs(&guest, &mut cfg, &target.function.inputs, &site, proof)
        } else {
            match &lifted_inputs {
                Some(Ok(inputs)) => site_inputs(&guest, &mut cfg, inputs, &site, proof),
                Some(Err(error)) => Err(format!("cannot establish required arguments: {error}")),
                None => Ok(()),
            }
        };
        if let Err(reason) = eligibility {
            row["verdict"] = json!({"kind":"Skipped", "reason":reason});
            skipped += 1;
        } else {
            if body.is_none() { body = Some(resolver.resolve(entry)?); }
            if let Some(Some(body)) = &body {
                let run = sandbox::evaluate(&body.function, &body.provenance, entry, &cfg, &mut resolver)?;
                steps += run.steps;
                returned += usize::from(run.verdict == Verdict::Returned);
                row["steps"] = json!(run.steps);
                row["verdict"] = guest.verdict(&run.verdict, !opts.include_initial_data);
                row["output_regs"] = json!(registrations(&guest, &run.state.registers));
                let buffers = buffers(&run);
                if let Some(buffer) = buffers.values().next() { row["preview"] = buffer["preview"].clone(); }
                row["buffers"] = json!(buffers);
            } else {
                row["verdict"] = declared_verdict(&Verdict::UnmodeledCall { target: entry, pc: Some(site.call_pc.into()) });
            }
        }
        rows.push(row);
    }
    let failed = rows.len() - returned - skipped;
    Ok(json!({"image_sha1":image.digest(), "entry":sites.target, "target":requested,
        "index_sha1":index.header().semantic_contract.sha1, "index_version":ir_index::CURRENT_SCHEMA_VERSION, "forced":opts.force,
        "target_provenance":target_provenance,
        "blocking_effects":blockers, "contracts":contracts, "call_sites":rows, "call_args_truncated":sites.call_args_truncated,
        "summary":{"returned":returned, "skipped":skipped, "failed":failed, "omitted":omitted, "steps":steps,
            "lifted_functions":resolver.lift_count(),
            "max_steps":opts.max_steps, "max_total_steps":opts.max_total_steps, "max_sites":opts.max_sites}}))
}

struct CallerFacts {
    entry: Address,
    body: ResolvedFunction,
    sites: BTreeMap<Pc, Option<BlockId>>,
    // Unknown or non-leaf bodies also occupy a cache entry.
    writes: BTreeMap<Address, Option<BTreeSet<RegId>>>,
    values: ir_analysis::value::ValueAnalysis,
    frame: ir_analysis::frame::Frame,
}

impl CallerFacts {
    fn new(resolver: &mut Resolver<'_, '_, '_>, entry: Address) -> Result<Self, String> {
        let body = resolver.analysis_body(entry).ok_or("no closed native caller body")?;
        let mut sites = BTreeMap::new();
        for (n, block) in body.function.blocks.iter().enumerate() {
            if !matches!(block.term, Term::Call { .. }) { continue; }
            let id = BlockId(n as u32);
            if let Some(at) = body.provenance.get(&IrSite::Term(id)).and_then(|bundle| bundle.last()) {
                sites.entry(Pc::from(at.address)).and_modify(|slot| *slot = None).or_insert(Some(id));
            }
        }
        let writes = BTreeMap::new();
        let (values, frame) = caller_values(resolver.guest, entry, &body, &writes)?;
        Ok(Self { entry, body, sites, writes, values, frame })
    }

    fn prove(&mut self, resolver: &mut Resolver<'_, '_, '_>, target: Address, site: &Site, budget: &mut usize)
        -> Option<(&Self, BlockId)> {
        use ir_analysis::extract::destination;
        let block = self.sites.get(&site.call_pc).copied().flatten()?;
        if destination(&self.body.function.blocks[block.0 as usize].term) != Some(target) {
            return None;
        }
        let missing: Vec<_> = site.args.iter().filter_map(|arg| {
            let reg = RegId(arg.register);
            let verified = match arg.value {
                CallArgValue::Const { v } => self.constant(block, reg) == Some(v),
                CallArgValue::Frame { off } => self.frame_delta(resolver.guest.abi, block, reg, off).is_some(),
                CallArgValue::GlobalWord { .. } | CallArgValue::Param { .. } => true,
            };
            (!verified).then_some(reg)
        }).collect();
        if !missing.is_empty() {
            let mut added = false;
            for at in preceding_calls(&self.body.function, block, &missing) {
                if at == self.entry || self.writes.contains_key(&at) { continue; }
                if !resolver.analysis.contains_key(&at) {
                    // Across the entire batch, leave room for runtime bodies.
                    if *budget == 0 || resolver.lift_count() >= MAX_FUNCTIONS - RESERVED_EXECUTION_LIFTS { continue; }
                    *budget -= 1;
                }
                let proof = concrete_leaf_writes(resolver, at);
                added |= proof.is_some();
                self.writes.insert(at, proof);
            }
            if added {
                (self.values, self.frame) = caller_values(resolver.guest, self.entry, &self.body, &self.writes).ok()?;
            }
        }
        Some((self, block))
    }

    fn constant(&self, block: BlockId, reg: RegId) -> Option<u64> {
        let (lo, hi) = self.values.register(block, reg)?.unsigned()?;
        (lo == hi).then_some(lo)
    }

    fn frame_delta(&self, abi: &Abi<'_>, block: BlockId, reg: RegId, off: i64) -> Option<usize> {
        let sp = self.frame.call_stack_pointer(block)?;
        let adjust = i64::from(abi.call_return_stack_adjust);
        if sp.wrapping_add(2 * adjust).rem_euclid(i64::from(abi.stack_alignment)) != 0
            || !self.frame.call_stack_arguments(block).contains(&(reg, off))
        { return None; }
        usize::try_from(off.checked_sub(sp)?.checked_sub(adjust)?).ok()
    }
}

fn caller_values(guest: &Guest<'_, '_>, entry: Address, body: &ResolvedFunction,
    writes: &BTreeMap<Address, Option<BTreeSet<RegId>>>)
    -> Result<(ir_analysis::value::ValueAnalysis, ir_analysis::frame::Frame), String> {
    let keeps = |term: &Term, reg| ir_analysis::extract::destination(term)
        .and_then(|at| writes.get(&at)?.as_ref()).is_some_and(|writes| !writes.contains(&reg));
    let readonly = concrete_readonly(guest.image);
    let image = ir_passes::ReadOnlyImage::new(&readonly)?;
    let values = ir_analysis::value::analyze_call_registers(&body.function, &image,
        &|term, reg| reg != guest.abi.stack_pointer && (guest.abi.callee_saved.contains(&reg) || keeps(term, reg)))?;
    let frame = ir_analysis::frame::recover_call_frame(&body.function, guest.abi, entry.context, &keeps)?;
    Ok((values, frame))
}

/// At a direct write, an older value of that register is no longer a
/// preservation candidate. Do not speculate about dependencies of the new
/// value: if the local analyses cannot recover it, the site is declined.
fn preceding_calls(f: &ir_core::ast::Function, site: BlockId, registers: &[RegId]) -> BTreeSet<Address> {
    use ir_core::ast::{Op, Operand};
    let blocks = &f.blocks;
    let mut predecessors = vec![Vec::new(); blocks.len()];
    for (i, body) in blocks.iter().enumerate() {
        for edge in body.term.edges() { predecessors[edge.block.0 as usize].push(i); }
    }
    // Trace an in-block write through scalar copies to the source register,
    // then continue before its read. Other expressions terminate this slice.
    let definitions: BTreeMap<_, _> = blocks.iter().enumerate().flat_map(|(i, block)|
        block.insts.iter().enumerate().flat_map(move |(j, inst)| inst.results.iter()
            .map(move |binding| (binding.id, (i, j, &inst.op, inst.args.as_slice()))))).collect();
    let before = |mut i: usize, mut reg| {
        let mut end = blocks[i].insts.len();
        loop {
            let Some(write) = blocks[i].insts[..end].iter().rfind(|inst|
                matches!(inst.op, Op::WriteReg(dst, _) if dst == reg))
            else { return Some((i, reg)); };
            let [source] = write.args.as_slice() else { return None };
            let mut source = source;
            loop {
                let Operand::Value(id) = source else { return None };
                let &(block, index, op, args) = definitions.get(id)?;
                match (op, args) {
                    (Op::ReadReg(src, _), _) => { i = block; end = index; reg = *src; break; }
                    (Op::Extract { lo: 0, .. } | Op::ZExt(_) | Op::Trunc(_) | Op::SExt(_), [value]) => source = value,
                    _ => return None,
                }
            }
        }
    };
    let mut calls = BTreeSet::new();
    let mut pending: Vec<_> = registers.iter().map(|&reg| (site.0 as usize, reg)).collect();
    let mut forward = BTreeMap::<_, Vec<_>>::new();
    let mut visited = BTreeSet::new();
    let mut definitions = Vec::new();
    while let Some(state @ (i, reg)) = pending.pop() {
        if !visited.insert(state) { continue; }
        if let Some((i, reg)) = before(i, reg) {
            // An incoming register value can be refined by a branch even
            // when its copied source is never assigned in this function.
            if i == 0 { definitions.push(state); }
            for &pred in &predecessors[i] {
                let prior = (pred, reg);
                forward.entry(prior).or_default().push(state);
                pending.push(prior);
            }
        } else {
            definitions.push(state);
        }
    }
    while let Some(state @ (i, _)) = definitions.pop() {
        if let Some(next) = forward.remove(&state) {
            calls.extend(ir_analysis::extract::destination(&blocks[i].term));
            definitions.extend(next);
        }
    }
    calls
}

fn concrete_leaf_writes(resolver: &mut Resolver<'_, '_, '_>, entry: Address) -> Option<BTreeSet<RegId>> {
    use ir_core::{ast::Op, memory::{MemoryContract, RegisterEffect}};
    let body = resolver.analysis_body(entry)?;
    let mut writes = BTreeSet::new();
    for block in &body.function.blocks {
        if matches!(block.term, Term::Call { .. }) { return None; }
        for inst in &block.insts {
            if let Op::WriteReg(reg, _) = inst.op {
                writes.insert(reg);
            } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber
                && !(matches!(inst.op, Op::Trap(_)) && matches!(block.term, Term::TrapExit(_)))
            { return None; }
        }
    }
    Some(writes)
}

fn site_inputs(guest: &Guest<'_, '_>, cfg: &mut SandboxConfig, required: &[u16], site: &Site,
    proof: Option<(&CallerFacts, BlockId)>) -> Result<(), String> {
    for id in required.iter().copied().map(RegId).filter(|&id| guest.abi.is_arg_register(id)) {
        if !site.args.iter().any(|arg| arg.register == id.0) {
            return Err(format!("missing indexed value for required argument {}", guest.reg_name(id)?));
        }
    }
    let mut frames = Vec::new();
    for arg in &site.args {
        let reg = guest.lifter.register(RegId(arg.register)).filter(|reg| guest.abi.is_arg_register(reg.id))
            .ok_or("indexed argument is not an ABI register")?;
        match arg.value {
            CallArgValue::Const { v } => {
                let synthetic = match guest.image {
                    Image::Elf(image) => image.synthetic_import(v),
                    Image::Pe(image) => image.synthetic_import(v),
                    Image::Real { .. } | Image::N64 { .. } => false,
                };
                if synthetic { return Err(format!("indexed argument {} is a synthetic import address", reg.name)); }
                if proof.and_then(|(caller, block)| caller.constant(block, reg.id)) != Some(v) {
                    return Err(format!("indexed constant argument {} is not verified by the concrete caller", reg.name));
                }
                cfg.initial_regs.insert(reg.id, number(reg, v)?);
            }
            CallArgValue::Frame { off } if guest.abi.args.contains(&reg.id) => {
                let delta = proof.and_then(|(caller, block)| caller.frame_delta(guest.abi, block, reg.id, off))
                    .ok_or_else(|| format!("no exact callee-SP-relative placement for caller-frame argument {}", reg.name))?;
                frames.push((delta, reg));
            }
            value @ (CallArgValue::Frame { .. } | CallArgValue::GlobalWord { .. } | CallArgValue::Param { .. }) => {
                if required.contains(&reg.id.0) {
                    return Err(format!("unresolved indexed argument {}: {value:?}", reg.name));
                }
            }
        }
    }
    if let Some(end) = frames.iter().map(|&(delta, _)| delta).max() {
        let size = end.checked_add(FRAME_BUFFER).filter(|&size| size <= MAX_BUFFER)
            .ok_or("caller-frame argument span exceeds the shared stack buffer cap")?;
        cfg.stack_buffer = Some(FRAME_BACKING);
        cfg.buffers.push((FRAME_BACKING, ScratchBufferSpec { name: FRAME_BACKING_NAME.into(), initial_bytes: Vec::new(),
            size: size.max(usize::from(cfg.stack_home_size)), uninitialized: true }));
        for (delta, alias) in frames {
            cfg.buffer_aliases.push((alias.id, ScratchBufferAlias {
                name: format!("frame_arg_{}", alias.name.trim_start_matches('$')),
                buffer_reg: FRAME_BACKING, offset: delta,
            }));
        }
    }
    Ok(())
}

pub(super) fn write_json(out: &mut impl Write, value: &Value) -> Result<(), String> {
    serde_json::to_writer(&mut *out, value).map_err(|err| err.to_string())?;
    writeln!(out).map_err(|err| err.to_string())
}

pub(super) fn write_text(out: &mut impl Write, value: &Value) -> io::Result<()> {
    if value["source"] == crate::standalone::SOURCE {
        writeln!(out, "Standalone IR {}", value["function"])?;
    } else {
        writeln!(out, "Guest {} entry {}", value["image_sha1"], value["entry"])?;
    }
    writeln!(out, "Contracts: {}", value["contracts"])?;
    if let Some(rows) = value["call_sites"].as_array() {
        writeln!(out, "forced={} blocking_effects={} call_args_truncated={}",
            value["forced"], value["blocking_effects"], value["call_args_truncated"])?;
        writeln!(out, "Target provenance: {}", value["target_provenance"])?;
        writeln!(out, "Caller / call PC | verdict | steps | inputs | output registers | buffers | caller provenance")?;
        for row in rows {
            writeln!(out, "{} {} / {} | {} | {} | {} | {} | {} | {} call_args_truncated={}", row["caller_name"], row["caller"], row["call_pc"],
                row["verdict"], row["steps"], row["inputs"], row["output_regs"], row["buffers"],
                row["caller_provenance"], row["call_args_truncated"])?;
        }
        writeln!(out, "Summary: {}", value["summary"])?;
    } else {
        writeln!(out, "{} after {} IR steps", value["verdict"], value["steps"])?;
        for key in ["inputs", "final_regs", "return_values", "buffers", "inspected_memory", "smt_concretization"] {
            if !value[key].is_null() { writeln!(out, "{key}: {}", value[key])?; }
        }
    }
    Ok(())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SeedInput {
    block: u32,
    inst: usize,
    source: u32,
    width: ir_core::ast::Width,
    value: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Seed {
    seed_version: u32,
    provenance: String,
    replayed: bool,
    entry: String,
    image_sha1: String,
    image_base: String,
    isa: String,
    abi: String,
    target: String,
    registers: BTreeMap<String, String>,
    memory: BTreeMap<u64, u8>,
    inputs: Vec<SeedInput>,
    private_stack: bool,
    ram: bool,
    aligned: bool,
    mxcsr: bool,
    inline_depth: usize,
}

fn replay_seed(path: &str, image: Options, entry: Option<&Literal>, max_steps: usize) -> Result<Value, String> {
    bounded("max_steps", max_steps, MAX_STEPS)?;
    let data = ir_core::io::read_file(path.as_ref(), 16 << 20).map_err(|e| e.to_string())?;
    let seed: Seed = serde_json::from_slice(&data).map_err(|e| format!("invalid reach seed: {e}"))?;
    if seed.seed_version != 1 || seed.provenance != crate::check::SEED_PROVENANCE || !seed.replayed
        || seed.inline_depth > 2 || seed.registers.len() > MAX_REGS || seed.memory.len() > 1 << 20 || seed.inputs.len() > MAX_STEPS {
        return Err("unsupported or oversized reach seed".into());
    }
    let pc = image_bytes::parse_address(&seed.entry).ok_or("invalid seed entry")?;
    let base = image_bytes::parse_address(&seed.image_base).ok_or("invalid seed base")?;
    if image.base().is_some_and(|b| b != base) { return Err("seed load base mismatch".into()); }
    let image = image.load_bound(false, Some(&mut |digest| {
        if digest != seed.image_sha1 { return Err("seed image_sha1 mismatch".into()); }
        Ok(base)
    }))?.ok_or("--seed requires a guest image")?;
    if image.load_base() != base || seed.isa != image.target_identity().0 { return Err("seed placement or ISA mismatch".into()); }
    if let Some(selector) = entry {
        let guest = Guest::new(&image, None)?;
        let (raw, context) = coordinate(selector)?;
        if guest.code_pc(raw, context)? != guest.code_pc(pc, None)? {
            return Err("seed entry mismatch".into());
        }
    }
    crate::guest::with_image(&image, None, None, |bound| {
        if bound.abi().name != seed.abi { return Err("seed ABI mismatch".into()); }
        let settings = crate::check::BoundOptions { private_stack: seed.private_stack, ordinary_ram: seed.ram,
            aligned: seed.aligned, mxcsr: seed.mxcsr, inline_depth: seed.inline_depth, ..Default::default() };
        let root = format!("{pc:#x}");
        bound.with_subject(root.as_str().into(), settings, false, |subject, arch, _| {
            let mut witness = ir_sat::check::Witness { memory: seed.memory, ..Default::default() };
            for (name, value) in &seed.registers {
                let id = crate::check::register(name, Some(arch))?;
                let reg = arch.register(id).ok_or("unknown seed register")?;
                if name != reg.name { return Err("non-canonical seed register".into()); }
                witness.registers.insert(id, Bits::parse(reg.width, value)?);
            }
            for input in seed.inputs {
                witness.inputs.push(ir_sat::check::InputReply { site: (BlockId(input.block), input.inst),
                    source: input.source, value: Bits::parse(input.width, &input.value)? });
            }
            crate::check::replay_seed(subject, bound.abi(), &seed.target, &witness, max_steps)?;
            Ok(json!({"verdict":"reached","replayed":true,"entry":root,"target":seed.target,"image_sha1":image.digest(),
                "provenance":seed.provenance,"witness":crate::check::witness_json(&witness)}))
        })
    })
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut image = Options::default();
    let mut args = args.into_iter().peekable();
    let mut single = SingleOptions { entry: Literal::Text(String::new()), regs: BTreeMap::new(), buffers: BTreeMap::new(),
        memory: Vec::new(), alloc: None, free: None,
        max_steps: default_steps(), assume_default_mxcsr: false, stop_at: None, inspect_mem: Vec::new(), smt_concretize: None, include_initial_data: false };
    let mut batch = BatchOptions { target: None, force: false, max_steps: default_steps(),
        max_total_steps: default_total_steps(), max_sites: default_sites(), assume_default_mxcsr: false, include_initial_data: false };
    let (mut index, mut write_overlay, mut json) = (None, None, false);
    let (mut snapshot_file, mut snapshot_id) = (None, None);
    let mut seed = None;
    let (mut ir, mut abi, mut ssa_args) = (None, None, BTreeMap::new());
    let mut inputs = BTreeMap::new();
    let mut auto = false;
    let mut seen = BTreeSet::new();
    while let Some(flag) = args.next() {
        if flag == "--base" {
            if !seen.insert(flag) { return Err("repeated --base".into()); }
            auto = args.next_if(|value| value == "auto").is_some();
            if !auto { image.take("--base", &mut args)?; }
            continue;
        }
        if image.take(&flag, &mut args)? { continue; }
        let flag_text = if flag == "--symbol" { "--entry" } else { flag.as_str() };
        if !matches!(flag_text, "--reg" | "--arg" | "--input" | "--buf" | "--buf-hex" | "--inspect-mem" | "--mem")
            && !seen.insert(flag_text.to_owned())
        {
            if flag_text == "--entry" { return Err("specify only one --entry or --symbol".into()); }
            return Err(format!("repeated {flag}"));
        }
        let mut value = || image_bytes::value(&flag, &mut args);
        match flag_text {
            "--index" => index = Some(value()?),
            "--write-overlay" => write_overlay = Some(value()?),
            "--entry" => single.entry = Literal::Text(value()?),
            "--seed" => seed = Some(value()?),
            "--snapshot" => snapshot_file = Some(value()?),
            "--snapshot-id" => snapshot_id = Some(value()?),
            "--eval-call-sites" => batch.target = Some(value()?),
            "--ir" => ir = Some(value()?),
            "--abi" => abi = Some(value()?),
            "--input" => {
                let pair = value()?;
                let (id, raw) = pair.split_once('=').ok_or("--input expects ID=VALUE")?;
                let id = id.parse::<u32>().map_err(|_| "--input expects a decimal input ID")?;
                if inputs.insert(id, Literal::Text(raw.into())).is_some() { return Err(format!("duplicate input {id}")); }
            }
            "--arg" => {
                let pair = value()?;
                let (name, value) = pair.split_once('=').ok_or("--arg expects NAME=VALUE")?;
                if ssa_args.insert(name.to_owned(), Literal::Text(value.to_owned())).is_some() {
                    return Err(format!("duplicate argument {name:?}"));
                }
            }
            "--reg" | "--buf" | "--buf-hex" => {
                let pair = value()?;
                let (name, value) = pair.split_once('=').ok_or_else(|| format!("{flag} expects NAME=VALUE"))?;
                let duplicate = match flag_text {
                    "--reg" => single.regs.insert(name.into(), Literal::Text(value.into())).is_some(),
                    "--buf" => single.buffers.insert(name.into(), Buffer::Size(parse_count(&flag, value)?)).is_some(),
                    _ => single.buffers.insert(name.into(), Buffer::Hex(value.into())).is_some(),
                };
                if duplicate { return Err(format!("duplicate input register {name:?}")); }
            }
            "--mem" => {
                check_region_count(single.memory.len() + 1)?;
                single.memory.push(value()?);
            }
            "--inspect-mem" => single.inspect_mem.push(value()?),
            "--stop-at" => single.stop_at = Some(Literal::Text(value()?)),
            "--smt-concretize" => single.smt_concretize = Some(value()?),
            "--alloc" => single.alloc = Some(Literal::Text(value()?)),
            "--free" => single.free = Some(Literal::Text(value()?)),
            "--assume-default-mxcsr" => { single.assume_default_mxcsr = true; batch.assume_default_mxcsr = true; }
            "--include-initial-data" => { single.include_initial_data = true; batch.include_initial_data = true; }
            "--max-steps" => { single.max_steps = parse_count(&flag, &value()?)?; batch.max_steps = single.max_steps; }
            "--max-total-steps" => batch.max_total_steps = parse_count(&flag, &value()?)?,
            "--max-sites" => batch.max_sites = parse_count(&flag, &value()?)?,
            "--force" => batch.force = true,
            "--format" => json = match value()?.as_str() { "text" => false, "json" => true, _ => return Err("--format expects text or json".into()) },
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        }
    }
    if !single.memory.is_empty()
        && let Some(flag) = ["--snapshot", "--snapshot-id", "--seed", "--eval-call-sites", "--ir"].into_iter().find(|f| seen.contains(*f))
    {
        return Err(format!("--mem cannot be combined with {flag}"));
    }
    if let Some(path) = seed {
        if !single.regs.is_empty() || !single.buffers.is_empty() || !inputs.is_empty() || !ssa_args.is_empty()
            || !single.inspect_mem.is_empty() || seen.iter().any(|f| !matches!(f.as_str(), "--seed" | "--entry" | "--base" | "--max-steps" | "--format")) {
            return Err("--seed cannot be combined with state overrides or other evaluation modes".into());
        }
        let result = replay_seed(&path, image, seen.contains("--entry").then_some(&single.entry), single.max_steps)?;
        return if json { write_json(out, &result) } else {
            writeln!(out, "REACHED {} from {} (replayed seed)", result["target"], result["entry"]).map_err(|e| e.to_string())
        };
    }
    if let Some(path) = &ir && image.is_set() && seen.contains("--entry") {
        if auto || !ssa_args.is_empty() || seen.iter().any(|flag| !matches!(flag.as_str(),
            "--ir" | "--entry" | "--base" | "--max-steps" | "--format" | "--include-initial-data" | "--assume-default-mxcsr"))
        {
            return Err("image-backed --ir requires ordinary single-entry replay options".into());
        }
        let image = image.load()?.ok_or("image-backed --ir requires a guest image")?;
        let data = ir_core::io::read_file(path.as_ref(), crate::standalone::MAX_INLINE_IR_BYTES)
            .map_err(|e| e.to_string())?;
        let text = std::str::from_utf8(&data).map_err(|e| e.to_string())?;
        let result = standalone_eval::image_eval(&image, text, inputs, single)?;
        return if json { write_json(out, &result) } else { write_text(out, &result).map_err(|e| e.to_string()) };
    }
    if !inputs.is_empty() { return Err("--input requires image-backed --ir and --entry".into()); }
    if let Some(path) = ir {
        if image.is_set() || seen.iter().any(|flag| !matches!(flag.as_str(), "--ir" | "--abi" | "--max-steps" | "--format")) {
            return Err("--ir cannot be combined with guest image or execution options".into());
        }
        let abi = abi.as_deref().map(standalone_eval::parse_abi).transpose()?;
        let input = crate::standalone::load(std::path::Path::new(&path))?;
        let result = standalone_eval::evaluate(&input, abi, &ssa_args, single)?;
        return if json { write_json(out, &result) } else { write_text(out, &result).map_err(|e| e.to_string()) };
    }
    if abi.is_some() || !ssa_args.is_empty() { return Err("--abi and --arg require --ir".into()); }
    if auto && snapshot_file.is_none() { return Err("--base auto requires --snapshot".into()); }
    let open_index = || index.as_deref().map(WorkspaceSession::open).transpose();
    let snapshot_args = if snapshot_file.is_some() || snapshot_id.is_some() {
        if ["--eval-call-sites", "--alloc", "--free", "--max-total-steps", "--max-sites", "--force", "--smt-concretize"]
            .iter().any(|flag| seen.contains(*flag)) {
            return Err("snapshot replay cannot use call-site batch, allocator or SMT options".into());
        }
        let path = snapshot_file.as_deref().ok_or("--snapshot-id requires --snapshot")?;
        let id = snapshot_id.as_deref().ok_or("--snapshot requires --snapshot-id")?;
        Some((path, id))
    } else { None };
    let explicit_entry = seen.contains("--entry");
    let call_sites = seen.contains("--eval-call-sites");
    if let Some((_, id)) = snapshot_args {
        name(id)?;
        if !single.buffers.is_empty() || single.include_initial_data {
            return Err("snapshot replay cannot map synthetic buffers or initial writable image data".into());
        }
        if !explicit_entry { single.entry = Literal::Number(0); }
        single.validate()?;
    } else if explicit_entry && !call_sites {
        if ["--force", "--max-total-steps", "--max-sites"].iter().any(|&flag| seen.contains(flag)) {
            return Err("--force, --max-total-steps and --max-sites require --eval-call-sites".into());
        }
        single.validate()?;
    } else if call_sites && !explicit_entry {
        if !single.regs.is_empty() || !single.buffers.is_empty() || !single.inspect_mem.is_empty()
            || single.stop_at.is_some() || single.smt_concretize.is_some() || single.alloc.is_some() || single.free.is_some() {
            return Err("single-run input, observation and allocator options require --entry".into());
        }
        if index.is_none() { return Err("--eval-call-sites requires --index".into()); }
        batch.validate()?;
    } else { return Err("select exactly one of --entry or --eval-call-sites".into()); }
    let explicit_base = image.base();
    let mut capture = None;
    let mut index = None;
    let image = if let Some((path, id)) = snapshot_args { image.load_bound(auto, Some(&mut |digest| {
        index = open_index()?;
        if let Some(index) = &index && !index.header().semantic_contract.sha1.eq_ignore_ascii_case(digest) {
            return Err(format!("index image SHA-1 mismatch: index {}, active image {digest}", index.header().semantic_contract.sha1));
        }
        let trace = ir_index::trace::Trace::load_runtime(std::path::Path::new(path), digest)?;
        let runtime = trace.module_base;
        if let Some(index) = &index {
            let index_base = crate::trace_audit::index_base(index.header()).ok_or("cannot determine index image base for --snapshot")?;
            if let Some(base) = explicit_base && base != index_base {
                return Err(format!("--base {base:#x} disagrees with index image base {index_base:#x}"));
            }
            if index_base != runtime {
                return Err(format!("index image base {index_base:#x} disagrees with snapshot runtime base {runtime:#x}"));
            }
        }
        if let Some(base) = explicit_base && base != runtime {
            return Err(format!("--base {base:#x} disagrees with snapshot runtime base {runtime:#x}"));
        }
        capture = Some((trace, id));
        Ok(runtime)
    })) } else { image.load() }?.ok_or("eval requires --elf, --pe, --real or --n64")?;
    if let Some((trace, id)) = capture.take() {
        capture = Some((trace.bind_isa(crate::trace_audit::isa(&image))?, id));
    }
    if snapshot_args.is_none() { index = open_index()?; }
    let overlay = write_overlay.as_deref().map(std::path::Path::new)
        .map(|path| {
            let mut overlay = crate::overlay::update(path, Some(image.digest()))?;
            overlay.check_base(Some(image.load_base()))?;
            overlay.image_base = Some(image.load_base());
            Ok::<_, String>((path, overlay))
        }).transpose()?;
    let result = if let Some((trace, id)) = capture {
        snapshot(&image, index.as_mut(), &trace, id, &single, explicit_entry)?
    } else if call_sites {
        self::batch(&image, index.as_mut().expect("validated index option"), &batch)?
    } else {
        self::single(&image, index.as_mut(), &single)?
    };
    if let Some((path, mut overlay)) = overlay
        && record_overlay(&mut overlay, &result)?
    {
        overlay.write_atomic(path)?;
    }
    if json { write_json(out, &result) } else { write_text(out, &result).map_err(|err| err.to_string()) }
}

fn record_overlay(overlay: &mut ir_index::overlay::Overlay, result: &Value) -> Result<bool, String> {
    use ir_index::overlay::{OverlayProvenance, SiteNote, site_key};

    fn pc(value: &Value) -> Result<Pc, String> {
        serde_json::from_value(value.clone()).map_err(|e| format!("missing evaluated site coordinate: {e}"))
    }
    fn previews(row: &Value) -> impl Iterator<Item = &Value> {
        row["inspected_memory"].as_array().into_iter().flatten()
            .chain(row["buffers"].as_object().into_iter().flat_map(|buffers| buffers.values()))
            .map(|observation| &observation["preview"])
            .filter(|preview| preview["hex"].as_str().is_some_and(|hex| !hex.is_empty()))
    }
    fn decoded(preview: &Value) -> Option<&str> {
        let utf8 = preview["utf8"].as_str();
        let utf16 = preview["utf16le"].as_str();
        match (utf8, utf16) {
            (Some(prefix), Some(wide)) if wide.len() > prefix.len() && wide.starts_with(prefix)
                && preview["hex"].as_str().is_some_and(|hex| hex.ends_with("0000")) => Some(wide),
            _ => utf8.or(utf16),
        }
    }

    let mut changed = false;
    let mut record = |row: &Value, entry: &Value, source: &Value| -> Result<(), String> {
        if !matches!(row["verdict"]["kind"].as_str(), Some("Returned" | "StoppedAtPc")) { return Ok(()); }
        let mut candidates = previews(row);
        let Some(first) = candidates.next() else { return Ok(()); };
        let preview = if decoded(first).is_some() { first } else { candidates.find(|p| decoded(p).is_some()).unwrap_or(first) };
        let key = site_key(pc(entry)?, pc(source)?).to_string();
        let note = overlay.site_notes.entry(key).or_insert_with(|| SiteNote {
            provenance: OverlayProvenance::EvaluatedConstant,
            comment: Some("Observed in a bounded concrete evaluation; not a general claim.".into()),
            ..Default::default()
        });
        note.decoded_string = decoded(preview).map(str::to_owned);
        note.decoded_utf16le = preview["utf16le"].as_str()
            .filter(|wide| Some(*wide) != note.decoded_string.as_deref()).map(str::to_owned);
        note.evaluated_bytes_hex = preview["hex"].as_str().map(str::to_owned);
        note.evaluated_provenance = Some(OverlayProvenance::EvaluatedConstant);
        changed = true;
        Ok(())
    };
    if let Some(rows) = result["call_sites"].as_array() {
        for row in rows { record(row, &row["caller"], &row["call_pc"])?; }
    } else {
        let entry = &result["entry"];
        let source = if result["stop_pc"].is_null() { entry } else { &result["stop_pc"] };
        record(result, entry, source)?;
    }
    Ok(changed)
}

fn parse_count(flag: &str, text: &str) -> Result<usize, String> {
    text.parse().map_err(|_| format!("{flag} expects an unsigned decimal count"))
}

#[cfg(test)]
#[test]
fn evaluated_utf16_does_not_relabel_analyst_comments() {
    use ir_index::overlay::{Overlay, OverlayProvenance, SiteNote};
    let mut overlay = Overlay::new(&"0".repeat(40)).expect("digest");
    overlay.site_notes.insert("0x10@0x10".into(), SiteNote {
        comment: Some("reviewed site".into()), ..Default::default()
    });
    let result = |bytes: &[u8]| json!({"entry":[0,16],"verdict":{"kind":"Returned"},
        "inspected_memory":[{"preview":preview(bytes, bytes.len())}]});
    let first = result(&[0x41, 0, 0x2d, 0x4e, 0, 0]);
    assert!(record_overlay(&mut overlay, &first).expect("record evaluated bytes"));
    let note = &overlay.site_notes["0x10@0x10"];
    assert_eq!(note.provenance, OverlayProvenance::Analyst);
    assert_eq!(note.evaluated_provenance, Some(OverlayProvenance::EvaluatedConstant));
    assert_eq!(note.comment.as_deref(), Some("reviewed site"));
    assert_eq!(note.decoded_string.as_deref(), Some("A中"));
    assert!(record_overlay(&mut overlay, &result(&[0x2d, 0x4e, 0, 0])).expect("record ambiguous bytes"));
    let note = &overlay.site_notes["0x10@0x10"];
    assert_eq!(note.decoded_string.as_deref(), Some("-N"));
    assert_eq!(note.decoded_utf16le.as_deref(), Some("中"));
    assert!(record_overlay(&mut overlay, &result(&[0x2d, 0x4e])).expect("record unterminated bytes"));
    assert_eq!(overlay.site_notes["0x10@0x10"].decoded_utf16le.as_deref(), Some("中"));
    let counted = result(&[0x41, 0x42, 0x43, 0]);
    assert_eq!(counted["inspected_memory"][0]["preview"]["utf16le"], "䉁C");
    assert!(record_overlay(&mut overlay, &counted).expect("record counted text"));
    assert_eq!(overlay.site_notes["0x10@0x10"].decoded_utf16le.as_deref(), Some("䉁C"));
    let padded = result(b"Alpha\0\0\0");
    assert_eq!(padded["inspected_memory"][0]["preview"]["utf16le"], "汁桰a");
    assert!(record_overlay(&mut overlay, &padded).expect("record padded text"));
    let note = &overlay.site_notes["0x10@0x10"];
    assert_eq!(note.decoded_string.as_deref(), Some("Alpha"));
    assert_eq!(note.decoded_utf16le.as_deref(), Some("汁桰a"));
}

#[cfg(test)]
#[test]
fn runtime_and_caller_analysis_share_the_lift_cap() -> Result<(), String> {
    let image = Image::Real { bytes: Vec::new(), digest: String::new(), elf: None, path: Default::default() };
    let guest = Guest::new(&image, None)?;
    let mut resolver = Resolver::new(&guest, &[]);
    let at = |i| Address { context: arch_gba::ARM, pc: gba_image::ROM + 4 * i };
    for i in 0..(MAX_FUNCTIONS / 2) as u64 {
        resolver.resolve(at(i))?;
        resolver.analysis_body(at(i));
    }
    let extra = at(MAX_FUNCTIONS as u64);
    resolver.resolve(extra)?;
    resolver.analysis_body(extra);
    assert_eq!(resolver.lift_count(), MAX_FUNCTIONS);
    assert!(!resolver.functions.contains_key(&extra) && !resolver.analysis.contains_key(&extra));
    Ok(())
}

#[cfg(test)]
#[test]
fn thumb_native_call_covers_both_instruction_halfwords() -> Result<(), String> {
    let mut bytes = vec![0; (gba_image::HEADER_END - gba_image::ROM) as usize];
    bytes.extend([0xb510u16, 0x202a, 0xf000, 0xf803, 0xbc06, 0x4710, 0x46c0, 0x4770].into_iter().flat_map(u16::to_le_bytes));
    let image = Image::Real { bytes, digest: String::new(), elf: None, path: Default::default() };
    let guest = Guest::new(&image, None)?;
    let mut resolver = Resolver::new(&guest, &[]);
    let entry = Address { context: arch_gba::THUMB, pc: gba_image::HEADER_END };
    let caller = CallerFacts::new(&mut resolver, entry)?;
    let second_halfword = Pc::from(Address { pc: entry.pc + 6, ..entry });
    let block = caller.sites[&second_halfword].expect("one native BL");
    assert_eq!(caller.constant(block, RegId(0)), Some(42));
    Ok(())
}

#[cfg(test)]
#[test]
fn gba_literal_pool_argument_is_verified_from_rom() -> Result<(), String> {
    let mut bytes = vec![0; (gba_image::FOLDABLE_START - gba_image::ROM) as usize];
    bytes.extend([0xb510u16, 0x4803, 0xf000, 0xf803, 0xbc06, 0x4710, 0x46c0, 0x4770].into_iter().flat_map(u16::to_le_bytes));
    bytes.extend(0x1234_5678u32.to_le_bytes());
    let image = Image::Real { bytes, digest: String::new(), elf: None, path: Default::default() };
    let guest = Guest::new(&image, None)?;
    let mut resolver = Resolver::new(&guest, &[]);
    let entry = Address { context: arch_gba::THUMB, pc: gba_image::FOLDABLE_START };
    let caller = CallerFacts::new(&mut resolver, entry)?;
    let site = Site { caller: entry.into(), caller_name: String::new(),
        call_pc: Address { pc: entry.pc + 6, ..entry }.into(),
        args: vec![CallSiteArg { register: 0, value: CallArgValue::Const { v: 0x1234_5678 } }], call_args_truncated: false };
    let mut cfg = guest.config(128, false, false)?;
    site_inputs(&guest, &mut cfg, &[0], &site, Some((&caller, caller.sites[&site.call_pc].expect("one native BL"))))?;
    assert_eq!(cfg.initial_regs[&RegId(0)].low_u64(), 0x1234_5678);
    Ok(())
}

#[cfg(test)]
#[test]
fn predecessor_lifts_stop_at_the_definition_and_preserve_execution_budget() -> Result<(), String> {
    let mut bytes = vec![0; (gba_image::FOLDABLE_START - gba_image::ROM) as usize];
    let mut code = vec![0xb510u16];
    let bl = |code: &mut Vec<u16>, target: usize| {
        let next = code.len() * 2 + 4;
        code.extend([0xf000, 0xf800 | ((target - next) / 2) as u16]);
    };
    bl(&mut code, 0x60); // Before the definition: must not spend any proof budget here.
    code.push(0x202a);
    for pc in (0x62..0x74).step_by(2) { bl(&mut code, pc); }
    bl(&mut code, 0x74);
    let call_offset = (code.len() * 2 - 2) as u64;
    code.extend([0xbc06, 0x4710]);
    code.resize(0x60 / 2, 0x46c0);
    code.resize(0x76 / 2, 0x4770);
    bytes.extend(code.into_iter().flat_map(u16::to_le_bytes));
    let image = Image::Real { bytes, digest: String::new(), elf: None, path: Default::default() };
    let guest = Guest::new(&image, None)?;
    let mut resolver = Resolver::new(&guest, &[]);
    let at = |offset| Address { context: arch_gba::THUMB, pc: gba_image::FOLDABLE_START + offset };
    let mut caller = CallerFacts::new(&mut resolver, at(0))?;
    let site = Site { caller: at(0).into(), caller_name: String::new(), call_pc: at(call_offset).into(),
        args: vec![CallSiteArg { register: 0, value: CallArgValue::Const { v: 42 } }], call_args_truncated: false };
    let mut budget = 8;
    let (facts, block) = caller.prove(&mut resolver, at(0x74), &site, &mut budget).expect("native call");
    assert_eq!(budget, 0);
    assert_eq!(facts.constant(block, RegId(0)), None); // The ninth predecessor is unproved.
    assert_eq!(resolver.analysis.len(), 9);
    assert!(!resolver.analysis.contains_key(&at(0x60)));
    assert!(resolver.resolve(at(0x74))?.is_some());
    Ok(())
}
