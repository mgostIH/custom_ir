use std::{borrow::Cow, path::Path};

use arch_gba::{C, LR, N, PC, SP, T, THUMB, V, Z};
use gba_image::{Elf, ExecutableRom, FOLDABLE_START, ROM, entry_address, parse_elf, read_images};
use ir_analysis::project::{
    ByteRange, RegisterBinding, RelativeRange, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack,
    ValueConstraint, ValuePrecondition,
};
use ir_core::{
    ast::{Bits, Endian, Function, RegId, Width},
    provenance::Address,
    text,
};
use ir_sat::spec::{BinaryExit, Bus, Byte, Contract, LoopAnnotation, MemoryWord, Output, Region, RegionKind, Source, WordInit};
use object::{Object, ObjectSection, ObjectSymbol};

use super::load::{ElfEntry, elf_entry, elf_guest, executable_map};
use super::export;

mod helpers;
mod loops;
pub(super) use loops::Style;
use helpers::{ExtraResult, ItemTable, Kind, R0, R1};
pub(super) use helpers::SamplePlan;

pub(super) const FIXTURE_ELF: &[u8] = include_bytes!("data/thumb.elf");
const SAVE: u64 = 0x0200_0000;
const OUT_X: u64 = 0x0200_0100;
const OUT_Y: u64 = 0x0200_0104;
const BUFFER: u64 = 0x0200_0000;
const MAX_LENGTH: usize = 4096;
const CHECKSUM_CLOBBERS: &[RegId] = &[R1, RegId(2), RegId(3), PC, N, Z, C, V];
const MAP: u64 = 0x0200_1000;
const EVENTS: u64 = 0x0200_1100;
const TABLE: u64 = 0x0200_1200;
const ROW_SIZE: usize = 12;
const STACK_TOP: u64 = 0x0300_7f00;
const RETURN: Address = Address { pc: 0x0800_ff00, context: THUMB };
const X: RegId = RegId(1);
const Y: RegId = RegId(2);
const ELEVATION: RegId = RegId(3);

#[derive(Clone, Copy)]
enum Demo {
    GetCamera,
    SetCamera,
    Checksum,
    Search,
    Helper(Kind),
}

impl Demo {
    fn named(name: &str) -> Result<Self, String> {
        // Same order as the fixture names shown in `verify --help`.
        const CASES: [Demo; 9] = [
            Demo::GetCamera, Demo::SetCamera, Demo::Checksum, Demo::Search,
            Demo::Helper(Kind::SignedDiv), Demo::Helper(Kind::UnsignedDiv), Demo::Helper(Kind::SignedRem),
            Demo::Helper(Kind::Sanitize), Demo::Helper(Kind::Item),
        ];
        include_str!("data/demo_names.txt").split([',', '\n']).map(str::trim).filter(|name| !name.is_empty())
            .zip(CASES).find_map(|(label, case)| (label == name).then_some(case))
            .ok_or_else(|| format!("unknown demo {name:?}; see --help for the list"))
    }

    fn spec_text(self, mutant: bool, table: Option<&ItemTable<'_>>) -> Result<Cow<'static, str>, String> {
        Ok(Cow::Borrowed(match (self, mutant) {
            (Self::GetCamera, false) => include_str!("data/get_camera_coords.ir"),
            (Self::GetCamera, true) => include_str!("data/get_camera_coords_mutant.ir"),
            (Self::SetCamera, false) => include_str!("data/set_camera_coords.ir"),
            (Self::SetCamera, true) => include_str!("data/set_camera_coords_mutant.ir"),
            (Self::Checksum, false) => include_str!("data/calculate_checksum.ir"),
            (Self::Checksum, true) => include_str!("data/calculate_checksum_mutant.ir"),
            (Self::Search, false) => include_str!("data/get_background_event_at_position.ir"),
            (Self::Search, true) => return Err("search has no mutant; omit --assume-aligned-loads to compare lossless GBA with the clean spec on the odd-address domain".into()),
            (Self::Helper(kind), _) => return Ok(kind.spec(mutant, table)),
        }))
    }
}

pub(super) fn check_export(name: &str) -> Result<(), String> {
    match Demo::named(name)? {
        Demo::Checksum | Demo::Helper(_) => Ok(()),
        Demo::GetCamera | Demo::SetCamera | Demo::Search => Err(format!("{name} has no summary export projection")),
    }
}

pub(super) fn domain(name: &str, assume_aligned_loads: bool) -> Result<(&'static str, &'static str), String> {
    let demo = Demo::named(name)?;
    let layer = if matches!(demo, Demo::Checksum) { "canonical L1" } else { "L0" };
    let description = match demo {
        Demo::GetCamera => "fixed, disjoint, aligned pointer cell, coordinate area and X and Y destinations; arbitrary entry coordinate halfwords and destination bytes; final X/Y and ordered halfword stores; SP preserved",
        Demo::SetCamera => "fixed, disjoint, aligned pointer cell and coordinate area; arbitrary u16 coordinates and previous coordinate bytes; final X/Y and ordered halfword stores; SP preserved",
        Demo::Checksum => "4096 arbitrary bytes at a fixed word-aligned address, any byte length 0..4096, trailing incomplete word ignored; private initialized stack and initialized register cells; r4 and SP preserved",
        Demo::Search if assume_aligned_loads => "fixed aligned header, events and table, 0..3 rows; arbitrary row and query X/Y/elevation; first match (including zero elevation) or null; private stack; r4-r7 and SP preserved",
        Demo::Search => "separate lossless GBA domain outside the aligned precondition; one concrete 12-byte row at odd table address 0x02001201, query (0x1234, 0x5678, 7), row elevation zero",
        Demo::Helper(kind) => kind.domain(),
    };
    Ok((description, layer))
}

pub(super) struct Loaded<B = Function> {
    pub binary: B,
    pub spec: Function,
    pub contract: Contract,
    pub samples: SamplePlan,
    pub export: Option<(export::Source, Vec<u8>)>,
}

#[derive(Clone, Copy)]
pub(super) enum ExtraResults {
    Full,
    NonzeroDivisor,
}

impl ExtraResults {
    pub(super) fn new(enabled: bool, range: Option<super::cli::EntryRange>) -> Option<Self> {
        enabled.then_some(if range.is_some_and(|range| range.register == R1 && range.lo > 0) {
            Self::NonzeroDivisor
        } else {
            Self::Full
        })
    }
}

/// [`load_lifting`] with the demo's L0 lifted.
#[cfg(test)]
pub(super) fn load(
    name: &str,
    real: Option<&Path>,
    mutant: bool,
    assume_aligned_loads: bool,
    lift_budget: usize,
    export_summary: bool,
    extra_results: bool,
) -> Result<Loaded, String> {
    let Loaded { binary, spec, contract, samples, export } =
        load_lifting(name, real, mutant, assume_aligned_loads, Some(lift_budget), export_summary, ExtraResults::new(extra_results, None))?;
    let binary = binary.ok_or("the demo's L0 was not lifted")?;
    Ok(Loaded { binary, spec, contract, samples, export })
}

/// [`load`], lifting the demo's L0 only with a `lift_budget` (`None`: composition
/// supplies the binary, so only the spec and contract are built).
pub(super) fn load_lifting(
    name: &str,
    real: Option<&Path>,
    mutant: bool,
    assume_aligned_loads: bool,
    lift_budget: Option<usize>,
    export_summary: bool,
    extra_results: Option<ExtraResults>,
) -> Result<Loaded<Option<Function>>, String> {
    let demo = Demo::named(name)?;
    if export_summary { check_export(name)?; }
    let images = real.map(|dir| {
        read_images(dir)?.ok_or_else(|| format!("missing GBA cartridge ELF or ROM in {}", dir.display()))
    }).transpose()?;
    let elf = parse_elf(images.as_ref().map_or(FIXTURE_ELF, |images| &images.elf))?;
    let rom = match &images {
        Some(images) => Cow::Borrowed(images.rom.as_slice()),
        None => Cow::Owned(fixture_rom(&elf)?),
    };
    let symbol = elf.symbol_by_name(name).ok_or_else(|| format!("missing {name} in ELF"))?;
    let body_len = symbol.size();
    let libgcc = match demo {
        Demo::Helper(kind) if matches!(kind.plan(), SamplePlan::Division) => helper_layout(&elf, &rom, name, symbol.address() & !1, body_len)?,
        Demo::Helper(_) | Demo::GetCamera | Demo::SetCamera | Demo::Checksum | Demo::Search => false,
    };
    let extra = extra_results.map(|scope| {
        let Demo::Helper(kind) = demo else { return Err(format!("--extra-results applies to the division helpers, not {name}")) };
        if mutant { return Err("--extra-results has no mutant spec".into()); }
        kind.extra_result(libgcc, scope).ok_or_else(|| format!("{name} in this image leaves no further result register exactly defined"))
    }).transpose()?;
    let cart = ExecutableRom::new(&elf, &rom)?;
    let (entry, binary, code) = if let Some(budget) = lift_budget {
        let entry = elf_entry(&cart, ElfEntry::Symbol(name), Some(THUMB))?;
        let code = executable_map(&cart)?;
        let binary = elf_guest(&code, entry, assume_aligned_loads, budget)?;
        (entry, Some(binary), Some(code))
    } else {
        (entry_address(symbol.address(), THUMB)?, None, None)
    };
    let table = if matches!(demo, Demo::Helper(Kind::Item)) {
        Some(ItemTable::read(&elf, &cart, entry, body_len)?)
    } else {
        None
    };
    let spec_text = match extra {
        Some(extra) => Cow::Borrowed(extra.spec),
        None => demo.spec_text(mutant, table.as_ref())?,
    };
    let spec = text::parse(&spec_text)?;
    let mut contract = Contract { binary_bus: Bus::Gba, binary_exit: BinaryExit::Indirect(RETURN), ..Contract::default() };
    fixed(&mut contract, LR, RETURN.pc | 1);
    fixed(&mut contract, SP, STACK_TOP);
    contract.preserved.push(SP);
    let mut samples = SamplePlan::Default;
    let binary = match demo {
        Demo::GetCamera | Demo::SetCamera => {
            camera(&mut contract, &elf, &cart, name, demo)?;
            binary
        }
        Demo::Checksum => {
            checksum(&mut contract, entry.pc);
            samples = SamplePlan::Checksum;
            // Promote the ordinary-RAM guest to L1 without folding any image data.
            binary.as_ref().map(ir_passes::canonicalize).transpose()?
        }
        Demo::Search => {
            search(&mut contract, assume_aligned_loads);
            binary
        }
        Demo::Helper(kind) => {
            helper_state(&mut contract, entry.pc, kind.private_bytes(libgcc), kind.clobbers());
            let args = if matches!(kind.plan(), SamplePlan::Division) { &[R0, R1][..] } else { &[R0][..] };
            contract.spec_args = args.iter().copied().map(Source::Register).collect();
            contract.outputs.push((Output::Register(R0), Output::Return(0)));
            if let Some(extra) = extra {
                if extra.entry_input {
                    contract.spec_args.push(Source::Register(extra.register));
                }
                contract.outputs.push((Output::Register(extra.register), Output::Return(1)));
            }
            if let Some(table) = &table { table.contract_regions(&mut contract); }
            samples = kind.plan();
            binary
        }
    };
    let export = if export_summary {
        let executable_map = code.as_ref().ok_or("summary export requires the original ELF lift")?.fingerprint();
        let (projection, footprint) = summary_contract(demo, table.as_ref(), &contract, samples, assume_aligned_loads, extra)?;
        let catalog = cart.function_catalog();
        let readonly = cart.readonly().iter().map(|&(base, bytes)| (base, bytes.len())).collect();
        let rom = images.ok_or("summary export requires real paired ELF/ROM")?.rom;
        Some((export::Source { name: name.to_owned(), entry, body_len, executable_map, catalog, readonly,
            spec_text: spec_text.into_owned(), projection, footprint }, rom))
    } else {
        None
    };
    Ok(Loaded { binary, spec, contract, samples, export })
}

/// Built-in loop annotations of a demo (`verify --demo NAME --inductive`). With `core`
/// (`--houdini`), only the loop's remainder and quotient relations (for the real
/// helpers, phase 3's in `style`), for Houdini to complete.
pub(super) fn loop_annotations(
    name: &str,
    real: Option<&Path>,
    binary: &Function,
    style: Style,
    core: bool,
) -> Result<Vec<LoopAnnotation>, String> {
    let kind = match Demo::named(name)? {
        Demo::Helper(kind @ (Kind::SignedDiv | Kind::UnsignedDiv | Kind::SignedRem)) => kind,
        Demo::GetCamera | Demo::SetCamera | Demo::Checksum | Demo::Search | Demo::Helper(Kind::Sanitize | Kind::Item) => {
            return Err(format!("{name} has no built-in loop annotations"));
        }
    };
    let Some(dir) = real else {
        if style != Style::Quotient {
            return Err("--invariant multiplicative applies to the real helpers (--real)".into());
        }
        // The fixture's helpers share __udivsi3's loop, which starts after four instructions.
        let elf = parse_elf(FIXTURE_ELF)?;
        let udiv = elf.symbol_by_name("__udivsi3").ok_or("missing __udivsi3 in ELF")?.address() & !1;
        return loops::division(kind, binary, udiv + 8, !core);
    };
    // The real helpers' loops carry the ELF's local labels Loop1..Loop3.
    let images = read_images(dir)?.ok_or_else(|| format!("missing GBA cartridge ELF or ROM in {}", dir.display()))?;
    let elf = parse_elf(&images.elf)?;
    let symbol = elf.symbol_by_name(name).ok_or_else(|| format!("missing {name} in ELF"))?;
    let (start, end) = (symbol.address() & !1, (symbol.address() & !1) + symbol.size());
    let mut heads = [0u64; 3];
    for (head, label) in heads.iter_mut().zip(["Loop1", "Loop2", "Loop3"]) {
        let mut inside = elf.symbols().filter(|s| s.name() == Ok(label) && (start..end).contains(&(s.address() & !1)));
        let (Some(found), None) = (inside.next(), inside.next()) else {
            return Err(format!("no unique {label} label inside {name}"));
        };
        *head = found.address() & !1;
    }
    loops::real_division(kind, binary, heads, style, !core)
}

fn helper_state(contract: &mut Contract, entry: u64, stack: usize, clobbers: &[RegId]) {
    for r in 0..=12 { range(contract, RegId(r), u64::from(u32::MAX)); }
    for register in [N, Z, C, V] {
        contract.registers.insert(register, WordInit::Range { width: Width::B1, lo: 0, hi: 1 });
    }
    fixed(contract, PC, entry);
    contract.registers.insert(T, WordInit::Fixed(Bits::from_u64(Width::B1, 1)));
    contract.preserved.extend((1..=12).map(RegId).chain([LR, T]).filter(|r| !clobbers.contains(r)));
    contract.regions.push(Region { base: STACK_TOP - stack as u64, bytes: vec![Byte::ANY; stack], kind: RegionKind::Ram });
}

fn summary_contract(
    demo: Demo, table: Option<&ItemTable<'_>>, contract: &Contract, plan: SamplePlan, aligned: bool, extra: Option<ExtraResult>,
) -> Result<(SummaryContract, SummaryFootprint), String> {
    let (mut params, clobbers, stack, meaning, preconditions, memory_reads, relative_reads) = match demo {
        Demo::Helper(kind) => {
            let params: &[RegId] = if matches!(plan, SamplePlan::Division) { &[R0, R1] } else { &[R0] };
            let memory: Vec<ByteRange> = table.map_or_else(Vec::new, ItemTable::read_envelopes);
            // The receipt's private window is the proof's stack region below entry SP.
            let stack = contract.regions.iter().find(|r| r.base + r.bytes.len() as u64 == STACK_TOP).map_or(0, |r| r.bytes.len());
            (params.to_vec(), kind.clobbers(), stack, kind.domain(), Vec::new(), memory, Vec::new())
        }
        Demo::Checksum => (
            vec![R0, R1], CHECKSUM_CLOBBERS, 8,
            "r0 is the fixed word-aligned readable EWRAM buffer at 0x02000000, r1 is byte length 0..4096 inclusive; read floor(length/4) little-endian words, ignore trailing bytes, observe r0, callee-saved registers, Thumb state and normal exit",
            vec![bounded(R0, BUFFER, BUFFER), bounded(R1, 0, MAX_LENGTH as u64)], Vec::new(),
            vec![RelativeRange { register: R0.0, start: 0, end: MAX_LENGTH as i64 }],
        ),
        Demo::GetCamera | Demo::SetCamera | Demo::Search => return Err("no summary projection for this demo".into()),
    };
    let layer = if matches!(demo, Demo::Checksum) {
        "canonical L1 (no image data folded)"
    } else {
        "linked L0 (machine transfers guarded by context and PC)"
    };
    let table = table.map_or_else(String::new, ItemTable::test_layout);
    let data = match plan {
        SamplePlan::Checksum => "; r0 fixed to 0x02000000, r1 in 0..=4096, 4096 arbitrary read-only buffer bytes at 0x02000000",
        SamplePlan::Item => "; r0 arbitrary bv32, r1 arbitrary incoming bv32 but not a spec parameter",
        SamplePlan::Division => "; r0 and r1 arbitrary bv32",
        SamplePlan::Default => unreachable!("only helper sample plans are exported"),
    };
    let test_domain = format!(
        "{layer}, {} GBA lift; PC fixed to selected entry, Thumb fixed, LR={:#010x}, SP={STACK_TOP:#010x}; arbitrary incoming r2-r12 and NZCV; {stack} arbitrary private writable stack bytes{data}{table}; {}",
        if aligned { "assume-aligned" } else { "lossless" }, RETURN.pc | 1, plan.schedule(),
    );
    let domain = format!(
        "{meaning}{}; normal GBA ordinary-memory bus; the {stack} bytes directly below entry SP are aligned, writable, disjoint, ABI-private and unobserved (including transient spills); no MMIO, traps or async observers; remaining caller-saved state is not an output",
        extra.map_or_else(String::new, |extra| format!("; {}", extra.meaning)),
    );
    let mut results = vec![R0];
    if let Some(extra) = extra {
        results.push(extra.register);
        if extra.entry_input {
            params.push(extra.register);
        }
    }
    let binding = |&r: &RegId| RegisterBinding { register: r.0, width: 32 };
    let register_writes = std::iter::once(R0.0).chain(clobbers.iter().map(|r| r.0)).collect();
    Ok((SummaryContract {
        domain, test_domain, parameters: params.iter().map(binding).collect(), results: results.iter().map(binding).collect(),
        preserved: contract.preserved.iter().map(|r| r.0).collect(),
        clobbers: clobbers.iter().filter(|r| !results.contains(r)).map(|r| r.0).collect(),
        preconditions, stack: SummaryStack::AbiPrivate { below_sp: stack as u64 }, bus: SummaryBus::Gba,
    }, SummaryFootprint {
        register_reads: params.iter().map(|r| r.0).collect(), register_writes, memory_reads, relative_reads,
        ..SummaryFootprint::default()
    }))
}

fn bounded(reg: RegId, min: u64, max: u64) -> ValuePrecondition {
    ValuePrecondition { register: reg.0, width: 32, constraint: ValueConstraint::UnsignedRange { min, max } }
}

pub(super) fn fixture_rom(elf: &Elf<'_>) -> Result<Vec<u8>, String> {
    // The offline cartridge is only a byte-addressed view of the linked fixture's .text.
    let text = elf.section_by_name(".text").ok_or("fixture has no .text")?;
    if text.address() != FOLDABLE_START {
        return Err("fixture .text does not start after the cartridge header".into());
    }
    let mut rom = vec![0; (FOLDABLE_START - ROM) as usize];
    rom.extend_from_slice(text.data().map_err(|error| error.to_string())?);
    Ok(rom)
}

fn word(value: u64) -> Bits {
    Bits::from_u64(Width::B32, value)
}

fn fixed(contract: &mut Contract, register: RegId, value: u64) {
    contract.registers.insert(register, WordInit::Fixed(word(value)));
}

fn range(contract: &mut Contract, register: RegId, hi: u64) {
    contract.registers.insert(register, WordInit::Range { width: Width::B32, lo: 0, hi });
}

fn memory(address: u64, width: Width) -> MemoryWord {
    MemoryWord { address, width, endian: Endian::Little }
}

fn fixed_bytes(bytes: &[u8]) -> Vec<Byte> {
    bytes.iter().copied().map(Byte::fixed).collect()
}

fn private_stack(contract: &mut Contract, callee_saved: &[RegId]) {
    let bytes = (callee_saved.len() + 1) * 4; // Callee-saved spills and the saved Thumb link.
    contract.regions.push(Region { base: STACK_TOP - bytes as u64, bytes: vec![Byte::ANY; bytes], kind: RegionKind::Ram });
    for &register in callee_saved {
        range(contract, register, u64::from(u32::MAX));
        contract.preserved.push(register);
    }
}

fn fixture_object(key: &str) -> &'static str {
    include_str!("data/demo_objects.txt").lines().filter_map(|line| line.split_once(' '))
        .find_map(|(id, symbol)| (id == key).then_some(symbol)).expect("fixture object binding")
}

fn camera(
    contract: &mut Contract,
    elf: &Elf<'_>,
    cart: &ExecutableRom<'_, '_>,
    name: &str,
    demo: Demo,
) -> Result<(), String> {
    let entry = elf.symbol_by_name(name).ok_or_else(|| format!("missing {name} in ELF"))?;
    let pc = entry_address(entry.address(), THUMB)?.pc;
    let read = |addr: u64, len: usize| {
        cart.readonly().iter().find_map(|&(base, bytes)| {
            let start = usize::try_from(addr.checked_sub(base)?).ok()?;
            bytes.get(start..)?.get(..len)
        })
    };
    let [lo, hi] = read(pc, 2).ok_or("camera entry missing from verified ROM bytes")? else {
        return Err("truncated camera entry".into());
    };
    let opcode = u16::from_le_bytes([*lo, *hi]);
    if opcode & 0xf800 != 0x4800 {
        return Err(format!("{name} does not begin with the expected Thumb LDR literal"));
    }
    let literal = ((pc + 4) & !3) + u64::from(opcode & 0xff) * 4;
    let bytes = read(literal, 4).ok_or("camera LDR literal missing from verified ROM bytes")?;
    let cell_name = fixture_object("camera-pointer-cell");
    let cell = elf.symbol_by_name(cell_name).ok_or_else(|| format!("missing {cell_name} in ELF"))?;
    let cell_address = cell.address();
    if cell.size() != 4 || !cell_address.is_multiple_of(4)
        || bytes != (cell_address as u32).to_le_bytes()
        || ![0x0200_0000..=0x0203_fffc, 0x0300_0000..=0x0300_7ffc].iter().any(|r| r.contains(&cell_address))
    {
        return Err(format!("{name} literal does not name a four-byte aligned GBA RAM {cell_name} cell"));
    }
    contract.regions.extend([
        Region { base: literal, bytes: fixed_bytes(bytes), kind: RegionKind::ReadOnly },
        Region { base: cell_address, bytes: fixed_bytes(&(SAVE as u32).to_le_bytes()), kind: RegionKind::ReadOnly },
    ]);
    let output_addresses = if matches!(demo, Demo::GetCamera) {
        fixed(contract, RegId(0), OUT_X);
        fixed(contract, RegId(1), OUT_Y);
        contract.regions.push(Region { base: SAVE, bytes: vec![Byte::ANY; 4], kind: RegionKind::ReadOnly });
        for base in [OUT_X, OUT_Y] {
            contract.regions.push(Region { base, bytes: vec![Byte::ANY; 2], kind: RegionKind::ObservedRam });
        }
        contract.spec_args = vec![
            Source::Register(RegId(0)), Source::Register(RegId(1)),
            Source::Memory(memory(SAVE, Width::B16)), Source::Memory(memory(SAVE + 2, Width::B16)),
        ];
        [OUT_X, OUT_Y]
    } else {
        range(contract, RegId(0), u64::from(u16::MAX));
        range(contract, RegId(1), u64::from(u16::MAX));
        contract.regions.push(Region { base: SAVE, bytes: vec![Byte::ANY; 4], kind: RegionKind::ObservedRam });
        contract.spec_args = vec![Source::Constant(word(SAVE)), Source::Register(RegId(0)), Source::Register(RegId(1))];
        [SAVE, SAVE + 2]
    };
    for address in output_addresses {
        let output = Output::Memory(memory(address, Width::B16));
        contract.outputs.push((output, output));
    }
    Ok(())
}

fn checksum(contract: &mut Contract, entry: u64) {
    helper_state(contract, entry, 8, CHECKSUM_CLOBBERS);
    fixed(contract, R0, BUFFER);
    range(contract, R1, MAX_LENGTH as u64);
    contract.regions.push(Region { base: BUFFER, bytes: vec![Byte::ANY; MAX_LENGTH], kind: RegionKind::ReadOnly });
    contract.spec_args = vec![Source::Register(RegId(0)), Source::Register(RegId(1))];
    contract.outputs.push((Output::Register(RegId(0)), Output::Return(0)));
}

fn search(contract: &mut Contract, aligned: bool) {
    fixed(contract, RegId(0), MAP);
    let table = if aligned {
        range(contract, X, u64::from(u16::MAX));
        range(contract, Y, u64::from(u16::MAX));
        range(contract, ELEVATION, u64::from(u8::MAX));
        let mut bytes = vec![Byte::fixed(0); 3 * ROW_SIZE];
        for row in bytes.as_chunks_mut::<ROW_SIZE>().0 {
            row[..5].fill(Byte::ANY);
        }
        contract.regions.push(Region { base: TABLE, bytes, kind: RegionKind::ReadOnly });
        TABLE
    } else {
        fixed(contract, X, 0x1234);
        fixed(contract, Y, 0x5678);
        fixed(contract, ELEVATION, 7);
        // ARM7TDMI LDRH at TABLE+1 reads the aligned-down halfword 0x349a,
        // then rotates it by 8 in bv32. The sequential spec reads 0x1234.
        let mut bytes = vec![Byte::fixed(0); 1 + ROW_SIZE];
        bytes[..5].copy_from_slice(&[0x9a, 0x34, 0x12, 0x78, 0x56].map(Byte::fixed));
        contract.regions.push(Region { base: TABLE, bytes, kind: RegionKind::ReadOnly });
        TABLE + 1
    };
    let mut events = [Byte::fixed(0); 20];
    events[3] = if aligned { Byte { value: 0, free: 3 } } else { Byte::fixed(1) };
    events[16..20].copy_from_slice(&(table as u32).to_le_bytes().map(Byte::fixed));
    let mut map = [Byte::fixed(0); 8];
    map[4..8].copy_from_slice(&(EVENTS as u32).to_le_bytes().map(Byte::fixed));
    contract.regions.extend([
        Region { base: MAP, bytes: map.to_vec(), kind: RegionKind::ReadOnly },
        Region { base: EVENTS, bytes: events.to_vec(), kind: RegionKind::ReadOnly },
    ]);
    private_stack(contract, &[RegId(4), RegId(5), RegId(6), RegId(7)]);
    contract.spec_args = vec![
        Source::Memory(memory(EVENTS + 16, Width::B32)), Source::Memory(memory(EVENTS + 3, Width::B8)),
        Source::Register(X), Source::Register(Y), Source::Register(ELEVATION),
    ];
    contract.outputs.push((Output::Register(RegId(0)), Output::Return(0)));
}

/// Whether the division helper `name` at `start` is libgcc's (its loops carry the local
/// `Loop1` label) rather than the offline fixture's (its bytes are the embedded
/// fixture's); the two keep different frames and result registers, and any other
/// layout is refused.
fn helper_layout(elf: &Elf<'_>, rom: &[u8], name: &str, start: u64, len: u64) -> Result<bool, String> {
    let labelled = elf.symbols().any(|s| s.name() == Ok("Loop1") && (start..start + len).contains(&(s.address() & !1)));
    let fixture_elf = parse_elf(FIXTURE_ELF)?;
    let fixture_rom = fixture_rom(&fixture_elf)?;
    let bytes = gba_image::rom_bytes(rom, start, usize::try_from(len).map_err(|e| e.to_string())?)?;
    let fixture = fixture_elf.symbol_by_name(name).is_some_and(|s| {
        usize::try_from(s.size()).ok().and_then(|n| gba_image::rom_bytes(&fixture_rom, s.address() & !1, n).ok()) == Some(bytes)
    });
    match (labelled, fixture) {
        (true, false) => Ok(true),
        (false, true) => Ok(false),
        (true, true) | (false, false) => Err(format!(
            "{name}: unrecognized division helper layout (neither libgcc's Loop1-labelled loops nor the offline fixture)"
        )),
    }
}

#[cfg(test)]
mod tests;
