use std::{collections::BTreeMap, path::Path};

use gba_image::entry_address;
use ir_core::{
    ast::{Bits, ContextId, Endian, RegId, Width},
    provenance::Address,
};
use ir_sat::spec::{
    BinaryExit, Bus, Byte, Case, Contract, Counterexample, CutValue, InvariantFailure,
    LoopAnnotation, Measure, MemoryWord, Observations, Output, Predicate, Region, RegionKind,
    Source, Split, StepReplay, WordInit,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

#[derive(Deserialize, Serialize)]
#[serde(untagged)]
enum Number {
    Decimal(u64),
    Text(String),
}

impl Number {
    fn get(self, what: &str) -> Result<u64, String> {
        match self {
            Self::Decimal(n) => Ok(n),
            Self::Text(text) => integer(&text, what),
        }
    }
    fn get_bits(self, width: Width, what: &str) -> Result<Bits, String> {
        match self {
            Self::Decimal(n) => {
                if width.bits() < 64 && n > (u64::MAX >> (64 - width.bits())) {
                    return Err(format!("{what} {n} does not fit in {width}"));
                }
                Ok(Bits::from_u64(width, n))
            }
            Self::Text(text) => Bits::parse(width, text.trim()).map_err(|e| format!("{what}: {e}")),
        }
    }
}

#[derive(Deserialize)]
#[serde(untagged)]
enum JsonReg {
    Id(u16),
    Name(String),
}

impl JsonReg {
    fn resolve(self, abi: GuestAbi) -> Result<RegId, String> {
        match self {
            Self::Id(id) => Ok(RegId(id)),
            Self::Name(name) => resolve_reg_name(&name, abi),
        }
    }
}

fn resolve_reg_name(name: &str, abi: GuestAbi) -> Result<RegId, String> {
    let abi = abi.ok_or_else(|| format!("register name {name:?} requires a target binary ABI (use an integer register ID for --guest-ir)"))?;
    let bank = match abi.name {
        "sysv" | "win64" => &arch_common::registers::x86::BANK,
        "aapcs" => &arch_common::registers::gba::BANK,
        "o32" => &arch_common::registers::mips::BANK,
        other => {
            return Err(format!(
                "register name lookup is not available for ABI {other:?}"
            ));
        }
    };
    if matches!(abi.name, "sysv" | "win64") && name == "rflags" {
        return Err("register name \"rflags\" is a synthetic aggregate and not a contract register cell; specify individual flags (cf, pf, af, zf, sf, of, df)".into());
    }
    bank.physical()
        .map(|(reg, _)| reg)
        .find(|&reg| bank.name(reg) == Some(name))
        .ok_or_else(|| format!("unknown {} register name {name:?}", abi.name))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonContract {
    #[serde(default)]
    registers: Vec<Register>,
    #[serde(default)]
    regions: Vec<JsonRegion>,
    binary_args: Vec<JsonSource>,
    spec_args: Vec<JsonSource>,
    outputs: Vec<OutputPair>,
    #[serde(default)]
    preserved: Vec<JsonReg>,
    binary_exit: JsonExit,
    binary_bus: JsonBus,
    spec_bus: JsonBus,
    #[serde(default)]
    requires: Vec<JsonFunction>,
    #[serde(default)]
    loops: Vec<JsonLoop>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonLoop {
    header: usize,
    invariant: JsonFunction,
    #[serde(default)]
    variant: Option<JsonMeasure>,
    #[serde(default)]
    split: Option<JsonSplit>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonFunction {
    ir: String,
    args: Vec<JsonCutValue>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonMeasure {
    ir: String,
    args: Vec<JsonCutValue>,
    #[serde(default)]
    signed: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonSplit {
    value: JsonCutValue,
    #[serde(default)]
    lo: Option<Number>,
    #[serde(default)]
    hi: Option<Number>,
    #[serde(default)]
    cases: Option<Vec<Number>>,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonCutValue {
    Entry(JsonReg),
    Register(JsonReg),
    Param(usize),
    Memory(JsonWord),
    EntryMemory(JsonWord),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Register {
    id: JsonReg,
    init: Init,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Init {
    Full(u16),
    Fixed(String),
    Range(Range),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Range {
    width: u16,
    lo: Number,
    hi: Number,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonRegion {
    base: Coordinate,
    kind: JsonKind,
    #[serde(default, deserialize_with = "present")]
    bytes: Option<Vec<ByteRun>>,
    #[serde(default, deserialize_with = "present")]
    from_rom: Option<Number>,
}

/// A key that is present must hold a valid value: an explicit `null` is not an omitted
/// key (`default` covers omission).
fn present<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(
    deserializer: D,
) -> Result<Option<T>, D::Error> {
    T::deserialize(deserializer).map(Some)
}

/// The paired ELF/ROM's immutable matched bytes (`ExecutableRom::readonly`), which
/// `"from_rom"` regions copy.
pub type RomSpans<'a> = &'a [(u64, &'a [u8])];

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonKind {
    Ram,
    ReadOnly,
    ObservedRam,
    MmioWrite,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum ByteRun {
    Hex(String),
    Fill(Fill),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fill {
    count: usize,
    value: Number,
    free: Number,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonSource {
    Constant(String),
    Register(JsonReg),
    Memory(JsonWord),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OutputPair {
    binary: JsonOutput,
    spec: JsonOutput,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonOutput {
    Return(usize),
    Register(JsonReg),
    Memory(JsonWord),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonWord {
    address: Coordinate,
    width: u16,
    endian: JsonEndian,
}

#[derive(Deserialize)]
#[serde(untagged, deny_unknown_fields)]
enum Coordinate {
    Absolute(Number),
    Register {
        entry_reg: JsonReg,
        #[serde(default)]
        displacement: i64,
    },
    Stack {
        entry_sp: i64,
    },
}
impl Coordinate {
    fn span(self, abi: GuestAbi, len: u64) -> Result<ir_sat::spec::ByteSpan, String> {
        use ir_sat::spec::{Base, ByteSpan};
        let len = std::num::NonZeroU64::new(len).ok_or("empty or wrapping interface region")?;
        let (base, displacement) = match self {
            Self::Absolute(n) => {
                let mut a = n.get("memory address")?;
                a.checked_add(len.get() - 1)
                    .ok_or("empty or wrapping interface region")?;
                if let Some(abi) = abi {
                    a = ir_index::GuestDataAddr::span(abi, a, len.get())?.get();
                }
                (Base::Absolute(a), 0)
            }
            Self::Register {
                entry_reg,
                displacement,
            } => (Base::EntryReg(entry_reg.resolve(abi)?), displacement),
            Self::Stack { entry_sp } => (Base::EntrySp, entry_sp),
        };
        Ok(ByteSpan {
            base,
            displacement,
            len,
        })
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonEndian {
    Le,
    Be,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonExit {
    Return,
    MachineReturn,
    Indirect(Indirect),
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Indirect {
    Gba(GbaExit),
    Ir(IrExit),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct GbaExit {
    address: Number,
    mode: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct IrExit {
    address: Number,
    context: u32,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonBus {
    Flat,
    Gba,
}

// Bus selection governs memory effects, not the machine's address width.
// A supplied IR program has no architectural address or context domain.
pub type GuestAbi = Option<&'static arch_common::Abi<'static>>;

pub fn read(
    path: &Path,
    rom: Option<RomSpans<'_>>,
    max_bytes: usize,
    abi: GuestAbi,
) -> Result<Contract, String> {
    decode(&load::read_data(path)?, rom, max_bytes, abi)
        .map_err(|error| format!("{}: {error}", path.display()))
}

/// Decodes a contract; its regions together may hold at most `max_bytes` bytes, checked
/// before any region is allocated.
pub fn decode(
    text: &[u8],
    rom: Option<RomSpans<'_>>,
    max_bytes: usize,
    abi: GuestAbi,
) -> Result<Contract, String> {
    let input: JsonContract = serde_json::from_slice(text).map_err(|error| error.to_string())?;
    let mut registers = BTreeMap::new();
    for Register { id, init } in input.registers {
        let reg = id.resolve(abi)?;
        let init = match init {
            Init::Full(width) => WordInit::Full(word_width(width)?),
            Init::Fixed(value) => WordInit::Fixed(parse_bits(&value)?),
            Init::Range(Range { width, lo, hi }) => {
                let w = word_width(width)?;
                let lo = lo.get_bits(w, "range lower bound")?;
                let hi = hi.get_bits(w, "range upper bound")?;
                WordInit::range(lo, hi)?
            }
        };
        if registers.insert(reg, init).is_some() {
            return Err(format!("duplicate entry register {}", reg.0));
        }
    }
    let binary_exit = match input.binary_exit {
        JsonExit::Return => BinaryExit::Return,
        JsonExit::MachineReturn => BinaryExit::MachineReturn,
        JsonExit::Indirect(exit) => {
            let target = match exit {
                Indirect::Gba(GbaExit { address, mode }) => {
                    entry_address(address.get("exit address")?, gba_mode(&mode)?)?
                }
                Indirect::Ir(IrExit { address, context }) => Address {
                    pc: address.get("exit address")?,
                    context: ContextId(context),
                },
            };
            BinaryExit::Indirect(match abi {
                Some(abi) => ir_index::GuestCodePc::resolve(
                    abi,
                    ir_index::overlay::PcSelector {
                        pc: target.pc,
                        context: Some(target.context.0),
                    },
                )?
                .address(),
                None => target,
            })
        }
    };
    let mut budget = max_bytes;
    let regions: Vec<Region> = input
        .regions
        .into_iter()
        .map(|r| region(r, rom, &mut budget, max_bytes, abi))
        .collect::<Result<_, _>>()?;
    let requires = if input.requires.is_empty() {
        None
    } else {
        use ir_sat::receipt::{
            Moment, Precondition, Predicate as ReceiptPredicate, Requirement, ValueSource,
        };
        let widths = registers.iter().map(|(&r, v)| (r, v.width())).collect();
        let mapped: Vec<_> = regions
            .iter()
            .filter(|r| r.kind != RegionKind::MmioWrite)
            .map(|r| r.span)
            .collect();
        let mut conjuncts = Vec::with_capacity(input.requires.len());
        for req in input.requires {
            let body = std::sync::Arc::new(
                ir_core::verified::OwnedVerifiedFunction::verify(
                    ir_core::text::parse(&req.ir).map_err(|e| format!("requires: {e}"))?,
                )
                .map_err(|e| format!("requires: {e}"))?,
            );
            let mut sources = Vec::with_capacity(req.args.len());
            for arg in req.args {
                let src = match cut_value(arg, abi)? {
                    CutValue::Entry(reg) => ValueSource::Register {
                        when: Moment::Entry,
                        reg,
                    },
                    CutValue::EntryMemory(word) => ValueSource::Bytes {
                        when: Moment::Entry,
                        range: word.span,
                        endian: word.endian,
                    },
                    other @ (CutValue::Register(_) | CutValue::Param(_) | CutValue::Memory(_)) => {
                        return Err(format!(
                            "requires only supports entry register/memory arguments, got {other:?}"
                        ));
                    }
                };
                sources.push(src);
            }
            let pred = ReceiptPredicate::check_mapped(
                body,
                sources.into(),
                Moment::Entry,
                &widths,
                &[],
                &mapped,
            )?;
            conjuncts.push(Requirement::Predicate(pred));
        }
        Some(Precondition {
            conjuncts: conjuncts.into(),
        })
    };
    Ok(Contract {
        registers,
        regions,
        requires,
        binary_args: input
            .binary_args
            .into_iter()
            .map(|s| source(s, abi))
            .collect::<Result<_, _>>()?,
        spec_args: input
            .spec_args
            .into_iter()
            .map(|s| source(s, abi))
            .collect::<Result<_, _>>()?,
        outputs: input
            .outputs
            .into_iter()
            .map(|pair| Ok((output(pair.binary, abi)?, output(pair.spec, abi)?)))
            .collect::<Result<_, String>>()?,
        preserved: input
            .preserved
            .into_iter()
            .map(|r| r.resolve(abi))
            .collect::<Result<_, _>>()?,
        binary_exit,
        binary_bus: bus(input.binary_bus),
        spec_bus: bus(input.spec_bus),
        loops: input
            .loops
            .into_iter()
            .map(|l| loop_annotation(l, abi))
            .collect::<Result<_, _>>()?,
        ..Default::default()
    })
}

fn loop_annotation(
    JsonLoop {
        header,
        invariant,
        variant,
        split,
    }: JsonLoop,
    abi: GuestAbi,
) -> Result<LoopAnnotation, String> {
    let function = |text: &str, what: &str| {
        ir_core::text::parse(text).map_err(|error| format!("bb{header} {what}: {error}"))
    };
    let args = |values: Vec<JsonCutValue>| {
        values
            .into_iter()
            .map(|v| cut_value(v, abi))
            .collect::<Result<Vec<_>, String>>()
    };
    Ok(LoopAnnotation {
        header,
        invariant: Predicate {
            function: function(&invariant.ir, "invariant")?,
            args: args(invariant.args)?,
        },
        extra: Vec::new(),
        variant: variant
            .map(|m| {
                Ok::<_, String>(Measure {
                    function: function(&m.ir, "variant")?,
                    args: args(m.args)?,
                    signed: m.signed,
                })
            })
            .transpose()?,
        split: split
            .map(|s| {
                let value = cut_value(s.value, abi)?;
                match (s.lo, s.hi, s.cases) {
                    (Some(lo), Some(hi), None) => {
                        Split::range(value, lo.get("split low")?, hi.get("split high")?)
                    }
                    (None, None, Some(cases)) => Ok(Split {
                        value,
                        cases: cases
                            .into_iter()
                            .map(|c| c.get("split case"))
                            .collect::<Result<_, String>>()?,
                    }),
                    _ => Err(format!(
                        "bb{header} split needs \"lo\" and \"hi\", or \"cases\""
                    )),
                }
            })
            .transpose()?,
    })
}

fn cut_value(value: JsonCutValue, abi: GuestAbi) -> Result<CutValue, String> {
    Ok(match value {
        JsonCutValue::Entry(id) => CutValue::Entry(id.resolve(abi)?),
        JsonCutValue::Register(id) => CutValue::Register(id.resolve(abi)?),
        JsonCutValue::Param(index) => CutValue::Param(index),
        JsonCutValue::Memory(w) => CutValue::Memory(word(w, abi)?),
        JsonCutValue::EntryMemory(w) => CutValue::EntryMemory(word(w, abi)?),
    })
}

pub fn failure_record(f: &InvariantFailure, c: &Contract) -> Value {
    let state = |s: &Case| {
        json!({
            "registers":s.registers.iter().map(|(r,b)|json!({"id":r.0,"value":format_bits(b)})).collect::<Vec<_>>(),
            "memory":s.memory.iter().zip(&c.regions).map(|(data,r)|json!({"base":c.resolve(&f.inputs.registers,r.span).ok(),"bytes":format_bytes(data)})).collect::<Vec<_>>()
        })
    };
    let cut = |v: &ir_sat::spec::CutState| {
        json!({"header":v.header,"state":state(&v.state),
        "params":v.params.iter().map(format_bits).collect::<Vec<_>>()})
    };
    let replay = match &f.replay {
        StepReplay::Arrived {
            header,
            state,
            invariant,
            measure_before,
            measure_after,
        } => json!({"kind":"Arrived","header":header,
            "state":cut(state),"invariant":invariant,"measure_before":measure_before.as_ref().map(format_bits),"measure_after":measure_after.as_ref().map(format_bits)}),
        StepReplay::Exited { binary, spec } => {
            json!({"kind":"Exited","binary":observations(binary),"spec":observations(spec)})
        }
        StepReplay::Failed(error) => json!({"kind":"Failed","error":error}),
        StepReplay::SpecFailed { binary, error } => {
            json!({"kind":"SpecFailed","binary":observations(binary),"error":error})
        }
        StepReplay::UncutCycle { from, to } => json!({"kind":"UncutCycle","from":from,"to":to}),
        StepReplay::Start { invariant } => json!({"kind":"Start","invariant":invariant}),
    };
    json!({"obligation":format!("{:?}",f.obligation),"inputs":state(&f.inputs),"from":f.from.as_ref().map(cut),
        "case":f.case,"replay":replay})
}

/// A readable account of a failed inductive obligation.
pub fn describe_failure(failure: &InvariantFailure) -> String {
    use std::fmt::Write as _;
    let registers = |bank: &BTreeMap<RegId, Bits>| -> String {
        bank.iter()
            .map(|(reg, value)| format!("r{}={}", reg.0, format_bits(value)))
            .collect::<Vec<_>>()
            .join(" ")
    };
    let mut text = String::new();
    let from = failure
        .from
        .as_ref()
        .map_or("the entry".to_string(), |cut| format!("bb{}", cut.header));
    let _ = write!(text, "obligation: {:?} from {from}", failure.obligation);
    if let Some(case) = failure.case {
        let _ = write!(text, " (split case {case})");
    }
    let _ = writeln!(
        text,
        "\nentry registers: {}",
        registers(&failure.inputs.registers)
    );
    if let Some(cut) = &failure.from {
        let params: Vec<String> = cut.params.iter().map(format_bits).collect();
        let _ = writeln!(
            text,
            "state at bb{}: params [{}] registers {}",
            cut.header,
            params.join(", "),
            registers(&cut.state.registers)
        );
    }
    let _ = match &failure.replay {
        StepReplay::Arrived {
            header,
            state,
            invariant,
            measure_before,
            measure_after,
        } => {
            let params: Vec<String> = state.params.iter().map(format_bits).collect();
            let measure = match (measure_before, measure_after) {
                (Some(b), Some(a)) => format!(", measure {} -> {}", format_bits(b), format_bits(a)),
                _ => String::new(),
            };
            writeln!(
                text,
                "replay: reached bb{header} with invariant {invariant}{measure}; params [{}] registers {}",
                params.join(", "),
                registers(&state.state.registers)
            )
        }
        StepReplay::Exited { binary, spec } => writeln!(
            text,
            "replay: exited; guest outputs [{}] preserved [{}]; spec outputs [{}] preserved [{}]",
            binary
                .outputs
                .iter()
                .map(format_bits)
                .collect::<Vec<_>>()
                .join(", "),
            binary
                .preserved
                .iter()
                .map(format_bits)
                .collect::<Vec<_>>()
                .join(", "),
            spec.outputs
                .iter()
                .map(format_bits)
                .collect::<Vec<_>>()
                .join(", "),
            spec.preserved
                .iter()
                .map(format_bits)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        StepReplay::Failed(error) => writeln!(text, "replay: the step failed: {error}"),
        StepReplay::SpecFailed { binary, error } => writeln!(
            text,
            "replay: the step exited with outputs {:?}; the spec's replay failed: {error}",
            binary.outputs.iter().map(format_bits).collect::<Vec<_>>()
        ),
        StepReplay::UncutCycle { from, to } => writeln!(
            text,
            "replay: the step took bb{from} -> bb{to}, which closes a cycle avoiding every cut point"
        ),
        StepReplay::Start { invariant } => writeln!(
            text,
            "replay: the start state's invariant is {invariant}, with the split value outside the cases"
        ),
    };
    text
}

fn word_width(width: u16) -> Result<Width, String> {
    Width::new(width).ok_or_else(|| "bit width must be positive".into())
}

fn parse_bits(value: &str) -> Result<Bits, String> {
    let (value, width) = value.split_once(":bv").ok_or_else(|| {
        format!("expected a width-qualified literal such as 0xff:bv8, got {value:?}")
    })?;
    let width = word_width(
        width
            .parse::<u16>()
            .map_err(|error| format!("invalid bit width {width:?}: {error}"))?,
    )?;
    Bits::parse(width, value)
}

fn format_bits(bits: &Bits) -> String {
    format!("{bits}:{}", bits.width())
}

fn bus(bus: JsonBus) -> Bus {
    match bus {
        JsonBus::Flat => Bus::Flat,
        JsonBus::Gba => Bus::Gba,
    }
}

fn endian(endian: Endian) -> &'static str {
    match endian {
        Endian::Little => "le",
        Endian::Big => "be",
    }
}

fn word(
    JsonWord {
        address,
        width,
        endian,
    }: JsonWord,
    abi: GuestAbi,
) -> Result<MemoryWord, String> {
    let width = word_width(width)?;
    if !width.bits().is_multiple_of(8) {
        return Err(format!(
            "memory word width must be a multiple of 8 bits, got {width}"
        ));
    }
    Ok(MemoryWord {
        span: address.span(abi, u64::from(width.bits() / 8))?,
        endian: match endian {
            JsonEndian::Le => Endian::Little,
            JsonEndian::Be => Endian::Big,
        },
    })
}

fn source(source: JsonSource, abi: GuestAbi) -> Result<Source, String> {
    Ok(match source {
        JsonSource::Constant(value) => Source::Constant(parse_bits(&value)?),
        JsonSource::Register(id) => Source::Register(id.resolve(abi)?),
        JsonSource::Memory(memory) => Source::Memory(word(memory, abi)?),
    })
}

fn output(output: JsonOutput, abi: GuestAbi) -> Result<Output, String> {
    Ok(match output {
        JsonOutput::Return(index) => Output::Return(index),
        JsonOutput::Register(id) => Output::Register(id.resolve(abi)?),
        JsonOutput::Memory(memory) => Output::Memory(word(memory, abi)?),
    })
}

fn hex_digit(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

fn hex_bytes(text: &str) -> Result<impl ExactSizeIterator<Item = Result<u8, String>> + '_, String> {
    let (pairs, remainder) = text.as_bytes().as_chunks::<2>();
    if !remainder.is_empty() {
        return Err("hex byte string must have an even number of digits".into());
    }
    Ok(pairs.iter().enumerate().map(|(index, &[hi, lo])| {
        (|| Some((hex_digit(hi)? << 4) | hex_digit(lo)?))()
            .ok_or_else(|| format!("invalid hexadecimal byte at offset {index}"))
    }))
}

fn format_bytes(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len() * 2);
    let digits = b"0123456789abcdef";
    for &byte in bytes {
        text.push(char::from(digits[usize::from(byte >> 4)]));
        text.push(char::from(digits[usize::from(byte & 15)]));
    }
    text
}

fn region(
    JsonRegion {
        base,
        kind,
        bytes,
        from_rom,
    }: JsonRegion,
    rom: Option<RomSpans<'_>>,
    budget: &mut usize,
    max_bytes: usize,
    abi: GuestAbi,
) -> Result<Region, String> {
    let kind = match kind {
        JsonKind::Ram => RegionKind::Ram,
        JsonKind::ReadOnly => RegionKind::ReadOnly,
        JsonKind::ObservedRam => RegionKind::ObservedRam,
        JsonKind::MmioWrite => RegionKind::MmioWrite,
    };
    let from_rom = from_rom
        .map(|count| count.get("from_rom byte count"))
        .transpose()?;
    let bytes = match (bytes, from_rom) {
        (Some(_), Some(_)) => {
            return Err("a region takes \"bytes\" or \"from_rom\", not both".into());
        }
        (None, None) => return Err("a region needs \"bytes\" or \"from_rom\"".into()),
        (bytes, _) => bytes.unwrap_or_default(),
    };
    let len = match from_rom {
        Some(count) => {
            if kind != RegionKind::ReadOnly {
                return Err(
                    "\"from_rom\" copies immutable image bytes, so its region must be read_only"
                        .into(),
                );
            }
            usize::try_from(count).map_err(|_| "from_rom byte count does not fit the host size")?
        }
        None => bytes.iter().try_fold(0usize, |total, run| {
            let len = match run {
                ByteRun::Hex(text) => hex_bytes(text)?.len(),
                ByteRun::Fill(fill) if fill.count != 0 => fill.count,
                ByteRun::Fill(_) => return Err("fill count must be positive".into()),
            };
            total
                .checked_add(len)
                .ok_or_else(|| "region byte count overflows".to_owned())
        })?,
    };
    let span = base.span(abi, len as u64)?;
    *budget = budget.checked_sub(len).ok_or_else(|| {
        format!("contract regions exceed the {max_bytes}-byte budget (--max-bytes) at {span:?}")
    })?;
    let mut data = Vec::new();
    data.try_reserve_exact(len)
        .map_err(|error| format!("region is too large: {error}"))?;
    if from_rom.is_some() {
        let spans = rom.ok_or("\"from_rom\" needs the paired --elf and --rom (raw --rom, --guest-ir and --fixture have no matched immutable bytes)")?;
        let ir_sat::spec::Base::Absolute(base) = span.base else {
            return Err("from_rom needs an absolute base".into());
        };
        data.extend(
            immutable(spans, base, len)?
                .iter()
                .map(|&byte| Byte::fixed(byte)),
        );
        return Ok(Region {
            span,
            kind,
            bytes: data,
        });
    }
    for run in bytes {
        match run {
            ByteRun::Hex(text) => {
                for byte in hex_bytes(&text)? {
                    data.push(Byte::fixed(byte?));
                }
            }
            ByteRun::Fill(Fill { count, value, free }) => {
                let value = u8::try_from(value.get("fill value")?)
                    .map_err(|_| "fill value does not fit a byte")?;
                let free = u8::try_from(free.get("fill free mask")?)
                    .map_err(|_| "fill free mask does not fit a byte")?;
                if value & free != 0 {
                    return Err("fill value overlaps its free-bit mask".into());
                }
                data.resize(data.len() + count, Byte { value, free });
            }
        }
    }
    Ok(Region {
        span,
        kind,
        bytes: data,
    })
}

/// `len` bytes at `base` from one span of the image's immutable matched bytes.
fn immutable<'a>(spans: RomSpans<'a>, base: u64, len: usize) -> Result<&'a [u8], String> {
    spans.iter().find_map(|&(start, bytes)| {
        let offset = usize::try_from(base.checked_sub(start)?).ok()?;
        bytes.get(offset..)?.get(..len)
    }).ok_or_else(|| format!(
        "from_rom: {len} bytes at {base:#010x} are not inside one read-only ELF section matched against the ROM"
    ))
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct CaseRegister {
    id: u16,
    value: String,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct CaseRegion {
    base: Number,
    bytes: String,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct CaseInputs {
    registers: Vec<CaseRegister>,
    memory: Vec<CaseRegion>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct WitnessChoice {
    binary: bool,
    root_context: u32,
    root_pc: Number,
    call_path: Vec<(u32, u32)>,
    site_is_term: bool,
    site_block: u32,
    site_index: u32,
    visit: u32,
    width: u32,
    value: u16,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    format: String,
    aligned_loads: bool,
    seed: Option<Number>,
    case: Option<usize>,
    inputs: CaseInputs,
    binary: Value,
    spec: Value,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    undef_flags: Vec<WitnessChoice>,
}

const WITNESS_FORMAT: &str = "verify_spec-counterexample-v1";

pub fn encode_witness(
    item: &Counterexample,
    contract: &Contract,
    aligned: bool,
    seed: Option<u64>,
) -> Result<Vec<u8>, String> {
    let witness = Witness {
        format: WITNESS_FORMAT.to_owned(),
        aligned_loads: aligned,
        seed: seed.map(|seed| Number::Text(format!("{seed:#x}"))),
        case: item.case,
        inputs: CaseInputs {
            registers: item
                .inputs
                .registers
                .iter()
                .map(|(&id, value)| CaseRegister {
                    id: id.0,
                    value: format_bits(value),
                })
                .collect(),
            memory: item
                .inputs
                .memory
                .iter()
                .zip(&contract.regions)
                .map(|(bytes, region)| {
                    Ok(CaseRegion {
                        base: Number::Text(format!(
                            "{:#x}",
                            contract.resolve(&item.inputs.registers, region.span)?
                        )),
                        bytes: format_bytes(bytes),
                    })
                })
                .collect::<Result<_, String>>()?,
        },
        binary: observations(&item.binary_outputs),
        spec: observations(&item.spec_outputs),
        undef_flags: item
            .undef_flags
            .iter()
            .map(|c| WitnessChoice {
                binary: c.binary,
                root_context: c.root_context,
                root_pc: Number::Text(format!("{:#x}", c.root_pc)),
                call_path: c.call_path.clone(),
                site_is_term: c.site_is_term,
                site_block: c.site_block,
                site_index: c.site_index,
                visit: c.visit,
                width: c.width,
                value: c.value,
            })
            .collect(),
    };
    let mut json = serde_json::to_vec_pretty(&witness).map_err(|error| error.to_string())?;
    json.push(b'\n');
    Ok(json)
}

fn observations(observations: &Observations) -> Value {
    json!({
        "outputs": observations.outputs.iter().map(format_bits).collect::<Vec<_>>(),
        "preserved": observations.preserved.iter().map(format_bits).collect::<Vec<_>>(),
        "stores": observations.stores.iter().map(|store| json!({
            "address": format!("{:#x}", store.address), "width": store.access.width.bits(),
            "endian": endian(store.access.endian), "align": store.access.align, "value": format_bits(&store.value),
        })).collect::<Vec<_>>(),
    })
}

pub fn replay_case(
    path: &Path,
    contract: &Contract,
    aligned: bool,
) -> Result<(Case, Vec<ir_sat::spec::ChoiceEntry>), String> {
    decode_witness(&load::read_data(path)?, contract, aligned)
        .map_err(|error| format!("{}: {error}", path.display()))
}

pub(super) fn decode_witness(
    text: &[u8],
    contract: &Contract,
    aligned: bool,
) -> Result<(Case, Vec<ir_sat::spec::ChoiceEntry>), String> {
    let witness: Witness = serde_json::from_slice(text).map_err(|error| error.to_string())?;
    if witness.format != WITNESS_FORMAT {
        return Err(format!(
            "unknown witness format {:?}; --replay expects {WITNESS_FORMAT} from --counterexample",
            witness.format
        ));
    }
    if witness.aligned_loads != aligned {
        return Err(
            "witness uses a different load view; match the original --assume-aligned-loads setting"
                .into(),
        );
    }
    if witness.inputs.memory.len() != contract.regions.len() {
        return Err(format!(
            "witness has {} memory regions, contract expects {}; replay with the original region layout",
            witness.inputs.memory.len(),
            contract.regions.len()
        ));
    }
    let mut registers = BTreeMap::new();
    for CaseRegister { id, value } in witness.inputs.registers {
        if registers.insert(RegId(id), parse_bits(&value)?).is_some() {
            return Err(format!("duplicate witness register {id}"));
        }
    }
    let mut memory = Vec::with_capacity(contract.regions.len());
    for (saved, region) in witness.inputs.memory.into_iter().zip(&contract.regions) {
        let base = saved.base.get("witness region base")?;
        let expected = contract.resolve(&registers, region.span)?;
        if base != expected {
            return Err(format!(
                "witness region at {base:#x} does not match contract region at {expected:#x}"
            ));
        }
        let bytes = hex_bytes(&saved.bytes)?;
        if bytes.len() != region.bytes.len() {
            return Err(format!(
                "witness region at {base:#x} has {} bytes, contract expects {}",
                bytes.len(),
                region.bytes.len()
            ));
        }
        memory.push(bytes.collect::<Result<_, _>>()?);
    }
    let undef_flags = witness
        .undef_flags
        .into_iter()
        .map(|c| {
            Ok::<_, String>(ir_sat::spec::ChoiceEntry {
                binary: c.binary,
                root_context: c.root_context,
                root_pc: c.root_pc.get("choice root pc")?,
                call_path: c.call_path,
                site_is_term: c.site_is_term,
                site_block: c.site_block,
                site_index: c.site_index,
                visit: c.visit,
                width: c.width,
                value: c.value,
            })
        })
        .collect::<Result<_, _>>()?;
    let case = Case { registers, memory };
    contract.validate_case(&case)?;
    Ok((case, undef_flags))
}

use super::load;
use arch_common::registers::gba::{ARM, THUMB};
fn gba_mode(text: &str) -> Result<ContextId, String> {
    match text {
        "arm" => Ok(ARM),
        "thumb" => Ok(THUMB),
        _ => Err(format!("expected ARM7 mode arm or thumb, got {text:?}")),
    }
}

fn integer(text: &str, what: &str) -> Result<u64, String> {
    let (radix, digits) =
        if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
            (16, hex)
        } else {
            (10, text)
        };
    u64::from_str_radix(digits, radix).map_err(|error| format!("invalid {what} {text:?}: {error}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    const BUDGET: usize = 64 * 1024;
    const EMPTY: &str = r#"{"binary_args": [], "spec_args": [], "outputs": [],
            "binary_exit":"return", "binary_bus":"flat", "spec_bus":"flat"}"#;

    fn with(fields: &str) -> String {
        format!("{{{fields},{}", &EMPTY[1..])
    }

    #[test]
    fn machine_contracts_bind_exits_and_all_flat_memory_to_the_guest() {
        let arm = Some(&arch_common::abi::AAPCS);
        let exit = |pc: u64, ctx: u32| {
            EMPTY.replace(
                r#""return""#,
                &json!({"indirect":{"address":pc,"context":ctx}}).to_string(),
            )
        };
        for (pc, ctx) in [(0x800_0100, 2), (0x1_0000_0000, 1), (0x800_0102, 0)] {
            let raw = exit(pc, ctx);
            assert!(decode(raw.as_bytes(), None, BUDGET, arm).is_err());
            let ir = decode(raw.as_bytes(), None, BUDGET, None).expect("IR coordinate");
            assert!(
                matches!(ir.binary_exit, BinaryExit::Indirect(at) if at.pc == pc && at.context.0 == ctx)
            );
        }
        let thumb = decode(exit(0x800_0102, 1).as_bytes(), None, BUDGET, arm).expect("Thumb exit");
        assert!(
            matches!(thumb.binary_exit, BinaryExit::Indirect(at) if at.context == arch_common::registers::gba::THUMB)
        );
        let memory = json!({"memory":{"address":"0xffffffff","width":16,"endian":"le"}});
        for (field, value) in [
            (
                "regions",
                json!([{"kind":"ram","base":"0xffffffff","bytes":[{"hex":"0000"}]}]),
            ),
            ("spec_args", json!([memory])),
            ("binary_args", json!([memory])),
            ("outputs", json!([{"binary":memory,"spec":memory}])),
        ] {
            let mut input: Value = serde_json::from_str(EMPTY).expect("contract");
            input[field] = value;
            let raw = serde_json::to_vec(&input).expect("contract");
            assert!(decode(&raw, None, BUDGET, arm).is_err(), "{field}");
            assert!(decode(&raw, None, BUDGET, None).is_ok(), "{field}");
        }
    }

    #[test]
    fn contract_rejects_unknown_fields_duplicates_and_overflow() {
        assert!(decode(EMPTY.as_bytes(), None, BUDGET, None).is_ok());
        for fields in [
            r#""unknown":true"#,
            r#""binary_bus":"gba""#,
            r#""registers":[{"id":1,"init":{"fixed":"0x100:bv8"}}]"#,
            r#""registers":[{"id":1,"init":{"fixed":"1:bv8"}},{"id":1,"init":{"fixed":"2:bv8"}}]"#,
            r#""regions":[{"base":32,"kind":"ram","bytes":[{"hex":"abc"}]}]"#,
            r#""regions":[{"base":32,"kind":"ram","bytes":[{"fill":{"count":1,"value":1,"free":1}}]}]"#,
        ] {
            let invalid = with(fields);
            assert!(
                decode(invalid.as_bytes(), None, BUDGET, None).is_err(),
                "accepted {invalid}"
            );
        }
    }

    /// `"from_rom"` copies the paired image's immutable matched bytes into a read-only
    /// region, and refuses anything else: no image, a writable region, bytes outside one
    /// immutable span, or both sources at once.
    #[test]
    fn from_rom_regions_copy_only_immutable_image_bytes() {
        let image = [0x10, 0x11, 0x12, 0x13, 0x14, 0x15];
        let spans: &[(u64, &[u8])] = &[(0x0800_0100, &image)];
        let region = |kind: &str, base: &str, count: u64| {
            with(&format!(
                r#""regions":[{{"base":"{base}","kind":"{kind}","from_rom":{count}}}]"#
            ))
        };
        let contract = decode(
            region("read_only", "0x08000101", 4).as_bytes(),
            Some(spans),
            BUDGET,
            None,
        )
        .expect("inside the span");
        assert_eq!(
            contract.regions[0].absolute_base().expect("absolute ROM"),
            0x0800_0101
        );
        assert_eq!(
            contract.regions[0].bytes,
            [0x11, 0x12, 0x13, 0x14].map(Byte::fixed)
        );
        assert_eq!(contract.regions[0].kind, RegionKind::ReadOnly);
        for (json, rom, expected) in [
            (
                region("read_only", "0x08000101", 4),
                None,
                "paired --elf and --rom",
            ),
            (
                region("ram", "0x08000101", 4),
                Some(spans),
                "must be read_only",
            ),
            (
                region("read_only", "0x08000103", 4),
                Some(spans),
                "not inside one read-only ELF section",
            ),
            (
                region("read_only", "0x080000ff", 2),
                Some(spans),
                "not inside one read-only ELF section",
            ),
            (
                with(
                    r#""regions":[{"base":"0x08000101","kind":"read_only","from_rom":2,"bytes":[{"hex":"1112"}]}]"#,
                ),
                Some(spans),
                "not both",
            ),
            // Review regression: an explicitly empty "bytes" is still a second source.
            (
                with(
                    r#""regions":[{"base":"0x08000101","kind":"read_only","from_rom":1,"bytes":[]}]"#,
                ),
                Some(spans),
                "not both",
            ),
            // Round 2: an explicit null is not an omitted key.
            (
                with(
                    r#""regions":[{"base":"0x08000101","kind":"read_only","from_rom":1,"bytes":null}]"#,
                ),
                Some(spans),
                "invalid type: null",
            ),
            (
                with(
                    r#""regions":[{"base":"0x08000101","kind":"read_only","from_rom":null,"bytes":[{"hex":"11"}]}]"#,
                ),
                Some(spans),
                "did not match any variant",
            ),
            (
                with(r#""regions":[{"base":"0x08000101","kind":"read_only"}]"#),
                Some(spans),
                "needs \"bytes\" or \"from_rom\"",
            ),
        ] {
            let error = decode(json.as_bytes(), rom, BUDGET, None)
                .map(|_| ())
                .expect_err(&json);
            assert!(error.contains(expected), "{json}: {error}");
        }
    }

    /// Addendum regression: the regions' cumulative size is checked against
    /// `--max-bytes` before any region is allocated (a huge fill count used to reach the
    /// allocator, and regions over the budget were refused only after decoding).
    #[test]
    fn region_bytes_are_budgeted_before_allocation() {
        let fill = |count: u64| {
            format!(
                r#"{{"base":"0x02000000","kind":"ram","bytes":[{{"fill":{{"count":{count},"value":0,"free":255}}}}]}}"#
            )
        };
        let huge = with(&format!(r#""regions":[{}]"#, fill(1 << 40)));
        let two = with(&format!(
            r#""regions":[{},{}]"#,
            fill(40_000),
            fill(40_000).replace("0x02000000", "0x03000000")
        ));
        for json in [huge, two] {
            let error = decode(json.as_bytes(), None, BUDGET, None)
                .map(|_| ())
                .expect_err("over budget");
            assert!(error.contains("--max-bytes"), "{error}");
        }
        let one = with(&format!(r#""regions":[{}]"#, fill(40_000)));
        assert!(decode(one.as_bytes(), None, BUDGET, None).is_ok());
    }

    #[test]
    fn abi_register_names_resolve_and_reject_unknown_or_untargeted() {
        let sysv_json = r#"{
            "registers": [
                {"id": "rdi", "init": {"full": 64}},
                {"id": "rsp", "init": {"fixed": "0x7ff8:bv64"}}
            ],
            "regions": [],
            "binary_args": [{"register": "rdi"}],
            "spec_args": [{"register": "rdi"}],
            "outputs": [{"binary": {"register": "rax"}, "spec": {"return": 0}}],
            "preserved": ["rbx", "r12"],
            "binary_exit": "return",
            "binary_bus": "flat",
            "spec_bus": "flat"
        }"#;
        let parsed = decode(
            sysv_json.as_bytes(),
            None,
            BUDGET,
            Some(&arch_common::abi::SYSV),
        )
        .expect("SysV names");
        assert!(
            parsed
                .registers
                .contains_key(&arch_common::abi::SYSV.args[0])
        );
        assert!(
            parsed
                .registers
                .contains_key(&arch_common::registers::x86::RSP)
        );
        assert_eq!(parsed.preserved.len(), 2);
        let untargeted = decode(sysv_json.as_bytes(), None, BUDGET, None)
            .map(|_| ())
            .expect_err("no ABI");
        assert!(
            untargeted.contains("requires a target binary ABI"),
            "{untargeted}"
        );

        let o32_json = r#"{
            "registers": [{"id": "$a0", "init": {"full": 64}}],
            "regions": [],
            "binary_args": [{"register": "$a0"}],
            "spec_args": [{"register": "$a0"}],
            "outputs": [{"binary": {"register": "$v0"}, "spec": {"return": 0}}],
            "preserved": ["$s0"],
            "binary_exit": "machine_return",
            "binary_bus": "flat",
            "spec_bus": "flat"
        }"#;
        assert!(
            decode(
                o32_json.as_bytes(),
                None,
                BUDGET,
                Some(&arch_common::abi::O32)
            )
            .is_ok()
        );

        let bad_name = sysv_json.replace("\"rax\"", "\"bogus_reg\"");
        let err = decode(
            bad_name.as_bytes(),
            None,
            BUDGET,
            Some(&arch_common::abi::SYSV),
        )
        .map(|_| ())
        .expect_err("bad name");
        assert!(err.contains("unknown sysv register name"), "{err}");
    }
}
