use std::{collections::BTreeMap, path::Path};

use gba_image::entry_address;
use ir_core::{ast::{Bits, ContextId, Endian, RegId, Width}, provenance::Address};
use ir_sat::spec::{
    BinaryExit, Bus, Byte, Case, Contract, Counterexample, CutValue, InvariantFailure, LoopAnnotation, Measure,
    MemoryWord, Observations, Output, Predicate, Region, RegionKind, Source, Split, StepReplay, WordInit,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::{cli::{gba_mode, integer}, load};

pub(super) const HELP: &str = r#"Interface JSON example (guest and spec both take bv32 and return bv32):
{
  "registers": [{"id": 0, "init": {"range": {"width": 32, "lo": 0, "hi": "0xffffffff"}}}],
  "regions": [{"base": "0x02000000", "kind": "ram", "bytes": [
    {"hex": "cafe"}, {"fill": {"count": 6, "value": 0, "free": "0xff"}}
  ]}],
  "binary_args": [{"register": 0}], "spec_args": [{"register": 0}],
  "outputs": [{"binary": {"return": 0}, "spec": {"return": 0}}],
  "preserved": [], "binary_exit": "return", "binary_bus": "flat", "spec_bus": "flat"
}
Other register initialization: {"fixed": "0x1234:bv32"}. Sources also accept
{"constant": "1:bv32"} or {"memory": {"address": "0x02000000", "width": 16, "endian": "le"}}.
Outputs also accept {"register": 0} or {"memory": {...}}. Memory mappings read raw
initial/final bytes, not CPU bus events. Region kinds: ram, read_only, observed_ram,
mmio_write; a fill byte's fixed value and independent free-bit mask must not overlap.
A read_only region may take "from_rom": N instead of "bytes": N bytes copied from the
paired --elf/--rom image at its base, which must lie in one span of the ELF's read-only
sections matched against the ROM (literal pools, tables); raw --rom, --guest-ir and
--fixture have no such span. Region bytes count against --max-bytes (default 65536).
Memory byte order: le or be. Bus: flat or gba. Indirect guest exit example:
{"indirect": {"address": "0x03007f00", "mode": "thumb"}}. Declare guest LR separately.
For supplied IR, use {"indirect": {"address": "0x00400000", "context": 1}}.
Unlisted registers and addresses are not initialized to zero. A mismatch exits 1;
invalid inputs, unsupported behavior, and exhausted budgets exit 2, not a proof.
Optional "loops" prove the guest inductively at cut-point blocks instead of unrolling:
[{"header": 2, "invariant": {"ir": "fn @inv(%n: bv32, %i: bv32) -> bv1 {...}",
  "args": [{"entry": 0}, {"register": 3}]},
  "variant": {"ir": "...", "args": [{"param": 0}], "signed": false},
  "split": {"value": {"register": 3}, "lo": 0, "hi": 32}}]
A split lists its values as "lo"/"hi" (inclusive) or "cases": [1, 2, 4].
Cut values: {"entry": REG}, {"register": REG}, {"param": INDEX}, {"memory": WORD},
{"entry_memory": WORD}. Without a variant at every cut point only partial correctness
is proved (exit 0 with PROVED PARTIAL); a failed obligation prints its witness and the
interpreter's replay of the failing step and exits 2 (INVARIANT FAILED: not a proof, and not
a counterexample unless a whole run from its entry inputs mismatches, which is reported as
COUNTEREXAMPLE). Edges closing a cycle that avoids every cut point are never unrolled: taking
one must be impossible (obligation UncutCycle).
"#;

#[derive(Deserialize, Serialize)]
#[serde(untagged)]
enum Number { Decimal(u64), Text(String) }

impl Number {
    fn get(self, what: &str) -> Result<u64, String> {
        match self { Self::Decimal(n) => Ok(n), Self::Text(text) => integer(&text, what) }
    }
    fn get_bits(self, width: Width, what: &str) -> Result<Bits, String> {
        let max_bits = usize::from(width.bits());
        let byte_len = max_bits.div_ceil(8);
        let top_mask = {
            let rem = max_bits % 8;
            if rem == 0 { 0xffu8 } else { (1u8 << rem) - 1 }
        };
        let check_le = |mut bytes: Vec<u8>, text: &str| -> Result<Bits, String> {
            while bytes.len() > byte_len {
                if bytes.pop() != Some(0) {
                    return Err(format!("{what} {text} does not fit in {width}"));
                }
            }
            bytes.resize(byte_len, 0);
            if let Some(&last) = bytes.last()
                && last & !top_mask != 0
            {
                return Err(format!("{what} {text} does not fit in {width}"));
            }
            Ok(Bits::from_le_bytes(width, &bytes))
        };
        match self {
            Self::Decimal(n) => {
                if width.bits() < 64 && n > (u64::MAX >> (64 - width.bits())) {
                    return Err(format!("{what} {n} does not fit in {width}"));
                }
                Ok(Bits::from_u64(width, n))
            }
            Self::Text(text) => {
                let s = text.trim();
                let mut bytes = Vec::with_capacity(byte_len);
                if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                    let hex = hex.trim_start_matches('0');
                    if hex.is_empty() && !s.ends_with('0') {
                        return Err(format!("invalid {what}: {text:?}"));
                    }
                    if !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                        return Err(format!("invalid {what}: {text:?}"));
                    }
                    let mut i = hex.len();
                    while i > 0 {
                        let start = i.saturating_sub(2);
                        let b = u8::from_str_radix(&hex[start..i], 16)
                            .map_err(|_| format!("invalid {what}: {text:?}"))?;
                        bytes.push(b);
                        i = start;
                    }
                } else {
                    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
                        return Err(format!("invalid {what}: {text:?}"));
                    }
                    for ch in s.bytes() {
                        let mut carry = u16::from(ch - b'0');
                        for slot in &mut bytes {
                            let acc = u16::from(*slot) * 10 + carry;
                            *slot = acc as u8;
                            carry = acc >> 8;
                        }
                        if carry != 0 {
                            bytes.push(carry as u8);
                        }
                    }
                }
                check_le(bytes, &text)
            }
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonContract {
    #[serde(default)] registers: Vec<Register>,
    #[serde(default)] regions: Vec<JsonRegion>,
    binary_args: Vec<JsonSource>,
    spec_args: Vec<JsonSource>,
    outputs: Vec<OutputPair>,
    #[serde(default)] preserved: Vec<u16>,
    binary_exit: JsonExit,
    binary_bus: JsonBus,
    spec_bus: JsonBus,
    #[serde(default)] loops: Vec<JsonLoop>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonLoop {
    header: usize,
    invariant: JsonFunction,
    #[serde(default)] variant: Option<JsonMeasure>,
    #[serde(default)] split: Option<JsonSplit>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonFunction { ir: String, args: Vec<JsonCutValue> }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonMeasure { ir: String, args: Vec<JsonCutValue>, #[serde(default)] signed: bool }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonSplit {
    value: JsonCutValue,
    #[serde(default)] lo: Option<Number>,
    #[serde(default)] hi: Option<Number>,
    #[serde(default)] cases: Option<Vec<Number>>,
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonCutValue { Entry(u16), Register(u16), Param(usize), Memory(JsonWord), EntryMemory(JsonWord) }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Register { id: u16, init: Init }

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Init { Full(u16), Fixed(String), Range(Range) }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Range { width: u16, lo: Number, hi: Number }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonRegion {
    base: Number,
    kind: JsonKind,
    #[serde(default, deserialize_with = "present")] bytes: Option<Vec<ByteRun>>,
    #[serde(default, deserialize_with = "present")] from_rom: Option<Number>,
}

/// A key that is present must hold a valid value: an explicit `null` is not an omitted
/// key (`default` covers omission).
fn present<'de, D: serde::Deserializer<'de>, T: Deserialize<'de>>(deserializer: D) -> Result<Option<T>, D::Error> {
    T::deserialize(deserializer).map(Some)
}

/// The paired ELF/ROM's immutable matched bytes (`ExecutableRom::readonly`), which
/// `"from_rom"` regions copy.
pub(super) type RomSpans<'a> = &'a [(u64, &'a [u8])];

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonKind { Ram, ReadOnly, ObservedRam, MmioWrite }

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum ByteRun { Hex(String), Fill(Fill) }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Fill { count: usize, value: Number, free: Number }

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonSource { Constant(String), Register(u16), Memory(JsonWord) }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OutputPair { binary: JsonOutput, spec: JsonOutput }

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonOutput { Return(usize), Register(u16), Memory(JsonWord) }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct JsonWord { address: Number, width: u16, endian: JsonEndian }

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonEndian { Le, Be }

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonExit { Return, Indirect(Indirect) }

#[derive(Deserialize)]
#[serde(untagged)]
enum Indirect { Gba(GbaExit), Ir(IrExit) }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct GbaExit { address: Number, mode: String }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct IrExit { address: Number, context: u32 }

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum JsonBus { Flat, Gba }

// Bus selection governs memory effects, not the machine's address width.
// A supplied IR program has no architectural address or context domain.
type GuestAbi = Option<&'static arch_common::Abi<'static>>;

pub(super) fn read(path: &Path, rom: Option<RomSpans<'_>>, max_bytes: usize, abi: GuestAbi) -> Result<Contract, String> {
    decode(&load::read_data(path)?, rom, max_bytes, abi).map_err(|error| format!("{}: {error}", path.display()))
}

/// Decodes a contract; its regions together may hold at most `max_bytes` bytes, checked
/// before any region is allocated.
fn decode(text: &[u8], rom: Option<RomSpans<'_>>, max_bytes: usize, abi: GuestAbi) -> Result<Contract, String> {
    let input: JsonContract = serde_json::from_slice(text).map_err(|error| error.to_string())?;
    let mut registers = BTreeMap::new();
    for Register { id, init } in input.registers {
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
        if registers.insert(RegId(id), init).is_some() {
            return Err(format!("duplicate entry register {id}"));
        }
    }
    let binary_exit = match input.binary_exit {
        JsonExit::Return => BinaryExit::Return,
        JsonExit::Indirect(exit) => {
            let target = match exit {
                Indirect::Gba(GbaExit { address, mode }) => entry_address(address.get("exit address")?, gba_mode(&mode)?)?,
                Indirect::Ir(IrExit { address, context }) => Address { pc: address.get("exit address")?, context: ContextId(context) },
            };
            BinaryExit::Indirect(match abi {
                Some(abi) => ir_index::GuestCodePc::resolve(abi, ir_index::overlay::PcSelector {
                    pc: target.pc, context: Some(target.context.0),
                })?.address(),
                None => target,
            })
        }
    };
    let mut budget = max_bytes;
    let regions = input.regions.into_iter().map(|r| region(r, rom, &mut budget, max_bytes, abi)).collect::<Result<_, _>>()?;
    Ok(Contract {
        registers,
        regions,
        binary_args: input.binary_args.into_iter().map(|s| source(s, abi)).collect::<Result<_, _>>()?,
        spec_args: input.spec_args.into_iter().map(|s| source(s, abi)).collect::<Result<_, _>>()?,
        outputs: input.outputs.into_iter().map(|pair| Ok((output(pair.binary, abi)?, output(pair.spec, abi)?)))
            .collect::<Result<_, String>>()?,
        preserved: input.preserved.into_iter().map(RegId).collect(),
        binary_exit,
        binary_bus: bus(input.binary_bus),
        spec_bus: bus(input.spec_bus),
        loops: input.loops.into_iter().map(|l| loop_annotation(l, abi)).collect::<Result<_, _>>()?,
        ..Default::default()
    })
}

fn loop_annotation(JsonLoop { header, invariant, variant, split }: JsonLoop, abi: GuestAbi) -> Result<LoopAnnotation, String> {
    let function = |text: &str, what: &str| ir_core::text::parse(text).map_err(|error| format!("bb{header} {what}: {error}"));
    let args = |values: Vec<JsonCutValue>| values.into_iter().map(|v| cut_value(v, abi)).collect::<Result<Vec<_>, String>>();
    Ok(LoopAnnotation {
        header,
        invariant: Predicate { function: function(&invariant.ir, "invariant")?, args: args(invariant.args)? },
        extra: Vec::new(),
        variant: variant.map(|m| Ok::<_, String>(Measure { function: function(&m.ir, "variant")?, args: args(m.args)?, signed: m.signed }))
            .transpose()?,
        split: split.map(|s| {
            let value = cut_value(s.value, abi)?;
            match (s.lo, s.hi, s.cases) {
                (Some(lo), Some(hi), None) => Split::range(value, lo.get("split low")?, hi.get("split high")?),
                (None, None, Some(cases)) => Ok(Split {
                    value, cases: cases.into_iter().map(|c| c.get("split case")).collect::<Result<_, String>>()?,
                }),
                _ => Err(format!("bb{header} split needs \"lo\" and \"hi\", or \"cases\"")),
            }
        }).transpose()?,
    })
}

fn cut_value(value: JsonCutValue, abi: GuestAbi) -> Result<CutValue, String> {
    Ok(match value {
        JsonCutValue::Entry(id) => CutValue::Entry(RegId(id)),
        JsonCutValue::Register(id) => CutValue::Register(RegId(id)),
        JsonCutValue::Param(index) => CutValue::Param(index),
        JsonCutValue::Memory(w) => CutValue::Memory(word(w, abi)?),
        JsonCutValue::EntryMemory(w) => CutValue::EntryMemory(word(w, abi)?),
    })
}

pub(super) fn failure_record(f: &InvariantFailure, c:&Contract) -> Value {
    let state = |s:&Case| json!({
        "registers":s.registers.iter().map(|(r,b)|json!({"id":r.0,"value":format_bits(b)})).collect::<Vec<_>>(),
        "memory":s.memory.iter().zip(&c.regions).map(|(data,r)|json!({"base":r.base,"bytes":format_bytes(data)})).collect::<Vec<_>>()
    });
    let cut = |v:&ir_sat::spec::CutState|json!({"header":v.header,"state":state(&v.state),
        "params":v.params.iter().map(format_bits).collect::<Vec<_>>()});
    let replay = match &f.replay {
        StepReplay::Arrived{header,state,invariant,measure_before,measure_after} => json!({"kind":"Arrived","header":header,
            "state":cut(state),"invariant":invariant,"measure_before":measure_before.as_ref().map(format_bits),"measure_after":measure_after.as_ref().map(format_bits)}),
        StepReplay::Exited{binary,spec} => json!({"kind":"Exited","binary":observations(binary),"spec":observations(spec)}),
        StepReplay::Failed(error) => json!({"kind":"Failed","error":error}),
        StepReplay::SpecFailed{binary,error} => json!({"kind":"SpecFailed","binary":observations(binary),"error":error}),
        StepReplay::UncutCycle{from,to} => json!({"kind":"UncutCycle","from":from,"to":to}),
        StepReplay::Start{invariant} => json!({"kind":"Start","invariant":invariant}),
    };
    json!({"obligation":format!("{:?}",f.obligation),"inputs":state(&f.inputs),"from":f.from.as_ref().map(cut),
        "case":f.case,"replay":replay})
}

/// A readable account of a failed inductive obligation.
pub(super) fn describe_failure(failure: &InvariantFailure) -> String {
    use std::fmt::Write as _;
    let registers = |bank: &BTreeMap<RegId, Bits>| -> String {
        bank.iter().map(|(reg, value)| format!("r{}={}", reg.0, format_bits(value))).collect::<Vec<_>>().join(" ")
    };
    let mut text = String::new();
    let from = failure.from.as_ref().map_or("the entry".to_string(), |cut| format!("bb{}", cut.header));
    let _ = write!(text, "obligation: {:?} from {from}", failure.obligation);
    if let Some(case) = failure.case {
        let _ = write!(text, " (split case {case})");
    }
    let _ = writeln!(text, "\nentry registers: {}", registers(&failure.inputs.registers));
    if let Some(cut) = &failure.from {
        let params: Vec<String> = cut.params.iter().map(format_bits).collect();
        let _ = writeln!(text, "state at bb{}: params [{}] registers {}", cut.header, params.join(", "), registers(&cut.state.registers));
    }
    let _ = match &failure.replay {
        StepReplay::Arrived { header, state, invariant, measure_before, measure_after } => {
            let params: Vec<String> = state.params.iter().map(format_bits).collect();
            let measure = match (measure_before, measure_after) {
                (Some(b), Some(a)) => format!(", measure {} -> {}", format_bits(b), format_bits(a)),
                _ => String::new(),
            };
            writeln!(text, "replay: reached bb{header} with invariant {invariant}{measure}; params [{}] registers {}",
                params.join(", "), registers(&state.state.registers))
        }
        StepReplay::Exited { binary, spec } => writeln!(text, "replay: exited; guest outputs [{}] preserved [{}]; spec outputs [{}] preserved [{}]",
            binary.outputs.iter().map(format_bits).collect::<Vec<_>>().join(", "),
            binary.preserved.iter().map(format_bits).collect::<Vec<_>>().join(", "),
            spec.outputs.iter().map(format_bits).collect::<Vec<_>>().join(", "),
            spec.preserved.iter().map(format_bits).collect::<Vec<_>>().join(", ")),
        StepReplay::Failed(error) => writeln!(text, "replay: the step failed: {error}"),
        StepReplay::SpecFailed { binary, error } => writeln!(text, "replay: the step exited with outputs {:?}; the spec's replay failed: {error}", binary.outputs.iter().map(format_bits).collect::<Vec<_>>()),
        StepReplay::UncutCycle { from, to } => writeln!(text, "replay: the step took bb{from} -> bb{to}, which closes a cycle avoiding every cut point"),
        StepReplay::Start { invariant } => writeln!(text, "replay: the start state's invariant is {invariant}, with the split value outside the cases"),
    };
    text
}

fn word_width(width: u16) -> Result<Width, String> {
    Width::new(width).ok_or_else(|| "bit width must be positive".into())
}

fn parse_bits(value: &str) -> Result<Bits, String> {
    let (value, width) = value.split_once(":bv").ok_or_else(|| format!("expected a width-qualified literal such as 0xff:bv8, got {value:?}"))?;
    let width = word_width(width.parse::<u16>().map_err(|error| format!("invalid bit width {width:?}: {error}"))?)?;
    Bits::parse(width, value)
}

fn format_bits(bits: &Bits) -> String { format!("{bits}:{}", bits.width()) }

fn bus(bus: JsonBus) -> Bus {
    match bus { JsonBus::Flat => Bus::Flat, JsonBus::Gba => Bus::Gba }
}

fn endian(endian: Endian) -> &'static str {
    match endian { Endian::Little => "le", Endian::Big => "be" }
}

fn word(JsonWord { address, width, endian }: JsonWord, abi: GuestAbi) -> Result<MemoryWord, String> {
    let width = word_width(width)?;
    let mut address = address.get("memory address")?;
    if let Some(abi) = abi {
        address = ir_index::GuestDataAddr::span(abi, address, u64::from(width.bits()).div_ceil(8))?.get();
    }
    Ok(MemoryWord {
        address, width,
        endian: match endian { JsonEndian::Le => Endian::Little, JsonEndian::Be => Endian::Big },
    })
}

fn source(source: JsonSource, abi: GuestAbi) -> Result<Source, String> {
    Ok(match source {
        JsonSource::Constant(value) => Source::Constant(parse_bits(&value)?),
        JsonSource::Register(id) => Source::Register(RegId(id)),
        JsonSource::Memory(memory) => Source::Memory(word(memory, abi)?),
    })
}

fn output(output: JsonOutput, abi: GuestAbi) -> Result<Output, String> {
    Ok(match output {
        JsonOutput::Return(index) => Output::Return(index),
        JsonOutput::Register(id) => Output::Register(RegId(id)),
        JsonOutput::Memory(memory) => Output::Memory(word(memory, abi)?),
    })
}

fn hex_digit(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'), b'a'..=b'f' => Some(c - b'a' + 10), b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

fn hex_bytes(text: &str) -> Result<impl ExactSizeIterator<Item = Result<u8, String>> + '_, String> {
    let (pairs, remainder) = text.as_bytes().as_chunks::<2>();
    if !remainder.is_empty() { return Err("hex byte string must have an even number of digits".into()); }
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
    JsonRegion { base, kind, bytes, from_rom }: JsonRegion, rom: Option<RomSpans<'_>>, budget: &mut usize, max_bytes: usize, abi: GuestAbi,
) -> Result<Region, String> {
    let base = base.get("region base")?;
    let kind = match kind {
        JsonKind::Ram => RegionKind::Ram, JsonKind::ReadOnly => RegionKind::ReadOnly,
        JsonKind::ObservedRam => RegionKind::ObservedRam, JsonKind::MmioWrite => RegionKind::MmioWrite,
    };
    let from_rom = from_rom.map(|count| count.get("from_rom byte count")).transpose()?;
    let bytes = match (bytes, from_rom) {
        (Some(_), Some(_)) => return Err("a region takes \"bytes\" or \"from_rom\", not both".into()),
        (None, None) => return Err("a region needs \"bytes\" or \"from_rom\"".into()),
        (bytes, _) => bytes.unwrap_or_default(),
    };
    let len = match from_rom {
        Some(count) => {
            if kind != RegionKind::ReadOnly {
                return Err("\"from_rom\" copies immutable image bytes, so its region must be read_only".into());
            }
            usize::try_from(count).map_err(|_| "from_rom byte count does not fit the host size")?
        }
        None => bytes.iter().try_fold(0usize, |total, run| {
            let len = match run {
                ByteRun::Hex(text) => hex_bytes(text)?.len(),
                ByteRun::Fill(fill) if fill.count != 0 => fill.count,
                ByteRun::Fill(_) => return Err("fill count must be positive".into()),
            };
            total.checked_add(len).ok_or_else(|| "region byte count overflows".to_owned())
        })?,
    };
    len.checked_sub(1).and_then(|last| u64::try_from(last).ok())
        .and_then(|last| base.checked_add(last)).ok_or("empty or wrapping interface region")?;
    let base = match abi {
        Some(abi) => ir_index::GuestDataAddr::span(abi, base, len as u64)?.get(),
        None => base,
    };
    *budget = budget.checked_sub(len)
        .ok_or_else(|| format!("contract regions exceed the {max_bytes}-byte budget (--max-bytes) at the region at {base:#x}"))?;
    let mut data = Vec::new();
    data.try_reserve_exact(len).map_err(|error| format!("region is too large: {error}"))?;
    if from_rom.is_some() {
        let spans = rom.ok_or("\"from_rom\" needs the paired --elf and --rom (raw --rom, --guest-ir and --fixture have no matched immutable bytes)")?;
        data.extend(immutable(spans, base, len)?.iter().map(|&byte| Byte::fixed(byte)));
        return Ok(Region { base, kind, bytes: data });
    }
    for run in bytes {
        match run {
            ByteRun::Hex(text) => {
                for byte in hex_bytes(&text)? { data.push(Byte::fixed(byte?)); }
            }
            ByteRun::Fill(Fill { count, value, free }) => {
                let value = u8::try_from(value.get("fill value")?).map_err(|_| "fill value does not fit a byte")?;
                let free = u8::try_from(free.get("fill free mask")?).map_err(|_| "fill free mask does not fit a byte")?;
                if value & free != 0 { return Err("fill value overlaps its free-bit mask".into()); }
                data.resize(data.len() + count, Byte { value, free });
            }
        }
    }
    Ok(Region { base, kind, bytes: data })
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
struct CaseRegister { id: u16, value: String }

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct CaseRegion { base: Number, bytes: String }

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct CaseInputs { registers: Vec<CaseRegister>, memory: Vec<CaseRegion> }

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
}

const WITNESS_FORMAT: &str = "verify_spec-counterexample-v1";

pub(super) fn encode_witness(
    item: &Counterexample, contract: &Contract, aligned: bool, seed: Option<u64>,
) -> Result<Vec<u8>, String> {
    let witness = Witness {
        format: WITNESS_FORMAT.to_owned(), aligned_loads: aligned,
        seed: seed.map(|seed| Number::Text(format!("{seed:#x}"))), case: item.case,
        inputs: CaseInputs {
            registers: item.inputs.registers.iter().map(|(&id, value)| CaseRegister { id: id.0, value: format_bits(value) }).collect(),
            memory: item.inputs.memory.iter().zip(&contract.regions).map(|(bytes, region)| CaseRegion {
                base: Number::Text(format!("{:#x}", region.base)), bytes: format_bytes(bytes),
            }).collect(),
        },
        binary: observations(&item.binary_outputs), spec: observations(&item.spec_outputs),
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

pub(super) fn replay_case(path: &Path, contract: &Contract, aligned: bool) -> Result<Case, String> {
    decode_witness(&load::read_data(path)?, contract, aligned).map_err(|error| format!("{}: {error}", path.display()))
}

fn decode_witness(text: &[u8], contract: &Contract, aligned: bool) -> Result<Case, String> {
    let witness: Witness = serde_json::from_slice(text).map_err(|error| error.to_string())?;
    if witness.format != WITNESS_FORMAT { return Err(format!("unknown witness format {:?}", witness.format)); }
    if witness.aligned_loads != aligned {
        return Err("witness uses a different load view; match the original --assume-aligned-loads setting".into());
    }
    if witness.inputs.memory.len() != contract.regions.len() { return Err("witness region count does not match the contract".into()); }
    let mut memory = Vec::with_capacity(contract.regions.len());
    for (saved, region) in witness.inputs.memory.into_iter().zip(&contract.regions) {
        let base = saved.base.get("witness region base")?;
        if base != region.base { return Err(format!("witness region at {base:#x} does not match contract region at {:#x}", region.base)); }
        let bytes = hex_bytes(&saved.bytes)?;
        if bytes.len() != region.bytes.len() { return Err(format!("witness region at {base:#x} has the wrong byte count")); }
        memory.push(bytes.collect::<Result<_, _>>()?);
    }
    let mut registers = BTreeMap::new();
    for CaseRegister { id, value } in witness.inputs.registers {
        if registers.insert(RegId(id), parse_bits(&value)?).is_some() {
            return Err(format!("duplicate witness register {id}"));
        }
    }
    let case = Case { registers, memory };
    contract.validate_case(&case)?;
    Ok(case)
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
        let exit = |pc: u64, ctx: u32| EMPTY.replace(r#""return""#, &json!({"indirect":{"address":pc,"context":ctx}}).to_string());
        for (pc, ctx) in [(0x800_0100, 2), (0x1_0000_0000, 1), (0x800_0102, 0)] {
            let raw = exit(pc, ctx);
            assert!(decode(raw.as_bytes(), None, BUDGET, arm).is_err());
            let ir = decode(raw.as_bytes(), None, BUDGET, None).expect("IR coordinate");
            assert!(matches!(ir.binary_exit, BinaryExit::Indirect(at) if at.pc == pc && at.context.0 == ctx));
        }
        let thumb = decode(exit(0x800_0102,1).as_bytes(), None, BUDGET, arm).expect("Thumb exit");
        assert!(matches!(thumb.binary_exit, BinaryExit::Indirect(at) if at.context == arch_common::registers::gba::THUMB));
        let memory = json!({"memory":{"address":"0xffffffff","width":16,"endian":"le"}});
        for (field, value) in [("regions",json!([{"kind":"ram","base":"0xffffffff","bytes":[{"hex":"0000"}]}])),
            ("spec_args",json!([memory])), ("binary_args",json!([memory])),
            ("outputs",json!([{"binary":memory,"spec":memory}]))] {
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
            assert!(decode(invalid.as_bytes(), None, BUDGET, None).is_err(), "accepted {invalid}");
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
            with(&format!(r#""regions":[{{"base":"{base}","kind":"{kind}","from_rom":{count}}}]"#))
        };
        let contract = decode(region("read_only", "0x08000101", 4).as_bytes(), Some(spans), BUDGET, None).expect("inside the span");
        assert_eq!(contract.regions[0].base, 0x0800_0101);
        assert_eq!(contract.regions[0].bytes, [0x11, 0x12, 0x13, 0x14].map(Byte::fixed));
        assert_eq!(contract.regions[0].kind, RegionKind::ReadOnly);
        for (json, rom, expected) in [
            (region("read_only", "0x08000101", 4), None, "paired --elf and --rom"),
            (region("ram", "0x08000101", 4), Some(spans), "must be read_only"),
            (region("read_only", "0x08000103", 4), Some(spans), "not inside one read-only ELF section"),
            (region("read_only", "0x080000ff", 2), Some(spans), "not inside one read-only ELF section"),
            (
                with(r#""regions":[{"base":"0x08000101","kind":"read_only","from_rom":2,"bytes":[{"hex":"1112"}]}]"#),
                Some(spans), "not both",
            ),
            // Review regression: an explicitly empty "bytes" is still a second source.
            (
                with(r#""regions":[{"base":"0x08000101","kind":"read_only","from_rom":1,"bytes":[]}]"#),
                Some(spans), "not both",
            ),
            // Round 2: an explicit null is not an omitted key.
            (
                with(r#""regions":[{"base":"0x08000101","kind":"read_only","from_rom":1,"bytes":null}]"#),
                Some(spans), "invalid type: null",
            ),
            (
                with(r#""regions":[{"base":"0x08000101","kind":"read_only","from_rom":null,"bytes":[{"hex":"11"}]}]"#),
                Some(spans), "did not match any variant",
            ),
            (with(r#""regions":[{"base":"0x08000101","kind":"read_only"}]"#), Some(spans), "needs \"bytes\" or \"from_rom\""),
        ] {
            let error = decode(json.as_bytes(), rom, BUDGET, None).map(|_| ()).expect_err(&json);
            assert!(error.contains(expected), "{json}: {error}");
        }
    }

    /// Addendum regression: the regions' cumulative size is checked against
    /// `--max-bytes` before any region is allocated (a huge fill count used to reach the
    /// allocator, and regions over the budget were refused only after decoding).
    #[test]
    fn region_bytes_are_budgeted_before_allocation() {
        let fill = |count: u64| format!(r#"{{"base":"0x02000000","kind":"ram","bytes":[{{"fill":{{"count":{count},"value":0,"free":255}}}}]}}"#);
        let huge = with(&format!(r#""regions":[{}]"#, fill(1 << 40)));
        let two = with(&format!(r#""regions":[{},{}]"#, fill(40_000), fill(40_000).replace("0x02000000", "0x03000000")));
        for json in [huge, two] {
            let error = decode(json.as_bytes(), None, BUDGET, None).map(|_| ()).expect_err("over budget");
            assert!(error.contains("--max-bytes"), "{error}");
        }
        let one = with(&format!(r#""regions":[{}]"#, fill(40_000)));
        assert!(decode(one.as_bytes(), None, BUDGET, None).is_ok());
    }
}
