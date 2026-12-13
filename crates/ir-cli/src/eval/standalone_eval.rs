use super::*;

use ir_core::{ast::{Function, Op, Width}, text::Names};
use serde::de::value::{BorrowedStrDeserializer, Error as DeError};

use crate::{format::TextFormat, learn::wire::Abi as GuestAbi, standalone};

fn register(name: &str, abi: Option<GuestAbi>) -> Result<RegId, String> {
    if let Some(reg) = abi.and_then(|abi| {
        (0..=u16::from(u8::MAX)).filter_map(|id| abi.lifter().register(RegId(id)))
            .find(|r| r.name.trim_start_matches('$').eq_ignore_ascii_case(name.trim_start_matches('$')))
    }) { return Ok(reg.id); }
    name.strip_prefix('r').unwrap_or(name).parse().map(RegId).map_err(|_| {
        if abi.is_some() { format!("unknown register {name:?}") }
        else { format!("register {name:?} needs a numeric ID or --abi") }
    })
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct IrRequest {
    ir: String,
    #[serde(default, deserialize_with = "present")]
    entry: Option<Literal>,
    #[serde(default)]
    inputs: BTreeMap<u32, Literal>,
    #[serde(default)]
    include_initial_data: bool,
    #[serde(default, deserialize_with = "present")]
    abi: Option<GuestAbi>,
    #[serde(default)]
    args: BTreeMap<String, Literal>,
    #[serde(default)]
    regs: BTreeMap<String, Literal>,
    #[serde(default)]
    buffers: BTreeMap<String, Buffer>,
    #[serde(default)]
    inspect_mem: Vec<String>,
    #[serde(default = "default_steps")]
    max_steps: usize,
    #[serde(default)]
    format: TextFormat,
}

impl IrRequest {
    pub(crate) fn run(self, image: Option<&Image>) -> Result<(Value, TextFormat), String> {
        let Self { ir, entry, inputs, include_initial_data, abi, args, regs, buffers, inspect_mem, max_steps, format } = self;
        if let Some(entry) = entry {
            if abi.is_some() || !args.is_empty() { return Err("image-backed IR takes architectural inputs only".into()); }
            let image = image.ok_or("no guest image was bound at MCP startup")?;
            return image_eval(image, &ir, inputs, SingleOptions { entry, regs, buffers, inspect_mem, max_steps,
                assume_default_mxcsr: false, stop_at: None, smt_concretize: None, include_initial_data }).map(|v| (v, format));
        }
        if !inputs.is_empty() || include_initial_data { return Err("inputs and include_initial_data require entry".into()); }
        let input = standalone::inline(&ir)?;
        evaluate(&input, abi, &args, SingleOptions { entry: Literal::Number(0), regs, buffers, inspect_mem,
            max_steps, assume_default_mxcsr: false, stop_at: None, smt_concretize: None, include_initial_data: false })
            .map(|report| (report, format))
    }
}

pub(super) struct ImageIr<'a> {
    text: &'a str,
    inputs: BTreeMap<u32, Literal>,
}

pub(super) fn image_eval(image: &Image, text: &str, inputs: BTreeMap<u32, Literal>, opts: SingleOptions) -> Result<Value, String> {
    opts.validate()?;
    if !matches!(image, Image::Elf(_) | Image::Pe(_)) { return Err("image-backed IR requires ELF or PE".into()); }
    if inputs.len() > MAX_REGS { return Err("too many read_input bindings".into()); }
    single_with_allocator(image, None, &opts, Allocator::default(), None, Some(ImageIr { text, inputs }))
}

impl ImageIr<'_> {
    pub(super) fn prepare(self, guest: &Guest<'_, '_>, entry: Address, cfg: &mut SandboxConfig) -> Result<ResolvedFunction, String> {
        let (function, _) = standalone::inline(self.text)?;
        if !function.params.is_empty() || !function.returns.is_empty() {
            return Err("image-backed replay requires a machine L1 signature".into());
        }
        let mut widths = BTreeMap::new();
        for inst in function.blocks.iter().flat_map(|b| &b.insts) {
            if let Op::ReadReg(id, width) | Op::WriteReg(id, width) = inst.op
                && guest.lifter.register(id).is_none_or(|reg| reg.width != width)
            {
                return Err(format!("invalid machine register {} or width", id.0));
            }
            if let Op::ReadInput(id, width) = inst.op && widths.insert(id, width).is_some_and(|w| w != width) {
                return Err(format!("conflicting widths for input {id}"));
            }
        }
        for (id, value) in self.inputs {
            value.validate()?;
            let width = *widths.get(&id).ok_or_else(|| format!("unknown input {id}"))?;
            cfg.inputs.insert(id, Bits::parse(width, &value.into_spelling())?);
        }
        // A comment identifies a candidate, not an authority. Recover actual
        // bytes from the bound decoder; the sandbox independently checks the
        // spilled return pointer against this instruction's fallthrough.
        let mut provenance = ir_core::provenance::Provenance::new();
        for line in self.text.lines().filter_map(|s| s.strip_prefix("// call-site bb")) {
            let (index, pc) = line.split_once(" 0x").ok_or("invalid call-site metadata")?;
            let block = BlockId(index.parse().map_err(|_| "invalid call-site block")?);
            let at = Address { pc: u64::from_str_radix(pc, 16).map_err(|_| "invalid call-site PC")?, ..entry };
            if !matches!(function.blocks.get(block.0 as usize).map(|b| &b.term), Some(Term::Call { .. }))
                || provenance.contains_key(&IrSite::Term(block))
            {
                return Err("invalid or duplicate call-site block".into());
            }
            let unit = guest.decode_machine(entry, at)?.ok_or("unavailable call site")?;
            let site = unit.direct_call.map(|c| c.block).or_else(|| unit.computed_call.map(|c| c.block))
                .ok_or("call-site PC is not a machine call")?;
            let bundle = unit.provenance.get(&IrSite::Term(site)).ok_or("missing machine call provenance")?;
            provenance.insert(IrSite::Term(block), bundle.clone());
        }
        Ok(ResolvedFunction { function: function.into(), provenance: provenance.into() })
    }
}

pub(super) fn parse_abi(text: &str) -> Result<GuestAbi, String> {
    GuestAbi::deserialize(BorrowedStrDeserializer::<DeError>::new(text))
        .map_err(|_| "--abi expects sysv, win64, o32 or aapcs".into())
}

pub(super) fn evaluate(input: &(Function, Names), abi: Option<GuestAbi>, args: &BTreeMap<String, Literal>, mut opts: SingleOptions) -> Result<Value, String> {
    if args.len() > MAX_REGS { return Err(format!("at most {MAX_REGS} standalone arguments are allowed")); }
    if opts.regs.len() + opts.buffers.len() > MAX_REGS { return Err(format!("at most {MAX_REGS} combined register bindings are allowed")); }
    opts.entry = Literal::Number(0);
    opts.validate()?;
    let (f, names) = input;
    const MAX_RETURNS: usize = 64;
    const MAX_RETURN_BITS: usize = 65_536;
    if f.returns.len() > MAX_RETURNS
        || f.returns.iter().map(|width| usize::from(width.bits())).sum::<usize>() > MAX_RETURN_BITS
    {
        return Err(format!("standalone eval allows at most {MAX_RETURNS} return values and {MAX_RETURN_BITS} total return bits"));
    }
    let mut arguments = vec![None; f.params.len()];
    for (key, value) in args {
        name(key)?;
        value.validate()?;
        let i = standalone::parameter(f, names, key).ok_or_else(|| format!("{key:?} is not a function parameter"))?;
        let width = f.params[i].width;
        let bits = match value {
            Literal::Text(text) => Bits::parse(width, text).map_err(|e| format!("argument {key}: {e}"))?,
            Literal::Number(word) if width.bits() >= 64 || word >> width.bits() == 0 => Bits::from_u64(width, *word),
            Literal::Number(_) => return Err(format!("argument {key} value exceeds {} bits", width.bits())),
        };
        if arguments[i].replace(bits).is_some() { return Err(format!("duplicate binding for parameter p{i}")); }
    }
    let arguments = arguments.into_iter().enumerate().map(|(i, v)| v.ok_or_else(|| format!("missing --arg for parameter p{i}")))
        .collect::<Result<Vec<_>, _>>()?;
    let mut widths: BTreeMap<RegId, Width> = BTreeMap::new();
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::ReadReg(id, width) | Op::WriteReg(id, width) = inst.op {
            widths.insert(id, width); // Verified L1 uses one width per register.
        }
    }
    let desc = |id| abi.and_then(|abi| abi.lifter().register(id));
    let spelling = |id: RegId| desc(id).map_or_else(|| format!("r{}", id.0), |r| r.name.to_owned());
    let mut initial_regs = BTreeMap::new();
    for (key, value) in &opts.regs {
        let id = register(key, abi)?;
        let width = widths.get(&id).copied().or_else(|| desc(id).map(|d| d.width)).unwrap_or(Width::B64);
        let bits = match value {
            Literal::Text(text) => Bits::parse(width, text).map_err(|e| format!("register {key}: {e}"))?,
            Literal::Number(word) if width.bits() >= 64 || word >> width.bits() == 0 => Bits::from_u64(width, *word),
            Literal::Number(_) => return Err(format!("register {key} value exceeds {} bits", width.bits())),
        };
        if initial_regs.insert(id, bits).is_some() { return Err(format!("duplicate register binding {key:?}")); }
    }
    let mut buffers_config = BTreeMap::new();
    let mut pointer_width = None;
    for (key, buf) in &opts.buffers {
        let id = register(key, abi)?;
        if initial_regs.contains_key(&id) || buffers_config.insert(id, buf.spec(key)?).is_some() {
            return Err(format!("duplicate register binding {key:?}"));
        }
        if let Some(width) = widths.get(&id).copied().or_else(|| desc(id).map(|r| r.width)) {
            if !matches!(width.bits(), 32 | 64) { return Err(format!("buffer {key} requires a 32- or 64-bit pointer register")); }
            if pointer_width.replace(width).is_some_and(|prior| prior != width) {
                return Err("standalone buffers must use a common pointer width".into());
            }
        }
    }
    let inspections = opts.inspect_mem.iter().map(|text| {
        let (key, len) = inspect_spec(text)?;
        let id = register(key, abi)?;
        Ok::<_, String>((id, len))
    }).collect::<Result<Vec<_>, _>>()?;
    let config = SandboxConfig {
        addr_bits: pointer_width.or_else(|| abi.map(|a| a.frame().pointer_width)).unwrap_or(Width::B64).bits(),
        arguments, initial_regs,
        buffers: buffers_config.into_iter().collect(),
        observed_regs: inspections.iter().map(|&(id, _)| id).collect(),
        max_steps: opts.max_steps, ..SandboxConfig::default()
    };
    let run = sandbox::evaluate_standalone(f, &config)?;
    let regs = |map: &BTreeMap<RegId, Bits>| map.iter()
        .map(|(&id, bits)| (spelling(id), bits_text(bits))).collect::<BTreeMap<_, _>>();
    let inspected: Vec<_> = inspections.into_iter().map(|(id, len)| memory(&run, id, &spelling(id), len, config.addr_bits)).collect();
    Ok(json!({
        "source":standalone::SOURCE, "function":f.name,
        "contracts":{"source":standalone::SOURCE, "register_abi":abi.map(|a| a.frame().name),
            "address_bits":config.addr_bits, "max_steps":config.max_steps, "external_callees":false},
        "inputs":{"arguments":config.arguments.iter().map(bits_text).collect::<Vec<_>>(), "registers":regs(&config.initial_regs)},
        "steps":run.steps, "verdict":declared_verdict(&run.verdict),
        "return_values":run.return_values.iter().map(bits_text).collect::<Vec<_>>(),
        "final_regs":regs(&run.state.registers), "buffers":buffers(&run), "inspected_memory":inspected,
    }))
}

#[cfg(test)]
#[test]
fn argument_id_is_not_confused_with_position_or_block_local() -> Result<(), String> {
    let (f, names) = ir_core::text::parse_with_names("fn @identity(%4: bv8, %byte: bv8) -> bv8 {
        entry:
        %local: bv8 = add %4, %byte
        ret %local
    }")?;
    for (selector, position) in [("%4", Some(0)), ("p1", Some(1)), ("%byte", Some(1)), ("byte", Some(1)),
        ("4", None), ("%local", None)] {
        assert_eq!(standalone::parameter(&f, &names, selector), position, "{selector}");
    }
    Ok(())
}
