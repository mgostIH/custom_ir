use super::*;

use ir_core::{ast::{Function, Op, Width}, text::Names};
use serde::de::value::{BorrowedStrDeserializer, Error as DeError};

use crate::{learn::wire::Abi as GuestAbi, standalone};

fn register(name: &str, abi: Option<GuestAbi>) -> Result<RegId, String> {
    if let Some(reg) = abi.and_then(|abi| crate::find_lifter_register(abi.lifter(), name, true)) {
        return Ok(reg.id);
    }
    name.strip_prefix('r').unwrap_or(name).parse().map(RegId).map_err(|_| {
        if abi.is_some() { format!("unknown register {name:?}") }
        else { format!("register {name:?} needs a numeric ID or --abi") }
    })
}

pub(super) struct ImageIr<'a> {
    text: &'a str,
    inputs: BTreeMap<u32, Literal>,
}

pub(super) fn image_eval(image: &Image, text: &str, inputs: BTreeMap<u32, Literal>, opts: SingleOptions) -> Result<Value, String> {
    let opts = opts.validate()?;
    if inputs.len() > MAX_REGS { return Err(format!("too many read_input bindings; supply at most {MAX_REGS} root inputs")); }
    single_run(image, None, opts, RunOptions { inline: Some(ImageIr { text, inputs }), ..Default::default() })
}

impl<'a> ImageIr<'a> {
    pub(super) fn into_sdk_args(self) -> Result<(&'a str, BTreeMap<u32, Bits>), String> {
        let widths = ir_sdk::eval::image_ir_input_widths(self.text).map_err(|e| e.to_string())?;
        let mut inputs = BTreeMap::new();
        for (id, value) in self.inputs {
            value.validate()?;
            let width = *widths.get(&id).ok_or_else(|| format!("unknown root input {id}"))?;
            inputs.insert(id, Bits::parse(width, &value.into_spelling())?);
        }
        Ok((self.text, inputs))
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
    let ValidatedSingle { options: opts, .. } = opts.validate()?;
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
    let mut buffers_config = Vec::new();
    let mut seen_buf = BTreeSet::new();
    let mut pointer_width = None;
    for (key, buf) in &opts.buffers {
        let id = register(key, abi)?;
        if initial_regs.contains_key(&id) || !seen_buf.insert(id) {
            return Err(format!("duplicate register binding {key:?}"));
        }
        if let Some(width) = widths.get(&id).copied().or_else(|| desc(id).map(|r| r.width)) {
            if !matches!(width.bits(), 32 | 64) {
                return Err(format!("buffer {key} requires a 32- or 64-bit pointer register"));
            }
            if pointer_width.replace(width).is_some_and(|prior| prior != width) {
                return Err("standalone buffers must use a common pointer width".into());
            }
        }
        let spec = buf.spec(key)?;
        buffers_config.push(ir_sdk::eval::EvalBufferSpec {
            reg: id,
            name: spec.name,
            initial_bytes: spec.initial_bytes,
            size: spec.size,
            uninitialized: spec.uninitialized,
        });
    }
    let inspections = opts
        .inspect_mem
        .iter()
        .map(|text| {
            let (key, len) = inspect_spec(text)?;
            let id = register(key, abi)?;
            Ok::<_, String>((id, spelling(id), len))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let addr_bits = pointer_width
        .or_else(|| abi.map(|a| a.frame().pointer_width))
        .unwrap_or(Width::B64)
        .bits();
    let arg_texts: Vec<String> = arguments.iter().map(bits_text).collect();
    let run = ir_sdk::eval::eval_ir_with_options(
        f,
        ir_sdk::eval::StandaloneIrEvalRequest {
            arguments,
            registers: initial_regs,
            buffers: buffers_config,
            inspect_mem: inspections,
            addr_bits,
            abi_label: abi.map_or_else(|| "none".to_owned(), |a| a.frame().name.to_owned()),
            max_steps: opts.max_steps,
        },
    )
    .map_err(|e| e.to_string())?;
    let regs = |map: &BTreeMap<RegId, Bits>| {
        map.iter()
            .map(|(&id, bits)| (spelling(id), bits_text(bits)))
            .collect::<BTreeMap<_, _>>()
    };
    let inspected = render::render_inspected(&run.inspected_memory);
    Ok(json!({
        "source": standalone::SOURCE,
        "function": f.name,
        "contracts": {
            "source": standalone::SOURCE,
            "register_abi": abi.map(|a| a.frame().name),
            "address_bits": run.contract.addr_bits,
            "max_steps": run.contract.max_steps,
            "external_callees": false,
        },
        "inputs": {
            "arguments": arg_texts,
            "registers": regs(&run.initial_regs),
        },
        "steps": run.steps,
        "verdict": declared_verdict(&run.stop.to_verdict()),
        "return_values": run.return_values.iter().map(bits_text).collect::<Vec<_>>(),
        "final_regs": regs(&run.registers),
        "buffers": render::render_buffers(&run.buffers),
        "inspected_memory": inspected,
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
