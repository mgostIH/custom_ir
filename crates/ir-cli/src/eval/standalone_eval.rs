use ir_image::ImageBytes;
use super::*;

use ir_core::{ast::{Function, Op, Width}, provenance::{Bundle, Provenance, SourceInst}, text::Names};
use serde::de::value::{BorrowedStrDeserializer, Error as DeError};

use crate::{format::TextFormat, learn::wire::Abi as GuestAbi, standalone};

fn register(name: &str, abi: Option<GuestAbi>) -> Result<RegId, String> {
    if let Some(reg) = abi.and_then(|abi| crate::find_lifter_register(abi.lifter(), name, true)) {
        return Ok(reg.id);
    }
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
    #[serde(default)]
    assume_default_mxcsr: bool,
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
        let Self { ir, entry, inputs, include_initial_data, assume_default_mxcsr, abi, args, regs, buffers, inspect_mem, max_steps, format } = self;
        if let Some(entry) = entry {
            if abi.is_some() || !args.is_empty() { return Err("image-backed IR takes architectural inputs only".into()); }
            let image = image.ok_or("no guest image was bound at MCP startup")?;
            return image_eval(image, &ir, inputs, SingleOptions { entry, regs, buffers, inspect_mem, max_steps,
                memory: Vec::new(), alloc: None, free: None,
                assume_default_mxcsr, stop_at: None, smt_concretize: None, include_initial_data }).map(|v| (v, format));
        }
        if !inputs.is_empty() || include_initial_data || assume_default_mxcsr {
            return Err("inputs, include_initial_data and assume_default_mxcsr require entry".into());
        }
        let input = standalone::inline(&ir)?;
        evaluate(&input, abi, &args, SingleOptions { entry: Literal::Number(0), regs, buffers, inspect_mem,
            memory: Vec::new(), alloc: None, free: None,
            max_steps, assume_default_mxcsr: false, stop_at: None, smt_concretize: None, include_initial_data: false })
            .map(|report| (report, format))
    }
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

impl ImageIr<'_> {
    pub(super) fn prepare(
        self,
        guest: &Guest<'_, '_>,
        entry: Address,
        cfg: &mut SandboxConfig,
    ) -> Result<ir_sdk::eval::ImageIrInput, String> {
        let (function, _) = standalone::inline_structure(self.text)?;
        if !function.params.is_empty() || !function.returns.is_empty() {
            return Err("image-backed replay requires a machine L1 signature with no parameters or return values; use standalone --ir for SSA arguments".into());
        }
        let mut widths = BTreeMap::new();
        for inst in function.blocks.iter().flat_map(|b| &b.insts) {
            if let Op::ReadReg(id, width) | Op::WriteReg(id, width) = inst.op
                && guest.lifter.register(id).is_none_or(|reg| reg.width != width)
            {
                return Err(format!("invalid machine register {} or width", id.0));
            }
            if let Op::ReadInput(id, width) = inst.op
                && widths.insert(id, width).is_some_and(|w| w != width)
            {
                return Err(format!("conflicting widths for input {id}"));
            }
        }
        let mut inputs = BTreeMap::new();
        for (id, value) in self.inputs {
            value.validate()?;
            let width = *widths.get(&id).ok_or_else(|| format!("unknown root input {id}"))?;
            inputs.insert(id, Bits::parse(width, &value.into_spelling())?);
        }
        let provenance = replay_provenance(self.text, &function, guest, entry)?;
        // Re-establish use obligations before accepting any imported observer.
        let mut root = Lifted::new(function, provenance, 0);
        let layout = cfg.replay.as_ref().ok_or("missing image replay layout")?;
        if guest.x86() {
            status::guard(&mut root)?;
        }
        eval_lift::preserve_uses(&mut root, layout.opaque_widths())?;
        ir_core::verify::verify_with_layout(&root.function, layout)?;
        Ok(ir_sdk::eval::ImageIrInput {
            body: ir_eval::sandbox::ResolvedFunction {
                function: root.function.into(),
                provenance: root.provenance.into(),
            },
            inputs,
        })
    }
}

fn valid_address(guest: &Guest<'_, '_>, at: Address) -> bool {
    let pointer = if matches!(guest.image.bytes(), ImageBytes::Gba { .. }) { interwork_return(at) } else { Some(at.pc) };
    pointer.and_then(|v| guest.abi.code_pointer.decode(v)) == Some(at)
}

// A jump through a register may be constant only in its predecessor's
// context. Rediscover once from the machine entry, without supplied IR.
fn resolved_tails(guest: &Guest<'_, '_>, entry: Address, spans: &[(u64,&[u8])]) -> Result<BTreeSet<(Address,Address)>,String> {
    use ir_analysis::discover::{Limits, Tails, discover_scoped};
    let starts = |at| match guest.image.bytes() {
        ImageBytes::Elf(image) => executable::elf_start(image, at),
        ImageBytes::Pe(image) => image.roots.contains(&at),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => false,
    };
    let found = discover_scoped(&[entry], guest.abi, spans, Limits { max_functions: 1, ..Limits::default() },
        |root, at| {
            if root != entry { return Ok(None); }
            guard_loader_bytes(guest.image, at, || guest.decode_machine(root, at), |_, _| Ok(None))
        }, None, Tails { starts: &starts, ..Tails::REFUSED })?;
    let body = found.function(&entry).ok_or("missing machine entry")?;
    let sources = found.source(&entry).ok_or("missing machine provenance")?;
    Ok(body.blocks.iter().enumerate().filter_map(|(i,b)| {
        let dest = ir_analysis::extract::destination(&b.term)?;
        let at = sources.get(&IrSite::Term(BlockId(i as u32)))?.first()?.address;
        Some((at,dest))
    }).collect())
}

fn tail_bundle(guest: &Guest<'_, '_>, mut unit: Lifted, at: Address, term: &Term, image: &ir_passes::ReadOnlyImage<'_>,
    resolved: impl Fn(Address) -> bool)
    -> Result<ir_core::provenance::Bundle, String>
{
    use ir_core::ast::Operand;
    let invalid = "call-site PC is neither a machine call nor a matching tail jump";
    let dest = ir_analysis::extract::destination(term)
        .filter(|&dest| unit.exits.is_jump() && valid_address(guest, dest)).ok_or(invalid)?;
    // Prune constant branches and resolve local targets on the decoded
    // window, never on supplied IR. Only surviving exits can justify a tail.
    let input = ir_passes::VerifiedBody::canonical(unit.function, unit.provenance)?;
    (unit.function, unit.provenance) = ir_passes::canonicalize(input, image)?.transformed.body.into_parts();
    let matches = |operand: &Operand, expected: u64| match operand {
        Operand::Imm(bits) => bits.low_u64() == expected,
        Operand::Value(_) => resolved(dest),
    };
    // The branch PC can differ from the source of a delay-slot guard.
    // Take the evidence from the matching exit, not the entry block.
    unit.function.blocks.iter().enumerate().find_map(|(i, block)| {
        let Term::IndirectJump { context, target } = &block.term else { return None };
        if !matches(context, dest.context.0.into()) || !matches(target, dest.pc) { return None; }
        unit.provenance.get(&IrSite::Term(BlockId(i as u32)))
            .filter(|bundle| bundle.first().is_some_and(|s| s.address == at)).cloned()
    }).ok_or_else(|| invalid.into())
}

fn replay_provenance(text: &str, function: &Function, guest: &Guest<'_, '_>, entry: Address)
    -> Result<Provenance, String>
{
    let mut provenance = Provenance::new();
    let spans = std::cell::LazyCell::new(|| concrete_readonly(guest.image));
    let image = std::cell::LazyCell::new(|| ir_passes::ReadOnlyImage::new(&spans));
    let tails = std::cell::LazyCell::new(|| resolved_tails(guest, entry, &spans));
    for line in text.lines() {
        if let Some((site, point)) = diagnostic_source(guest, function, line)? {
            if provenance.insert(site, [point].into()).is_some() {
                return Err("duplicate diagnostic site".into());
            }
            continue;
        }
        let Some(line) = line.strip_prefix("// call-site bb") else { continue };
        let (index, pc) = line.split_once(" 0x").ok_or("invalid call-site metadata")?;
        let block = BlockId(index.parse().map_err(|_| "invalid call-site block")?);
        let at = provenance_address(guest, pc)?;
        let Some(term @ Term::Call { continuation, .. }) = function.blocks.get(block.0 as usize).map(|b| &b.term)
            else { return Err("invalid call-site block".into()) };
        if provenance.contains_key(&IrSite::Term(block)) { return Err("duplicate call-site block".into()); }
        let unit = guard_loader_bytes(guest.image, at, || guest.decode_machine(entry, at),
            |_, _| Err("call-site overlaps unverified loader bytes".into()))?.ok_or("unavailable call site")?;
        let bundle = if let Some((site, resume)) = unit.exits.call_site() {
            let parts = call_fallthrough(&unit, site, at, resume, matches!(guest.image.bytes(), ImageBytes::N64(_)))?;
            // Metadata describes the taken exit even for a statically
            // false conditional link. Check its original terminator survives.
            if unit.function.blocks.len() > 1 {
                let input = ir_passes::VerifiedBody::canonical(unit.function, unit.provenance)?;
                let view = ir_passes::canonicalize(input, image.as_ref().map_err(Clone::clone)?)?;
                if !view.terminators.contains(&site) { return Err("infeasible machine call exit".into()); }
            }
            parts
        } else {
            // Discovery links an eligible jump as a call and a synthetic
            // empty return with identical source. Reconstruct only that pair.
            let next = &function.blocks[continuation.block.0 as usize];
            let bundle = tail_bundle(guest, unit, at, term, image.as_ref().map_err(Clone::clone)?,
                |dest| tails.as_ref().is_ok_and(|set| set.contains(&(at,dest))))?;
            if !next.params.is_empty() || !next.insts.is_empty() || !matches!(&next.term, Term::Return(v) if v.is_empty())
            {
                return Err("call-site PC is neither a machine call nor a matching tail jump".into());
            }
            if provenance.insert(IrSite::Term(continuation.block), bundle.clone()).is_some_and(|prior| prior != bundle) {
                return Err("ambiguous tail continuation".into());
            }
            bundle
        };
        provenance.insert(IrSite::Term(block), bundle);
    }
    if function.blocks.iter().enumerate().any(|(i, b)| matches!(b.term, Term::Call { .. })
        && !provenance.contains_key(&IrSite::Term(BlockId(i as u32))))
    {
        return Err("missing call-site metadata; preserve the // call-site comments in exported machine IR".into());
    }
    Ok(provenance)
}

fn provenance_address(guest: &Guest<'_, '_>, text: &str) -> Result<Address, String> {
    let (pc, context) = text.split_once("/ctx").ok_or("missing site context")?;
    let at = Address {
        pc: u64::from_str_radix(pc, 16).map_err(|_| "invalid site PC")?,
        context: ir_core::ast::ContextId(context.parse().map_err(|_| "invalid site context")?),
    };
    if !valid_address(guest, at) {
        return Err("invalid site PC/context".into());
    }
    Ok(at)
}

fn diagnostic_source(guest: &Guest<'_, '_>, function: &Function, line: &str)
    -> Result<Option<(IrSite, SourceInst)>, String>
{
    let Some((kind, metadata)) = line.strip_prefix("// ").and_then(|s| s.split_once("-site bb")) else {
        return Ok(None);
    };
    if !matches!(kind, "mem" | "input" | "fp" | "device" | "barrier" | "trap" | "reg" | "havoc" | "indirect" | "branch" | "return" | "observe") {
        return Ok(None);
    }
    let (location, pc) = metadata.split_once(" 0x").ok_or("invalid diagnostic site metadata")?;
    let (block, index) = location.split_once(':').map_or((location, None), |(b, n)| (b, Some(n)));
    let block = BlockId(block.parse().map_err(|_| "invalid diagnostic site block")?);
    let body = function.blocks.get(block.0 as usize).ok_or("missing diagnostic site block")?;
    let site = if let Some(index) = index {
        let index = index.parse::<usize>().map_err(|_| "invalid diagnostic site index")?;
        let op = &body.insts.get(index).ok_or("missing diagnostic site instruction")?.op;
        if crate::emit::diagnostic_kind(op) != Some(kind) {
            return Err("diagnostic site does not match the operation".into());
        }
        IrSite::Inst(block, index)
    } else if crate::emit::diagnostic_term(&body.term) == Some(kind) {
        IrSite::Term(block)
    } else {
        return Err("invalid diagnostic terminator site".into());
    };
    // These comments provide attribution, not machine bytes or transfer authority.
    let point = SourceInst { address: provenance_address(guest, pc)?, bytes: Box::default() };
    Ok(Some((site, point)))
}

fn call_fallthrough(unit: &Lifted, site: BlockId, at: Address, resume: Address, delay_slot: bool)
    -> Result<Bundle, String>
{
    let bundle = unit.provenance.get(&IrSite::Term(site)).ok_or("missing machine call provenance")?;
    // Delayed transfers label slot effects separately. Include the slot in
    // the fallthrough witness, just as a paired instruction includes both parts.
    let parts = if delay_slot {
        let [branch] = bundle.as_ref() else { return Err("invalid delayed call bundle".into()) };
        let slot = at.pc.checked_add(4).ok_or("call-site offset overflows")?;
        let point = unit.provenance.values().flat_map(|b| b.iter())
            .find(|s| s.address == Address { pc: slot, ..at }).ok_or("missing decoded delay slot")?;
        [branch.clone(), point.clone()].into()
    } else {
        bundle.clone()
    };
    let end = parts.iter().try_fold(at, |pc, source| {
        if pc != source.address || source.bytes.is_empty() {
            return None;
        }
        Some(Address { pc: pc.pc.checked_add(source.bytes.len() as u64)?, ..pc })
    });
    if resume.context != at.context || at.pc.checked_add(unit.len as u64) != Some(resume.pc) || end != Some(resume) {
        return Err("call-site fallthrough differs from decoded resume".into());
    }
    Ok(parts)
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
