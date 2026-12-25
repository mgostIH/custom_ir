use ir_image::ImageBytes;
use super::*;

fn smt(
    guest: &Guest<'_, '_>,
    body: &ResolvedFunction,
    entry: Address,
    cfg: &SandboxConfig,
    reg: RegDesc,
    resolver: &mut impl CalleeResolver,
    supplied: bool,
) -> Value {
    if guest.x86() && status::may_be_undefined(&body.function, reg.id) {
        return json!({"register":reg.name, "verdict":{"kind":"Unknown", "reason":"output status bit may be undefined", "solver_calls":0}});
    }
    let mut observation = ConcretizeConfig {
        abi: Some((cfg, entry)),
        addr_bits: cfg.addr_bits,
        stop_at: cfg.stop_at,
        output_reg: reg.id,
        output_width: Some(reg.width),
        ..Default::default()
    };
    observation.limits.max_steps = observation.limits.max_steps.min(cfg.max_steps);
    // Keep witness replay on the checked executable. Only native bytes can
    // be lifted independently for symbolic evaluation, never supplied IR.
    let symbolic = if guest.x86() && !supplied {
        if let Err(reason) = status::check_reads(&body.function) {
            return json!({"register":reg.name, "verdict":{"kind":"Unknown", "reason":reason, "solver_calls":0}});
        }
        let mut proof = status::ProofStatus::default();
        let decoded = eval_lift::body(entry, guest.abi.pointer_width, false, |at| {
            let mut unit = guard_loader_bytes(guest.image, at, || guest.decode_machine(entry, at),
                |_, _| Err("unverified instruction bytes".into()))?;
            if let Some(unit) = &mut unit { proof.prepare(unit, at)?; }
            Ok(unit)
        });
        match decoded.and_then(|body| body.ok_or_else(|| "missing proof entry".into())) {
            Ok(body) => Some(body),
            Err(reason) => return json!({"register":reg.name, "verdict":{"kind":"Unknown", "reason":reason, "solver_calls":0}}),
        }
    } else { None };
    let solver_body = symbolic.as_ref().unwrap_or(body);
    let result = deobf::concretize_output(&solver_body.function, &solver_body.provenance, &observation);
    let mut witness = |inputs: &deobf::WitnessInputs, value: &Bits| {
        deobf::verify_witness(
            &body.function,
            &body.provenance,
            entry,
            cfg.clone(),
            resolver,
            &observation,
            (inputs, value),
        )?;
        Ok::<_, String>(json!({"inputs":registrations(guest, inputs, None), "value":bits_text(value)}))
    };
    let report = match result {
        ConcretizeVerdict::Unique { value, witness_inputs, solver_calls } => match witness(&witness_inputs, &value) {
            Ok(witness) => {
                json!({"kind":"Unique", "value":bits_text(&value), "witness":witness, "solver_calls":solver_calls})
            }
            Err(reason) => unknown_witness(&reason, solver_calls),
        },
        ConcretizeVerdict::Ambiguous { witness_a: (a, av), witness_b: (b, bv), solver_calls } => {
            match witness(&a, &av).and_then(|a| witness(&b, &bv).map(|b| (a, b))) {
                Ok((a, b)) => json!({"kind":"Ambiguous", "witness_a":a, "witness_b":b, "solver_calls":solver_calls}),
                Err(reason) => unknown_witness(&reason, solver_calls),
            }
        }
        ConcretizeVerdict::Unfeasible { solver_calls } => json!({"kind":"Unfeasible", "solver_calls":solver_calls}),
        ConcretizeVerdict::Unknown { reason, solver_calls } => {
            json!({"kind":"Unknown", "reason":reason, "solver_calls":solver_calls})
        }
    };
    json!({"register":reg.name, "verdict":report})
}

fn unknown_witness(reason: &str, solver_calls: usize) -> Value {
    json!({"kind":"Unknown", "reason":format!("witness replay failed: {reason}"), "solver_calls":solver_calls})
}

#[derive(Default)]
pub(super) struct RunOptions<'a> {
    pub(super) captured: Option<(&'a ir_index::trace::Snapshot, bool)>,
    pub(super) inline: Option<standalone_eval::ImageIr<'a>>,
}

pub(super) fn inline_memory(pair: &str) -> Result<(u64, &str, usize), String> {
    let (addr, hex) = pair.split_once('=').ok_or("--mem expects ADDR=HEX")?;
    let start = image_bytes::parse_address(addr).ok_or("--mem expects a hexadecimal guest address")?;
    let len = hex_size(hex, "--mem bytes")?;
    if len == 0 {
        return Err("--mem requires nonempty hex bytes".into());
    }
    Ok((start, hex, len))
}

pub(crate) fn inline_memory_size(pair: &str) -> Result<usize, String> {
    inline_memory(pair).map(|(_, _, len)| len)
}

fn map_analyst_memory(abi: &Abi<'_>, region: AnalystMemory) -> Result<MemoryRegion, String> {
    let len = region.bytes.len() as u64;
    let start = ir_index::GuestDataAddr::span(abi, region.start, len)?.get();
    start.checked_add(len).ok_or("--mem address range overflows")?;
    Ok(MemoryRegion { start, bytes: region.bytes, writable: true, name: ANALYST_MEM.into() })
}

impl ValidatedSingle {
    pub(crate) fn evaluate(self, image: &Image, index: Option<&mut WorkspaceSession>) -> Result<Value, String> {
        single_run(image, index, self, RunOptions::default())
    }
}

pub(super) fn single_run(
    image: &Image,
    mut index: Option<&mut WorkspaceSession>,
    ValidatedSingle { options: opts, memory }: ValidatedSingle,
    options: RunOptions<'_>,
) -> Result<Value, String> {
    let RunOptions { captured, inline } = options;
    if let Some(index) = &index {
        image.check_index(index.header())?;
    }
    let elf = cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let mut cfg = guest.config(opts.max_steps, opts.assume_default_mxcsr, opts.include_initial_data)?;
    let supplied_start = install_memory(&guest, &mut cfg, memory, captured.map(|(snapshot, _)| snapshot))?;
    let mut used = BTreeSet::new();
    apply_registers(&guest, &mut cfg, &opts, &mut used)?;
    let entry = if let Some((snapshot, explicit)) = captured {
        let raw = if matches!(image.bytes(), ImageBytes::Gba { .. }) {
            cfg.initial_regs.get(&arch_common::registers::gba::T).map_or(snapshot.entry, |t| (snapshot.entry & !1) | t.low_u64())
        } else {
            snapshot.entry
        };
        let entry = guest.captured_pc(raw)?;
        if explicit && guest.select(&opts.entry, index.as_deref_mut())? != entry {
            return Err("--entry does not match the captured snapshot entry".into());
        }
        entry
    } else {
        guest.select(&opts.entry, index.as_deref_mut())?
    };
    if captured.is_none()
        && supplied_start < cfg.regions.len()
        && let ImageBytes::N64(image) = image.bytes()
    {
        check_boot_code(image, entry, index.as_deref_mut(), &cfg.regions[supplied_start..])?;
    }
    configure_control(&guest, &mut cfg, &opts, entry, index)?;
    install_buffers(&guest, &mut cfg, &opts, &mut used)?;
    let inspections = opts
        .inspect_mem
        .iter()
        .map(|text| {
            let (reg, len) = inspect_spec(text)?;
            Ok((guest.register(reg)?, len))
        })
        .collect::<Result<Vec<_>, String>>()?;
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
    if let Some(error) = resolver.mapping_error.take() {
        return Err(error);
    }
    let checked = concretize.map(|reg| smt(&guest, &body, entry, &cfg, reg, &mut resolver, supplied));
    if let Some(error) = resolver.mapping_error {
        return Err(error);
    }
    Ok(render::single_report(
        &guest,
        &cfg,
        &run,
        render::SingleReport {
            entry,
            inspections,
            checked,
            inline: supplied,
            captured: captured.is_some(),
            include_initial_data: opts.include_initial_data,
            supplied_memory,
        },
    ))
}

fn install_memory(
    guest: &Guest<'_, '_>,
    cfg: &mut SandboxConfig,
    mappings: Vec<AnalystMemory>,
    captured: Option<&ir_index::trace::Snapshot>,
) -> Result<usize, String> {
    let supplied_start = if let Some(snapshot) = captured {
        prepare_capture(guest, cfg, snapshot)?
    } else {
        let first = cfg.regions.len();
        if !mappings.is_empty() {
            cfg.regions.reserve(mappings.len());
            for region in mappings {
                cfg.regions.push(map_analyst_memory(guest.abi, region)?);
            }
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
    if supplied_start < cfg.regions.len() {
        check_image_code(guest.image, &cfg.regions[supplied_start..])?;
    }
    Ok(supplied_start)
}

fn apply_registers(
    guest: &Guest<'_, '_>,
    cfg: &mut SandboxConfig,
    opts: &SingleOptions,
    used: &mut BTreeSet<RegId>,
) -> Result<(), String> {
    let mut rflags_seen = false;
    let mut rflags_entry: Option<&Literal> = None;
    let mut deferred_flags: Vec<(RegDesc, &Literal)> = Vec::new();
    for (name, value) in &opts.regs {
        if guest.x86() && name.eq_ignore_ascii_case("rflags") {
            if rflags_seen {
                return Err("duplicate --reg rflags".into());
            }
            rflags_seen = true;
            rflags_entry = Some(value);
            continue;
        }
        if guest.x86()
            && let Some(idx) = parse_ymm_index(name)
        {
            let lo = guest.register(&format!("xmm{idx}"))?;
            let hi = guest.register(&format!("ymm{idx}h"))?;
            bind(cfg, used, lo)?;
            bind(cfg, used, hi)?;
            let width = ir_core::ast::Width::new(256).expect("256-bit ymm");
            let bits = match value {
                Literal::Text(text) => Bits::parse(width, text)?,
                Literal::Number(word) => Bits::from_u64(width, *word),
            };
            let bytes = bits.to_le_bytes();
            let half = ir_core::ast::Width::new(128).expect("128-bit xmm/ymm half");
            let lo_bits = Bits::from_le_bytes(half, &bytes[..16]);
            let hi_bits = Bits::from_le_bytes(half, &bytes[16..32]);
            cfg.initial_regs.insert(lo.id, lo_bits);
            cfg.initial_regs.insert(hi.id, hi_bits);
            continue;
        }
        let reg = guest.register(name)?;
        if guest.x86() && arch_common::registers::x86::FLAGS.iter().any(|&(id, _)| id == reg.id) {
            deferred_flags.push((reg, value));
            continue;
        }
        bind(cfg, used, reg)?;
        let bits = match value {
            Literal::Text(text) => Bits::parse(reg.width, text)?,
            Literal::Number(word) => number(reg, *word)?,
        };
        cfg.initial_regs.insert(reg.id, bits);
    }
    if let Some(value) = rflags_entry {
        if let Some((flag_reg, _)) = deferred_flags.first() {
            return Err(format!("--reg rflags conflicts with explicit --reg {}", flag_reg.name));
        }
        let flags = match value {
            Literal::Text(text) => Bits::parse(ir_core::ast::Width::B64, text)?.low_u64(),
            Literal::Number(word) => *word,
        };
        if (flags & !0x0cd5) != 0x0202 {
            return Err(format!(
                "unsupported RFLAGS value {flags:#x}: expected (flags & !0x0cd5) == 0x0202 (only CF/PF/AF/ZF/SF/DF/OF may vary; reserved bit 1 and IF=0x200 must match)"
            ));
        }
        for (flag_id, bit) in arch_common::registers::x86::FLAGS {
            if !used.insert(flag_id) {
                let flag_name = guest.reg_name(flag_id)?;
                return Err(format!("--reg rflags conflicts with explicit --reg {flag_name}"));
            }
            cfg.initial_regs.insert(flag_id, Bits::from_u64(ir_core::ast::Width::B1, (flags >> bit) & 1));
        }
    } else {
        for (reg, value) in deferred_flags {
            bind(cfg, used, reg)?;
            let bits = match value {
                Literal::Text(text) => Bits::parse(reg.width, text)?,
                Literal::Number(word) => number(reg, *word)?,
            };
            cfg.initial_regs.insert(reg.id, bits);
        }
    }
    Ok(())
}

fn parse_ymm_index(name: &str) -> Option<u8> {
    let lower = name.to_ascii_lowercase();
    let lower = lower.strip_prefix('$').unwrap_or(&lower);
    let rest = lower.strip_prefix("ymm")?;
    if rest.is_empty() || rest.ends_with('h') || !rest.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    if rest.len() > 1 && rest.starts_with('0') {
        return None;
    }
    let idx: u8 = rest.parse().ok()?;
    (idx < 16).then_some(idx)
}

fn configure_control(
    guest: &Guest<'_, '_>,
    cfg: &mut SandboxConfig,
    opts: &SingleOptions,
    entry: Address,
    mut index: Option<&mut WorkspaceSession>,
) -> Result<(), String> {
    if let Some(stop) = &opts.stop_at {
        let (pc, context) = coordinate(stop)?;
        // An untagged cartridge stop PC uses the entry's instruction mode.
        cfg.stop_at = Some(if matches!(guest.image.bytes(), ImageBytes::Gba { .. }) && pc & 1 == 0 && context.is_none() {
            let raw = if entry.context == arch_common::registers::gba::THUMB { pc | 1 } else { pc };
            guest.code_pc(raw, None)?
        } else {
            guest.code_pc(pc, context)?
        });
    }
    if let Some(alloc) = &opts.alloc {
        let alloc = guest.select(alloc, index.as_deref_mut())?;
        let free = opts.free.as_ref().map(|free| guest.select(free, index)).transpose()?;
        cfg.allocator = Some(BumpAllocatorConfig {
            alloc_entries: vec![alloc],
            free_entries: free.into_iter().collect(),
            size_arg_reg: guest.abi.args[0],
            result_reg: guest.abi.results[0],
            heap_base: if cfg.addr_bits == 64 && !cfg.sign_extended_pointers { 0x7100_0000_0000 } else { 0x7100_0000 },
            heap_size: 1 << 20,
        });
    }
    Ok(())
}

fn install_buffers(
    guest: &Guest<'_, '_>,
    cfg: &mut SandboxConfig,
    opts: &SingleOptions,
    used: &mut BTreeSet<RegId>,
) -> Result<(), String> {
    for (name, buffer) in &opts.buffers {
        let reg = guest.register(name)?;
        bind(cfg, used, reg)?;
        if !guest.abi.args.contains(&reg.id) {
            return Err(format!("{} is not an ABI integer argument register", reg.name));
        }
        cfg.buffers.push((reg.id, buffer.spec(reg.name)?));
    }
    cfg.buffers.sort_unstable_by_key(|(reg, _)| *reg);
    Ok(())
}

fn bind(cfg: &SandboxConfig, used: &mut BTreeSet<RegId>, reg: RegDesc) -> Result<(), String> {
    if reg.id == cfg.sp_reg || Some(reg.id) == cfg.link_reg || Some(reg.id) == cfg.pc_reg || !used.insert(reg.id) {
        return Err(format!("conflicting or reserved input register {}", reg.name));
    }
    Ok(())
}

pub(super) fn number(reg: RegDesc, word: u64) -> Result<Bits, String> {
    if word.checked_shr(u32::from(reg.width.bits())).is_some_and(|high| high != 0) {
        return Err(format!("value {word:#x} does not fit {} ({})", reg.name, reg.width));
    }
    Ok(Bits::from_u64(reg.width, word))
}
