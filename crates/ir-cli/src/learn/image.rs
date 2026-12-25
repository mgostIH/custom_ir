//! Bind a learn contract to one image and lift only its admitted bodies.
use ir_image::ImageBytes;
use super::*;
use crate::{eval::{self, Guest, Literal}, eval_lift, image_bytes::{self, Image, Options}};
use ir_analysis::discover::{self, EdgeEvidence, Limits, Tails};
use ir_passes::ReadOnlyImage;

pub(super) fn load(path: &Path, options: &[OsString], c: &mut Contract) -> Result<(Program, Setup, &'static str), String> {
    let mut args = crate::strings(options.to_vec())?.into_iter().peekable();
    let mut seen = BTreeSet::new();
    let mut image = Options::matched_cartridge_only();
    let (mut rom, mut project) = (None, None);
    let (mut mxcsr, mut initial_data) = (false, false);
    let mut format = "text";
    while let Some(flag) = args.next() {
        if !seen.insert(flag.clone()) { return Err(format!("repeated {flag}")); }
        if flag != "--n64" && image.take(&flag, &mut args)? { continue; }
        let mut value = || image_bytes::value(&flag, &mut args);
        match flag.as_str() {
            "--n64" => rom = Some(value()?),
            "--project" => project = Some(value()?),
            "--assume-default-mxcsr" => mxcsr = true,
            "--include-initial-data" => initial_data = true,
            "--format" => format = match value()?.as_str() {
                "text" => "text", "json" => "json", _ => return Err("expected --format text or json".into()),
            },
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        }
    }
    if let Some(dir) = project {
        if image.is_set() || mxcsr || initial_data || !c.handlers.is_empty() || !c.bodies.is_empty() || c.entry.is_some() {
            return Err("--project requires an N64 table contract; omit entry, handlers, bodies, other images, --base, --assume-default-mxcsr and --include-initial-data".into());
        }
        let mut setup = Setup::default();
        bind_coordinates(c, &arch_common::abi::O32, &mut setup)?;
        let (Some(rom), Some(table)) = (rom, &c.table) else {
            return Err("--project requires --n64 ROM and a table with address and count in MACHINE.json".into());
        };
        if !c.big_endian { return Err("N64 project table requires \"big_endian\": true in MACHINE.json".into()); }
        if c.abi.is_some_and(|abi| abi != wire::Abi::O32) { return Err("ROM table requires o32 ABI".into()); }
        c.abi = Some(wire::Abi::O32);
        let program = crate::n64::learning::load(Path::new(&rom), Path::new(&dir), table, &c.assume_disjoint)?;
        setup.lifted = true;
        setup.targets.extend(program.bodies.keys().map(|&pc| (Address { pc, context: arch_common::registers::mips::MIPS }, pc)));
        return Ok((program, setup, format));
    }
    if let Some(rom) = rom {
        image.take("--n64", &mut std::iter::once(rom).peekable())?;
    }
    let Some(image) = image.load()? else {
        if mxcsr || initial_data || c.table.is_some() {
            return Err("table, --assume-default-mxcsr and --include-initial-data require an image; use --elf, --pe, --real or --n64".into());
        }
        let mut p = Program { handlers: c.handlers.clone(), ..Program::default() };
        for (&pc, file) in &c.bodies {
            let file = path.parent().unwrap_or(Path::new(".")).join(file);
            let (f, _) = crate::standalone::load(&file)?;
            p.bodies.insert(pc, f);
        }
        return Ok((p, Setup::default(), format));
    };
    let (p, setup) = lift(&image, c, mxcsr, initial_data)?;
    Ok((p, setup, format))
}

pub(super) fn abi(image: &Image) -> wire::Abi {
    match image.bytes() {
        ImageBytes::Elf(_) => wire::Abi::Sysv,
        ImageBytes::Pe(_) => wire::Abi::Win64,
        ImageBytes::Gba { .. } => wire::Abi::Aapcs,
        ImageBytes::N64(_) => wire::Abi::O32,
    }
}

fn guarded_decode(image: &Image, at: Address, decode: impl FnOnce() -> Result<Option<arch_common::Lifted>, String>)
    -> Result<Option<arch_common::Lifted>, String> {
    eval::guard_loader_bytes(image, at, decode, |bundle, len| Ok(Some(eval::unverified_instruction(bundle, len))))
}

// Only explicit image coordinates are literals. Relative cells use the actual
// architectural register contents, and IR-only contracts have no guest image.
fn bind_coordinates(c: &mut Contract, abi: &arch_common::Abi<'_>, setup: &mut Setup) -> Result<(), String> {
    for raw in std::mem::take(&mut c.assume_disjoint) {
        let at = ir_index::GuestCodePc::resolve(abi, ir_index::overlay::PcSelector { pc: raw, context: None })?.address();
        let dest = key(c.abi, at);
        c.assume_disjoint.insert(dest);
        setup.targets.insert(at, dest);
    }
    let bind = |addr: &mut u64, bits: u16| -> Result<(), String> {
        *addr = ir_index::GuestDataAddr::span(abi, *addr, u64::from(bits).div_ceil(8))?.get();
        Ok(())
    };
    for cell in c.state.iter_mut().chain(c.states.iter_mut().flatten()).chain(c.observe.iter_mut().flatten()) {
        if let Some(addr) = &mut cell.address { bind(addr, cell.width)?; }
    }
    for input in &mut c.inputs {
        if let Some(addr) = &mut input.address { bind(addr, input.width)?; }
    }
    for reset in &mut c.memory { bind(&mut reset.address, reset.width)?; }
    if let Some(table) = &mut c.table { table.address = ir_index::GuestDataAddr::resolve(abi, table.address)?.get(); }
    Ok(())
}

pub(super) fn lift(image: &Image, c: &mut Contract, mxcsr: bool, initial_data: bool) -> Result<(Program, Setup), String> {
    if !c.bodies.is_empty() || c.table.is_some() && !c.handlers.is_empty() {
        return Err("image contracts use entry, handlers or table, not bodies or both handlers and table".into());
    }
    let abi = abi(image);
    if c.abi.is_some_and(|declared| declared != abi) { return Err(format!("image requires ABI {}", abi.frame().name)); }
    c.abi = Some(abi);
    c.big_endian |= abi == wire::Abi::O32;
    let sentinel_mapped = match image.bytes() {
        ImageBytes::Elf(exe) => exe.bytes(STACK_RETURN).is_some(),
        ImageBytes::Pe(exe) => exe.byte_span(STACK_RETURN).is_some(),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => false,
    };
    if sentinel_mapped { return Err("stack return sentinel overlaps the mapped image".into()); }
    let sentinel_import = match image.bytes() {
        ImageBytes::Elf(exe) => exe.imports.contains_key(&STACK_RETURN),
        ImageBytes::Pe(exe) => exe.imports.contains_key(&STACK_RETURN),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => false,
    };
    if sentinel_import { return Err("stack return sentinel overlaps a loader-bound import".into()); }
    let elf = eval::cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let mut config = guest.config(10_000, mxcsr, initial_data)?;
    if let Some(reg) = config.mxcsr_reg.filter(|_| mxcsr) {
        // The strict lift still checks the effects of a nondefault explicit binding.
        config.initial_regs.insert(reg, Bits::from_u64(Width::B32, 0x1f80));
    }
    let mut p = Program::default();
    let mut setup = Setup {
        layout: matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_)).then_some(&*crate::eval_status::X86_LAYOUT),
        registers: config.initial_regs.into_iter().map(|(reg, bits)| (reg, bits.low_u64())).collect(),
        lifted: true, ..Default::default()
    };
    for region in config.regions {
        let spans = if region.writable { &mut setup.initial_data } else { &mut p.immutable };
        spans.push((region.start, region.bytes));
    }
    bind_coordinates(c, guest.abi, &mut setup)?;
    if let (ImageBytes::N64(image), Some(table)) = (image.bytes(), &mut c.table) {
        if !(1..=64).contains(&table.count) { return Err("action table count outside 1..64".into()); }
        // The declared table admits only those bytes of the boot payload, not the
        // rest of its initially writable storage.
        if !initial_data {
            let end = table.address.checked_add(4 * table.count as u64).ok_or("table wraps")?;
            let bytes = image.payload_slice(table.address..end).ok_or("action table outside boot payload")?;
            p.immutable.push((table.address, bytes.to_vec()));
        }
    }
    let spans: Vec<_> = p.immutable.iter().map(|(addr, data)| (*addr, data.as_slice())).collect();
    let memory = ReadOnlyImage::new(&spans)?;
    let select = |word| guest.select(&Literal::Text(format!("{word:#x}")), None);
    let endian = if c.big_endian { Endian::Big } else { Endian::Little };
    let handlers = if let Some(table) = &c.table {
        if !(1..=64).contains(&table.count) { return Err("action table count outside 1..64".into()); }
        // O32 stores code pointers as 32-bit words even though the lift uses 64-bit registers.
        let width = if abi == wire::Abi::O32 { Width::B32 } else { guest.abi.pointer_width };
        let word = width.bits() / 8;
        let access = Access { width, endian, align: word };
        (0..table.count).map(|i| {
            let at = table.address.checked_add(u64::from(word) * i as u64).ok_or("table wraps")?;
            let value = memory.read(at, access).ok_or_else(|| format!("table word at {at:#x} is not immutable or aligned"))?;
            ir_index::GuestCodePc::resolve(guest.abi, ir_index::overlay::PcSelector { pc: value.low_u64(), context: None })
                .map(ir_index::GuestCodePc::address).map_err(|_| format!("invalid code pointer in table at {at:#x}"))
        }).collect::<Result<Vec<_>, String>>()?
    } else {
        c.handlers.iter().copied().map(select).collect::<Result<_, _>>()?
    };
    let explicit_entry = c.entry.as_ref().map(|value| {
        if let Ok(word) = value.address() { return select(word); }
        let value = match value {
            wire::Entry::Address(n) => Literal::Text(format!("{n:#x}")),
            wire::Entry::Text(s) => Literal::Text(s.clone()),
        };
        guest.select(&value, None)
    }).transpose()?;
    let dispatcher = explicit_entry.or_else(|| match handlers.as_slice() {
        [only] if c.table.is_none() => Some(*only),
        _ => None,
    });
    p.handlers = handlers.iter().map(|&at| key(c.abi, at)).collect();
    let mut tails = BTreeSet::new();
    if explicit_entry.is_some() { tails.extend(handlers.iter().copied()); }
    if let Some(entry) = dispatcher.filter(|_| tails.is_empty()) {
        // Static discovery proposes addresses only. The strict one-tick projection
        // must independently establish coverage of every feasible actual transfer.
        let mut resolver = ir_sat::resolve::PathSatResolver::default().with_discovery_projection();
        let x86 = ir_image::elf::analysis_lifter(mxcsr);
        let discovered = discover::discover_scoped(&[entry], guest.abi, &spans,
            Limits { max_functions: 1, max_indirect_targets: 64, ..Limits::default() },
            |root, at| guarded_decode(image, at, || match image.bytes() {
                // Candidate discovery may follow a table outside the dispatcher's symbol extent.
                // The execution lift below still scopes each admitted body independently.
                ImageBytes::Elf(image) => image.decode(at, None, &x86),
                ImageBytes::Pe(image) => image.decode(at, None, &x86),
                ImageBytes::Gba { .. } | ImageBytes::N64(_) => guest.decode_machine(root, at),
            }), Some(&mut resolver), Tails::REFUSED)?;
        tails.extend(discovered.indirect_jumps(entry).iter().filter_map(|j| j.exhaustive_targets.as_ref()).flatten().copied());
        tails.extend(discovered.edges().iter().filter(|edge| {
            matches!(edge.evidence, EdgeEvidence::RomStatic { .. } | EdgeEvidence::SatExhaustive)
        }).map(|edge| edge.target));
    }
    setup.entry = explicit_entry.map(|a| key(c.abi, a));
    setup.tails = tails.iter().map(|&a| (a, key(c.abi, a))).collect();
    let required: BTreeSet<_> = handlers.into_iter().chain(explicit_entry).chain(tails).collect();
    let mut pending: Vec<_> = required.iter().copied().collect();
    let mut seen = BTreeSet::new();
    let mut decoded = BTreeMap::<u64, usize>::new();
    while let Some(root) = pending.pop() {
        if !seen.insert(root) { continue; }
        if seen.len() > 128 { return Err(format!("learn transitive body budget (128) exhausted at {:#x}; narrow the handler set", root.pc)); }
        let Some(body) = eval_lift::body(root, guest.abi.pointer_width, setup.layout.is_some(), |at| {
            let unit = guarded_decode(image, at, || guest.decode(root, at))?;
            if matches!(image.bytes(), ImageBytes::N64(_)) && let Some(unit) = &unit {
                for pc in [at.pc, u64::from(at.pc as u32)] {
                    let len = decoded.entry(pc).or_default();
                    *len = (*len).max(unit.len);
                }
            }
            Ok(unit)
        })? else {
            if required.contains(&root) { return Err(format!("no admitted body at {:#x}", root.pc)); }
            continue;
        };
        let f = std::sync::Arc::unwrap_or_clone(body.function);
        let pc = key(c.abi, root);
        for (n, b) in f.blocks.iter().enumerate() {
            if let Term::Call { context, target, .. } = &b.term {
                if matches!(abi, wire::Abi::Sysv | wire::Abi::Win64) {
                    let at = BlockId(n as u32);
                    let source = body.provenance.get(&Site::Term(at)).and_then(|b| b.last())
                        .filter(|s| !s.bytes.is_empty()).ok_or("stack call requires continuation PC provenance")?;
                    let resume = source.address.pc.checked_add(source.bytes.len() as u64).ok_or("call continuation PC wraps")?;
                    setup.continuations.insert((pc, at), resume);
                }
                if let Some(at) = direct_target(context, target).map(|a| call_address(c.abi, a)) {
                    let dest = key(c.abi, at);
                    if !c.assume_disjoint.contains(&dest) { pending.push(at); }
                }
            }
        }
        setup.targets.insert(root, pc);
        if p.bodies.insert(pc, f).is_some() { return Err(format!("ambiguous code context at {pc:#x}")); }
    }
    // Keep write protection separate from readable data: decoding does not
    // opt the caller into reset-time boot payload reads.
    for (pc, len) in decoded {
        if let Some((base, size)) = setup.protected_code.last_mut()
            && let Some(offset) = pc.checked_sub(*base).and_then(|n| usize::try_from(n).ok()).filter(|n| *n <= *size)
        {
            *size = (*size).max(offset + len);
        } else {
            setup.protected_code.push((pc, len));
        }
    }
    Ok((p, setup))
}
