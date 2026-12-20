//! A starter is output only: `verify` never consumes an implicit interface.
use std::{collections::BTreeSet, io::Write, path::Path};
use serde_json::json;
use arch_common::registers::gba::{C, LR, N, PC, SP, T, THUMB, V, Z};
use super::{cli, demo, load};

pub(super) fn run<T: AsRef<str>>(args: &[T], out: &mut impl Write) -> super::Result<()> {
    let (mut elf, mut rom, mut symbol, mut address, mut mode, mut demo, mut checkout) = (None, None, None, None, None, None, None);
    let mut real_dir = None;
    let mut args = args.iter().map(AsRef::as_ref).peekable();
    let mut seen = BTreeSet::new();
    while let Some(flag) = args.next() {
        if !seen.insert(flag) { return Err(format!("repeated option {flag}").into()); }
        let mut value = || args.next().filter(|v| crate::image_bytes::is_value(v)).ok_or_else(|| format!("{flag} needs a value"));
        match flag {
            "--scaffold-contract" => (),
            "--real" => real_dir = crate::image_bytes::optional_path(&mut args)?.map(Path::new),
            "--format" if matches!(value()?, "json" | "text") => (),
            "--format" => return Err("--format expects text or json".into()),
            "--elf" => elf = Some(Path::new(value()?)), "--rom" => rom = Some(Path::new(value()?)),
            "--symbol" => symbol = Some(value()?), "--entry" => address = Some(cli::guest_entry(value()?)?),
            "--mode" => mode = Some(cli::gba_mode(value()?)?), "--demo" => demo = Some(value()?),
            "--checkout" => checkout = Some(Path::new(crate::image_bytes::checkout_path(&mut args)?)),
            _ => return Err(format!("{flag} does not apply to a scaffold (no proof is run)").into()),
        }
    }
    let (address, mode) = match (&elf, &rom, address, mode) {
        (Some(_), None, Some(sel), None) => (Some(sel), None),
        _ => {
            let (site, resolved_mode) = cli::resolve_entry(address, mode)?;
            (site.map(|s| s.selector()), resolved_mode)
        }
    };
    if let (None, Some(e), None, target_sym, target_addr) = (demo, elf, rom, symbol, address)
        && !seen.contains("--real")
        && checkout.is_none()
        && mode.is_none()
        && target_sym.is_some() != target_addr.is_some()
    {
        return scaffold_x86_elf(e, target_sym, target_addr.map(|s| s.pc), out);
    }
    let address = address
        .map(|sel| ir_index::GuestSite::resolve(&arch_common::abi::AAPCS, sel))
        .transpose()?;
    let paired;
    let fixture_rom;
    let raw_elf;
    let raw_rom;
    let real = seen.contains("--real");
    let checkout = crate::image_bytes::real_dir(real_dir, checkout)?.map(Path::to_owned);
    let (elf_bytes, rom_bytes) = match (demo, elf, rom, symbol, address) {
        (Some(name), None, None, None, None) if mode.is_none() && (real || checkout.is_none()) => {
            demo::domain(name, false)?;
            symbol = Some(name);
            if real {
                let dir = gba_image::checkout(checkout)?;
                paired = gba_image::read_images(&dir)?.ok_or("missing paired ELF/ROM for demo scaffold")?;
                (&*paired.elf, &*paired.rom)
            } else {
                fixture_rom = demo::fixture_rom(&gba_image::parse_elf(demo::FIXTURE_ELF)?)?;
                (demo::FIXTURE_ELF, fixture_rom.as_slice())
            }
        }
        (None, None, None, Some(_), None) if real => {
            let dir = gba_image::checkout(checkout)?;
            paired = gba_image::read_images(&dir)?
                .ok_or_else(|| format!("missing GBA cartridge ELF or ROM in {}", dir.display()))?;
            (&*paired.elf, &*paired.rom)
        }
        (None, Some(e), Some(r), Some(_), None) | (None, Some(e), Some(r), None, Some(_)) if !real && checkout.is_none() => {
            raw_elf = load::read_elf(e)?; raw_rom = load::read_rom(r)?;
            (raw_elf.as_slice(), raw_rom.as_slice())
        }
        _ => return Err("--scaffold-contract requires --real [DIR] --symbol NAME, --demo NAME [--real], paired --elf/--rom with one --symbol/--entry, or x86-64 --elf with one --symbol/--entry".into()),
    };
    let elf = gba_image::parse_elf(elf_bytes)?;
    let cart = gba_image::ExecutableRom::new(&elf, rom_bytes)?;
    let selected = match (symbol, address) {
        (Some(name), None) => cart.select(&[name.to_owned()], &[], mode)?,
        (None, Some(pc)) => cart.select(&[], &[pc.code().address().pc], mode)?,
        _ => return Err("select a single scaffold entry".into()),
    };
    let [entry] = selected.roots.as_slice() else { return Err("ambiguous scaffold entry".into()); };
    let discovered = ir_analysis::discover::discover(&[*entry], &arch_common::abi::AAPCS, cart.readonly(),
        ir_analysis::discover::Limits { max_functions: 1, ..Default::default() }, |a| cart.decode(a, &arch_gba::Gba), None)?;
    let analysis = ir_analysis::analyze_with_readonly(&discovered.functions, &arch_common::abi::AAPCS, 100_000,
        &discovered.provenance, ir_analysis::frame::FrameContract::AbiPrivateLocals, cart.readonly())?;
    let mut regions = Vec::new();
    let frame = analysis.frames.get(entry).ok_or("scaffold entry not decoded")?;
    let sp = 0x0300_7f00_u64;
    if let Some(depth) = frame.slots.values().filter(|s| s.offset < 0 &&
        s.lifetime == ir_analysis::frame::SlotLifetime::NonEscaping)
        .map(|s| s.offset.unsigned_abs()).max().filter(|&n| n <= sp - 0x0300_0000) {
        regions.push(json!({"kind":"ram","base":sp-depth,"bytes":[{"fill":{"count":depth,"value":0,"free":255}}]}));
    }
    // A literal load is contained in one checked byte span. Do not join
    // adjacent loads across a span boundary or assume bytes in a gap.
    let pools: BTreeSet<_> = analysis.immutable_literals.iter()
        .filter(|((owner, _), lit)| owner == entry && lit.local_pool)
        .map(|(_, lit)| (lit.address, u64::from(lit.access.width.bits().div_ceil(8)))).collect();
    let mut prior_end = 0;
    for (base, count) in pools {
        let start = base.max(prior_end);
        prior_end = prior_end.max(base + count);
        if start < prior_end { regions.push(json!({"kind":"read_only","base":start,"from_rom":prior_end-start})); }
    }
    let mut registers: Vec<_> = (0..13).map(|id| json!({"id":id,"init":{"range":{"width":32,"lo":0,"hi":"0xffffffff"}}})).collect();
    let thumb = entry.context == THUMB;
    for (r, value, width) in [(SP, 0x0300_7f00, 32), (LR, 0x0300_7e00 | u64::from(thumb), 32), (PC, entry.pc, 32), (T, u64::from(thumb), 1)] {
        registers.push(json!({"id":r.0,"init":{"fixed":format!("{value:#x}:bv{width}")}}));
    }
    for r in [N, Z, C, V] { registers.push(json!({"id":r.0,"init":{"range":{"width":1,"lo":0,"hi":1}}})); }
    let contract = json!({"registers":registers,"regions":regions,"binary_args":[],"spec_args":[{"register":0}],
        "outputs":[{"binary":{"register":0},"spec":{"return":0}}],"preserved":[4,5,6,7,8,9,10,11,13],
        "binary_exit":{"indirect":{"address":"0x03007e00","mode":if thumb {"thumb"} else {"arm"}}},"binary_bus":"gba","spec_bus":"flat"});
    serde_json::to_writer_pretty(&mut *out, &contract)?;
    writeln!(out)?;
    Ok(())
}

fn scaffold_x86_elf(
    path: &Path,
    symbol: Option<&str>,
    entry_pc: Option<u64>,
    out: &mut impl Write,
) -> super::Result<()> {
    let raw = load::read_elf(path)?;
    let image = ir_image::elf::Executable::load(&raw, None)?;
    let entry = match (symbol, entry_pc) {
        (Some(name), None) => crate::inspect::executable::elf_symbol(&image, name)?,
        (None, Some(pc)) => {
            let at = ir_core::provenance::Address { context: arch_common::registers::x86::LONG, pc };
            if image.extent(at).is_none() {
                return Err(format!("x86-64 entry {pc:#x} has no executable function extent").into());
            }
            at
        }
        _ => return Err("select a single x86-64 scaffold entry".into()),
    };
    let abi = &arch_common::abi::SYSV;
    let mut registers: Vec<_> = abi
        .args
        .iter()
        .chain(abi.callee_saved.iter().filter(|r| r.0 < 16))
        .chain([&abi.stack_pointer])
        .copied()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|reg| json!({"id": reg.0, "init": {"range": {"width": 64, "lo": 0, "hi": "0xffffffffffffffff"}}}))
        .collect();
    // Ensure result register rax (0) is visible in the editable starter.
    if !abi.args.contains(&abi.results[0]) && !abi.callee_saved.contains(&abi.results[0]) {
        registers.push(json!({"id": abi.results[0].0, "init": {"range": {"width": 64, "lo": 0, "hi": "0xffffffffffffffff"}}}));
    }
    let preserved: Vec<u16> = abi
        .callee_saved
        .iter()
        .copied()
        .filter(|&r| r.0 < 16 && r != abi.stack_pointer)
        .map(|r| r.0)
        .collect();
    // Output starter JSON is explicitly unverified; user edits args/outputs/regions/loops.
    let contract = json!({
        "registers": registers,
        "regions": [],
        "binary_args": [],
        "spec_args": [{"register": abi.args[0].0}],
        "outputs": [{"binary": {"register": abi.results[0].0}, "spec": {"return": 0}}],
        "preserved": preserved,
        "binary_exit": "return",
        "binary_bus": "flat",
        "spec_bus": "flat"
    });
    let _ = entry;
    serde_json::to_writer_pretty(&mut *out, &contract)?;
    writeln!(out)?;
    Ok(())
}
