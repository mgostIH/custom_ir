//! Draft a target-shaped interface. A scaffold is a proposal, not proof evidence.
use super::{ElfEntry, StackEntry, demo, load};
use arch_common::registers::gba::{C, LR, N, PC, SP, T, THUMB, V, Z};
use serde_json::{Value, json};
use std::{collections::BTreeSet, path::Path};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub fn fixture(name: &str) -> Result<Value> {
    demo::domain(name, false)?;
    let elf = gba_image::parse_elf(demo::FIXTURE_ELF)?;
    let rom = demo::fixture_rom(&elf)?;
    cartridge(
        &gba_image::ExecutableRom::new(&elf, &rom)?,
        ElfEntry::Symbol(name),
        None,
    )
}
pub fn cartridge(
    cart: &gba_image::ExecutableRom<'_, '_>,
    selector: ElfEntry<'_>,
    mode: Option<ir_core::ast::ContextId>,
) -> Result<Value> {
    let entry = &load::elf_entry(cart, selector, mode)?;
    let discovered = ir_analysis::discover::discover(
        &[*entry],
        &arch_common::abi::AAPCS,
        cart.readonly(),
        ir_analysis::discover::Limits {
            max_functions: 1,
            ..Default::default()
        },
        |a| cart.decode(a, &arch_gba::Gba),
        None,
    )?;
    let analysis = ir_analysis::analyze_with_readonly(
        &discovered,
        &arch_common::abi::AAPCS,
        100_000,
        &discovered,
        ir_analysis::frame::FrameContract::AbiPrivateLocals,
        cart.readonly(),
    )?;
    let mut regions = Vec::new();
    let frame = analysis
        .frames
        .get(entry)
        .ok_or("scaffold entry not decoded")?;
    let sp = 0x0300_7f00_u64;
    if let Some(depth) = frame
        .slots
        .values()
        .filter(|s| s.offset < 0 && s.lifetime == ir_analysis::frame::SlotLifetime::NonEscaping)
        .map(|s| s.offset.unsigned_abs())
        .max()
        .filter(|&n| n <= sp - 0x0300_0000)
    {
        regions.push(json!({"kind":"ram","base":sp-depth,"bytes":[{"fill":{"count":depth,"value":0,"free":255}}]}));
    }
    // A literal load is contained in one checked byte span. Do not join
    // adjacent loads across a span boundary or assume bytes in a gap.
    let pools: BTreeSet<_> = analysis
        .immutable_literals
        .iter()
        .filter(|((owner, _), lit)| owner == entry && lit.local_pool)
        .map(|(_, lit)| (lit.address, u64::from(lit.access.width.bits().div_ceil(8))))
        .collect();
    let mut prior_end = 0;
    for (base, count) in pools {
        let start = base.max(prior_end);
        prior_end = prior_end.max(base + count);
        if start < prior_end {
            regions.push(json!({"kind":"read_only","base":start,"from_rom":prior_end-start}));
        }
    }
    let bank = &arch_common::registers::gba::BANK;
    let reg_name = |id: u16| {
        bank.name(ir_core::ast::RegId(id))
            .expect("GBA register name")
    };
    let mut registers: Vec<_> = (0..13)
        .map(|id| json!({"id": reg_name(id), "init": {"range": {"width": 32, "lo": 0, "hi": "0xffffffff"}}}))
        .collect();
    let thumb = entry.context == THUMB;
    for (r, value, width) in [
        (SP, 0x0300_7f00, 32),
        (LR, 0x0300_7e00 | u64::from(thumb), 32),
        (PC, entry.pc, 32),
        (T, u64::from(thumb), 1),
    ] {
        registers
            .push(json!({"id": reg_name(r.0), "init": {"fixed": format!("{value:#x}:bv{width}")}}));
    }
    for r in [N, Z, C, V] {
        registers
            .push(json!({"id": reg_name(r.0), "init": {"range": {"width": 1, "lo": 0, "hi": 1}}}));
    }
    let contract = json!({"registers":registers,"regions":regions,"binary_args":[],"spec_args":[{"register":"r0"}],
        "outputs":[{"binary":{"register":"r0"},"spec":{"return":0}}],"preserved":["r4","r5","r6","r7","r8","r9","r10","r11","sp"],
        "binary_exit":"machine_return","binary_bus":"gba","spec_bus":"flat"});
    Ok(contract)
}

pub fn x86_elf(path: &Path, root: StackEntry<'_>) -> Result<Value> {
    let raw = load::read_elf(path)?;
    let image = ir_image::elf::Executable::load(&raw, None)?;
    let entry = match root {
        StackEntry::Symbol(name) => crate::inspect::elf_symbol(&image, name)?,
        StackEntry::Pc(pc) => {
            let at = ir_core::provenance::Address {
                context: arch_common::registers::x86::LONG,
                pc,
            };
            if image.extent(at).is_none() {
                return Err(
                    format!("x86-64 entry {pc:#x} has no executable function extent").into(),
                );
            }
            at
        }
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
    Ok(contract)
}

pub fn win64_pe(path: &Path, root: StackEntry<'_>) -> Result<Value> {
    let raw = load::read_elf(path)?;
    let image = ir_image::pe::Executable::load(&raw, None)?;
    let _entry = match root {
        StackEntry::Symbol(name) => crate::inspect::pe_symbol(&image, name)?,
        StackEntry::Pc(pc) => {
            let at = ir_core::provenance::Address {
                context: arch_common::registers::x86::LONG,
                pc,
            };
            if image.extent(at).is_none() {
                return Err(
                    format!("Win64 PE entry {pc:#x} has no executable function extent").into(),
                );
            }
            at
        }
    };
    let bank = &arch_common::registers::x86::BANK;
    let reg_name = |r| bank.name(r).unwrap_or("rax");
    let mut registers = vec![
        // Win64 ABI guarantees rsp % 16 == 8 on function entry (return slot at [rsp..rsp+8]).
        json!({"id": "rsp", "init": {"fixed": "0x7ff8:bv64"}}),
    ];
    for name in ["rcx", "rdx", "r8", "r9", "rax"] {
        registers.push(json!({"id": name, "init": {"range": {"width": 64, "lo": 0, "hi": "0xffffffffffffffff"}}}));
    }
    let preserved: Vec<_> = arch_common::abi::WIN64
        .callee_saved
        .iter()
        .copied()
        .filter(|&r| r.0 < 16 && r != arch_common::abi::WIN64.stack_pointer)
        .map(reg_name)
        .collect();
    // Contiguous 40-byte ABI stack window: 8-byte return slot [rsp..rsp+8] + 32-byte home space [rsp+8..rsp+40].
    let regions = json!([
        {"kind": "ram", "base": {"entry_sp": 0}, "bytes": [{"fill": {"count": 40, "value": 0, "free": 255}}]},
    ]);
    let contract = json!({
        "registers": registers,
        "regions": regions,
        "binary_args": [],
        "spec_args": [{"register": "rcx"}],
        "outputs": [{"binary": {"register": "rax"}, "spec": {"return": 0}}],
        "preserved": preserved,
        "binary_exit": "machine_return",
        "binary_bus": "flat",
        "spec_bus": "flat"
    });
    Ok(contract)
}

pub fn n64(path: &Path, entry_pc: u64) -> Result<Value> {
    let rom = ir_core::io::read_file(path, ir_image::n64::MAX_ROM_BYTES)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let image = ir_image::n64::Image::parse(rom)?;
    let resolved = ir_index::GuestCodePc::resolve(
        &arch_common::abi::O32,
        ir_index::overlay::PcSelector {
            pc: entry_pc,
            context: Some(arch_common::registers::mips::MIPS.0),
        },
    )?;
    if !image.kernel_range().contains(&resolved.address().pc) {
        return Err(format!(
            "N64 entry {:#x} lies outside the mapped boot payload",
            resolved.address().pc
        )
        .into());
    }
    let mut registers = Vec::new();
    for name in ["$a0", "$a1", "$a2", "$a3", "$v0", "$ra"] {
        registers.push(json!({"id": name, "init": {"range": {"width": 64, "lo": 0, "hi": "0xffffffffffffffff"}}}));
    }
    registers.push(json!({"id": "$sp", "init": {"fixed": "0xffffffff803ffff0:bv64"}}));
    let bank = &arch_common::registers::mips::BANK;
    let preserved: Vec<_> = arch_common::abi::O32
        .callee_saved
        .iter()
        .copied()
        .filter(|&r| r != arch_common::abi::O32.stack_pointer)
        .filter_map(|r| bank.name(r))
        .collect();
    let contract = json!({
        "registers": registers,
        "regions": [],
        "binary_args": [],
        "spec_args": [{"register": "$a0"}],
        "outputs": [{"binary": {"register": "$v0"}, "spec": {"return": 0}}],
        "preserved": preserved,
        "binary_exit": "machine_return",
        "binary_bus": "flat",
        "spec_bus": "flat"
    });
    Ok(contract)
}
