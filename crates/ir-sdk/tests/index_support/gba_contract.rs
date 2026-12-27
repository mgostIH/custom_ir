//! Shared guest contracts for two-build and explanation tests.
use ir_core::ast::{Bits, RegId, Width};
use ir_sat::spec::{BinaryExit, Bus, Byte, Contract, Output, Region, RegionKind, Source, WordInit};
use ir_sdk::{Gba, Program};

pub fn interface(entry: u64, regions: Vec<Region>) -> Contract {
    use arch_common::registers::gba::{C, LR, N, PC, SP, T, V, Z};
    let mut registers = std::collections::BTreeMap::new();
    for id in 0..13 {
        registers.insert(RegId(id), WordInit::Full(Width::B32));
    }
    for (r, value, width) in [
        (SP, 0x0300_7f00, Width::B32),
        (LR, 0x0300_7e01, Width::B32),
        (PC, entry, Width::B32),
        (T, 1, Width::B1),
    ] {
        registers.insert(r, WordInit::Fixed(Bits::from_u64(width, value)));
    }
    for r in [N, Z, C, V] {
        registers.insert(r, WordInit::Full(Width::B1));
    }
    Contract {
        registers,
        regions,
        binary_exit: BinaryExit::MachineReturn,
        binary_bus: Bus::Gba,
        spec_args: vec![Source::Register(RegId(0))],
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        preserved: (4..=11).map(RegId).chain([SP]).collect(),
        ..Default::default()
    }
}

pub fn readonly(image: &Program<Gba>, symbols: &[u8], name: &str) -> Region {
    let labels = ir_image::elf::link_symbols(symbols).expect("symbols");
    let symbol = labels.iter().find(|s| s.name == name).expect("symbol");
    let base = symbol.address & !1;
    let bytes = gba_image::rom_bytes(image.source_bytes(), base, symbol.size as usize)
        .expect("ROM literal");
    Region::absolute(
        base,
        bytes.iter().copied().map(Byte::fixed).collect(),
        RegionKind::ReadOnly,
    )
    .expect("span")
}
