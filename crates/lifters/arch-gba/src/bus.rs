//! Decode the CPU address window only. Timing, Game Pak GPIO/EEPROM, BIOS read protection,
//! and open-bus values require an external system model; never turn those into ordinary RAM.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Region {
    Bios,
    ExternalRam,
    InternalRam,
    Io,
    Palette,
    Vram,
    Oam,
    GamePak(u8),
    GamePakSave,
    Unmapped,
}

/// The wait-state window number distinguishes the three aliases of the Game Pak bus.
pub fn region(address: u32) -> Region {
    match address >> 24 {
        0 if address < 0x4000 => Region::Bios,
        2 => Region::ExternalRam,
        3 => Region::InternalRam,
        4 => Region::Io,
        5 => Region::Palette,
        6 => Region::Vram,
        7 => Region::Oam,
        n @ 8..=13 => Region::GamePak(((n - 8) / 2) as u8),
        14..=15 => Region::GamePakSave,
        _ => Region::Unmapped,
    }
}
