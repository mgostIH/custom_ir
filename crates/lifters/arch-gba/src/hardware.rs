//! Hardware names for inspection, not executable bus semantics. A label never
//! grants read-only, flat-RAM, or device-side-effect assumptions.
use crate::bus::{Region, region};
use std::fmt;

pub const IO_BASE: u32 = 0x0400_0000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Register {
    pub name: &'static str,
    pub address: u32,
    pub bytes: u8,
}

// Offsets in the primary I/O register page. Serial names depend on SIOCNT's
// mode; without a mode observation both interpretations must remain visible.
macro_rules! registers {
    ($($offset:literal $bytes:literal $name:literal),+ $(,)?) => {
        &[$(Register { address: IO_BASE + $offset, bytes: $bytes, name: $name }),+]
    };
}

pub const REGISTERS: &[Register] = registers![
    0x000 2 "DISPCNT", 0x002 2 "GREENSWAP", 0x004 2 "DISPSTAT", 0x006 2 "VCOUNT",
    0x008 2 "BG0CNT", 0x00a 2 "BG1CNT", 0x00c 2 "BG2CNT", 0x00e 2 "BG3CNT",
    0x010 2 "BG0HOFS", 0x012 2 "BG0VOFS", 0x014 2 "BG1HOFS", 0x016 2 "BG1VOFS",
    0x018 2 "BG2HOFS", 0x01a 2 "BG2VOFS", 0x01c 2 "BG3HOFS", 0x01e 2 "BG3VOFS",
    0x020 2 "BG2PA", 0x022 2 "BG2PB", 0x024 2 "BG2PC", 0x026 2 "BG2PD",
    0x028 4 "BG2X", 0x02c 4 "BG2Y", 0x030 2 "BG3PA", 0x032 2 "BG3PB",
    0x034 2 "BG3PC", 0x036 2 "BG3PD", 0x038 4 "BG3X", 0x03c 4 "BG3Y",
    0x040 2 "WIN0H", 0x042 2 "WIN1H", 0x044 2 "WIN0V", 0x046 2 "WIN1V",
    0x048 2 "WININ", 0x04a 2 "WINOUT", 0x04c 2 "MOSAIC", 0x050 2 "BLDCNT",
    0x052 2 "BLDALPHA", 0x054 2 "BLDY",
    0x060 2 "SOUND1CNT_L", 0x062 2 "SOUND1CNT_H", 0x064 2 "SOUND1CNT_X",
    0x068 2 "SOUND2CNT_L", 0x06c 2 "SOUND2CNT_H", 0x070 2 "SOUND3CNT_L",
    0x072 2 "SOUND3CNT_H", 0x074 2 "SOUND3CNT_X", 0x078 2 "SOUND4CNT_L",
    0x07c 2 "SOUND4CNT_H", 0x080 2 "SOUNDCNT_L", 0x082 2 "SOUNDCNT_H",
    0x084 2 "SOUNDCNT_X", 0x088 2 "SOUNDBIAS", 0x090 16 "WAVE_RAM",
    0x0a0 4 "FIFO_A", 0x0a4 4 "FIFO_B",
    0x0b0 4 "DMA0SAD", 0x0b4 4 "DMA0DAD", 0x0b8 2 "DMA0CNT_L", 0x0ba 2 "DMA0CNT_H",
    0x0bc 4 "DMA1SAD", 0x0c0 4 "DMA1DAD", 0x0c4 2 "DMA1CNT_L", 0x0c6 2 "DMA1CNT_H",
    0x0c8 4 "DMA2SAD", 0x0cc 4 "DMA2DAD", 0x0d0 2 "DMA2CNT_L", 0x0d2 2 "DMA2CNT_H",
    0x0d4 4 "DMA3SAD", 0x0d8 4 "DMA3DAD", 0x0dc 2 "DMA3CNT_L", 0x0de 2 "DMA3CNT_H",
    0x100 2 "TM0CNT_L", 0x102 2 "TM0CNT_H", 0x104 2 "TM1CNT_L", 0x106 2 "TM1CNT_H",
    0x108 2 "TM2CNT_L", 0x10a 2 "TM2CNT_H", 0x10c 2 "TM3CNT_L", 0x10e 2 "TM3CNT_H",
    0x120 2 "SIODATA32_L/SIOMULTI0", 0x122 2 "SIODATA32_H/SIOMULTI1",
    0x124 2 "SIOMULTI2", 0x126 2 "SIOMULTI3", 0x128 2 "SIOCNT", 0x12a 2 "SIOMLT_SEND/SIODATA8",
    0x130 2 "KEYINPUT", 0x132 2 "KEYCNT", 0x134 2 "RCNT", 0x140 2 "JOYCNT",
    0x150 4 "JOY_RECV", 0x154 4 "JOY_TRANS", 0x158 2 "JOYSTAT",
    0x200 2 "IE", 0x202 2 "IF", 0x204 2 "WAITCNT", 0x208 2 "IME",
    0x300 1 "POSTFLG", 0x301 1 "HALTCNT",
];

/// All named registers intersecting the byte span; e.g. a word store can touch
/// *both* IE and IF. Holes, mirrors and the rest of the I/O address space are not
/// silently named after a neighboring register.
pub fn registers_at(address: u32, bytes: u16) -> &'static [Register] {
    if bytes == 0 { return &[]; }
    let end = u64::from(address) + u64::from(bytes);
    let start = REGISTERS.partition_point(|r| r.address + u32::from(r.bytes) <= address);
    let tail = &REGISTERS[start..];
    &tail[..tail.partition_point(|r| u64::from(r.address) < end)]
}

pub fn region_name(address: u32) -> &'static str {
    match region(address) {
        Region::Bios => "BIOS",
        Region::ExternalRam => "EWRAM",
        Region::InternalRam => "IWRAM",
        Region::Io => "MMIO",
        Region::Palette => "Palette",
        Region::Vram => "VRAM",
        Region::Oam => "OAM",
        Region::GamePak(_) => "Game Pak ROM/peripheral",
        Region::GamePakSave => "SRAM/Flash bus",
        Region::Unmapped => "unmapped",
    }
}

/// Named registers intersecting `(physical address, byte length)`, or the bus region.
/// A label does not claim that the host provides backing bytes.
pub struct Label(pub u32, pub u16);
impl fmt::Display for Label {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let regs = registers_at(self.0, self.1);
        if regs.is_empty() {
            return out.write_str(region_name(self.0));
        }
        for (i, r) in regs.iter().enumerate() {
            if i != 0 { out.write_str("/")?; }
            out.write_str(r.name)?;
            if self.0 > r.address { write!(out, "+{}", self.0 - r.address)?; }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn disjoint_hardware_registers_preserve_lanes_holes_and_multi_register_writes() {
        assert!(REGISTERS.windows(2).all(|p| p[0].address + u32::from(p[0].bytes) <= p[1].address));
        assert_eq!(Label(IO_BASE + 0x131, 1).to_string(), "KEYINPUT+1");
        assert_eq!(Label(IO_BASE + 0x200, 4).to_string(), "IE/IF");
        assert!(registers_at(IO_BASE + 0x15a, 2).is_empty());
        assert!(registers_at(u32::MAX, 4).is_empty());
        assert_eq!(region_name(0x0f00_0000), "SRAM/Flash bus");
        assert_eq!(Label(IO_BASE + 0x516, 1).to_string(), "MMIO");
    }
}
