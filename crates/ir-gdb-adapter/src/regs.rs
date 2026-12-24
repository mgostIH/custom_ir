//! Architecture register layout mapping between GDB RSP packets and IRPB v8.
use std::collections::{BTreeMap, BTreeSet};

use ir_protocol::{Bits, Endian, Isa, MachineTarget, RegId, Width, registers, validate_regs};

use crate::xml::XmlReg;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EncodedSlotWrite {
    pub gdb_regnum: usize,
    pub offset: usize,
    pub end: usize,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RegSlot {
    pub gdb_regnum: usize,
    pub offset: usize,
    pub byte_len: usize,
    pub name: String,
    pub ir_reg: Option<RegId>,
}

#[derive(Clone, Debug)]
pub struct RegLayout {
    pub target: MachineTarget,
    pub endian: Endian,
    pub slots: Vec<RegSlot>,
    pub packet_bytes: usize,
}

impl RegLayout {
    pub fn from_target_and_xml(target: MachineTarget, xml_regs: Option<&[XmlReg]>) -> Result<Self, String> {
        let layout = match xml_regs {
            Some(regs) if !regs.is_empty() => Self::from_xml(target, regs)?,
            _ => Self::canonical(target),
        };
        Ok(layout)
    }

    pub fn canonical(target: MachineTarget) -> Self {
        match target.profile().isa() {
            Isa::X86_64 => Self::canonical_x86_64(target),
            Isa::MipsO32 => Self::canonical_mips_be(target, 4),
            Isa::Gba => Self::canonical_gba(target),
        }
    }

    /// Resolve register width for XML-less MIPS `g` packets (rejecting ambiguous lengths).
    pub fn for_packet_len(self, has_xml: bool, packet_len: usize) -> Result<Self, String> {
        if has_xml || self.target.profile().isa() != Isa::MipsO32 {
            return Ok(self);
        }
        match packet_len {
            152 | 288 | 292 => Ok(Self::canonical_mips_be(self.target, 4)),
            304 | 576 | 584 => Ok(Self::canonical_mips_be(self.target, 8)),
            other => Err(format!(
                "ambiguous XML-less MIPS g packet length ({other} bytes); target.xml is required"
            )),
        }
    }

    fn canonical_x86_64(target: MachineTarget) -> Self {
        // GDB standard x86-64 core layout: 16 GPRs (8B), rip (8B), eflags (4B), segments (6*4B).
        let names = [
            "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11",
            "r12", "r13", "r14", "r15", "rip", "eflags", "cs", "ss", "ds", "es", "fs", "gs",
        ];
        let mut slots = Vec::new();
        let mut offset = 0usize;
        for (i, &name) in names.iter().enumerate() {
            let byte_len = if i <= 16 { 8 } else { 4 };
            let ir_reg = map_x86_name(name);
            slots.push(RegSlot {
                gdb_regnum: i,
                offset,
                byte_len,
                name: name.to_string(),
                ir_reg,
            });
            offset += byte_len;
        }
        Self {
            target,
            endian: Endian::Little,
            slots,
            packet_bytes: offset,
        }
    }

    fn canonical_mips_be(target: MachineTarget, reg_bytes: usize) -> Self {
        // QEMU/GDB MIPS big-endian layout: 32 GPRs, sr, lo, hi, bad, cause, pc.
        let mut slots = Vec::new();
        let mut offset = 0usize;
        for i in 0..32usize {
            slots.push(RegSlot {
                gdb_regnum: i,
                offset,
                byte_len: reg_bytes,
                name: format!("r{i}"),
                ir_reg: Some(RegId(i as u16)),
            });
            offset += reg_bytes;
        }
        for (idx, name, ir_reg) in [
            (32, "sr", None),
            (33, "lo", Some(RegId(33))),
            (34, "hi", Some(RegId(32))),
            (35, "bad", None),
            (36, "cause", None),
            (37, "pc", Some(RegId(34))),
        ] {
            slots.push(RegSlot {
                gdb_regnum: idx,
                offset,
                byte_len: reg_bytes,
                name: name.to_string(),
                ir_reg,
            });
            offset += reg_bytes;
        }
        Self {
            target,
            endian: Endian::Big,
            slots,
            packet_bytes: offset,
        }
    }

    fn canonical_gba(target: MachineTarget) -> Self {
        let mut slots = Vec::new();
        let mut offset = 0usize;
        for i in 0..16usize {
            slots.push(RegSlot {
                gdb_regnum: i,
                offset,
                byte_len: 4,
                name: format!("r{i}"),
                ir_reg: Some(RegId(i as u16)),
            });
            offset += 4;
        }
        // Standard ARM stub places cpsr at slot 25 after 8x12-byte FPA regs + fps (4B).
        offset += 8 * 12 + 4;
        slots.push(RegSlot {
            gdb_regnum: 25,
            offset,
            byte_len: 4,
            name: "cpsr".into(),
            ir_reg: None,
        });
        offset += 4;
        Self {
            target,
            endian: Endian::Little,
            slots,
            packet_bytes: offset,
        }
    }

    fn from_xml(target: MachineTarget, xml_regs: &[XmlReg]) -> Result<Self, String> {
        let mut ordered = xml_regs.to_vec();
        ordered.sort_by_key(|r| r.regnum);
        let mut slots = Vec::with_capacity(ordered.len());
        let mut seen_regnums = BTreeSet::new();
        let mut seen_ir_regs = BTreeSet::new();
        let mut offset = 0usize;
        for r in ordered {
            if !seen_regnums.insert(r.regnum) {
                return Err(format!("duplicate GDB register number {}", r.regnum));
            }
            let byte_len = usize::from(r.bitsize).div_ceil(8);
            let mut ir_reg = match target.profile().isa() {
                Isa::X86_64 => map_x86_name(&r.name),
                Isa::MipsO32 => map_mips_name(&r.name, r.regnum),
                Isa::Gba => map_gba_name(&r.name),
            };
            if target.profile().isa() == Isa::X86_64
                && let Some(reg @ RegId(32..=63)) = ir_reg
                && target.bank().width(reg).is_none_or(|w| r.bitsize != w.bits())
            {
                ir_reg = None;
            }
            if let Some(reg) = ir_reg
                && !seen_ir_regs.insert(reg)
            {
                return Err(format!(
                    "duplicate GDB XML mapping for IR register RegId({}) (slot {:?})",
                    reg.0, r.name
                ));
            }
            slots.push(RegSlot {
                gdb_regnum: r.regnum,
                offset,
                byte_len,
                name: r.name,
                ir_reg,
            });
            offset += byte_len;
        }
        Ok(Self {
            target,
            endian: target.profile().endian(),
            slots,
            packet_bytes: offset,
        })
    }

    fn vector_slot_width_ok(&self, reg: RegId, slot: &RegSlot) -> bool {
        let Some(width) = self.target.bank().width(reg) else {
            return false;
        };
        self.target.profile().isa() != Isa::X86_64
            || !matches!(reg.0, 32..=63)
            || slot.byte_len * 8 == usize::from(width.bits())
    }

    pub fn slot_for_ir(&self, reg: RegId) -> Option<&RegSlot> {
        self.slots.iter().find(|s| s.ir_reg == Some(reg))
    }

    pub fn slot_for_name(&self, name: &str) -> Option<&RegSlot> {
        self.slots.iter().find(|s| s.name == name)
    }

    pub fn decode_bytes(&self, raw: &[u8]) -> Result<(BTreeMap<RegId, Bits>, Option<u64>), String> {
        let slots: Vec<Option<u8>> = raw.iter().copied().map(Some).collect();
        self.decode_slots(&slots)
    }

    pub fn decode_slots(&self, raw: &[Option<u8>]) -> Result<(BTreeMap<RegId, Bits>, Option<u64>), String> {
        let mut regs = BTreeMap::new();
        let mut status_or_flags = None;
        let isa = self.target.profile().isa();
        let mut scratch = Vec::new();
        for slot in &self.slots {
            let Some(opt_slice) = raw.get(slot.offset..slot.offset + slot.byte_len) else {
                continue;
            };
            scratch.clear();
            let mut complete = true;
            for &b in opt_slice {
                if let Some(byte) = b {
                    scratch.push(byte);
                } else {
                    complete = false;
                    break;
                }
            }
            if !complete {
                continue;
            }
            let slice = scratch.as_slice();
            match isa {
                Isa::X86_64 => {
                    if slot.name == "eflags" || slot.name == "rflags" {
                        let v = decode_u64(slice, self.endian);
                        status_or_flags = Some(v);
                        regs.insert(registers::x86::RFLAGS, Bits::from_u64(Width::B64, v));
                        for &(freg, bit) in &registers::x86::FLAGS {
                            regs.insert(freg, Bits::from_u64(Width::B1, (v >> bit) & 1));
                        }
                    } else if let Some(reg) = slot.ir_reg
                        && let Some(width) = self.target.bank().width(reg)
                        && self.vector_slot_width_ok(reg, slot)
                    {
                        regs.insert(reg, decode_bits(slice, width, self.endian, false));
                    }
                }
                Isa::MipsO32 => {
                    if slot.name == "sr" || slot.name == "status" {
                        status_or_flags = Some(decode_u64(slice, self.endian));
                    }
                    if let Some(reg) = slot.ir_reg
                        && let Some(width) = self.target.bank().width(reg)
                    {
                        let sext32 = slot.byte_len == 4 && width == Width::B64;
                        regs.insert(reg, decode_bits(slice, width, self.endian, sext32));
                    }
                }
                Isa::Gba => {
                    if slot.name == "cpsr" {
                        let v = decode_u64(slice, self.endian);
                        status_or_flags = Some(v);
                        regs.insert(RegId(16), Bits::from_u64(Width::B1, (v >> 31) & 1)); // N
                        regs.insert(RegId(17), Bits::from_u64(Width::B1, (v >> 30) & 1)); // Z
                        regs.insert(RegId(18), Bits::from_u64(Width::B1, (v >> 29) & 1)); // C
                        regs.insert(RegId(19), Bits::from_u64(Width::B1, (v >> 28) & 1)); // V
                        regs.insert(registers::gba::T, Bits::from_u64(Width::B1, (v >> 5) & 1)); // T
                    } else if let Some(reg) = slot.ir_reg
                        && let Some(width) = self.target.bank().width(reg)
                    {
                        regs.insert(reg, decode_bits(slice, width, self.endian, false));
                    }
                }
            }
        }
        if !regs.contains_key(&self.target.bank().pc) {
            return Err("truncated or unavailable GDB register packet: missing PC register".into());
        }
        if isa == Isa::Gba && !regs.contains_key(&registers::gba::T) {
            return Err("truncated or unavailable GDB register packet: missing CPSR register".into());
        }
        validate_regs(self.target, &regs).map_err(|e| e.to_string())?;
        Ok((regs, status_or_flags))
    }

    /// Encode a single register write into a slot slice, refusing unavailable (`None`) base bytes
    /// on read-modify-write flag/CPSR registers so unavailable slots are never zero-clobbered.
    pub fn encode_single_slots(&self, raw: &mut [Option<u8>], reg: RegId, value: &Bits) -> Result<Option<(usize, Vec<u8>)>, String> {
        Ok(self
            .encode_single_slots_range(raw, reg, value)?
            .map(|w| (w.gdb_regnum, w.bytes)))
    }

    /// Like [`Self::encode_single_slots`], also returning the modified byte range `[offset, end)`
    /// inside `raw` so callers can safely decide whether a truncated-prefix `G` packet covers it.
    pub fn encode_single_slots_range(
        &self,
        raw: &mut [Option<u8>],
        reg: RegId,
        value: &Bits,
    ) -> Result<Option<EncodedSlotWrite>, String> {
        let isa = self.target.profile().isa();
        let read_cur = |slots: &[Option<u8>], start: usize, len: usize| -> Result<Vec<u8>, String> {
            let slice = slots.get(start..start + len).ok_or("GDB register packet truncated")?;
            slice.iter().map(|b| b.ok_or_else(|| "register slot unavailable in GDB target".to_string())).collect()
        };
        if isa == Isa::X86_64 && (reg == registers::x86::RFLAGS || registers::x86::FLAGS.iter().any(|&(f, _)| f == reg)) {
            let Some(slot) = self.slot_for_name("eflags").or_else(|| self.slot_for_name("rflags")) else {
                return Err("GDB register layout missing eflags/rflags".into());
            };
            let cur = read_cur(raw, slot.offset, slot.byte_len)?;
            let mut flags = decode_u64(&cur, self.endian);
            if reg == registers::x86::RFLAGS {
                let raw_val = value.low_u64();
                if slot.byte_len < 8 && raw_val >= (1u64 << (slot.byte_len * 8)) {
                    return Err(format!("value {raw_val:#x} exceeds {}-bit GDB {} slot", slot.byte_len * 8, slot.name));
                }
                flags = raw_val;
            } else if let Some(&(_, bit)) = registers::x86::FLAGS.iter().find(|&&(f, _)| f == reg) {
                if value.low_u64() != 0 {
                    flags |= 1u64 << bit;
                } else {
                    flags &= !(1u64 << bit);
                }
            }
            let enc = encode_u64(flags, slot.byte_len, self.endian);
            let end = slot.offset + slot.byte_len;
            for (dst, &b) in raw[slot.offset..end].iter_mut().zip(&enc) {
                *dst = Some(b);
            }
            return Ok(Some(EncodedSlotWrite { gdb_regnum: slot.gdb_regnum, offset: slot.offset, end, bytes: enc }));
        }
        if isa == Isa::Gba && matches!(reg.0, 16..=20) {
            let Some(slot) = self.slot_for_name("cpsr") else {
                return Err("GDB register layout missing cpsr".into());
            };
            let cur = read_cur(raw, slot.offset, slot.byte_len)?;
            let mut cpsr = decode_u64(&cur, self.endian);
            let bit = match reg.0 {
                16 => 31,
                17 => 30,
                18 => 29,
                19 => 28,
                20 => 5,
                _ => unreachable!(),
            };
            if value.low_u64() != 0 {
                cpsr |= 1u64 << bit;
            } else {
                cpsr &= !(1u64 << bit);
            }
            let enc = encode_u64(cpsr, slot.byte_len, self.endian);
            let end = slot.offset + slot.byte_len;
            for (dst, &b) in raw[slot.offset..end].iter_mut().zip(&enc) {
                *dst = Some(b);
            }
            return Ok(Some(EncodedSlotWrite { gdb_regnum: slot.gdb_regnum, offset: slot.offset, end, bytes: enc }));
        }
        let Some(slot) = self.slot_for_ir(reg).filter(|slot| self.vector_slot_width_ok(reg, slot)) else {
            return Ok(None);
        };
        let _ = read_cur(raw, slot.offset, slot.byte_len)?;
        let enc = encode_bits(isa, slot, value, self.endian)?;
        let end = slot.offset + slot.byte_len;
        for (dst, &b) in raw[slot.offset..end].iter_mut().zip(&enc) {
            *dst = Some(b);
        }
        Ok(Some(EncodedSlotWrite { gdb_regnum: slot.gdb_regnum, offset: slot.offset, end, bytes: enc }))
    }

    pub fn encode_single(&self, raw: &mut [u8], reg: RegId, value: &Bits) -> Result<Option<(usize, Vec<u8>)>, String> {
        let isa = self.target.profile().isa();
        if isa == Isa::X86_64 && (reg == registers::x86::RFLAGS || registers::x86::FLAGS.iter().any(|&(f, _)| f == reg)) {
            let Some(slot) = self.slot_for_name("eflags").or_else(|| self.slot_for_name("rflags")) else {
                return Err("GDB register layout missing eflags/rflags".into());
            };
            let Some(cur_slice) = raw.get(slot.offset..slot.offset + slot.byte_len) else {
                return Err("GDB register packet truncated at eflags".into());
            };
            let mut flags = decode_u64(cur_slice, self.endian);
            if reg == registers::x86::RFLAGS {
                let raw_val = value.low_u64();
                if slot.byte_len < 8 && raw_val >= (1u64 << (slot.byte_len * 8)) {
                    return Err(format!("value {raw_val:#x} exceeds {}-bit GDB {} slot", slot.byte_len * 8, slot.name));
                }
                flags = raw_val;
            } else if let Some(&(_, bit)) = registers::x86::FLAGS.iter().find(|&&(f, _)| f == reg) {
                if value.low_u64() != 0 {
                    flags |= 1u64 << bit;
                } else {
                    flags &= !(1u64 << bit);
                }
            }
            let enc = encode_u64(flags, slot.byte_len, self.endian);
            raw[slot.offset..slot.offset + slot.byte_len].copy_from_slice(&enc);
            return Ok(Some((slot.gdb_regnum, enc)));
        }
        if isa == Isa::Gba && matches!(reg.0, 16..=20) {
            let Some(slot) = self.slot_for_name("cpsr") else {
                return Err("GDB register layout missing cpsr".into());
            };
            let Some(cur_slice) = raw.get(slot.offset..slot.offset + slot.byte_len) else {
                return Err("GDB register packet truncated at cpsr".into());
            };
            let mut cpsr = decode_u64(cur_slice, self.endian);
            let bit = match reg.0 {
                16 => 31,
                17 => 30,
                18 => 29,
                19 => 28,
                20 => 5,
                _ => unreachable!(),
            };
            if value.low_u64() != 0 {
                cpsr |= 1u64 << bit;
            } else {
                cpsr &= !(1u64 << bit);
            }
            let enc = encode_u64(cpsr, slot.byte_len, self.endian);
            raw[slot.offset..slot.offset + slot.byte_len].copy_from_slice(&enc);
            return Ok(Some((slot.gdb_regnum, enc)));
        }
        let Some(slot) = self.slot_for_ir(reg).filter(|slot| self.vector_slot_width_ok(reg, slot)) else {
            return Ok(None);
        };
        let enc = encode_bits(isa, slot, value, self.endian)?;
        let Some(dst) = raw.get_mut(slot.offset..slot.offset + slot.byte_len) else {
            return Err(format!("GDB register packet truncated at {}", slot.name));
        };
        dst.copy_from_slice(&enc);
        Ok(Some((slot.gdb_regnum, enc)))
    }

    pub fn sw_breakpoint_kind(&self, context: u32) -> u32 {
        match self.target.profile().isa() {
            Isa::X86_64 => 1,
            Isa::MipsO32 => 4,
            Isa::Gba => {
                if context == 1 {
                    2
                } else {
                    4
                }
            }
        }
    }
}

fn map_x86_name(name: &str) -> Option<RegId> {
    match name {
        "rax" => Some(RegId(0)),
        "rcx" => Some(RegId(1)),
        "rdx" => Some(RegId(2)),
        "rbx" => Some(RegId(3)),
        "rsp" => Some(RegId(4)),
        "rbp" => Some(RegId(5)),
        "rsi" => Some(RegId(6)),
        "rdi" => Some(RegId(7)),
        "r8" => Some(RegId(8)),
        "r9" => Some(RegId(9)),
        "r10" => Some(RegId(10)),
        "r11" => Some(RegId(11)),
        "r12" => Some(RegId(12)),
        "r13" => Some(RegId(13)),
        "r14" => Some(RegId(14)),
        "r15" => Some(RegId(15)),
        "rip" => Some(registers::x86::RIP),
        "mxcsr" => Some(registers::x86::MXCSR),
        "fs_base" => Some(registers::x86::FS_BASE),
        "gs_base" => Some(registers::x86::GS_BASE),
        "eflags" | "rflags" => Some(registers::x86::RFLAGS),
        _ => {
            if let Some(n) = name
                .strip_prefix("xmm")
                .filter(|s| s.len() == 1 || !s.starts_with('0'))
                .and_then(|n| n.parse::<u16>().ok())
                .filter(|&n| n < 16)
            {
                Some(RegId(32 + n))
            } else {
                name.strip_prefix("ymm")
                    .and_then(|s| s.strip_suffix('h'))
                    .filter(|s| s.len() == 1 || !s.starts_with('0'))
                    .and_then(|n| n.parse::<u16>().ok())
                    .filter(|&n| n < 16)
                    .map(|n| RegId(48 + n))
            }
        }
    }
}

fn map_mips_name(name: &str, regnum: usize) -> Option<RegId> {
    if regnum < 32 {
        return Some(RegId(regnum as u16));
    }
    match name {
        "hi" => Some(RegId(32)),
        "lo" => Some(RegId(33)),
        "pc" => Some(RegId(34)),
        "fcsr" | "fcr31" => Some(RegId(67)),
        _ => {
            if let Some(n) = name.strip_prefix('f').and_then(|s| s.parse::<u16>().ok())
                && n < 32
            {
                return Some(RegId(35 + n));
            }
            if let Some(n) = name.strip_prefix('r').and_then(|s| s.parse::<u16>().ok())
                && n < 32
            {
                return Some(RegId(n));
            }
            None
        }
    }
}

fn map_gba_name(name: &str) -> Option<RegId> {
    match name {
        "sp" => Some(registers::gba::SP),
        "lr" => Some(registers::gba::LR),
        "pc" => Some(registers::gba::PC),
        _ => name
            .strip_prefix('r')
            .and_then(|s| s.parse::<u16>().ok())
            .filter(|&n| n < 16)
            .map(RegId),
    }
}

fn decode_u64(slice: &[u8], endian: Endian) -> u64 {
    let mut buf = [0u8; 8];
    match endian {
        Endian::Little => {
            let n = slice.len().min(8);
            buf[..n].copy_from_slice(&slice[..n]);
            u64::from_le_bytes(buf)
        }
        Endian::Big => {
            let n = slice.len().min(8);
            buf[8 - n..].copy_from_slice(&slice[slice.len() - n..]);
            u64::from_be_bytes(buf)
        }
    }
}

fn decode_bits(slice: &[u8], width: Width, endian: Endian, sext32: bool) -> Bits {
    if width.bits() <= 64 {
        let raw = decode_u64(slice, endian);
        let val = if sext32 {
            (raw as u32 as i32 as i64) as u64
        } else {
            raw
        };
        return Bits::from_u64(width, val);
    }
    match endian {
        Endian::Little => Bits::from_le_bytes(width, slice),
        Endian::Big => Bits::from_be_bytes(width, slice),
    }
}

fn encode_u64(value: u64, byte_len: usize, endian: Endian) -> Vec<u8> {
    let full = match endian {
        Endian::Little => value.to_le_bytes(),
        Endian::Big => value.to_be_bytes(),
    };
    let n = byte_len.min(8);
    match endian {
        Endian::Little => full[..n].to_vec(),
        Endian::Big => full[8 - n..].to_vec(),
    }
}

fn encode_bits(isa: Isa, slot: &RegSlot, value: &Bits, endian: Endian) -> Result<Vec<u8>, String> {
    let byte_len = slot.byte_len;
    let le = value.to_le_bytes();
    if le.len() > byte_len {
        let sign_ok = isa == Isa::MipsO32
            && byte_len == 4
            && (le[3] & 0x80 != 0)
            && le[byte_len..].iter().all(|&b| b == 0xff);
        if !sign_ok && le[byte_len..].iter().any(|&b| b != 0) {
            return Err(format!("value exceeds {}-bit GDB {} slot", byte_len * 8, slot.name));
        }
    }
    let mut out = vec![0u8; byte_len];
    let n = byte_len.min(le.len());
    match endian {
        Endian::Little => out[..n].copy_from_slice(&le[..n]),
        Endian::Big => {
            for i in 0..n {
                out[byte_len - 1 - i] = le[i];
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn x86_mips_gba_register_roundtrips() {
        let x86 = RegLayout::canonical(MachineTarget::X86_SYSV);
        let mut buf = vec![0u8; x86.packet_bytes];
        let rip = Bits::from_u64(Width::B64, 0x401000);
        x86.encode_single(&mut buf, registers::x86::RIP, &rip).expect("enc rip");
        let zf = Bits::from_u64(Width::B1, 1);
        x86.encode_single(&mut buf, RegId(20), &zf).expect("enc zf");
        let mut opt_flags: Vec<Option<u8>> = buf.iter().copied().map(Some).collect();
        let ovf = Bits::from_u64(Width::B64, 0x1_0000_0000);
        assert!(x86.encode_single_slots(&mut opt_flags, registers::x86::RFLAGS, &ovf).is_err(), "rflags > 32-bit must fail closed");
        assert!(x86.encode_single(&mut buf, registers::x86::RFLAGS, &ovf).is_err(), "encode_single rflags > 32-bit must fail closed");
        let (decoded, _) = x86.decode_bytes(&buf).expect("dec x86");
        assert_eq!(decoded[&registers::x86::RIP].low_u64(), 0x401000);
        assert_eq!(decoded[&RegId(20)].low_u64(), 1);
        assert_eq!((decoded[&registers::x86::RFLAGS].low_u64() >> 6) & 1, 1);

        let mips = RegLayout::canonical(MachineTarget::MIPS_O32);
        let mut mbuf = vec![0u8; mips.packet_bytes];
        let pc_bytes = 0x8000_0100u32.to_be_bytes();
        mbuf[37 * 4..38 * 4].copy_from_slice(&pc_bytes);
        let (mdec, _) = mips.decode_bytes(&mbuf).expect("dec mips");
        assert_eq!(mdec[&RegId(34)].low_u64(), 0xffff_ffff_8000_0100);

        let gba = RegLayout::canonical(MachineTarget::GBA);
        let mut gbuf = vec![0u8; gba.packet_bytes];
        let t = Bits::from_u64(Width::B1, 1);
        gba.encode_single(&mut gbuf, registers::gba::T, &t).expect("enc t");
        let (gdec, _) = gba.decode_bytes(&gbuf).expect("dec gba");
        assert_eq!(gdec[&registers::gba::T].low_u64(), 1);
        assert!(x86.decode_bytes(&[]).is_err(), "truncated g packet must fail closed");
        let mut short = vec![0u8; 4];
        assert!(x86.encode_single(&mut short, registers::x86::RIP, &rip).is_err());

        // Unavailable trailing slot preserves RIP decoding; MIPS64 width resolved cleanly.
        let mut opt_buf: Vec<Option<u8>> = buf.iter().copied().map(Some).collect();
        opt_buf.extend([None; 16]);
        let (d2, _) = x86.decode_slots(&opt_buf).expect("dec with unavailable tail");
        assert_eq!(d2[&registers::x86::RIP].low_u64(), 0x401000);
        let m64 = mips.clone().for_packet_len(false, 38 * 8).expect("mips64 width");
        assert_eq!(m64.packet_bytes, 304);
        assert!(mips.for_packet_len(false, 123).is_err());
    }

    #[test]
    fn x86_ymmh_xml_validates_width_unavailable_bytes_and_truncation() {
        let xml_regs = vec![
            crate::xml::XmlReg { name: "rax".into(), bitsize: 64, regnum: 0 },
            crate::xml::XmlReg { name: "rip".into(), bitsize: 64, regnum: 1 },
            crate::xml::XmlReg { name: "ymm0h".into(), bitsize: 128, regnum: 2 },
            crate::xml::XmlReg { name: "ymm1h".into(), bitsize: 256, regnum: 3 }, // wrong width: ignored
            crate::xml::XmlReg { name: "ymm2h".into(), bitsize: 128, regnum: 4 },
            crate::xml::XmlReg { name: "ymm3h".into(), bitsize: 128, regnum: 5 },
            crate::xml::XmlReg { name: "ymm4h".into(), bitsize: 127, regnum: 6 }, // non-exact bitsize: ignored
        ];
        let layout = RegLayout::from_xml(MachineTarget::X86_SYSV, &xml_regs).expect("layout");
        let mut raw = vec![Some(0u8); layout.packet_bytes];
        // ymm0h = 0x1122...ff
        let y0: [u8; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
        for (i, &b) in y0.iter().enumerate() {
            raw[16 + i] = Some(b);
        }
        // ymm2h has one unavailable 'xx' byte -> omitted, never fabricated as 0
        raw[16 + 16 + 32 + 5] = None;
        // ymm3h truncated off the end -> omitted
        let mut enc_buf = vec![0u8; layout.packet_bytes];
        let val128 = Bits::from_le_bytes(Width::new(128).expect("128"), &y0);
        assert!(layout.encode_single(&mut enc_buf, RegId(49), &val128).expect("encode ymm1h").is_none());
        assert!(layout.encode_single(&mut enc_buf, RegId(52), &val128).expect("encode ymm4h").is_none());
        assert!(layout.encode_single_slots_range(&mut raw, RegId(49), &val128).expect("slot ymm1h").is_none());
        raw.truncate(16 + 16 + 32 + 16 + 4);
        let (decoded, _) = layout.decode_slots(&raw).expect("decode partial");
        assert_eq!(
            decoded.get(&RegId(48)).expect("ymm0h present"),
            &val128
        );
        assert!(!decoded.contains_key(&RegId(49)), "wrong-width ymm1h must not decode");
        assert!(!decoded.contains_key(&RegId(50)), "ymm2h with xx byte must be omitted");
        assert!(!decoded.contains_key(&RegId(51)), "truncated ymm3h must be omitted");
        assert!(!decoded.contains_key(&RegId(52)), "non-exact-bitsize ymm4h must never decode");
        assert!(!decoded.contains_key(&RegId(53)), "absent ymm5h must never be fabricated as 0");

        let dup_xml = vec![
            crate::xml::XmlReg { name: "rax".into(), bitsize: 64, regnum: 0 },
            crate::xml::XmlReg { name: "rip".into(), bitsize: 64, regnum: 1 },
            crate::xml::XmlReg { name: "ymm0h".into(), bitsize: 128, regnum: 2 },
            crate::xml::XmlReg { name: "ymm0h".into(), bitsize: 128, regnum: 3 },
        ];
        assert!(RegLayout::from_xml(MachineTarget::X86_SYSV, &dup_xml).is_err());
        assert!(map_x86_name("ymm00h").is_none());
        let dup_num = vec![
            crate::xml::XmlReg { name: "rax".into(), bitsize: 64, regnum: 0 },
            crate::xml::XmlReg { name: "rip".into(), bitsize: 64, regnum: 0 },
        ];
        assert!(RegLayout::from_xml(MachineTarget::X86_SYSV, &dup_num).is_err());
    }
}
