use arch_common::registers::gba::THUMB;
use arch_gba::{bus::{Region, region},
    hardware::{IO_BASE, Label},
    trace::{Bus, Cpu, Step, Trace},};
use ir_core::{ast::{Access, Bits, Endian, Width}, provenance::Address};
use ir_eval::{Event, Exit, MachineEnv};
use ir_sat::concolic::Inputs;
use std::{collections::BTreeMap, ops::RangeInclusive};

use gba_replay::{cpu::CpuFile, ram::check_bus};

pub(super) const KEYINPUT: u32 = IO_BASE + 0x130;
pub(super) const KEY_BITS: u16 = 0x03ff;

fn work_ram(address: u32) -> bool {
    matches!(region(address), Region::ExternalRam | Region::InternalRam)
}

fn rom_offset(address: u32, bytes: u8) -> Option<u32> {
    let offset = address & 0x01ff_ffff; // Three 32 MiB Game Pak wait-state aliases.
    let end = offset + u32::from(bytes);
    // Exclude the cartridge GPIO registers and the WS2 extension used by EEPROM.
    // The trace does not include their device state.
    (matches!(region(address), Region::GamePak(_)) && address < 0x0d00_0000
        && !(offset < 0xca && end > 0xc4)).then_some(offset)
}

fn key_read(bus: &Bus) -> bool {
    !bus.write && bus.bytes == 2 && bus.address == KEYINPUT
}

pub(super) fn same_access(a: &Bus, b: &Bus) -> bool {
    (a.address, a.bytes, a.write) == (b.address, b.bytes, b.write)
}

pub(super) fn check_context(trace: &Trace) -> Result<(), String> {
    if !trace.initial_events.is_empty() || trace.steps.iter().any(|step| !step.after.is_empty()) {
        return Err("button capture contains DMA or IRQ boundary events".into());
    }
    if trace.keys & !KEY_BITS != 0 {
        return Err("capture key mask contains non-GBA bits".into());
    }
    for (index, step) in trace.steps.iter().enumerate() {
        for bus in &step.bus {
            check_bus(bus)?;
            if key_read(bus) {
                if (!bus.value as u16 & KEY_BITS) != trace.keys {
                    return Err(format!("KEYINPUT at step {index} disagrees with the captured held key mask"));
                }
            } else if !(work_ram(bus.address) || !bus.write && rom_offset(bus.address, bus.bytes).is_some()) {
                return Err(format!("unmodeled device/access at step {index}: {} ({:#010x})", Label(bus.address, bus.bytes.into()), bus.address));
            }
        }
    }
    Ok(())
}

pub(super) struct Window<'a> {
    trace: &'a Trace,
    rom: BTreeMap<u32, u8>,
    pub bus: Vec<Bus>,
    pub key_seed: u16,
    key_reads: usize,
}

impl<'a> Window<'a> {
    pub(super) fn new(trace: &'a Trace, steps: &[Step]) -> Result<Self, String> {
        let mut rom = BTreeMap::new();
        let mut ram_code = BTreeMap::new();
        for step in steps {
            let address = u32::try_from(step.address.pc).map_err(|_| "fetch address exceeds GBA bus")?;
            let bytes = if step.address.context == THUMB { 2 } else { 4 };
            if work_ram(address) {
                ram_slice(trace, address, bytes)?;
                ram_code.insert(address, address + u32::from(bytes) - 1);
            } else if let Some(offset) = rom_offset(address, bytes) {
                record_rom(&mut rom, offset, bytes, step.opcode)?;
            } else {
                return Err(format!("unmodeled instruction fetch at {address:#010x}"));
            }
        }
        let mut key_seed = None;
        let mut key_reads = 0;
        let bus: Vec<_> = steps.iter().flat_map(|step| step.bus.iter().copied()).collect();
        for access in &bus {
            if key_read(access) {
                let word = access.value as u16;
                if key_seed.replace(word).is_some_and(|earlier| earlier != word) {
                    return Err("original KEYINPUT reads do not share one held hardware word".into());
                }
                key_reads += 1;
            } else if work_ram(access.address) {
                ram_slice(trace, access.address, access.bytes)?;
                let end = access.address + u32::from(access.bytes) - 1;
                if access.write && ram_code.range(..=end).next_back().is_some_and(|(_, &last)| last >= access.address) {
                    return Err(format!("store at {:#010x} changes code within the observed prefix", access.address));
                }
            } else if let Some(offset) = rom_offset(access.address, access.bytes) {
                record_rom(&mut rom, offset, access.bytes, access.value)?;
            }
        }
        Ok(Self { trace, rom, bus, key_seed: key_seed.ok_or("no observed KEYINPUT halfword before the branch")?, key_reads })
    }

    pub(super) fn ram_ranges(&self) -> Vec<RangeInclusive<u64>> {
        self.trace.initial_ram.iter().filter(|&(&base, _)| work_ram(base)).map(|(&base, bytes)| {
            let start = u64::from(base);
            start..=start + bytes.len() as u64 - 1
        }).collect()
    }

    pub(super) fn held_word(&self, inputs: &Inputs) -> Result<u16, String> {
        let mut words = inputs.ordered_reads.values();
        if words.len() != self.key_reads {
            return Err("concolic run did not account for every ordered KEYINPUT read".into());
        }
        let first = words.next().ok_or("concolic run has no ordered KEYINPUT read")?;
        let word = first.low_u64() as u16;
        if first.width() != Width::B16 || words.any(|other| other != first) {
            return Err("independent KEYINPUT witnesses do not represent one held key mask".into());
        }
        if (word ^ self.key_seed) & !KEY_BITS != 0 {
            return Err("concolic witness changed fixed KEYINPUT high bits".into());
        }
        Ok(word)
    }
}

fn record_rom(rom: &mut BTreeMap<u32, u8>, offset: u32, bytes: u8, value: u32) -> Result<(), String> {
    for (index, byte) in value.to_le_bytes().into_iter().take(bytes.into()).enumerate() {
        if rom.insert(offset + index as u32, byte).is_some_and(|previous| previous != byte) {
            return Err(format!("inconsistent immutable Game Pak bytes at ROM offset {:#x}", offset + index as u32));
        }
    }
    Ok(())
}

fn ram_slice(trace: &Trace, address: u32, len: u8) -> Result<&[u8], String> {
    trace.initial_ram.range(..=address).next_back().and_then(|(&base, data)| {
        let offset = (address - base) as usize;
        data.get(offset..offset + usize::from(len))
    }).ok_or_else(|| format!("physical work RAM backing not captured at {address:#010x} ({len} bytes)"))
}

pub(super) struct Host<'a> {
    window: &'a Window<'a>,
    keys: u16,
    cpu: CpuFile,
    edits: BTreeMap<u32, u8>,
    bus: Vec<Bus>,
}

impl<'a> Host<'a> {
    pub(super) fn new(window: &'a Window<'a>, keys: u16) -> Result<Self, String> {
        Ok(Self { window, keys, cpu: CpuFile::new(&window.trace.initial)?, edits: BTreeMap::new(),
            bus: Vec::with_capacity(window.bus.len()) })
    }

    fn transfer(&mut self, address: u64, access: Access, value: Option<&Bits>) -> Result<Option<Bits>, String> {
        let address = u32::try_from(address).map_err(|_| "physical address exceeds GBA bus")?;
        let bytes = (access.width.bits() / 8) as u8;
        if !matches!(access.width, Width::B8 | Width::B16 | Width::B32) || access.endian != Endian::Little
            || access.align != 1 || !address.is_multiple_of(u32::from(bytes))
        {
            // Symbolic RAM indexes the actual bytes of a request; it cannot alias
            // unaligned or mirrored CPU addresses into a different RAM window.
            return Err(format!("unsupported effective access at {address:#010x}: {access:?}"));
        }
        let mut bus = Bus { address, bytes, write: value.is_some(), value: 0 };
        let index = self.bus.len();
        if !self.window.bus.get(index).is_some_and(|expected| same_access(expected, &bus)) {
            return Err(format!("bus access {index} changed shape/order: {bus:?}"));
        }
        let mut data = [0; 4];
        if work_ram(address) {
            let original = ram_slice(self.window.trace, address, bytes)?;
            if let Some(value) = value {
                bus.value = value.low_u64() as u32;
                for (i, byte) in bus.value.to_le_bytes().into_iter().take(bytes.into()).enumerate() {
                    self.edits.insert(address + i as u32, byte);
                }
            } else {
                for (i, &byte) in original.iter().enumerate() {
                    data[i] = self.edits.get(&(address + i as u32)).copied().unwrap_or(byte);
                }
            }
        } else if key_read(&bus) {
            data[..2].copy_from_slice(&self.keys.to_le_bytes());
        } else if let Some(offset) = rom_offset(address, bytes).filter(|_| !bus.write) {
            for i in 0..bytes {
                data[usize::from(i)] = *self.window.rom.get(&(offset + u32::from(i)))
                    .ok_or_else(|| format!("immutable byte not captured at {:#010x}", address + u32::from(i)))?;
            }
        } else {
            return Err(format!("unmodeled physical access: {bus:?}"));
        }
        let result = if bus.write { None } else {
            bus.value = u32::from_le_bytes(data);
            Some(Bits::from_u64(access.width, bus.value.into()))
        };
        self.bus.push(bus);
        Ok(result)
    }

    pub(super) fn finish(self, exit: Exit) -> Result<Outcome, String> {
        if self.bus.len() != self.window.bus.len() {
            return Err(format!("unconsumed bus accesses at event {}", self.bus.len()));
        }
        let cpu = self.cpu.snapshot()?;
        if exit != Exit::IndirectJump(cpu.address()) {
            return Err(format!("exit {exit:?} disagrees with CPU address {:?}", cpu.address()));
        }
        Ok(Outcome { cpu, exit, bus: self.bus, edits: self.edits })
    }
}

impl MachineEnv for Host<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(reg, width) => self.cpu.read(reg, width).map(Some),
            Event::WriteReg(reg, value) => self.cpu.write(reg, value).map(|()| None),
            Event::ReadMem(address, access) => self.transfer(address, access, None),
            Event::WriteMem(address, access, value) => self.transfer(address, access, Some(value)),
            Event::ReadInput(..) | Event::Trap(_) | Event::Barrier(_) | Event::DeviceRead(..) | Event::DeviceWrite(..) => {
                Err(format!("unmodeled IR event: {event:?}"))
            }
        }
    }
}

#[derive(Debug)]
pub(super) struct Outcome {
    cpu: Cpu,
    exit: Exit,
    bus: Vec<Bus>,
    edits: BTreeMap<u32, u8>,
}

impl Outcome {
    pub(super) fn expect_capture(&self, mut bus: impl Iterator<Item = Bus>, cpu: &Cpu, destination: Address) -> Result<(), String> {
        if self.exit != Exit::IndirectJump(destination) {
            return Err(format!("exit: expected {destination:?}, got {:?}", self.exit));
        }
        for (index, expected) in self.bus.iter().enumerate() {
            let actual = bus.next();
            if actual.as_ref() != Some(expected) {
                return Err(format!("ordered bus event {index} ({}): expected {expected:?}, got {actual:?}", Label(expected.address, expected.bytes.into())));
            }
        }
        if bus.next().is_some() {
            return Err("extra ordered bus events after prediction".into());
        }
        if &self.cpu != cpu {
            return Err(format!("CPU: expected {:?}, got {cpu:?}", self.cpu));
        }
        Ok(())
    }

    pub(super) fn expect(&self, predicted: &Self, engine: &str) -> Result<(), String> {
        predicted.expect_capture(self.bus.iter().copied(), &self.cpu, self.cpu.address())
            .map_err(|error| format!("solved {engine}: {error}"))?;
        if self.edits != predicted.edits {
            return Err(format!("solved {engine} RAM changes disagree with prediction"));
        }
        Ok(())
    }
}
