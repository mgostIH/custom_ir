//! Import a version-1 mGBA trace at the physical GBA data bus.
//!
//! Instruction results precede any external boundary transitions. This parser checks
//! the stream's structure and continuity; it does not execute its instructions or
//! derive the final RAM snapshot from the recorded writes.
use std::{
    collections::BTreeMap,
    io::{BufRead, Read},
};

use ir_core::{
    ast::{Access, Bits, Endian, Width},
    provenance::Address,
};
use ir_eval::trace::{Record, Request};

use crate::{
    ARM, THUMB,
    bus::{Region, region},
    cpu::Mode,
};

const MAX_SNAPSHOT_BYTES: usize = 512 * 1024;
const MAX_SNAPSHOT_RANGES: usize = 256;
const MAX_LINE_BYTES: usize = 2 * MAX_SNAPSHOT_BYTES + 128;
const MAX_INPUT_BYTES: usize = 128 * 1024 * 1024;
const MAX_STEPS: usize = 1 << 18;
const MAX_EVENTS: usize = 1 << 20;
const CPSR_MODE: u32 = 0x1f;
const FIQ_MODE: u32 = 0x11;
const IRQ_MODE: u32 = 0x12;
const CPSR_T: u32 = 1 << 5;
const CPSR_I: u32 = 1 << 7;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Cpu {
    pub cpsr: u32,
    pub regs: [u32; 16],
}

impl Cpu {
    /// Address of the next instruction, not the pipelined architectural PC read.
    pub fn address(&self) -> Address {
        Address {
            context: if self.cpsr & CPSR_T == 0 { ARM } else { THUMB },
            pc: self.regs[15].into(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Bus {
    pub write: bool,
    pub bytes: u8,
    pub address: u32,
    pub value: u32,
}

impl Bus {
    /// Convert a successful physical transaction without reapplying CPU-side
    /// alignment, mirroring, or rotation. Panics for an unrepresentable width/value.
    pub fn record(&self) -> Record {
        let width = match self.bytes {
            1 => Width::B8,
            2 => Width::B16,
            4 => Width::B32,
            _ => panic!("invalid GBA trace bus width"),
        };
        assert!(
            value_fits(self.bytes, self.value),
            "oversized GBA trace bus value"
        );
        let access = Access {
            width,
            endian: Endian::Little,
            align: self.bytes.into(),
        };
        let address = self.address.into();
        let value = Bits::from_u64(width, self.value.into());
        if self.write {
            Record {
                request: Request::WriteMem(address, access, value),
                outcome: Ok(None),
            }
        } else {
            Record {
                request: Request::ReadMem(address, access),
                outcome: Ok(Some(value)),
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Boundary {
    Dma { channel: u8, event: Bus },
    Irq { entered: bool, state: Cpu },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Step {
    pub address: Address,
    pub opcode: u32,
    pub bus: Vec<Bus>,
    /// Instruction result before external events.
    pub state: Cpu,
    pub indirect: Option<Address>,
    pub after: Vec<Boundary>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Trace {
    pub version: String,
    pub rom_sha1: [u8; 20],
    pub frame: u32,
    pub keys: u16,
    pub initial: Cpu,
    pub final_state: Cpu,
    pub initial_ram: BTreeMap<u32, Vec<u8>>,
    pub final_ram: BTreeMap<u32, Vec<u8>>,
    pub initial_events: Vec<Boundary>,
    pub steps: Vec<Step>,
}

impl Trace {
    pub fn parse(reader: impl BufRead) -> Result<Self, String> {
        let mut lines = Lines {
            reader,
            buffer: Vec::new(),
            number: 0,
            bytes: 0,
        };
        let mut line = lines.next()?;
        line.expect("mgba-trace")?;
        if line.token("format version")? != "1" || line.token("platform")? != "gba-le" {
            return Err(line.error("unsupported trace version or platform"));
        }
        line.finish()?;

        let mut line = lines.next()?;
        line.expect("meta")?;
        let version = line.token("mGBA version")?;
        if version.len() > 128 || !version.bytes().all(|b| b.is_ascii_graphic()) {
            return Err(line.error("invalid mGBA version"));
        }
        let version = version.to_owned();
        let digest = line.token("ROM SHA-1")?.as_bytes();
        if digest.len() != 40 || !digest.iter().all(|&b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            return Err(line.error("ROM SHA-1 must be 40 lowercase hex digits"));
        }
        let mut rom_sha1 = [0; 20];
        for (byte, pair) in rom_sha1.iter_mut().zip(digest.as_chunks::<2>().0) {
            *byte = hex_byte(pair).ok_or_else(|| line.error("invalid ROM SHA-1"))?;
        }
        let frame = line.hex("frame")?;
        let keys = line.hex("key mask")?;
        if keys > 0x3ff {
            return Err(line.error("key mask contains non-GBA bits"));
        }
        line.finish()?;

        let mut line = lines.next()?;
        line.expect("initial")?;
        let initial = line.cpu()?;
        let mut initial_ram = BTreeMap::new();
        let mut total_bytes = 0;
        let mut line = lines.next()?;
        while line.kind == "ram" {
            line.ram(&mut initial_ram, &mut total_bytes, None)?;
            line = lines.next()?;
        }
        if initial_ram.is_empty() {
            return Err(line.error("missing initial RAM snapshots"));
        }

        let mut current = initial;
        let mut initial_events = Vec::new();
        let mut steps = Vec::<Step>::new();
        let mut events = 0;
        while line.kind != "final" {
            match line.kind {
                "step" => {
                    if steps.len() == MAX_STEPS {
                        return Err(line.error("too many steps"));
                    }
                    let address = line.address()?;
                    if address != current.address() {
                        return Err(line.error(format_args!(
                            "step address {address:?} does not match boundary CPU address {:?}",
                            current.address()
                        )));
                    }
                    let opcode = line.hex("opcode")?;
                    if address.context == THUMB && opcode > u32::from(u16::MAX) {
                        return Err(line.error("Thumb opcode exceeds 16 bits"));
                    }
                    line.finish()?;
                    let mut bus = Vec::new();
                    line = lines.next()?;
                    while matches!(line.kind, "read" | "write") {
                        line.count_event(&mut events)?;
                        let write = line.kind == "write";
                        bus.push(line.bus(write)?);
                        line = lines.next()?;
                    }
                    line.expect("state")?;
                    current = line.cpu()?;
                    line = lines.next()?;
                    let indirect = if line.kind == "edge" {
                        let from = line.address()?;
                        let to = line.address()?;
                        line.finish()?;
                        if from != address || to != current.address() {
                            return Err(
                                line.error("edge does not match step and result addresses")
                            );
                        }
                        line = lines.next()?;
                        Some(to)
                    } else {
                        None
                    };
                    steps.push(Step {
                        address,
                        opcode,
                        bus,
                        state: current,
                        indirect,
                        after: Vec::new(),
                    });
                    continue;
                }
                "dma" | "irq" => {
                    line.count_event(&mut events)?;
                    let event = line.boundary(&mut current)?;
                    steps
                        .last_mut()
                        .map_or(&mut initial_events, |step| &mut step.after)
                        .push(event);
                }
                _ => return Err(line.error("expected step, dma, irq, or final")),
            }
            line = lines.next()?;
        }
        let final_state = line.cpu()?;
        if final_state != current {
            return Err(line.error("final CPU state does not match the last boundary state"));
        }

        let mut final_ram = BTreeMap::new();
        let mut total_bytes = 0;
        let mut line = lines.next()?;
        while line.kind == "endram" {
            line.ram(&mut final_ram, &mut total_bytes, Some(&initial_ram))?;
            line = lines.next()?;
        }
        line.expect("end")?;
        line.finish()?;
        if final_ram.len() != initial_ram.len() {
            return Err(line.error("missing final RAM snapshot ranges"));
        }
        lines.finish()?;

        Ok(Self {
            version,
            rom_sha1,
            frame,
            keys: keys as u16,
            initial,
            final_state,
            initial_ram,
            final_ram,
            initial_events,
            steps,
        })
    }
}

struct Lines<R> {
    reader: R,
    buffer: Vec<u8>,
    number: usize,
    bytes: usize,
}

impl<R: BufRead> Lines<R> {
    fn next(&mut self) -> Result<Line<'_>, String> {
        self.number += 1;
        self.buffer.clear();
        let mut limited = self.reader.by_ref().take((MAX_LINE_BYTES + 1) as u64);
        let size = limited
            .read_until(b'\n', &mut self.buffer)
            .map_err(|error| format!("line {}: {error}", self.number))?;
        if size == 0 {
            return Err(format!("line {}: unexpected end of trace", self.number));
        }
        if size > MAX_LINE_BYTES {
            return Err(format!("line {}: line exceeds size limit", self.number));
        }
        self.bytes += size;
        if self.bytes > MAX_INPUT_BYTES {
            return Err(format!("line {}: trace exceeds size limit", self.number));
        }
        let bytes = self
            .buffer
            .strip_suffix(b"\n")
            .ok_or_else(|| format!("line {}: missing terminating newline", self.number))?;
        let bytes = bytes.strip_suffix(b"\r").unwrap_or(bytes);
        let text = std::str::from_utf8(bytes)
            .map_err(|_| format!("line {}: invalid text", self.number))?;
        let mut fields = text.split([' ', '\t']);
        let kind = fields
            .find(|field| !field.is_empty())
            .ok_or_else(|| format!("line {}: empty line", self.number))?;
        Ok(Line {
            kind,
            fields,
            number: self.number,
        })
    }

    fn finish(&mut self) -> Result<(), String> {
        let number = self.number + 1;
        if self
            .reader
            .fill_buf()
            .map_err(|error| format!("line {number}: {error}"))?
            .is_empty()
        {
            Ok(())
        } else {
            Err(format!("line {number}: trailing data after end"))
        }
    }
}

struct Line<'a> {
    kind: &'a str,
    fields: std::str::Split<'a, [char; 2]>,
    number: usize,
}

impl<'a> Line<'a> {
    fn error(&self, reason: impl std::fmt::Display) -> String {
        format!("line {}: {reason}", self.number)
    }

    fn token(&mut self, field: &str) -> Result<&'a str, String> {
        self.fields
            .find(|token| !token.is_empty())
            .ok_or_else(|| self.error(format_args!("missing {field}")))
    }

    fn hex(&mut self, field: &str) -> Result<u32, String> {
        let token = self.token(field)?;
        let invalid = || self.error(format_args!("invalid hex {field}"));
        // from_str_radix accepts a leading +, which is not part of the wire format.
        if token.len() > 8 || token.starts_with('+') {
            return Err(invalid());
        }
        u32::from_str_radix(token, 16).map_err(|_| invalid())
    }

    fn expect(&self, kind: &str) -> Result<(), String> {
        if self.kind != kind {
            return Err(self.error(format_args!("expected {kind}")));
        }
        Ok(())
    }

    fn finish(&mut self) -> Result<(), String> {
        if self.fields.any(|token| !token.is_empty()) {
            return Err(self.error("unexpected extra field"));
        }
        Ok(())
    }

    fn cpu(&mut self) -> Result<Cpu, String> {
        let cpsr = self.hex("CPSR")?;
        Mode::decode(cpsr).map_err(|error| self.error(error))?;
        let mut regs = [0; 16];
        for reg in &mut regs {
            *reg = self.hex("register")?;
        }
        self.finish()?;
        let cpu = Cpu { cpsr, regs };
        self.aligned_pc(cpu.address())?;
        Ok(cpu)
    }

    fn address(&mut self) -> Result<Address, String> {
        let pc = self.hex("PC")?.into();
        let context = match self.token("instruction mode")? {
            "a" => ARM,
            "t" => THUMB,
            _ => return Err(self.error("instruction mode must be a or t")),
        };
        let address = Address { context, pc };
        self.aligned_pc(address)?;
        Ok(address)
    }

    fn aligned_pc(&self, address: Address) -> Result<(), String> {
        let align = if address.context == THUMB { 2 } else { 4 };
        if !address.pc.is_multiple_of(align) {
            return Err(self.error("misaligned instruction PC"));
        }
        Ok(())
    }

    fn count_event(&self, events: &mut usize) -> Result<(), String> {
        if *events == MAX_EVENTS {
            return Err(self.error("too many events"));
        }
        *events += 1;
        Ok(())
    }

    fn bus(&mut self, write: bool) -> Result<Bus, String> {
        let bytes = match self.token("bus width")? {
            "1" => 1,
            "2" => 2,
            "4" => 4,
            _ => return Err(self.error("bus width must be 1, 2, or 4 bytes")),
        };
        let address = self.hex("bus address")?;
        let value = self.hex("bus value")?;
        self.finish()?;
        if address % u32::from(bytes) != 0 {
            return Err(self.error("misaligned physical bus address"));
        }
        if region(address) == Region::GamePakSave && bytes != 1 {
            return Err(self.error("Game Pak save bus transactions must be bytes"));
        }
        if !value_fits(bytes, value) {
            return Err(self.error("bus value exceeds transfer width"));
        }
        Ok(Bus {
            write,
            bytes,
            address,
            value,
        })
    }

    fn boundary(&mut self, current: &mut Cpu) -> Result<Boundary, String> {
        if self.kind == "dma" {
            let channel = self.hex("DMA channel")?;
            if channel > 3 {
                return Err(self.error("DMA channel must be 0 through 3"));
            }
            let write = match self.token("DMA direction")? {
                "r" => false,
                "w" => true,
                _ => return Err(self.error("DMA direction must be r or w")),
            };
            return Ok(Boundary::Dma {
                channel: channel as u8,
                event: self.bus(write)?,
            });
        }

        let entered = match self.token("IRQ direction")? {
            "enter" => true,
            "exit" => false,
            _ => return Err(self.error("IRQ direction must be enter or exit")),
        };
        let state = self.cpu()?;
        if entered {
            if current.cpsr & CPSR_I != 0 {
                return Err(self.error("IRQ entered with interrupts masked"));
            }
            let expected_cpsr = (current.cpsr & !(CPSR_T | CPSR_MODE)) | CPSR_I | IRQ_MODE;
            if state.cpsr != expected_cpsr
                || state.regs[15] != 0x18
                || state.regs[14] != current.regs[15].wrapping_add(4)
            {
                return Err(self.error("invalid IRQ entry CPSR, vector, or link register"));
            }
        } else if current.cpsr & CPSR_MODE != IRQ_MODE {
            return Err(self.error("IRQ exit outside IRQ mode"));
        }
        // FIQ has a separate r8-r12 bank. r0-r7 never change banks.
        let shared = if current.cpsr & CPSR_MODE == FIQ_MODE || state.cpsr & CPSR_MODE == FIQ_MODE {
            8
        } else {
            13
        };
        if current.regs[..shared] != state.regs[..shared] {
            return Err(self.error("IRQ boundary changed shared registers"));
        }
        *current = state;
        Ok(Boundary::Irq { entered, state })
    }

    fn ram(
        &mut self,
        ranges: &mut BTreeMap<u32, Vec<u8>>,
        total_bytes: &mut usize,
        initial: Option<&BTreeMap<u32, Vec<u8>>>,
    ) -> Result<(), String> {
        let base = self.hex("RAM base")?;
        let data = self.token("RAM bytes")?.as_bytes();
        self.finish()?;
        if data.len() % 2 != 0 {
            return Err(self.error("RAM hex data has odd length"));
        }
        let len = data.len() / 2;
        if len + *total_bytes > MAX_SNAPSHOT_BYTES || ranges.len() == MAX_SNAPSHOT_RANGES {
            return Err(self.error("RAM snapshot exceeds size limit"));
        }
        let end = u64::from(base) + len as u64;
        if end > 1u64 << 32 {
            return Err(self.error("RAM range exceeds 32-bit address space"));
        }
        let overlaps_before = ranges.range(..=base).next_back().is_some_and(|(&start, bytes)| {
            u64::from(start) + bytes.len() as u64 > u64::from(base)
        });
        let overlaps_after = ranges
            .range(base..)
            .next()
            .is_some_and(|(&start, _)| end > u64::from(start));
        if overlaps_before || overlaps_after {
            return Err(self.error("overlapping or duplicate RAM range"));
        }
        if initial.is_some_and(|ranges| ranges.get(&base).map(Vec::len) != Some(len)) {
            return Err(self.error("final RAM range does not match initial RAM range"));
        }
        let mut bytes = Vec::with_capacity(len);
        for pair in data.as_chunks::<2>().0 {
            bytes.push(hex_byte(pair).ok_or_else(|| self.error("invalid RAM hex data"))?);
        }
        ranges.insert(base, bytes);
        *total_bytes += len;
        Ok(())
    }
}

fn value_fits(bytes: u8, value: u32) -> bool {
    bytes == 4 || value < (1 << (bytes * 8))
}

fn hex_byte(pair: &[u8]) -> Option<u8> {
    fn nibble(byte: u8) -> Option<u8> {
        match byte {
            b'0'..=b'9' => Some(byte - b'0'),
            b'a'..=b'f' => Some(byte - b'a' + 10),
            b'A'..=b'F' => Some(byte - b'A' + 10),
            _ => None,
        }
    }
    Some((nibble(pair[0])? << 4) | nibble(pair[1])?)
}
