use super::{cpu::CpuFile, native, ram::{FastWindows, Ram}};
use arch_gba::{bus::GbaBus, trace::Bus};
use ir_core::ast::{Access, Bits, Endian, Width};
use ir_cranelift::{FastMemoryEnv, FastRegion};
use ir_eval::{Event, MachineEnv, trace::{Record, Replay}};

pub(super) enum Observe<'a> {
    Interpret,
    Audit(&'a mut Vec<usize>),
    Fast(&'a [usize]),
}

struct Records<'a> {
    bus: std::iter::Enumerate<std::slice::Iter<'a, Bus>>,
    skip: &'a [usize],
}

impl Iterator for Records<'_> {
    type Item = Record;

    fn next(&mut self) -> Option<Record> {
        loop {
            let (index, bus) = self.bus.next()?;
            if self.skip.first() == Some(&index) {
                self.skip = &self.skip[1..];
            } else {
                return Some(bus.record());
            }
        }
    }
}

struct Physical<'a, 'records> {
    ram: &'a Ram,
    replay: &'a mut Replay<Records<'records>>,
    inlined: bool,
}

impl MachineEnv for Physical<'_, '_> {
    fn event(&mut self, actual: Event<'_>) -> Result<Option<Bits>, String> {
        // Request identity (including actual address and write payload) is
        // checked before touching any cells, on the physical side of GbaBus.
        let observed = self.replay.event(actual)?;
        self.ram.transact(actual, observed, self.inlined)
    }
}

#[derive(Debug, Eq, PartialEq)]
struct MemoryAction {
    address: u64,
    access: Access,
    write: bool,
    value: u64,
}

pub(super) struct StepHost<'a> {
    cpu: &'a mut CpuFile,
    ram: &'a Ram,
    windows: Option<&'a FastWindows<'a>>,
    replay: Replay<Records<'a>>,
    observe: Observe<'a>,
    pending: Option<MemoryAction>,
    audited: usize,
}

impl<'a> StepHost<'a> {
    pub(super) fn new(
        cpu: &'a mut CpuFile,
        ram: &'a Ram,
        windows: Option<&'a FastWindows<'a>>,
        bus: &'a [Bus],
        observe: Observe<'a>,
    ) -> Self {
        let skip = match &observe {
            Observe::Fast(skip) => *skip,
            Observe::Interpret | Observe::Audit(_) => &[],
        };
        Self {
            cpu, ram, windows, observe,
            replay: Replay::new(Records { bus: bus.iter().enumerate(), skip }),
            pending: None,
            audited: 0,
        }
    }

    pub(super) fn finish(self) -> Result<(), String> {
        if self.pending.is_some() {
            return Err("unpaired slow memory callback at step exit".into());
        }
        self.replay.finish()
    }

    fn memory(&mut self, event: Event<'_>, inlined: bool) -> Result<Option<Bits>, String> {
        GbaBus { inner: Physical { ram: self.ram, replay: &mut self.replay, inlined } }.event(event)
    }

    fn callback(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        if self.pending.is_some() {
            return Err("slow memory callback preceded its predecessor's audit marker".into());
        }
        let result = self.memory(event, false)?;
        if matches!(self.observe, Observe::Audit(_)) {
            let (address, access, value, write) = match event {
                Event::ReadMem(address, access) => {
                    (address, access, result.as_ref().ok_or("read returned no bits")?, false)
                }
                Event::WriteMem(address, access, value) => (address, access, value, true),
                Event::ReadReg(..) | Event::WriteReg(..) | Event::ReadInput(..) | Event::Trap(_)
                | Event::Barrier(_) | Event::DeviceRead(..) | Event::DeviceWrite(..) =>
                    return Err("expected a CPU bus callback".into()),
            };
            self.pending = Some(MemoryAction { address, access, write, value: value.low_u64() });
        }
        Ok(result)
    }

    fn marker(&mut self, write: bool, width: Width, packed: &Bits) -> Result<Option<Bits>, String> {
        if !matches!(self.observe, Observe::Audit(_)) || packed.width() != Width::B64 {
            return Err("unexpected native memory marker".into());
        }
        let packed = packed.low_u64();
        let address = u64::from(packed as u32);
        let value = Bits::from_u64(width, packed >> 32);
        if value.low_u64() != packed >> 32 {
            return Err("oversized native memory marker value".into());
        }
        let access = Access { width, endian: Endian::Little, align: 1 };
        if let Some(callback) = self.pending.take() {
            let marker = MemoryAction { address, access, write, value: value.low_u64() };
            if callback != marker {
                return Err(format!("audit marker {marker:?} does not match fallback {callback:?}"));
            }
        } else {
            if !self.windows.is_some_and(|windows| windows.contains(address, width)) {
                return Err(format!("audit marker without fallback outside fast RAM at {address:#010x}"));
            }
            // Fast stores already changed the real backing; the observer must
            // never perform the store itself. A fast read's independently
            // reported payload must match the validated contents of the cells.
            if write {
                self.memory(Event::WriteMem(address, access, &value), true)?;
            } else {
                let expected = self.memory(Event::ReadMem(address, access), true)?;
                if expected.as_ref() != Some(&value) {
                    return Err(format!("inline read at {address:#010x}: expected {expected:?}, got {value:?}"));
                }
            }
            if let Observe::Audit(hits) = &mut self.observe {
                hits.push(self.audited);
            }
        }
        self.audited += 1;
        Ok(None)
    }
}

impl MachineEnv for StepHost<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(reg, width) => self.cpu.read(reg, width).map(Some),
            Event::WriteReg(reg, value) => self.cpu.write(reg, value).map(|()| None),
            Event::ReadMem(..) | Event::WriteMem(..) => self.callback(event),
            Event::DeviceWrite(id, value) => {
                let (write, width) = native::decode_marker(id)
                    .ok_or_else(|| format!("unsupported IR device {id:#x}"))?;
                self.marker(write, width, value)
            }
            Event::Trap(_) => Ok(None), // Compared as an exit, never treated as success.
            Event::ReadInput(..) | Event::DeviceRead(..) | Event::Barrier(_) => {
                Err(format!("unexpected GBA IR event: {event:?}"))
            }
        }
    }
}

impl<'a> FastMemoryEnv<'a> for StepHost<'a> {
    fn fast_regions(&self) -> &[FastRegion<'a>] {
        self.windows.map_or(&[], FastWindows::regions)
    }
}
