use ir_protocol::{AccessKind, AddrSpan, ProbeId, RuntimeError, WriteDelta};

use super::{Result, Tracee, memory::Memory};

const SLOTS: usize = 4;
const DR6: usize = 6;
const DR7: usize = 7;

struct Watch {
    id: ProbeId,
    span: AddrSpan,
    config: u64,
    baseline: Option<[u8; 8]>,
}

#[derive(Default)]
pub(super) struct Watches([Option<Watch>; SLOTS]);

pub(super) struct Hit {
    pub id: ProbeId,
    pub delta: Option<WriteDelta>,
}

impl Watches {
    pub fn install(&mut self, child: &Tracee, memory: &Memory, id: ProbeId, span: AddrSpan, access: AccessKind) -> Result<()> {
        let len = match span.len {
            1 => 0b00,
            2 => 0b01,
            4 => 0b11,
            8 => 0b10,
            _ => return Err(RuntimeError::InvalidProbe),
        };
        let rw = match access {
            AccessKind::Write => 0b01,
            AccessKind::ReadWrite => 0b11,
            AccessKind::Read => return Err(RuntimeError::InvalidProbe),
        };
        if !span.start.is_multiple_of(span.len) { return Err(RuntimeError::MisalignedMemory(span)); }
        let slot = self.0.iter().position(Option::is_none).ok_or(RuntimeError::InvalidProbe)?;
        let baseline = Some(memory.watch_bytes(child, span)?);
        let watch = Watch { id, span, config: rw | (len << 2), baseline };
        // Program a disabled slot first. Only the final DR7 write enables it.
        child.set_debug(slot, span.start)?;
        child.set_debug(DR6, 0)?;
        self.0[slot] = Some(watch);
        if let Err(error) = child.set_debug(DR7, self.control()) {
            self.0[slot] = None;
            return Err(error.into());
        }
        Ok(())
    }

    pub fn remove(&mut self, child: &Tracee, id: ProbeId, live: bool) -> Result<()> {
        let slot = self.0.iter().position(|w| w.as_ref().is_some_and(|w| w.id == id)).expect("installed watch");
        self.0[slot] = None;
        if live { child.set_debug(DR7, self.control())?; }
        Ok(())
    }

    fn control(&self) -> u64 {
        let mut dr7 = 0;
        for (i, watch) in self.0.iter().enumerate() {
            if let Some(watch) = watch {
                dr7 |= 1 << (i * 2);
                dr7 |= watch.config << (16 + i * 4);
            }
        }
        dr7
    }

    pub fn owned(&self, status: u64) -> u64 {
        let mut mask = 0;
        for (i, watch) in self.0.iter().enumerate() {
            if watch.is_some() { mask |= 1 << i; }
        }
        status & mask
    }

    pub fn refresh(&mut self, child: &Tracee, memory: &Memory) -> Result<()> {
        for watch in self.0.iter_mut().flatten() {
            watch.baseline = Some(memory.watch_bytes(child, watch.span)?);
        }
        Ok(())
    }

    /// Advance *all* fired baselines before publishing the first event. A
    /// failed read invalidates the baseline rather than merging two stores.
    pub fn sample(&mut self, child: &Tracee, memory: &Memory, fired: u64) -> [Option<Hit>; SLOTS] {
        std::array::from_fn(|i| {
            if fired & (1 << i) == 0 { return None; }
            let watch = self.0[i].as_mut()?;
            let now = memory.watch_bytes(child, watch.span).ok();
            let old = std::mem::replace(&mut watch.baseline, now);
            let len = watch.span.len as usize;
            let delta = old.zip(now).map(|(old, new)| WriteDelta {
                old_bytes: old[..len].to_vec(),
                new_bytes: new[..len].to_vec(),
            });
            Some(Hit { id: watch.id, delta })
        })
    }
}
