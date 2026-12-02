//! Record or consume ordered architectural requests at one `MachineEnv` boundary.
//! Record and replay the same IR level and the same side of any bus adapter. A
//! physical device log is not a log of CPU register accesses. No emulator-specific
//! file format, instruction timing, or implicit initial RAM state is assumed.
use crate::{Event, MachineEnv, MachineEvent};
use ir_core::ast::Bits;

impl<T> MachineEvent<T> {
    fn map_write<'a, U>(&'a self, payload: impl FnOnce(&'a T) -> U) -> MachineEvent<U> {
        match self {
            Self::ReadReg(r, w) => MachineEvent::ReadReg(*r, *w),
            Self::WriteReg(r, v) => MachineEvent::WriteReg(*r, payload(v)),
            Self::ReadMem(a, m) => MachineEvent::ReadMem(*a, *m),
            Self::WriteMem(a, m, v) => MachineEvent::WriteMem(*a, *m, payload(v)),
            Self::Trap(r) => MachineEvent::Trap(*r),
            Self::Barrier(r) => MachineEvent::Barrier(*r),
            Self::DeviceRead(id, w) => MachineEvent::DeviceRead(*id, *w),
            Self::DeviceWrite(id, v) => MachineEvent::DeviceWrite(*id, payload(v)),
        }
    }
}

/// One imported host interaction, including a rejected request if the host faulted.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Record {
    pub request: MachineEvent<Bits>,
    pub outcome: Result<Option<Bits>, String>,
}

impl Record {
    pub fn capture(event: Event<'_>, outcome: &Result<Option<Bits>, String>) -> Self {
        Self {
            request: event.map_write(|v| (*v).clone()),
            outcome: outcome.clone(),
        }
    }
}

/// A streaming tap: the sink borrows the actual request and reply after the host
/// runs. A sink can persist them directly or call `Record::capture` to retain them.
/// A sink error stops execution; the host operation must not be retried.
pub struct Recorder<'a, H, S> {
    host: &'a mut H,
    sink: S,
}

impl<'a, H, S> Recorder<'a, H, S>
where
    S: FnMut(Event<'_>, &Result<Option<Bits>, String>) -> Result<(), String>,
{
    pub fn new(host: &'a mut H, sink: S) -> Self {
        Self { host, sink }
    }
}

impl<H: MachineEnv, S> MachineEnv for Recorder<'_, H, S>
where
    S: FnMut(Event<'_>, &Result<Option<Bits>, String>) -> Result<(), String>,
{
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        let outcome = self.host.event(event);
        (self.sink)(event, &outcome)?;
        outcome
    }
}

/// A host backed by an imported event stream, not by live memory or devices.
/// Requests must agree exactly, including write bits, width, endianness and alignment.
pub struct Replay<I> {
    records: I,
    index: usize,
    diverged: bool,
}

impl<I: Iterator<Item = Record>> Replay<I> {
    pub fn new(records: I) -> Self {
        Self {
            records,
            index: 0,
            diverged: false,
        }
    }

    /// Check the other direction of agreement: the run did not stop early.
    /// This compares host interactions only; compare the machine's `Exit` separately.
    pub fn finish(mut self) -> Result<(), String> {
        if self.diverged {
            Err(format!("trace diverged at event {}", self.index))
        } else if self.records.next().is_some() {
            Err(format!("unconsumed trace at event {}", self.index))
        } else {
            Ok(())
        }
    }
}

impl<I: Iterator<Item = Record>> MachineEnv for Replay<I> {
    fn event(&mut self, actual: Event<'_>) -> Result<Option<Bits>, String> {
        if std::mem::replace(&mut self.diverged, true) {
            return Err(format!("trace already diverged at event {}", self.index));
        }
        let record = self
            .records
            .next()
            .ok_or_else(|| format!("trace ended before event {}: {actual:?}", self.index))?;
        let expected = record.request.map_write(|v| v);
        if actual != expected {
            return Err(format!(
                "trace event {}: expected {expected:?}, got {actual:?}",
                self.index
            ));
        }
        self.index += 1;
        self.diverged = false;
        record.outcome
    }
}
