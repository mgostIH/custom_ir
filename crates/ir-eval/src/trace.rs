//! Record or consume ordered architectural requests at one `MachineEnv` boundary.
//! Record and replay the same IR level and the same side of any bus adapter. A
//! physical device log is not a log of CPU register accesses. No emulator-specific
//! file format, instruction timing, or implicit initial RAM state is assumed.
use crate::{Event, MachineEnv};
use ir_core::ast::{Access, BarrierReason, Bits, RegId, TrapReason, Width};

/// Owned wire-format-neutral counterpart to the borrowed execution event.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Request {
    ReadReg(RegId, Width),
    WriteReg(RegId, Bits),
    ReadMem(u64, Access),
    WriteMem(u64, Access, Bits),
    ReadInput(u32, Width),
    Trap(TrapReason),
    Barrier(BarrierReason),
    DeviceRead(u32, Width),
    DeviceWrite(u32, Bits),
}

impl From<Event<'_>> for Request {
    fn from(event: Event<'_>) -> Self {
        match event {
            Event::ReadReg(r, w) => Self::ReadReg(r, w),
            Event::WriteReg(r, v) => Self::WriteReg(r, v.clone()),
            Event::ReadMem(a, m) => Self::ReadMem(a, m),
            Event::WriteMem(a, m, v) => Self::WriteMem(a, m, v.clone()),
            Event::ReadInput(id, w) => Self::ReadInput(id, w),
            Event::Trap(r) => Self::Trap(r),
            Event::Barrier(r) => Self::Barrier(r),
            Event::DeviceRead(id, w) => Self::DeviceRead(id, w),
            Event::DeviceWrite(id, v) => Self::DeviceWrite(id, v.clone()),
        }
    }
}

impl Request {
    /// Borrow the recorded request without reallocating its write payload.
    pub fn as_event(&self) -> Event<'_> {
        match self {
            Self::ReadReg(r, w) => Event::ReadReg(*r, *w),
            Self::WriteReg(r, v) => Event::WriteReg(*r, v),
            Self::ReadMem(a, m) => Event::ReadMem(*a, *m),
            Self::WriteMem(a, m, v) => Event::WriteMem(*a, *m, v),
            Self::ReadInput(id, w) => Event::ReadInput(*id, *w),
            Self::Trap(r) => Event::Trap(*r),
            Self::Barrier(r) => Event::Barrier(*r),
            Self::DeviceRead(id, w) => Event::DeviceRead(*id, *w),
            Self::DeviceWrite(id, v) => Event::DeviceWrite(*id, v),
        }
    }
}

/// One imported host interaction, including a rejected request if the host faulted.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Record {
    pub request: Request,
    pub outcome: Result<Option<Bits>, String>,
}

impl Record {
    pub fn capture(event: Event<'_>, outcome: &Result<Option<Bits>, String>) -> Self {
        Self {
            request: event.into(),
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
    fn observations(&mut self) -> Option<&mut crate::ObservationState> {
        self.host.observations()
    }

    fn memory_address(&self, operand: &Bits) -> u64 {
        self.host.memory_address(operand)
    }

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
    sign_extend_addresses: bool,
    observations: Option<crate::ObservationState>,
}

impl<I: Iterator<Item = Record>> Replay<I> {
    pub fn new(records: I) -> Self {
        Self {
            records,
            index: 0,
            diverged: false,
            sign_extend_addresses: false,
            observations: None,
        }
    }

    pub fn with_sign_extend_addresses(mut self, enabled: bool) -> Self {
        self.sign_extend_addresses = enabled;
        self
    }

    pub fn with_observations(mut self, observations: crate::ObservationState) -> Self {
        self.observations = Some(observations);
        self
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
    fn observations(&mut self) -> Option<&mut crate::ObservationState> {
        self.observations.as_mut()
    }

    fn memory_address(&self, operand: &Bits) -> u64 {
        if self.sign_extend_addresses {
            operand.low_u64() as i32 as i64 as u64
        } else {
            operand.low_u64()
        }
    }

    fn event(&mut self, actual: Event<'_>) -> Result<Option<Bits>, String> {
        if std::mem::replace(&mut self.diverged, true) {
            return Err(format!("trace already diverged at event {}", self.index));
        }
        let record = self
            .records
            .next()
            .ok_or_else(|| format!("trace ended before event {}: {actual:?}", self.index))?;
        let expected = record.request.as_event();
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
