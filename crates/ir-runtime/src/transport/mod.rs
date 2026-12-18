//! Safe synchronous IRPB client and server-side capability dispatch.

use std::io::{Read, Write};

use crate::{Arch, Capability, CheckpointId, ImageContract, MutableMachine, ObservableMachine, PartialState, Placement, ProbeId, ProbeSpec, ProtocolError, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StateQuery, StopReport};

pub mod protocol;
pub use protocol::{CAP_HW_WATCHPOINT, CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, Capabilities};
use protocol::{Message, read_message, write_message};

pub struct TransportMachine<R, W> {
    reader: R,
    writer: W,
    contract: ImageContract,
    capabilities: Capabilities,
    closed: bool,
}

impl<R: Read, W: Write> TransportMachine<R, W> {
    /// Require the expected image identity and static coordinate convention.
    /// The peer is authoritative for the actual runtime placement.
    pub fn connect(mut reader: R, mut writer: W, expected: &ImageContract) -> Result<Self, RuntimeError> {
        let arch = expected.arch;
        write_message(&mut writer, arch, &Message::Hello { arch, sha1: expected.sha1, static_base: expected.placement.static_base })?;
        let response = required(&mut reader, arch)?;
        if let Message::Error(error) = response { return Err(error); }
        let Message::HelloResponse { contract, capabilities } = response else {
            return Err(ProtocolError::UnexpectedResponse.into());
        };
        verify_contract(&contract, expected)?;
        contract.placement.validate()?;
        require(capabilities, Capability::Observe)?;
        Ok(Self { reader, writer, contract, capabilities, closed: false })
    }

    pub fn capabilities(&self) -> Capabilities { self.capabilities }

    pub fn into_streams(self) -> (R, W) { (self.reader, self.writer) }

    fn exchange<T>(&mut self, request: Message, response: impl FnOnce(Message) -> Option<T>) -> Result<T, RuntimeError> {
        self.send(|writer, arch| write_message(writer, arch, &request), response)
    }

    fn send<T>(&mut self, request: impl FnOnce(&mut W, Arch) -> Result<(), RuntimeError>, response: impl FnOnce(Message) -> Option<T>) -> Result<T, RuntimeError> {
        if self.closed { return Err(ProtocolError::Closed.into()); }
        if let Err(error) = request(&mut self.writer, self.contract.arch) {
            // Encoding happens before any write. Only an I/O failure makes the
            // stream unusable for the next (independent) request.
            if matches!(error, RuntimeError::Io(_)) { self.closed = true; }
            return Err(error);
        }
        match required(&mut self.reader, self.contract.arch) {
            Ok(Message::Error(error)) => Err(error),
            Ok(message) => response(message).ok_or_else(|| { self.closed = true; ProtocolError::UnexpectedResponse.into() }),
            Err(error) => { self.closed = true; Err(error) }
        }
    }
}

fn verify_contract(actual: &ImageContract, expected: &ImageContract) -> Result<(), RuntimeError> {
    actual.verify_identity(expected)?;
    if actual.placement.static_base != expected.placement.static_base {
        return Err(RuntimeError::StaticPlacementMismatch { expected: expected.placement.static_base, actual: actual.placement.static_base });
    }
    Ok(())
}

fn require(caps: Capabilities, capability: Capability) -> Result<(), RuntimeError> {
    if caps.supports(capability) { Ok(()) } else { Err(RuntimeError::UnsupportedCapability(capability)) }
}

fn required(input: &mut impl Read, arch: Arch) -> Result<Message, RuntimeError> {
    read_message(input, arch)?.ok_or(ProtocolError::Closed.into())
}

impl<R: Read, W: Write> ObservableMachine for TransportMachine<R, W> {
    fn contract(&self) -> &ImageContract { &self.contract }

    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError> {
        self.send(|writer, arch| protocol::write_snapshot(writer, arch, query), |message| if let Message::SnapshotResponse(state) = message { Some(state) } else { None })
    }

    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> {
        spec.validate()?;
        self.exchange(Message::Install(spec), |message| if let Message::InstallResponse(id) = message { Some(id) } else { None })
    }

    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> {
        self.exchange(Message::Remove(id), |message| matches!(message, Message::RemoveResponse).then_some(()))
    }

    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> {
        self.exchange(Message::Run(until), |message| if let Message::RunResponse(stop) = message { Some(stop) } else { None })
    }

    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> {
        self.exchange(Message::DrainEvents, |message| if let Message::DrainEventsResponse(events) = message { Some(events) } else { None })
    }
}

impl<R: Read, W: Write> MutableMachine for TransportMachine<R, W> {
    fn apply(&mut self, delta: &StateDelta) -> Result<(), RuntimeError> {
        require(self.capabilities, Capability::Mutate)?;
        self.send(|writer, arch| protocol::write_apply(writer, arch, delta), |message| matches!(message, Message::ApplyResponse).then_some(()))
    }
}

impl<R: Read, W: Write> ReversibleMachine for TransportMachine<R, W> {
    fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError> {
        require(self.capabilities, Capability::Reversible)?;
        self.exchange(Message::Checkpoint, |message| if let Message::CheckpointResponse(id) = message { Some(id) } else { None })
    }

    fn restore(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        require(self.capabilities, Capability::Reversible)?;
        self.exchange(Message::Restore(id), |message| matches!(message, Message::RestoreResponse).then_some(()))
    }
}

/// Dispatch one stream to a typed machine until EOF. Unadvertised operations
/// are rejected before reaching the machine. Malformed requests fail closed.
pub fn serve<R: Read, W: Write, M: MutableMachine + ReversibleMachine>(mut reader: R, mut writer: W, machine: &mut M, capabilities: Capabilities) -> Result<(), RuntimeError> {
    let actual = machine.contract();
    let actual_arch = actual.arch;
    let Message::Hello { arch, sha1, static_base } = required(&mut reader, actual_arch)? else {
        return Err(ProtocolError::UnexpectedResponse.into());
    };
    let expected = ImageContract { arch, sha1, placement: Placement { static_base, runtime_base: 0, mapping_spans: vec![] } };
    let admitted = verify_contract(actual, &expected).and_then(|()| actual.placement.validate()).and_then(|()| require(capabilities, Capability::Observe));
    if let Err(error) = admitted {
        write_message(&mut writer, arch, &Message::Error(error))?;
        return Ok(());
    }
    write_message(&mut writer, arch, &Message::HelloResponse { contract: actual.clone(), capabilities })?;
    while let Some(request) = read_message(&mut reader, arch)? {
        let response = match request {
            Message::Snapshot(query) => machine.snapshot(&query).map(Message::SnapshotResponse),
            Message::Install(spec) => spec.validate().and_then(|()| machine.install(spec)).map(Message::InstallResponse),
            Message::Remove(id) => machine.remove(id).map(|()| Message::RemoveResponse),
            Message::Run(until) => machine.run(until).map(Message::RunResponse),
            Message::DrainEvents => machine.drain_events().map(Message::DrainEventsResponse),
            Message::Apply(delta) => require(capabilities, Capability::Mutate).and_then(|()| machine.apply(&delta)).map(|()| Message::ApplyResponse),
            Message::Checkpoint => require(capabilities, Capability::Reversible).and_then(|()| machine.checkpoint()).map(Message::CheckpointResponse),
            Message::Restore(id) => require(capabilities, Capability::Reversible).and_then(|()| machine.restore(id)).map(|()| Message::RestoreResponse),
            Message::Hello { .. } | Message::HelloResponse { .. } | Message::SnapshotResponse(_) | Message::InstallResponse(_) | Message::RemoveResponse | Message::RunResponse(_) | Message::DrainEventsResponse(_) | Message::ApplyResponse | Message::CheckpointResponse(_) | Message::RestoreResponse | Message::Error(_) => return Err(ProtocolError::UnexpectedResponse.into()),
        };
        write_message(&mut writer, arch, &response.unwrap_or_else(Message::Error))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
