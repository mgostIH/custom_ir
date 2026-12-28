//! Safe synchronous IRPB client and server-side capability dispatch.

use std::{collections::{BTreeMap, BTreeSet, VecDeque}, io::{Read, Write}, sync::Arc};

use arch_common::MachineTarget;
use crate::{AttestationReport, Capability, CheckpointId, EventPayload, ImageContract, LoadedObject, MAX_QUEUED_EVENT_BYTES, MutableMachine, ObservableMachine, PartialState, Placement, ProbeId, ProbeSpec, ProtocolError, ReversibleMachine, RunUntil, RuntimeError, RuntimeEvent, StateDelta, StateQuery, StopReport, ThreadInfo, insert_loaded_object, validate_loaded_objects};
use crate::check_epoch;

pub mod protocol;
pub use protocol::{CAP_ASYNC_INTERRUPT, CAP_HW_WATCHPOINT, CAP_MUTATE, CAP_OBSERVE, CAP_REVERSIBLE, CAP_THREADS, Capabilities};
pub use protocol::{IrpbVersion, V9Message};
use protocol::{Message, read_expected, write_message, write_versioned};

pub struct TransportMachine<R, W> {
    reader: R,
    writer: W,
    contract: ImageContract,
    attestation: AttestationReport,
    objects: Arc<Vec<LoadedObject>>,
    inventories: BTreeMap<u64, Arc<Vec<LoadedObject>>>,
    pending: VecDeque<RuntimeEvent>,
    pending_bytes: usize,
    capabilities: Capabilities,
    version: IrpbVersion,
    closed: bool,
}

impl<R: Read, W: Write> TransportMachine<R, W> {
    /// Require the expected image identity and static coordinate convention.
    /// The peer is authoritative for the actual runtime placement.
    pub fn connect(reader: R, writer: W, expected: &ImageContract) -> Result<Self, RuntimeError> {
        Self::connect_negotiated(reader, writer, expected, IrpbVersion::V8)
    }

    /// The offer is communicated at channel setup; see [`IrpbVersion`].
    /// An unmodified v8 server always receives the original v8 Hello.
    pub fn connect_negotiated(mut reader: R, mut writer: W, expected: &ImageContract, offer: IrpbVersion) -> Result<Self, RuntimeError> {
        let arch = expected.target;
        write_message(&mut writer, arch, &Message::Hello { target: arch, sha1: expected.sha1, static_base: expected.placement.static_base })?;
        let (version, response) = protocol::read_hello_response(&mut reader, arch, offer)?;
        if let Message::Error(error) = response { return Err(error); }
        let Message::HelloResponse { contract, capabilities, objects, attestation } = response else {
            return Err(ProtocolError::UnexpectedResponse.into());
        };
        verify_contract(&contract, expected)?;
        contract.placement.validate()?;
        validate_loaded_objects(&objects)?;
        attestation.validate()?;
        require(capabilities, Capability::Observe)?;
        Ok(Self { reader, writer, contract, attestation, objects: Arc::new(objects), inventories: BTreeMap::new(),
            pending: VecDeque::new(), pending_bytes: 0, capabilities, version, closed: false })
    }

    pub fn capabilities(&self) -> Capabilities { self.capabilities }
    pub fn version(&self) -> IrpbVersion { self.version }

    pub fn refresh_attestation(&mut self) -> Result<AttestationReport, RuntimeError> {
        let res = self.exchange(Message::QueryAttestation, 0x8e, |message| {
            if let Message::QueryAttestationResponse(report) = message { Some(report) } else { None }
        }).and_then(|updated| {
            updated.validate()?;
            Ok(updated)
        });
        match res {
            Ok(updated) => {
                self.attestation.merge_conservative(&updated);
                Ok(self.attestation.clone())
            }
            Err(err) => {
                // Fail closed so stale verified status cannot survive a failed refresh.
                self.attestation.evidence_level = crate::EvidenceLevel::Diverged;
                self.attestation.verified_bytes = 0;
                self.attestation.detail = Some(crate::truncate_attestation_detail(format!("failed to refresh attestation: {err}")));
                Err(err)
            }
        }
    }

    pub fn into_streams(self) -> (R, W) { (self.reader, self.writer) }
    pub fn streams_mut(&mut self) -> (&mut R, &mut W) { (&mut self.reader, &mut self.writer) }

    fn drain_remote(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> {
        let mut received: Vec<RuntimeEvent> = Vec::new();
        let mut received_bytes = 0;
        let mut staged_objects = self.objects.clone();
        let mut failure = None;
        for page in 0..protocol::MAX_DRAIN_PAGES {
            let response = self.exchange(Message::DrainEvents, 0x86, |message| {
                if let Message::DrainEventsResponse { more, events } = message && (!more || !events.is_empty()) {
                    Some((more, events))
                } else { None }
            });
            let (more, events) = match response {
                Ok(page) => page,
                // A framed error does not terminate an announced continuation.
                // Discard the whole batch through its terminal page.
                Err(error) if page != 0 && !self.closed => {
                    if failure.is_none() {
                        received = Vec::new();
                        failure = Some(error);
                    }
                    continue;
                }
                Err(error) => return Err(error),
            };
            let mut previous = received.last().map(|event| event.epoch);
            for event in &events {
                if failure.is_none() && let Some(last) = previous && let Err(error) = check_epoch(last, event.epoch) {
                    failure = Some(error);
                    received = Vec::new();
                }
                previous = Some(event.epoch);
                received_bytes += event.retained_bytes();
            }
            if received_bytes > MAX_QUEUED_EVENT_BYTES {
                self.closed = true;
                return Err(RuntimeError::EventQueueFull);
            }
            if failure.is_none() {
                for event in &events {
                    if let EventPayload::ObjectMapped { object } = &event.payload
                        && let Err(error) = insert_loaded_object(Arc::make_mut(&mut staged_objects), object.clone())
                    {
                        failure = Some(error);
                        received = Vec::new();
                        break;
                    }
                }
            }
            if failure.is_none() {
                if received.is_empty() { received = events; } else { received.extend(events); }
            }
            if !more {
                if let Some(error) = failure {
                    return Err(error);
                }
                self.objects = staged_objects;
                return Ok(received);
            }
        }
        self.closed = true;
        Err(RuntimeError::DrainPageLimit)
    }

    /// Restore after the session drained events and then mappings at its old
    /// cursor. In v9 no RPC may intervene between DrainMappings and Restore.
    /// V8 keeps its original implicit event drain.
    pub fn restore_after_drain(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        self.restore_inner(id, self.version == IrpbVersion::V8)
    }

    fn restore_inner(&mut self, id: CheckpointId, sync_events: bool) -> Result<(), RuntimeError> {
        require(self.capabilities, Capability::Reversible)?;
        let saved = self.inventories.get(&id.0).ok_or(RuntimeError::UnknownCheckpoint(id))?.clone();
        if sync_events {
            self.sync_pending()?;
        }
        self.exchange(Message::Restore(id), 0x89, |message| matches!(message, Message::RestoreResponse).then_some(()))?;
        self.objects = saved;
        Ok(())
    }

    fn sync_pending(&mut self) -> Result<(), RuntimeError> {
        let events = self.drain_remote()?;
        let added: usize = events.iter().map(RuntimeEvent::retained_bytes).sum();
        if self.pending_bytes.saturating_add(added) > MAX_QUEUED_EVENT_BYTES {
            self.closed = true;
            return Err(RuntimeError::EventQueueFull);
        }
        if let (Some(last), Some(first)) = (self.pending.back(), events.first()) {
            check_epoch(last.epoch, first.epoch)?;
        }
        self.pending_bytes += added;
        self.pending.extend(events);
        Ok(())
    }

    fn exchange<T>(&mut self, request: Message, tag: u8, response: impl FnOnce(Message) -> Option<T>) -> Result<T, RuntimeError> {
        self.send(|writer, arch, version| write_versioned(writer, arch, version, &request), tag, response)
    }

    fn sync_attestation_after_dispatch(&mut self, ok: bool, op: &str) -> Result<(), RuntimeError> {
        if self.closed {
            if !ok {
                self.attestation.evidence_level = crate::EvidenceLevel::Diverged;
                self.attestation.verified_bytes = 0;
                self.attestation.detail = Some(crate::truncate_attestation_detail(format!(
                    "{op} failed and transport closed; execution state is diverged"
                )));
            }
            return Ok(());
        }
        match self.refresh_attestation() {
            Ok(_) => Ok(()),
            Err(err) if ok => Err(err),
            Err(err) => {
                // Keep the original dispatch error while never exposing stale verified status.
                self.attestation.evidence_level = if self.closed {
                    crate::EvidenceLevel::Diverged
                } else {
                    self.attestation.evidence_level.meet(crate::EvidenceLevel::Unverified)
                };
                self.attestation.verified_bytes = 0;
                self.attestation.detail = Some(crate::truncate_attestation_detail(format!(
                    "attestation refresh after failed {op} failed: {err}"
                )));
                Ok(())
            }
        }
    }

    fn send<T>(&mut self, request: impl FnOnce(&mut W, MachineTarget, IrpbVersion) -> Result<(), RuntimeError>, tag: u8, response: impl FnOnce(Message) -> Option<T>) -> Result<T, RuntimeError> {
        let mut sent = false;
        self.send_tracked(request, tag, &mut sent, response)
    }

    fn send_tracked<T>(&mut self, request: impl FnOnce(&mut W, MachineTarget, IrpbVersion) -> Result<(), RuntimeError>, tag: u8, sent: &mut bool, response: impl FnOnce(Message) -> Option<T>) -> Result<T, RuntimeError> {
        if self.closed { return Err(ProtocolError::Closed.into()); }
        if let Err(error) = request(&mut self.writer, self.contract.target, self.version) {
            // Encoding happens before any write. Only an I/O failure makes the
            // stream unusable for the next (independent) request.
            if matches!(error, RuntimeError::Io(_)) { self.closed = true; }
            return Err(error);
        }
        *sent = true;
        match required(&mut self.reader, self.contract.target, self.version, Some(&self.contract.placement), |actual| actual == tag || actual == 0xff) {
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

fn required(input: &mut impl Read, arch: MachineTarget, version: IrpbVersion, placement: Option<&Placement>, allowed: impl FnOnce(u8) -> bool) -> Result<Message, RuntimeError> {
    read_expected(input, arch, version, placement, allowed)?.ok_or(ProtocolError::Closed.into())
}

impl<R: Read, W: Write> ObservableMachine for TransportMachine<R, W> {
    fn contract(&self) -> &ImageContract { &self.contract }

    fn irpb_version(&self) -> IrpbVersion { self.version }

    fn drain_mappings(&mut self) -> Result<crate::MappingBatch, RuntimeError> {
        self.exchange(Message::V9(V9Message::DrainMappings), 0x8f, |reply| {
            let Message::V9(V9Message::DrainMappingsResponse(batch)) = reply else { return None };
            Some(batch)
        })
    }

    fn coverage_bitmap(&mut self, window: crate::CoverageWindow) -> Result<crate::CoverageBitmap, RuntimeError> {
        self.exchange(Message::V9(V9Message::CoverageBitmap(window)), 0x90, |reply| {
            let Message::V9(V9Message::CoverageBitmapResponse(bitmap)) = reply else { return None };
            (bitmap.window == window).then_some(bitmap)
        })
    }

    fn capture_code(&mut self, request: &crate::CodeSnapshotRequest) -> Result<crate::CodeSnapshotCapture, RuntimeError> {
        self.send(|writer, arch, version| protocol::write_capture(writer, arch, version, request), 0x91, |reply| {
            let Message::V9(V9Message::CodeSnapshotCaptureResponse(capture)) = reply else { return None };
            request.matches(&capture).then_some(capture)
        })
    }

    fn attestation(&self) -> AttestationReport { self.attestation.clone() }

    fn loaded_objects(&self) -> &[LoadedObject] { &self.objects }

    fn snapshot(&mut self, query: &StateQuery) -> Result<PartialState, RuntimeError> {
        query.validate()?;
        self.send(|writer, arch, version| protocol::write_snapshot(writer, arch, version, query), 0x82, |message| {
            let Message::SnapshotResponse(state) = message else { return None; };
            query.validate_result(&state).ok()?;
            Some(state)
        })
    }

    fn install(&mut self, spec: ProbeSpec) -> Result<ProbeId, RuntimeError> {
        spec.validate_for_arch(self.contract.target)?;
        let id = self.exchange(Message::Install(spec), 0x83, |message| if let Message::InstallResponse(id) = message { Some(id) } else { None })?;
        if let Err(err) = self.refresh_attestation() {
            // Preserve the acknowledged ProbeId so the caller does not orphan it,
            // while failing closed without ever upgrading from Diverged.
            self.attestation.evidence_level = if self.closed {
                crate::EvidenceLevel::Diverged
            } else {
                self.attestation.evidence_level.meet(crate::EvidenceLevel::Unverified)
            };
            self.attestation.verified_bytes = 0;
            self.attestation.detail = Some(crate::truncate_attestation_detail(format!(
                "attestation refresh after install failed: {err}"
            )));
        }
        Ok(id)
    }

    fn remove(&mut self, id: ProbeId) -> Result<(), RuntimeError> {
        self.exchange(Message::Remove(id), 0x84, |message| matches!(message, Message::RemoveResponse).then_some(()))
    }

    fn run(&mut self, until: RunUntil) -> Result<StopReport, RuntimeError> {
        let res = self.exchange(Message::Run(until), 0x85, |message| if let Message::RunResponse(stop) = message { Some(stop) } else { None });
        self.sync_attestation_after_dispatch(res.is_ok(), "run")?;
        res
    }

    fn drain_events(&mut self) -> Result<Vec<RuntimeEvent>, RuntimeError> {
        let mut out: Vec<RuntimeEvent> = self.pending.drain(..).collect();
        self.pending_bytes = 0;
        let remote = self.drain_remote()?;
        if let (Some(last), Some(first)) = (out.last(), remote.first()) {
            check_epoch(last.epoch, first.epoch)?;
        }
        out.extend(remote);
        Ok(out)
    }

    fn list_threads(&mut self) -> Result<Vec<ThreadInfo>, RuntimeError> {
        require(self.capabilities, Capability::Threads)?;
        self.exchange(Message::ListThreads, 0x8b, |message| {
            if let Message::ListThreadsResponse(threads) = message { Some(threads) } else { None }
        })
    }

    fn select_thread(&mut self, thread_id: &str) -> Result<(), RuntimeError> {
        require(self.capabilities, Capability::Threads)?;
        self.exchange(Message::SelectThread(thread_id.to_owned()), 0x8c, |message| {
            matches!(message, Message::SelectThreadResponse).then_some(())
        })
    }

    fn interrupt(&mut self) -> Result<StopReport, RuntimeError> {
        require(self.capabilities, Capability::AsyncInterrupt)?;
        let res = self.exchange(Message::Interrupt, 0x8d, |message| {
            if let Message::InterruptResponse(stop) = message { Some(stop) } else { None }
        });
        self.sync_attestation_after_dispatch(res.is_ok(), "interrupt")?;
        res
    }
}

impl<R: Read, W: Write> MutableMachine for TransportMachine<R, W> {
    fn apply(&mut self, delta: &StateDelta) -> Result<(), RuntimeError> {
        require(self.capabilities, Capability::Mutate)?;
        crate::contract::validate_regs(self.contract.target, &delta.regs)?;
        let mut sent = false;
        let result = self.send_tracked(|writer, arch, version| protocol::write_apply(writer, arch, version, delta), 0x87, &mut sent, |message| matches!(message, Message::ApplyResponse).then_some(()));
        if result.is_err() && (sent || self.closed) && self.closed {
            // Ambiguous transmission or lost reply: never keep cached verified status.
            self.attestation.evidence_level = crate::EvidenceLevel::Diverged;
            self.attestation.verified_bytes = 0;
            self.attestation.detail = Some(crate::truncate_attestation_detail(
                "apply reply lost or transport failed; execution state is diverged".into(),
            ));
        } else if sent && !self.closed {
            // Sync CodeGeneration / Diverged status after both success and non-fatal failure.
            let refresh = self.refresh_attestation();
            if result.is_ok() {
                refresh?;
            }
        }
        result
    }
}

impl<R: Read, W: Write> ReversibleMachine for TransportMachine<R, W> {
    fn checkpoint(&mut self) -> Result<CheckpointId, RuntimeError> {
        require(self.capabilities, Capability::Reversible)?;
        self.sync_pending()?;
        let id = self.exchange(Message::Checkpoint, 0x88, |message| if let Message::CheckpointResponse(id) = message { Some(id) } else { None })?;
        let std::collections::btree_map::Entry::Vacant(slot) = self.inventories.entry(id.0) else {
            self.closed = true;
            return Err(ProtocolError::UnexpectedResponse.into());
        };
        slot.insert(Arc::clone(&self.objects));
        Ok(id)
    }

    fn restore(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        self.restore_inner(id, true)
    }

    fn release_checkpoint(&mut self, id: CheckpointId) -> Result<(), RuntimeError> {
        require(self.capabilities, Capability::Reversible)?;
        if !self.inventories.contains_key(&id.0) { return Err(RuntimeError::UnknownCheckpoint(id)); }
        self.exchange(Message::ReleaseCheckpoint(id), 0x8a, |message| matches!(message, Message::ReleaseCheckpointResponse).then_some(()))?;
        self.inventories.remove(&id.0);
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ServerLimits { pub max_steps: u64 }

impl Default for ServerLimits {
    fn default() -> Self { Self { max_steps: 1_000_000 } }
}

enum OptionalRequest { Apply(StateDelta), Checkpoint, Restore(CheckpointId), Release(CheckpointId) }

impl OptionalRequest {
    fn capability(&self) -> Capability {
        match self { Self::Apply(_) => Capability::Mutate, Self::Checkpoint | Self::Restore(_) | Self::Release(_) => Capability::Reversible }
    }
}

fn dispatch_reversible<M: ReversibleMachine>(machine: &mut M, request: OptionalRequest) -> Result<Message, RuntimeError> {
    match request {
        OptionalRequest::Apply(_) => Err(RuntimeError::UnsupportedCapability(Capability::Mutate)),
        OptionalRequest::Checkpoint => machine.checkpoint().map(Message::CheckpointResponse),
        OptionalRequest::Restore(id) => machine.restore(id).map(|()| Message::RestoreResponse),
        OptionalRequest::Release(id) => machine.release_checkpoint(id).map(|()| Message::ReleaseCheckpointResponse),
    }
}

/// Dispatch one stream to a typed machine until EOF.
pub fn serve<R: Read, W: Write, M: MutableMachine + ReversibleMachine>(reader: R, writer: W, machine: &mut M, caps: Capabilities) -> Result<(), RuntimeError> {
    serve_with_limits(reader, writer, machine, caps, ServerLimits::default())
}

type ReleaseFn<M> = fn(&mut M, CheckpointId) -> Result<(), RuntimeError>;

struct SessionLeases<'a, M> {
    machine: &'a mut M,
    ids: BTreeSet<u64>,
    release: Option<ReleaseFn<M>>,
}

impl<M> Drop for SessionLeases<'_, M> {
    fn drop(&mut self) {
        if let Some(release) = self.release {
            let ids = std::mem::take(&mut self.ids);
            for id in ids {
                let _ = release(self.machine, CheckpointId(id));
            }
        }
    }
}

fn release_reversible<M: ReversibleMachine>(machine: &mut M, id: CheckpointId) -> Result<(), RuntimeError> {
    machine.release_checkpoint(id)
}

pub fn serve_with_limits<R: Read, W: Write, M: MutableMachine + ReversibleMachine>(reader: R, writer: W, machine: &mut M, caps: Capabilities, limits: ServerLimits) -> Result<(), RuntimeError> {
    serve_inner(reader, writer, machine, caps, limits, Some(release_reversible::<M>), |m, request| match request {
        OptionalRequest::Apply(delta) => m.apply(&delta).map(|()| Message::ApplyResponse),
        request @ (OptionalRequest::Checkpoint | OptionalRequest::Restore(_) | OptionalRequest::Release(_)) => dispatch_reversible(m, request),
    })
}

/// Serve a mutable backend without advertising or implementing checkpoints.
pub fn serve_mutable<R: Read, W: Write, M: MutableMachine>(
    reader: R, writer: W, machine: &mut M, caps: Capabilities,
) -> Result<(), RuntimeError> {
    if caps.supports(Capability::Reversible) {
        return Err(RuntimeError::UnsupportedCapability(Capability::Reversible));
    }
    serve_inner(reader, writer, machine, caps, ServerLimits::default(), None, |m, request| match request {
        OptionalRequest::Apply(delta) => m.apply(&delta).map(|()| Message::ApplyResponse),
        OptionalRequest::Checkpoint | OptionalRequest::Restore(_) | OptionalRequest::Release(_) =>
            Err(RuntimeError::UnsupportedCapability(Capability::Reversible)),
    })
}

/// Serve a reversible backend without advertising or implementing mutation.
pub fn serve_reversible<R: Read, W: Write, M: ReversibleMachine>(
    reader: R, writer: W, machine: &mut M, caps: Capabilities, limits: ServerLimits,
) -> Result<(), RuntimeError> {
    if caps.supports(Capability::Mutate) {
        return Err(RuntimeError::UnsupportedCapability(Capability::Mutate));
    }
    serve_inner(reader, writer, machine, caps, limits, Some(release_reversible::<M>), dispatch_reversible)
}

/// Expose an observable backend without requiring mutation or checkpoint implementations.
pub fn serve_observable<R: Read, W: Write, M: ObservableMachine>(reader: R, writer: W, machine: &mut M, limits: ServerLimits) -> Result<(), RuntimeError> {
    let caps = Capabilities::from_bits(CAP_OBSERVE)?;
    serve_inner(reader, writer, machine, caps, limits, None, |_, request| Err(RuntimeError::UnsupportedCapability(request.capability())))
}

fn serve_inner<R: Read, W: Write, M: ObservableMachine>(
    mut reader: R, mut writer: W, machine: &mut M, capabilities: Capabilities, limits: ServerLimits,
    release: Option<ReleaseFn<M>>,
    mut optional: impl FnMut(&mut M, OptionalRequest) -> Result<Message, RuntimeError>,
) -> Result<(), RuntimeError> {
    let actual = machine.contract();
    let actual_arch = actual.target;
    let Message::Hello { target: arch, sha1, static_base } = required(&mut reader, actual_arch, IrpbVersion::V8, None, |tag| tag == 0x01)? else {
        return Err(ProtocolError::UnexpectedResponse.into());
    };
    let expected = ImageContract { target: arch, sha1, placement: Placement { static_base, runtime_base: 0, mapping_spans: vec![] } };
    let admitted = verify_contract(actual, &expected).and_then(|()| actual.placement.validate()).and_then(|()| require(capabilities, Capability::Observe));
    if let Err(error) = admitted {
        write_message(&mut writer, arch, &Message::Error(error))?;
        return Ok(());
    }
    let objects = machine.loaded_objects().to_vec();
    if let Err(error) = validate_loaded_objects(&objects) {
        write_message(&mut writer, arch, &Message::Error(error))?;
        return Ok(());
    }
    let attestation = machine.attestation();
    if let Err(error) = attestation.validate() {
        write_message(&mut writer, arch, &Message::Error(error))?;
        return Ok(());
    }
    let version = machine.irpb_version();
    write_versioned(&mut writer, arch, version, &Message::HelloResponse { contract: actual.clone(), capabilities, objects, attestation })?;
    let mut leases = SessionLeases { machine, ids: BTreeSet::new(), release };
    let mut pending = VecDeque::new();
    let last_request = match version { IrpbVersion::V8 => 0x0e, IrpbVersion::V9 => 0x11 };
    while let Some(request) = read_expected(&mut reader, arch, version, None, |tag| (0x02..=last_request).contains(&tag))? {
        let mut dispatch = |machine: &mut M, request: OptionalRequest| {
            require(capabilities, request.capability())?;
            optional(machine, request)
        };
        let response = match request {
            Message::Snapshot(query) => leases.machine.snapshot(&query).map(Message::SnapshotResponse),
            Message::Install(spec) => leases.machine.install(spec).map(Message::InstallResponse),
            Message::Remove(id) => leases.machine.remove(id).map(|()| Message::RemoveResponse),
            Message::Run(RunUntil::Steps(requested)) if requested > limits.max_steps => {
                Err(RuntimeError::StepBudgetExceeded { requested, max_steps: limits.max_steps })
            }
            Message::Run(until) => leases.machine.run(until).map(Message::RunResponse),
            Message::DrainEvents => {
                let ready = if pending.is_empty() {
                    leases.machine.drain_events().and_then(|events| {
                        if events.iter().map(RuntimeEvent::retained_bytes).sum::<usize>() > MAX_QUEUED_EVENT_BYTES {
                            return Err(RuntimeError::EventQueueFull);
                        }
                        pending = events.into();
                        Ok(())
                    })
                } else { Ok(()) };
                if let Err(error) = ready { Err(error) } else {
                    match protocol::write_event_page(&mut writer, arch, version, &pending) {
                        Ok(count) => { pending.drain(..count); continue; }
                        Err(error @ RuntimeError::Io(_)) => return Err(error),
                        // Discard the rest of the tainted batch so the next drain cannot read its suffix.
                        Err(error) => { pending.clear(); Err(error) }
                    }
                }
            }
            Message::Apply(delta) => dispatch(leases.machine, OptionalRequest::Apply(delta)),
            Message::Checkpoint => {
                let reply = dispatch(leases.machine, OptionalRequest::Checkpoint);
                if let Ok(Message::CheckpointResponse(id)) = &reply {
                    leases.ids.insert(id.0);
                }
                reply
            }
            Message::Restore(id) => {
                require(capabilities, Capability::Reversible)
                    .and_then(|()| {
                        if !leases.ids.contains(&id.0) {
                            Err(RuntimeError::UnknownCheckpoint(id))
                        } else {
                            optional(leases.machine, OptionalRequest::Restore(id))
                        }
                    })
            }
            Message::ReleaseCheckpoint(id) => {
                require(capabilities, Capability::Reversible)
                    .and_then(|()| {
                        if !leases.ids.contains(&id.0) {
                            Err(RuntimeError::UnknownCheckpoint(id))
                        } else {
                            let reply = optional(leases.machine, OptionalRequest::Release(id));
                            if reply.is_ok() {
                                leases.ids.remove(&id.0);
                            }
                            reply
                        }
                    })
            }
            Message::ListThreads => require(capabilities, Capability::Threads)
                .and_then(|()| leases.machine.list_threads())
                .map(Message::ListThreadsResponse),
            Message::SelectThread(id) => require(capabilities, Capability::Threads)
                .and_then(|()| leases.machine.select_thread(&id))
                .map(|()| Message::SelectThreadResponse),
            Message::Interrupt => require(capabilities, Capability::AsyncInterrupt)
                .and_then(|()| leases.machine.interrupt())
                .map(Message::InterruptResponse),
            Message::QueryAttestation => Ok(Message::QueryAttestationResponse(leases.machine.attestation())),
            Message::V9(request) => match request {
                V9Message::DrainMappings => leases.machine.drain_mappings().map(V9Message::DrainMappingsResponse),
                V9Message::CoverageBitmap(window) => leases.machine.coverage_bitmap(window).and_then(|bitmap| {
                    if bitmap.window != window {
                        return Err(RuntimeError::Trace("adapter returned a different coverage window".into()));
                    }
                    Ok(V9Message::CoverageBitmapResponse(bitmap))
                }),
                V9Message::CodeSnapshotCapture(request) => leases.machine.capture_code(&request).and_then(|capture| {
                    if !request.matches(&capture) {
                        return Err(RuntimeError::Trace("adapter returned different code ranges or contexts".into()));
                    }
                    Ok(V9Message::CodeSnapshotCaptureResponse(capture))
                }),
                V9Message::DrainMappingsResponse(_) | V9Message::CoverageBitmapResponse(_) | V9Message::CodeSnapshotCaptureResponse(_) =>
                    return Err(ProtocolError::UnexpectedResponse.into()),
            }.map(Message::V9),
            Message::Hello { .. } | Message::HelloResponse { .. } | Message::SnapshotResponse(_) | Message::InstallResponse(_) | Message::RemoveResponse | Message::RunResponse(_) | Message::DrainEventsResponse { .. } | Message::ApplyResponse | Message::CheckpointResponse(_) | Message::RestoreResponse | Message::ReleaseCheckpointResponse | Message::ListThreadsResponse(_) | Message::SelectThreadResponse | Message::InterruptResponse(_) | Message::QueryAttestationResponse(_) | Message::Error(_) => return Err(ProtocolError::UnexpectedResponse.into()),
        };
        let reply = response.unwrap_or_else(Message::Error);
        if let Err(error) = write_versioned(&mut writer, arch, version, &reply) {
            if let RuntimeError::Protocol(ProtocolError::Oversized(len)) = error {
                write_versioned(&mut writer, arch, version, &Message::Error(RuntimeError::FrameTooLarge(len)))?;
            } else if let RuntimeError::Protocol(_) = error {
                write_versioned(&mut writer, arch, version, &Message::Error(error))?;
            } else { return Err(error); }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod v9_tests;
