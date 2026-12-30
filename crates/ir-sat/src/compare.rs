//! Relational checking of two verified L1 subjects. Inputs are matched by parameter
//! position, register identity, RAM address and host-read (ordinal, width). An immutable
//! overlay belongs to the program, not to the shared mutable RAM. The contract does
//! not silently equate different addresses, ignore a fault, or assume termination.
use std::collections::{BTreeMap, BTreeSet, HashMap, hash_map::Entry};

use arch_common::{abi::SYSV, registers::x86};
use ir_core::{ast::{Access, BlockId, Endian, Function, RegId, Width}, provenance::Address};
use ir_passes::ReadOnlyImage;
use sat_smt::{Kind, RomId, RomTable, Solver, Term, Terms};

use crate::equiv::{PrivateStack, RamCounterexample, RamExit, RamLimits, relational};
pub use relational::{StreamSchedule, compare_stream, register_widths};
pub use relational::differential::{
    IoDifferential, IoFill, IoOutcome, IoReplay, IoSearch, IoSearchLimits, IoWitness,
};

/// Public projection: the entire integer result and a prefix of the output
/// object. The remaining bytes are still writable, not extra input padding.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct IoObservation {
    pub result: RegId,
    pub output_bytes: u8,
}

impl Default for IoObservation {
    fn default() -> Self {
        Self { result: SYSV.results[0], output_bytes: DisjointIoDomain::OUTPUT_CAPACITY }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IoFaultPolicy { NoTrapOverreadOrUnauthorizedWrite }

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IoReturnPolicy { RestoreAndReturn }

/// Normal form of `sysv_flat_ram_disjoint_io_v1`. The version fixes the
/// argument registers, shared immutable input, shared arbitrary initial output,
/// independent private stacks and side-local immutable images (`Contract::sides`).
/// Only occupied bytes require a mapping. The return slot is not scratch.
/// No sampling limit or solver fuel enters this type.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct DisjointIoDomain {
    min_len: u64,
    max_len: Option<u64>,
    observation: IoObservation,
    stack_bytes: u64,
}

impl DisjointIoDomain {
    pub const POLICY: &'static str = "sysv_flat_ram_disjoint_io_v1";
    pub const OUTPUT_CAPACITY: u8 = 64;
    pub const FAULT_POLICY: IoFaultPolicy = IoFaultPolicy::NoTrapOverreadOrUnauthorizedWrite;
    pub const RETURN_POLICY: IoReturnPolicy = IoReturnPolicy::RestoreAndReturn;
    pub const TERMINATION: crate::receipt::Termination = crate::receipt::Termination::Total;

    /// Inclusive endpoints. `None` admits every architecturally valid span.
    pub fn new(min_len: u64, max_len: Option<u64>) -> Result<Self, String> {
        if max_len.is_some_and(|max| max < min_len) || min_len > 1 << 47 {
            return Err("empty disjoint I/O length domain".into());
        }
        Ok(Self { min_len, max_len, observation: IoObservation::default(), stack_bytes: 4096 })
    }

    pub fn with_observation(mut self, observation: IoObservation) -> Result<Self, String> {
        if observation.result != SYSV.results[0] || observation.output_bytes > Self::OUTPUT_CAPACITY {
            return Err("invalid disjoint I/O observation".into());
        }
        self.observation = observation;
        Ok(self)
    }

    /// Bytes available below each entry SP, in addition to the ABI return word.
    pub fn with_stack_bytes(mut self, bytes: u64) -> Result<Self, String> {
        if bytes > (1 << 47) - 8 { return Err("stack cannot fit in a canonical half".into()); }
        self.stack_bytes = bytes;
        Ok(self)
    }

    pub const fn min_len(self) -> u64 { self.min_len }
    pub const fn max_len(self) -> Option<u64> { self.max_len }
    pub const fn observation(self) -> IoObservation { self.observation }
    pub const fn stack_bytes(self) -> u64 { self.stack_bytes }
    pub const fn input_pointer(self) -> RegId { SYSV.args[0] }
    pub const fn input_length(self) -> RegId { SYSV.args[1] }
    pub const fn output_pointer(self) -> RegId { SYSV.args[2] }
    pub const fn stack_pointer(self) -> RegId { SYSV.stack_pointer }

    pub fn admits_length(self, len: u64) -> bool {
        len >= self.min_len && self.max_len.is_none_or(|max| len <= max)
    }
}

/// One concrete environment, not part of the universal length/placement domain.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IoPlacement {
    pub input: u64,
    pub output: u64,
    pub stack_pointer: [u64; 2],
    pub return_pc: [u64; 2],
}

impl IoPlacement {
    pub fn validate(self, domain: DisjointIoDomain, len: u64, sides: &[Side<'_>; 2]) -> Result<(), String> {
        use crate::footprint::ByteRange;
        if !domain.admits_length(len) { return Err("input length outside domain".into()); }
        let mut occupied = Vec::with_capacity(4);
        if len != 0 { occupied.push(io_span(self.input, len)?); }
        occupied.push(io_span(self.output, DisjointIoDomain::OUTPUT_CAPACITY.into())?);
        for (&sp, &pc) in self.stack_pointer.iter().zip(&self.return_pc) {
            if sp % 16 != 8 || sp.checked_add(8).is_none() || !x86::canonical(pc) {
                return Err("invalid ABI stack or return token".into());
            }
            let low = sp.checked_sub(domain.stack_bytes).ok_or("stack underflow")?;
            occupied.push(io_span(low, domain.stack_bytes + 8)?);
        }
        for (i, &span) in occupied.iter().enumerate() {
            if occupied[..i].iter().any(|other: &ByteRange| other.overlaps(span)) {
                return Err("overlapping I/O or stack spans".into());
            }
        }
        for side in sides {
            side.validate_io()?;
            for (base, last) in side.ranges() {
                let image = io_span(base, last - base + 1)?;
                if occupied.iter().any(|span| span.overlaps(image)) {
                    return Err("I/O or stack overlaps immutable image".into());
                }
            }
        }
        Ok(())
    }
}

pub(crate) fn io_span(base: u64, len: u64) -> Result<crate::footprint::ByteRange, String> {
    let span = crate::footprint::ByteRange::checked(base, len)?;
    let last = base + (len - 1);
    if !x86::canonical(base) || !x86::canonical(last) || base >> 47 != last >> 47 {
        return Err("noncanonical disjoint I/O span".into());
    }
    Ok(span)
}

/// Keep retry scope and the public unknown kind independent of the diagnostic.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RamFailure {
    Unsupported,
    OpenControl,
    Replay,
    Contract,
    SegmentBudget,
    RetainedRom,
    DomainBudget,
    SolverBudget,
    SolverIncomplete,
    SolverInternal,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct RamError {
    pub failure: RamFailure,
    pub reason: String,
}

impl RamFailure {
    pub(crate) fn solver(reason: &sat_smt::Reason) -> Self {
        use sat_smt::Reason;
        match reason {
            Reason::TickLimit | Reason::RefinementLimit | Reason::GateLimit | Reason::TermLimit => Self::SolverBudget,
            Reason::Incomplete(_) => Self::SolverIncomplete,
            Reason::Internal(_) => Self::SolverInternal,
        }
    }

    pub(crate) fn error(self, reason: impl Into<String>) -> RamError {
        RamError { failure: self, reason: reason.into() }
    }

    pub(crate) fn kind(self) -> &'static str {
        match self {
            Self::OpenControl => "open_cfg",
            Self::Replay => "replay",
            Self::Contract => "contract",
            Self::SegmentBudget | Self::RetainedRom | Self::DomainBudget | Self::SolverBudget => "budget",
            Self::Unsupported | Self::SolverIncomplete | Self::SolverInternal => "unsupported",
        }
    }
}

impl From<String> for RamError {
    fn from(reason: String) -> Self { RamFailure::Unsupported.error(reason) }
}

impl From<&str> for RamError {
    fn from(reason: &str) -> Self { RamFailure::Unsupported.error(reason) }
}

impl From<RamError> for String {
    fn from(error: RamError) -> Self { error.reason }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Observe {
    /// Terminal kind/reason, outputs, selected registers, control target, first
    /// fault and architectural notifications at their host ordinals.
    #[default]
    Return,
    /// Also ordered external events and their live public RAM/register snapshots.
    Events,
    /// Also final public RAM, even at a fault.
    Ram,
}

/// Symbolic construction work per relational segment, including per-byte span guards.
pub const SEGMENT_WORK: usize = 250_000;

/// Maximum immutable byte storage retained by one relational solver.
pub const MAX_ROM_BYTES: usize = 64 * 1024 * 1024;

#[derive(Debug)]
pub struct Table {
    pub base: u64,
    pub bytes: Vec<u8>,
}

impl Table {
    pub(crate) fn last(&self) -> u64 { self.base + (self.bytes.len() - 1) as u64 }

    pub(crate) fn byte(&self, at: u64) -> Option<u8> {
        self.bytes.get(usize::try_from(at.checked_sub(self.base)?).ok()?).copied()
    }
}

/// Validated, borrowed loader bytes, including spans used by discovery folding.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Immutable<'a>(pub(crate) &'a [(u64, &'a [u8])]);

impl<'a> Immutable<'a> {
    pub fn spans(self) -> &'a [(u64, &'a [u8])] { self.0 }
}

impl<'a> From<&'a ReadOnlyImage<'_>> for Immutable<'a> {
    fn from(image: &'a ReadOnlyImage<'_>) -> Self { Self(image.ranges()) }
}

#[derive(Debug, Default)]
pub struct Side<'a> {
    pub table: Option<Table>,
    pub image: Immutable<'a>,
}

impl Side<'_> {
    pub(crate) fn validate_io(&self) -> Result<(), String> {
        if let Some(t) = &self.table {
            let overlay = io_span(t.base, t.bytes.len() as u64)?;
            for &(base, bytes) in self.image.spans() {
                if io_span(base, bytes.len() as u64)?.overlaps(overlay) {
                    return Err("table shadows immutable image".into());
                }
            }
        } else {
            for &(base, bytes) in self.image.spans() { io_span(base, bytes.len() as u64)?; }
        }
        Ok(())
    }

    pub(crate) fn span_count(&self) -> usize {
        self.image.0.len() + usize::from(self.table.is_some())
    }

    pub(crate) fn ranges(&self) -> impl Iterator<Item = (u64, u64)> {
        self.image.0.iter().map(|&(base, bytes)| (base, base + (bytes.len() - 1) as u64))
            .chain(self.table.iter().map(|t| (t.base, t.last())))
    }

    pub(crate) fn byte(&self, at: u64) -> Option<u8> {
        if let Some(byte) = self.table.as_ref().and_then(|t| t.byte(at)) { return Some(byte); }
        let i = self.image.0.partition_point(|&(base, _)| base <= at).checked_sub(1)?;
        let (base, bytes) = self.image.0[i];
        bytes.get(usize::try_from(at - base).ok()?).copied()
    }

    /// The caller checks address wrap separately.
    pub(crate) fn overlap(&self, s: &mut Terms, start: Term, count: usize) -> Term {
        self.ranges().fold(s.ff(), |any, (first, last)| {
            let first = s.bv_u64(first.saturating_sub((count - 1) as u64), 64);
            let last = s.bv_u64(last, 64);
            let lo = s.bvuge(start, first);
            let hi = s.bvuge(last, start);
            let hit = s.and2(lo, hi);
            s.or2(any, hit)
        })
    }

    /// Clip to the numeric address domain, then split at overlay boundaries.
    /// Only a *single* surviving slice covering the entire nonwrapping load
    /// envelope can replace the per-byte ROM/RAM selection.
    fn prepare_read<'a>(&'a self, s: &mut Terms, address: Term, count: usize,
        pool: &mut RomPool<'a>, work: &mut SegmentWork) -> Result<Option<WholeRead<'a>>, RamError> {
        work.active.clear();
        if self.span_count() == 0 { return Ok(None); }
        let constant = s.bv_value(address).map(|v| v.low_u64());
        if constant.is_some() && count > 8 { return Ok(None); }
        let (lo, hi) = match constant {
            Some(at) => (at, at),
            None => s.domain(address).map_or((0, u64::MAX), |d| (d.lo, d.hi)),
        };
        let end = hi.checked_add((count - 1) as u64);
        // A wrapping load faults. Its domain may also contain complete
        // loads, which still need the exact (clipped) bytewise fallback.
        let last = end.unwrap_or(u64::MAX);
        let mut whole = None;
        let mut admit = |layer, base: u64, bytes: &'a [u8], from: u64, to: u64| -> Result<(), RamError> {
            let full = count <= 8 && from == lo && Some(to) == end;
            let bytes = &bytes[(from - base) as usize..=(to - base) as usize];
            if constant.is_some() {
                // Both the word and mixed byte fallback use borrowed bytes
                // directly. The caller already paid for the load and scan.
                if full { whole = Some(WholeRead::Constant(bytes)); }
                return Ok(());
            }
            work.charge(count)?;
            let id = match work.cache.entry((from, to)) {
                std::collections::btree_map::Entry::Occupied(slot) => *slot.get(),
                std::collections::btree_map::Entry::Vacant(slot) => *slot.insert(pool.intern(s, layer, from, bytes)?),
            };
            if full {
                whole = Some(WholeRead::Symbolic(WholeRom { id, base: from, bytes }));
            } else {
                work.active.push(id);
            }
            Ok(())
        };
        for &(base, bytes) in self.image.0 {
            let from = lo.max(base);
            let to = last.min(base + (bytes.len() - 1) as u64);
            if from > to { continue; }
            if let Some(t) = &self.table && t.base <= to && t.last() >= from {
                // Strict inequalities keep both endpoints valid even at zero and u64::MAX.
                if from < t.base { admit(Layer::Image, base, bytes, from, t.base - 1)?; }
                if t.last() < to { admit(Layer::Image, base, bytes, t.last() + 1, to)?; }
            } else {
                admit(Layer::Image, base, bytes, from, to)?;
            }
        }
        if let Some(t) = &self.table && lo <= t.last() && t.base <= last {
            admit(Layer::Overlay, t.base, &t.bytes, lo.max(t.base), last.min(t.last()))?;
        }
        Ok(whole)
    }

    fn load_byte(&self, s: &mut Terms, at: Term, ram: Term, roms: &[RomId]) -> Term {
        if let Some(addr) = s.bv_value(at) {
            return match self.byte(addr.low_u64()) {
                Some(byte) => s.bv_u64(byte.into(), 8),
                None => s.select(ram, at),
            };
        }
        // Per-byte guards preserve partial overlaps, including reads spanning
        // two different tables and ordinary RAM.
        let mut byte = s.select(ram, at);
        for &rom in roms {
            let hit = s.rom_in_bounds(rom, at, 1);
            let value = s.rom_read(rom, at, 1, sat_smt::Endian::Little);
            byte = s.ite(hit, value, byte);
        }
        byte
    }
}

/// A symbolic activation, not a binding decision or a concrete execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Projection {
    Applied,
    Original(&'static str),
}

/// Attempted includes discarded engines, alignments, step rebuilds and
/// failures before a decision. Only the selected execution owns activations.
#[derive(Debug, Default)]
pub struct ProjectionCounts {
    pub attempted: u64,
    pub projected_activations: u64,
    pub original_activations: u64,
    pub refusals: BTreeMap<&'static str, u64>,
}

impl ProjectionCounts {
    pub fn failed_attempts(&self) -> u64 {
        self.attempted.saturating_sub(self.projected_activations).saturating_sub(self.original_activations)
    }

    pub(crate) fn finish(&mut self, decision: Projection) {
        let n = match decision {
            Projection::Applied => &mut self.projected_activations,
            Projection::Original(reason) => {
                let hits = self.refusals.entry(reason).or_default();
                *hits = hits.saturating_add(1);
                &mut self.original_activations
            }
        };
        *n = n.saturating_add(1);
    }

    fn merge(&mut self, other: &Self, part: ProjectionPart) {
        if part != ProjectionPart::Decisions {
            self.attempted = self.attempted.saturating_add(other.attempted);
        }
        if part != ProjectionPart::Attempts {
            self.projected_activations = self.projected_activations.saturating_add(other.projected_activations);
            self.original_activations = self.original_activations.saturating_add(other.original_activations);
            for (&reason, &count) in &other.refusals {
                let hits = self.refusals.entry(reason).or_default();
                *hits = hits.saturating_add(count);
            }
        }
    }
}

/// Speculation records attempts immediately; only the winner contributes
/// decisions. A conclusive engine transfers both parts together.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ProjectionPart {
    Attempts,
    Decisions,
    All,
}

/// Keyed by caller, original CALL block, and linked target within each side.
/// Diagnostics only: never part of a statement, domain, or proof.
#[derive(Debug, Default)]
pub struct ProjectionTelemetry {
    pub sides: [BTreeMap<(Address, BlockId, Address), ProjectionCounts>; 2],
}

impl ProjectionTelemetry {
    pub fn totals(&self) -> ProjectionCounts {
        let mut totals = ProjectionCounts::default();
        for counts in self.sides.iter().flat_map(BTreeMap::values) {
            totals.merge(counts, ProjectionPart::All);
        }
        totals
    }

    /// A host can reject the proof after SAT closes it. Keep the work
    /// performed at every site, but no decisions from the rejected result.
    pub fn discard_decisions(&mut self) {
        for counts in self.sides.iter_mut().flat_map(BTreeMap::values_mut) {
            *counts = ProjectionCounts { attempted: counts.attempted, ..Default::default() };
        }
    }

    pub(crate) fn merge(&mut self, other: &Self, part: ProjectionPart) {
        for (dst, src) in self.sides.iter_mut().zip(&other.sides) {
            for (&key, counts) in src {
                dst.entry(key).or_default().merge(counts, part);
            }
        }
    }
}

/// Frozen comparison context for one post-CALL state. No callee premise
/// can be inserted into the host domain.
#[derive(Clone, Copy)]
pub(crate) struct ProjectionHost {
    pub domain: Term,
    pub path: Term,
    pub canonical_48: bool,
    pub window: Option<(Term, u64, Term)>,
    pub has_overlay: bool,
}

impl ProjectionHost {
    pub(crate) fn discharges(self, s: &mut Solver, guard: Term) -> Result<bool, RamError> {
        let invalid = s.not(guard);
        Ok(relational::solve(s, &[self.domain, self.path, invalid])?.is_none())
    }
}

/// Counts across all engines used by one comparison, including failed
/// schedules and replays. Affine rewrites are a subset of whole reads.
#[derive(Debug, Default)]
pub struct CompareStats {
    pub projection_telemetry: ProjectionTelemetry,
    pub whole_reads: u64,
    pub affine_checks: u64,
    pub affine_reads: u64,
    pub gates: u64,
}

impl CompareStats {
    pub(crate) fn record(&mut self, pool: &RomPool<'_>, gates: u64) {
        self.whole_reads = self.whole_reads.saturating_add(pool.whole_reads);
        self.affine_checks = self.affine_checks.saturating_add(pool.affine_checks);
        self.affine_reads = self.affine_reads.saturating_add(pool.affine_reads);
        self.gates = self.gates.saturating_add(gates);
    }
}

enum WholeRead<'a> {
    Constant(&'a [u8]),
    Symbolic(WholeRom<'a>),
}

fn decode_word(bytes: &[u8], endian: Endian) -> u64 {
    let next = |acc: u64, &b: &u8| (acc << 8) | u64::from(b);
    match endian {
        Endian::Little => bytes.iter().rev().fold(0, next),
        Endian::Big => bytes.iter().fold(0, next),
    }
}

struct WholeRom<'a> {
    id: RomId,
    base: u64,
    bytes: &'a [u8],
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Layer { Image, Overlay }

/// Shared only within one solver. Slice keys hash and compare the actual bytes
/// (not their pointers); the base and slice length fix both address endpoints.
#[derive(Default)]
pub(crate) struct RomPool<'a> {
    ids: HashMap<(Layer, u64, &'a [u8]), RomId>,
    retained: usize,
    // Identity includes the exact slice and its base. Together with the
    // word width its length also fixes the candidate stride.
    affine: HashMap<(RomId, usize, Endian), Option<Affine>>,
    whole_reads: u64,
    affine_checks: u64,
    affine_reads: u64,
}

impl<'a> RomPool<'a> {
    /// The ranked stream adapter can stop before sending a non-affine
    /// lookup through a large mixed ROM/bitvector miter. Never a proof.
    pub(crate) fn rejected_affine(&self) -> bool {
        self.affine.values().any(Option::is_none)
    }

    fn intern(&mut self, s: &mut Terms, layer: Layer, from: u64, bytes: &'a [u8]) -> Result<RomId, RamError> {
        const EXHAUSTED: &str = "retained ROM byte budget exhausted";
        if bytes.len() > MAX_ROM_BYTES { return Err(RamFailure::RetainedRom.error(EXHAUSTED)); }
        match self.ids.entry((layer, from, bytes)) {
            Entry::Occupied(slot) => Ok(*slot.get()),
            Entry::Vacant(slot) => {
                if bytes.len() > MAX_ROM_BYTES - self.retained { return Err(RamFailure::RetainedRom.error(EXHAUSTED)); }
                self.retained += bytes.len();
                Ok(*slot.insert(s.add_rom(RomTable::new(from, bytes))))
            }
        }
    }
}

/// Per-segment execution budget and visible ROM slices. The address-only
/// cache is never shared between sides or solvers.
#[derive(Default)]
pub(crate) struct SegmentWork {
    used: usize,
    cache: BTreeMap<(u64, u64), RomId>,
    active: Vec<RomId>,
}

impl SegmentWork {
    pub(crate) fn charge(&mut self, amount: usize) -> Result<(), RamError> {
        self.used = self.used.saturating_add(amount);
        if self.used > SEGMENT_WORK { return Err(RamFailure::SegmentBudget.error("segment work budget exhausted")); }
        Ok(())
    }

    /// The caller checks faults and charges the byte count and span scan
    /// before deciding whether a generalized read should omit the image.
    pub(crate) fn read<'a>(&mut self, s: &mut Solver, address: Term, ram: Term, access: Access,
        side: Option<&'a Side<'a>>, pool: &mut RomPool<'a>) -> Result<Term, RamError> {
        let count = usize::from(access.width.bits() / 8);
        if let Some(side) = side
            && let Some(read) = side.prepare_read(s, address, count, pool, self)?
        {
            pool.whole_reads += 1;
            let rom = match read {
                WholeRead::Constant(bytes) => {
                    let word = decode_word(bytes, access.endian);
                    return Ok(s.bv_u64(word, u32::from(access.width.bits())));
                }
                WholeRead::Symbolic(rom) => rom,
            };
            if let Some(word) = self.affine_word(s, address, &rom, count, access.endian, pool) {
                pool.affine_reads += 1;
                return Ok(word);
            }
            let endian = match access.endian {
                Endian::Little => sat_smt::Endian::Little,
                Endian::Big => sat_smt::Endian::Big,
            };
            return Ok(s.rom_read(rom.id, address, count as u32, endian));
        }
        let mut value = None;
        for i in (0..count).rev() {
            let k = match access.endian { Endian::Little => i, Endian::Big => count - 1 - i };
            let offset = s.bv_u64(k as u64, 64);
            let at = s.bvadd(address, offset);
            let byte = match side {
                Some(side) => side.load_byte(s, at, ram, &self.active),
                None => s.select(ram, at),
            };
            value = Some(match value { None => byte, Some(high) => s.concat(high, byte) });
        }
        value.ok_or_else(|| "empty memory access".into())
    }

    fn affine_word(&mut self, s: &mut Solver, address: Term, rom: &WholeRom<'_>,
        count: usize, endian: Endian, pool: &mut RomPool<'_>) -> Option<Term> {
        if !count.is_power_of_two() { return None; }
        let distance = rom.bytes.len().checked_sub(count)?;
        if !distance.is_multiple_of(255) { return None; }
        let stride = distance / 255;
        if stride < count { return None; }
        let index = ByteIndex::recover(s, address, rom.base, stride as u64)?;
        // The term store cannot roll back a failed optimization. Even a
        // cached verification needs a fresh bound for this index expression.
        let emit = index.emission_bound(s, self)?;
        let affine = match pool.affine.entry((rom.id, count, endian)) {
            Entry::Occupied(slot) => slot.into_mut(),
            Entry::Vacant(slot) => {
                // Nine basis reads, then every word and one XOR per step.
                let scan = 9 * count + 256 * (count + 1);
                if SEGMENT_WORK - self.used < scan + emit { return None; }
                self.used += scan;
                pool.affine_checks += 1;
                slot.insert(Affine::verify(rom.bytes, count, stride, endian))
            }
        }.as_ref()?;
        self.used += emit;
        Some(affine.apply(s, index, 8 * count as u32))
    }
}

/// A proved index in 0..=255, not a sampled value. The numeric domain is
/// exactly bounded by base and base + 255*stride; no wider index is truncated.
struct ByteIndex {
    word: Term,
    shift: u32,
    bias: u8,
}

impl ByteIndex {
    fn recover(s: &Terms, address: Term, base: u64, stride: u64) -> Option<Self> {
        // Strip a zero-extension around narrow address arithmetic. Prefer
        // the input of an explicit scale so GF(2) sees the index, not an add.
        let mut word = address;
        while s.kind(word) == Kind::Concat && let &[high, low] = s.args(word)
            && s.bv_value(high).is_some_and(|v| v.low_u64() == 0)
        {
            word = low;
        }
        let offset = if base == 0 {
            Some(word)
        } else if s.kind(word) == Kind::BvAdd && let &[a, b] = s.args(word) {
            [(a, b), (b, a)].into_iter().find_map(|(k, t)| {
                s.bv_value(k).is_some_and(|v| v.low_u64() == base).then_some(t)
            })
        } else { None };
        if let Some(t) = offset {
            let max = u64::MAX >> (64 - s.width(t));
            if base.checked_add(255u64.checked_mul(stride)?)? > max { return None; }
            let scaled = if stride == 1 {
                Some(t)
            } else if s.kind(t) == Kind::BvShl && let &[x, k] = s.args(t) {
                s.bv_value(k).filter(|v| stride.is_power_of_two() && v.low_u64() == u64::from(stride.trailing_zeros()))
                    .map(|_| x)
            } else if s.kind(t) == Kind::BvMul && let &[a, b] = s.args(t) {
                [(a, b), (b, a)].into_iter().find_map(|(k, x)| {
                    s.bv_value(k).is_some_and(|v| v.low_u64() == stride).then_some(x)
                })
            } else { None };
            if let Some(x) = scaled && s.width(x) >= 8
                && (s.width(x) == 8 || s.domain(x).is_some_and(|d| d.hi <= 255))
            {
                return Some(Self { word: x, shift: 0, bias: 0 });
            }
        }
        // Folded shifts, concatenations and masks need no syntactic match:
        // fixed low bits prove congruence. Subtract the base byte modulo
        // 256; the checked envelope proves the quotient fits in one byte.
        if !stride.is_power_of_two() { return None; }
        let low = stride - 1;
        let shift = stride.trailing_zeros();
        let domain = s.domain(address)?;
        if (domain.zeros | domain.ones) & low != low || domain.ones & low != base & low {
            return None;
        }
        if let Some(t) = offset && s.width(t) >= shift + 8 {
            return Some(Self { word: t, shift, bias: 0 });
        }
        Some(Self { word: address, shift, bias: (base >> shift) as u8 })
    }

    /// Bound a *one-bit* slice, not just the number of extract calls.
    /// Count occurrences, not unique DAG nodes: slicing a bitwise operator
    /// can rebuild every operand, even when two operands share a subterm.
    fn emission_bound(&self, s: &Solver, work: &mut SegmentWork) -> Option<usize> {
        const MAX_NODES: usize = 64;
        fn supported(s: &Terms, t: Term, nodes: &mut usize, guard: &mut Option<Term>) -> bool {
            if *nodes == MAX_NODES { return false; }
            *nodes += 1;
            let kind = s.kind(t);
            if matches!(kind, Kind::Const(_) | Kind::Var(_)) { return true; }
            // Lifting two independent choices multiplies their leaf counts.
            // A shared guard instead selects both operands' arms together.
            if kind == Kind::Ite {
                let c = s.arg(t, 0);
                if guard.is_some_and(|prior| prior != c) { return false; }
                *guard = Some(c);
                return s.args(t)[1..].iter().all(|&x| s.bv_value(x).is_some());
            }
            // No products, carries, or other rewrites of wider operands.
            // A structural node routes a single bit to one child; a
            // pointwise node combines at most one bit from each child.
            if !matches!(kind, Kind::Concat | Kind::Extract { .. } | Kind::SignExt(_)
                | Kind::BvNot | Kind::BvXor | Kind::BvAnd | Kind::BvOr)
            {
                return false;
            }
            s.args(t).iter().all(|&x| supported(s, x, nodes, guard))
        }

        if SEGMENT_WORK - work.used < MAX_NODES { return None; }
        let mut nodes = 0;
        let mut guard = None;
        let ok = supported(s, self.word, &mut nodes, &mut guard);
        work.used += nodes;
        if !ok { return None; }
        // apply introduces no new guards. Each one-bit slice node or bitwise
        // operation emits at most one term, or two literals and their single
        // shared-guard select when lifted. This includes the accumulator XOR.
        let per_op = if guard.is_some() { 3 } else { 1 };
        let borrow = if self.bias == 0 { 0 } else { 4 }; // XOR, two NOTs, AND/OR
        // Origin and initial borrow; per column one literal, slice, optional
        // subtract, sign extension, mask AND and XOR.
        let emit = 2 + 8 * (1 + per_op * (nodes + borrow + 3));
        let terms_left = s.config().term_limit.saturating_sub(s.len() as u64);
        (terms_left >= emit as u64 && SEGMENT_WORK - work.used >= emit).then_some(emit)
    }
}

struct Affine {
    origin: u64,
    basis: [u64; 8],
}

impl Affine {
    fn verify(bytes: &[u8], count: usize, stride: usize, endian: Endian) -> Option<Self> {
        // The clipped slice has exactly 255*stride + count bytes.
        let word = |i: usize| {
            let at = i * stride;
            decode_word(&bytes[at..at + count], endian)
        };
        let origin = word(0);
        let basis = std::array::from_fn(|bit| word(1 << bit) ^ origin);
        // Gray order visits every byte once, toggling just one basis column.
        let mut expected = origin;
        for i in 0..256usize {
            if i != 0 { expected ^= basis[i.trailing_zeros() as usize]; }
            if word(i ^ (i >> 1)) != expected { return None; }
        }
        Some(Self { origin, basis })
    }

    fn apply(&self, s: &mut Terms, index: ByteIndex, width: u32) -> Term {
        let mut out = s.bv_u64(self.origin, width);
        let mut borrow = s.bv_zero(1);
        for (i, &column) in self.basis.iter().enumerate() {
            if column == 0 && index.bias == 0 { continue; }
            let pos = index.shift + i as u32;
            let mut bit = s.extract(index.word, pos, pos);
            if index.bias != 0 {
                // Subtract the constant modulo 256 without ever slicing a
                // freshly built arithmetic DAG. Even a zero column borrows.
                let difference = s.bvxor(bit, borrow);
                let clear = s.bvnot(bit);
                if index.bias & (1 << i) == 0 {
                    borrow = s.bvand(clear, borrow);
                    bit = difference;
                } else {
                    borrow = s.bvor(clear, borrow);
                    bit = s.bvnot(difference);
                }
                if column == 0 { continue; }
            }
            // Broadcast bv1 to all zeros/ones. An ITE on each bit instead
            // lets the solver distribute every XOR over a growing choice tree.
            let spread = s.sext(bit, width - 1);
            let mask = s.bv_u64(column, width);
            let contribution = s.bvand(spread, mask);
            out = s.bvxor(out, contribution);
        }
        out
    }
}

#[derive(Debug, Default)]
pub struct Contract<'a> {
    /// Opt in to the total, typed ABI contract instead of ordinary L1 observations.
    pub disjoint_io: Option<DisjointIoDomain>,
    pub observe: Observe,
    pub registers: BTreeSet<RegId>,
    /// Register widths supplied by the ABI, even when both bodies preserve a cell.
    pub entry_widths: BTreeMap<RegId, Width>,
    /// Entry register values must be zero-extended from this many low bits.
    /// No extension is inferred from a machine ABI or an access width.
    pub zero_extend: BTreeMap<RegId, u16>,
    /// Canonical-input domain for specialized lifts: nonwrapping accesses and
    /// indirect targets must be sign-extended from bit 47. False leaves the
    /// domain unrestricted: use a lossless lift to compare architectural exceptions.
    /// This never suppresses a trap already encoded in L1.
    /// An access wrapping the 64-bit address space faults unconditionally.
    pub canonical_48: bool,
    /// Require just the explicit private stack and return slot to occupy a
    /// single canonical half, even when comparing exceptions elsewhere.
    pub canonical_stack: bool,
    /// Lift assumption for machine bodies without an attached plan.
    pub assume_default_mxcsr: bool,
    /// Only hides the window from observation, without assuming away any aliases.
    /// SP is aligned, with room for the frame below and eight bytes above; this
    /// whole stack range must be disjoint from both immutable overlays and,
    /// with `canonical_48`, must lie within one canonical half.
    pub private_stack: Option<PrivateStack>,
    /// Required residue of `entry SP` modulo `private_stack.alignment`
    /// (e.g. `8` with `alignment = 16` for SysV x86-64 `entry_rsp % 16 == 8`).
    /// Must be strictly less than `private_stack.alignment` when `private_stack` is `Some`.
    pub entry_stack_residue: u64,
    pub sides: [Side<'a>; 2],
    /// Ordered independently bound originals, never a shared address index.
    pub calls: [Option<&'a crate::receipt::RamPlan>; 2],
    /// Execution strategy only. Does not change the observation or the input domain.
    pub force_original: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Fault {
    pub address: u64,
    pub access: Access,
    pub write: bool,
}

#[derive(Debug)]
pub enum Proof {
    Conditional { premise: crate::receipt::PremiseId, proof: Box<Proof> },
    Complete,
    /// Complete paths after finite expansion; `None` denotes an unchanged side.
    Specialized { residual_blocks: [Option<usize>; 2] },
    Lockstep { headers: [usize; 2], equalities: usize },
    /// Multi-rate induction stepping `headers[0]` by `strides[0]` and
    /// `headers[1]` by `strides[1]` per cut (e.g. `[2, 1]` or `[1, 2]`).
    PhasedLockstep { headers: [usize; 2], strides: [usize; 2], equalities: usize },
}

#[derive(Debug)]
pub struct Divergence {
    pub first: String,
    pub faults: [Option<Fault>; 2],
    pub replay: RamCounterexample,
}

#[derive(Debug)]
pub enum Verdict {
    Equivalent(Proof),
    Divergent(Box<Divergence>),
    Unknown { kind: &'static str, reason: String },
}

/// Only compare observations reconstructed by the two concrete interpreters.
/// The order within a terminal snapshot is fixed for deterministic diagnostics.
pub(crate) fn first_difference(c: &Contract, w: &RamCounterexample, faults: &[Option<Fault>; 2]) -> Option<String> {
    let (l, r) = (&w.left, &w.right);
    if let Some(domain) = c.disjoint_io {
        let observation = domain.observation();
        if l.registers[&observation.result] != r.registers[&observation.result] {
            return Some(format!("exit.reg{}", observation.result.0));
        }
        let base = w.registers[&domain.output_pointer()].low_u64();
        return (0..u64::from(observation.output_bytes))
            .find(|i| l.memory.get(&(base + i)) != r.memory.get(&(base + i)))
            .map(|i| format!("out[{i}]"));
    }
    for i in 0..l.events.len().max(r.events.len()) {
        if c.observe == Observe::Return {
            let notification = |o: &crate::equiv::RamOutcome| o.events.get(i).and_then(|(kind, _)| {
                if let crate::equiv::ObservationKind::Trap(reason) = kind { Some(*reason) } else { None }
            });
            if notification(l) != notification(r) { return Some(format!("event[{i}].trap")); }
        } else {
            if l.events.get(i) != r.events.get(i) { return Some(format!("event[{i}]")); }
            let (a, b) = (&l.host_state[&i], &r.host_state[&i]);
            if let Some(id) = a.registers.keys().find(|k| a.registers.get(k) != b.registers.get(k)) {
                return Some(format!("event[{i}].reg{}", id.0));
            }
            if let Some(addr) = a.memory.keys().find(|k| a.memory.get(k) != b.memory.get(k)) {
                return Some(format!("event[{i}].ram[{addr:#x}]"));
            }
        }
    }
    if faults[0] != faults[1] { return Some("exit.fault".into()); }
    if let (RamExit::Return(a), RamExit::Return(b)) = (&l.exit, &r.exit)
        && let Some(i) = a.iter().zip(b).position(|(a, b)| a != b)
    {
        return Some(format!("return[{i}]"));
    }
    if l.exit != r.exit {
        return Some(if matches!(l.exit, RamExit::Trap(_)) || matches!(r.exit, RamExit::Trap(_)) {
            "exit.trap"
        } else { "exit" }.into());
    }
    if let Some(id) = c.registers.iter().find(|k| l.registers.get(k) != r.registers.get(k)) {
        return Some(format!("exit.reg{}", id.0));
    }
    if c.observe == Observe::Ram && let Some(addr) = l.memory.keys().find(|k| l.memory.get(k) != r.memory.get(k)) {
        return Some(format!("exit.ram[{addr:#x}]"));
    }
    None
}

/// Indirect jumps are terminal observations in L1. Machine clients must separately
/// establish closure and identify the jumps as returns before comparing subjects.
pub fn compare(left: &Function, right: &Function, contract: &Contract, limits: RamLimits) -> Verdict {
    compare_with_stats(left, right, contract, limits).0
}

/// As `compare`, with per-invocation lowering and solver counters.
pub fn compare_with_stats(
    left: &Function, right: &Function, contract: &Contract, limits: RamLimits,
) -> (Verdict, CompareStats) {
    let mut stats = CompareStats::default();
    let mut mxcsr = contract.assume_default_mxcsr;
    for plan in contract.calls.iter().flatten() {
        let policy = plan.lift_policy();
        if !contract.canonical_48 && (policy.canonical_memory || policy.canonical_control_targets) {
            return (Verdict::Unknown { kind: "contract", reason: "exception-inclusive comparison requires retained address guards".into() }, stats);
        }
        mxcsr |= policy.default_mxcsr;
    }
    let verdict = compare_paths(left, right, contract, limits, &mut stats);
    if mxcsr && let Verdict::Equivalent(proof) = verdict {
        return (Verdict::Equivalent(Proof::Conditional {
            premise: crate::receipt::PremiseId::default_mxcsr(), proof: Box::new(proof),
        }), stats);
    }
    (verdict, stats)
}

fn compare_paths(left: &Function, right: &Function, contract: &Contract, limits: RamLimits, stats: &mut CompareStats) -> Verdict {
    let unknown = |kind, reason: String| Verdict::Unknown { kind, reason };
    for side in &contract.sides {
        if let Some(t) = &side.table && (t.bytes.is_empty()
            || t.base.checked_add((t.bytes.len() - 1) as u64).is_none())
        {
            return unknown("contract", "invalid immutable byte range".into());
        }
    }
    if left.params.iter().map(|p| p.width).ne(right.params.iter().map(|p| p.width)) || left.returns != right.returns {
        return unknown("contract", "parameter or return widths differ".into());
    }
    let functions = [left, right];
    for f in functions {
        if let Err(reason) = ir_core::verify::verify(f) { return unknown("invalid_ir", reason); }
    }
    // Ordinary matched progress is partial. Only complete entry coverage or
    // the separately ranked stream adapter can establish a total I/O claim.
    if contract.disjoint_io.is_some() {
        return relational::complete(functions, contract, limits, false, stats)
            .unwrap_or_else(|e| unknown(e.failure.kind(), e.reason));
    }
    let cuts = functions.map(relational::header);
    let mut why = None;
    if !matches!(cuts, [Ok(None), Ok(None)]) {
        if let [Ok(Some(a)), Ok(Some(b))] = cuts {
            match relational::induct_phased(functions, [a, b], contract, limits, stats) {
                Ok(verdict) => return verdict,
                Err(err) if err.failure == RamFailure::SolverInternal => {
                    return unknown(err.failure.kind(), err.reason);
                }
                Err(err) => why = Some(err.reason),
            }
        } else {
            why = Some("no unique paired loop headers".into());
        }
    }
    // A failed preservation obligation need not be reachable. Only a fresh query
    // from entry can give a replayable model (or exhaust all finite paths).
    match relational::complete(functions, contract, limits, why.is_some(), stats) {
        Ok(verdict) => verdict,
        Err(RamError { failure, reason }) => {
            if failure == RamFailure::SolverInternal {
                return unknown(failure.kind(), reason);
            }
            if let Some(why) = why { return unknown("loop", format!("lockstep: {why}; entry: {reason}")); }
            unknown(failure.kind(), reason)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comparison_classifies_unsupported_calls_by_cause_not_contract_wording() -> Result<(), String> {
        let f = ir_core::text::parse("fn @caller() -> () { entry: call 0:bv32, 4:bv64, done\n done: ret }")?;
        let verdict = compare(&f, &f, &Contract::default(), RamLimits::default());
        assert!(matches!(verdict, Verdict::Unknown { kind: "unsupported", ref reason }
            if reason.contains("without a callee contract")), "{verdict:?}");
        Ok(())
    }

    #[test]
    fn affine_preflight_preserves_the_exact_read_at_tight_limits() -> Result<(), String> {
        for biased in [false, true] {
            let mut s = Solver::with_config(sat_smt::Config { term_limit: 256, ..Default::default() });
            let ram = s.declare_array("ram", 64, 8);
            let (address, table, width) = if biased {
                let flag = s.declare_bool("flag");
                let lo = s.bv_u64(2, 64);
                let hi = s.bv_u64(512, 64);
                let bytes = (0..256u16).flat_map(|i| (i ^ 0x52a5).to_le_bytes()).collect();
                (s.ite(flag, lo, hi), Table { base: 2, bytes }, Width::B16)
            } else {
                let [a, b, c, d] = ["a", "b", "c", "d"].map(|name| s.declare_bv(name, 8));
                let ab = s.bvxor(a, b);
                let cd = s.bvxor(c, d);
                let index = s.bvxor(ab, cd);
                (s.zext(index, 56), Table { base: 0, bytes: (0..=255).collect() }, Width::B8)
            };
            let span = (table.base, table.last());
            let side = Side { table: Some(table), ..Side::default() };
            let access = Access { width, endian: Endian::Little, align: 1 };
            for _ in s.len()..256 - 48 { s.declare_bool("padding"); }
            let before = s.len();
            assert_eq!(256 - before, 48);
            let mut pool = RomPool::default();
            let mut work = SegmentWork::default();
            let word = work.read(&mut s, address, ram, access, Some(&side), &mut pool)?;
            assert_eq!(s.len(), before + 1, "only the exact read may allocate");
            assert!(!s.over_limit());
            let exact = s.rom_read(work.cache[&span], address, u32::from(width.bits() / 8), sat_smt::Endian::Little);
            assert_eq!(word, exact);
            assert_eq!((pool.whole_reads, pool.affine_checks, pool.affine_reads), (1, 0, 0));
        }
        Ok(())
    }

    #[test]
    fn affine_accumulation_stays_bounded_when_high_bit_tests_fold_to_true() -> Result<(), String> {
        let mut s = Solver::with_config(sat_smt::Config { term_limit: 256, ..Default::default() });
        let ram = s.declare_array("ram", 64, 8);
        let x = s.declare_bv("x", 8);
        let clear = [4, 5, 6, 7].map(|i| {
            let bit = s.extract(x, i, i);
            let set = crate::word::is_set(&mut s, bit);
            s.not(set)
        });
        let g = s.or(&clear);
        let high = s.bv_u64(0xf0, 8);
        let low = s.bv_u64(0x0f, 8);
        let choice = s.ite(g, high, low);
        let index = s.bvor(x, choice);
        let address = s.zext(index, 56);
        let table = Table { base: 0, bytes: (0..=255).map(|i| i ^ 0xa0).collect() };
        let side = Side { table: Some(table), ..Side::default() };
        let access = Access { width: Width::B8, endian: Endian::Little, align: 1 };
        for _ in s.len()..256 - 203 { s.declare_bool("padding"); }
        let before = s.len();
        assert_eq!(256 - before, 203);
        let mut pool = RomPool::default();
        let mut work = SegmentWork::default();
        let bound = ByteIndex::recover(&s, address, 0, 1).expect("byte index")
            .emission_bound(&s, &mut work).expect("bounded single choice");
        let word = work.read(&mut s, address, ram, access, Some(&side), &mut pool)?;
        assert_eq!((pool.whole_reads, pool.affine_checks, pool.affine_reads), (1, 1, 1));
        assert!(s.len() - before <= bound && !s.over_limit());
        let origin = s.bv_u64(0xa0, 8);
        let expected = s.bvxor(index, origin);
        let same = s.eq(word, expected);
        let differs = s.not(same);
        assert!(matches!(s.check_sat_assuming(&[differs]), sat_smt::SolveResult::Unsat(_)));
        Ok(())
    }

    #[test]
    fn affine_cache_does_not_authorize_independent_index_choices() -> Result<(), String> {
        let mut s = Solver::new();
        let ram = s.declare_array("ram", 64, 8);
        let x = s.declare_bv("x", 8);
        let a = s.declare_bool("a");
        let b = s.declare_bool("b");
        let high = s.bv_u64(0xf0, 8);
        let low = s.bv_u64(0x0f, 8);
        let first = s.ite(a, high, low);
        let second = s.ite(b, low, high);
        let mixed = s.bvor(x, first);
        let one = s.zext(mixed, 56);
        let both = s.bvxor(mixed, second);
        let two = s.zext(both, 56);
        let table = Table { base: 0, bytes: (0..=255).collect() };
        let side = Side { table: Some(table), ..Side::default() };
        let access = Access { width: Width::B8, endian: Endian::Little, align: 1 };
        let mut pool = RomPool::default();
        let mut work = SegmentWork::default();
        work.read(&mut s, one, ram, access, Some(&side), &mut pool)?;
        let before = s.len();
        let word = work.read(&mut s, two, ram, access, Some(&side), &mut pool)?;
        assert_eq!(s.len(), before + 1);
        assert_eq!(word, s.rom_read(work.cache[&(0, 255)], two, 1, sat_smt::Endian::Little));
        assert_eq!((pool.whole_reads, pool.affine_checks, pool.affine_reads), (2, 1, 1));
        Ok(())
    }

    #[test]
    fn affine_biased_address_bound_includes_every_basis_column() {
        let mut s = Solver::with_config(sat_smt::Config { term_limit: 512, ..Default::default() });
        let index = ByteIndex { word: s.declare_bv("address", 64), shift: 1, bias: 1 };
        let table = Affine { origin: 0x52a5, basis: std::array::from_fn(|i| 1 << i) };
        let mut work = SegmentWork::default();
        let bound = index.emission_bound(&s, &mut work).expect("ample capacity");
        for _ in s.len()..512 - bound { s.declare_bool("padding"); }
        assert_eq!(index.emission_bound(&s, &mut work), Some(bound));
        let before = s.len();
        table.apply(&mut s, index, 16);
        assert!(s.len() - before <= bound && !s.over_limit());
    }

    #[test]
    fn affine_verification_respects_segment_term_and_retention_limits() -> Result<(), String> {
        let table = Table { base: 0, bytes: (0..=255).collect() };
        let side = Side { table: Some(table), ..Side::default() };
        let access = Access { width: Width::B8, endian: Endian::Little, align: 1 };
        for (work_left, term_limit, checks) in [(40, 512, 0), (100, 512, 0), (1024, 32, 0), (1024, 512, 1)] {
            let mut work = SegmentWork { used: SEGMENT_WORK - work_left, ..SegmentWork::default() };
            let mut s = Solver::with_config(sat_smt::Config { term_limit, ..Default::default() });
            let x = s.declare_bv("x", 8);
            let address = s.zext(x, 56);
            let ram = s.declare_array("ram", 64, 8);
            let mut pool = RomPool::default();
            let word = work.read(&mut s, address, ram, access, Some(&side), &mut pool)?;
            assert_eq!((pool.whole_reads, pool.affine_checks, pool.affine_reads), (1, checks, checks));
            assert!(!s.over_limit());
            let exact = s.rom_read(work.cache[&(0, 255)], address, 1, sat_smt::Endian::Little);
            if checks == 0 {
                assert_eq!(word, exact);
            } else {
                // A cache hit skips verification but still pays for emission.
                work.used = SEGMENT_WORK - 40;
                let cached = work.read(&mut s, address, ram, access, Some(&side), &mut pool)?;
                assert_eq!(cached, exact);
                assert_eq!((pool.affine_checks, pool.affine_reads), (1, 1));
            }
            let mut pool = RomPool { retained: MAX_ROM_BYTES - 255, ..RomPool::default() };
            let mut work = SegmentWork::default();
            let err = work.read(&mut s, address, ram, access, Some(&side), &mut pool).expect_err("retention limit");
            assert_eq!(err.failure, RamFailure::RetainedRom);
            assert_eq!(pool.affine_checks, 0);
        }
        Ok(())
    }
}
