//! Frozen code snapshots with concrete placement, deterministic content keys,
//! snapshot-local discovery, and an explicitly empty immutable-data view.
//!
//! Identical bytes placed at distinct virtual addresses produce distinct
//! [`PlacementBinding`]s and distinct [`SnapshotKey`]s because lifting depends
//! on the concrete virtual address (RIP-relative, PC-relative, MIPS jump
//! regions, return addresses). Relative offsets are for lookup and display only.
//!
//! Because every [`CodeSnapshot`] binds an explicitly empty immutable-data
//! view, data loads whose effective address targets frozen code bytes are never
//! silently folded as immutable constants during discovery or analysis.

use std::{fmt, sync::Arc};

use arch_common::{Isa, Lifted, Lifter, MachineTarget, Window};
use ir_core::{ast::ContextId, observation::CommitPoint, provenance::Address};
use ir_passes::ReadOnlyImage;
use serde::Serialize;

use crate::{
    body::CanonicalBody,
    discover::{self, DiagnosticKind, Discovery, Limits},
    encoding::Encoder,
    view::{self, ExecutableMap},
};

/// Current semantic encoding version for [`SnapshotKey`].
pub const SNAPSHOT_LIFT_POLICY_VERSION: u32 = 1;

/// Checked contiguous virtual fetch extent `[start, start + len)`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
pub struct FetchExtent {
    start: u64,
    len: usize,
}

impl FetchExtent {
    /// Validate a non-empty, non-overflowing fetch extent `[start, start + len)`.
    pub fn new(start: u64, len: usize) -> Result<Self, SnapshotError> {
        if len == 0 {
            return Err(SnapshotError::EmptySpan);
        }
        let last_off =
            u64::try_from(len - 1).map_err(|_| SnapshotError::AddressOverflow { start, len })?;
        start
            .checked_add(last_off)
            .ok_or(SnapshotError::AddressOverflow { start, len })?;
        Ok(Self { start, len })
    }

    /// Inclusive starting virtual address.
    pub const fn start(self) -> u64 {
        self.start
    }

    /// Extent length in bytes (always non-zero).
    pub const fn len(self) -> usize {
        self.len
    }

    /// Always `false` because empty extents are rejected by [`Self::new`].
    pub const fn is_empty(self) -> bool {
        false
    }

    /// Inclusive last byte address (`start + len - 1`).
    pub const fn last_inclusive(self) -> u64 {
        self.start + (self.len as u64 - 1)
    }

    /// Checked exclusive end address (`start + len`), `None` if it equals `2^64`.
    pub fn end_checked(self) -> Option<u64> {
        self.start.checked_add(u64::try_from(self.len).ok()?)
    }

    /// Return `true` when `[addr, addr + size)` lies completely inside this extent.
    pub fn contains_range(self, addr: u64, size: usize) -> bool {
        if size == 0 {
            return false;
        }
        let Some(offset) = self.offset_of(addr) else {
            return false;
        };
        offset.checked_add(size).is_some_and(|end| end <= self.len)
    }

    /// Relative byte offset from [`Self::start`] for lookup and display only.
    pub fn offset_of(self, addr: u64) -> Option<usize> {
        let delta = addr.checked_sub(self.start)?;
        let off = usize::try_from(delta).ok()?;
        (off < self.len).then_some(off)
    }
}

/// Errors produced when constructing or discovering a [`CodeSnapshot`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SnapshotError {
    EmptySpan,
    AddressOverflow {
        start: u64,
        len: usize,
    },
    LengthMismatch {
        expected: usize,
        actual: usize,
    },
    InvalidContext {
        target: MachineTarget,
        context: ContextId,
    },
    InvalidPlacement(String),
    InvalidEntry(String),
    OutOfExtent {
        address: Address,
        extent: FetchExtent,
    },
    TruncatedInstruction {
        address: Address,
        available: usize,
        detail: String,
    },
    DecodeFailed {
        address: Address,
        detail: String,
    },
    DiscoveryFailed(String),
    ImmutableDataRejected(String),
}

impl fmt::Display for SnapshotError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptySpan => f.write_str("frozen code snapshot must not be empty"),
            Self::AddressOverflow { start, len } => {
                write!(
                    f,
                    "snapshot span at {start:#x} with length {len} overflows address space"
                )
            }
            Self::LengthMismatch { expected, actual } => {
                write!(
                    f,
                    "snapshot byte length {actual} does not match placement length {expected}"
                )
            }
            Self::InvalidContext { target, context } => {
                let (isa, abi) = target.identity();
                write!(f, "invalid execution context {} for {isa}/{abi}", context.0)
            }
            Self::InvalidPlacement(msg) => write!(f, "invalid snapshot placement: {msg}"),
            Self::InvalidEntry(msg) => write!(f, "invalid snapshot entry: {msg}"),
            Self::OutOfExtent { address, extent } => write!(
                f,
                "execution address {:#x}/ctx{} lies outside frozen extent [{:#x}, {:#x}]",
                address.pc,
                address.context.0,
                extent.start(),
                extent.last_inclusive(),
            ),
            Self::TruncatedInstruction {
                address,
                available,
                detail,
            } => write!(
                f,
                "truncated instruction at {:#x}/ctx{} with {available} byte(s) remaining in frozen span: {detail}",
                address.pc, address.context.0,
            ),
            Self::DecodeFailed { address, detail } => write!(
                f,
                "decode failed at {:#x}/ctx{}: {detail}",
                address.pc, address.context.0,
            ),
            Self::DiscoveryFailed(msg) => write!(f, "snapshot discovery failed: {msg}"),
            Self::ImmutableDataRejected(msg) => {
                write!(f, "frozen snapshot rejected immutable-data view: {msg}")
            }
        }
    }
}

impl std::error::Error for SnapshotError {}

/// Concrete virtual placement binding for one [`CodeSnapshot`].
///
/// Relative offsets derived via [`Self::relative_offset`] are strictly for
/// lookup and display; lifted IR is never shared across distinct VAs.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct PlacementBinding {
    base: u64,
    len: usize,
    arch_context: ContextId,
    target: MachineTarget,
}

impl PlacementBinding {
    /// Validate a concrete placement binding against `target`'s address space
    /// and instruction alignment for `arch_context`.
    pub fn new(
        base: u64,
        len: usize,
        arch_context: ContextId,
        target: MachineTarget,
    ) -> Result<Self, SnapshotError> {
        let extent = FetchExtent::new(base, len)?;
        let profile = target.profile();
        profile
            .canonicalize_pc(arch_context, base)
            .map_err(|e| SnapshotError::InvalidPlacement(e.to_string()))?;
        let last = extent.last_inclusive();
        let last_ok = match profile.isa() {
            // Both endpoints must be canonical and lie in the same canonical half
            // so a span can never cross the non-canonical hole between
            // 0x0000_7fff_ffff_ffff and 0xffff_8000_0000_0000.
            Isa::X86_64 => {
                arch_common::registers::x86::canonical(last) && ((base ^ last) >> 63) == 0
            }
            Isa::Gba => u32::try_from(last).is_ok(),
            // Match `SandboxConfig::contains_address_range` sign-extended 32-bit domain
            // so spans never cross the non-canonical gap between 0x7fff_ffff and 0xffff_ffff_8000_0000.
            Isa::MipsO32 => last <= i32::MAX as u64 || base >= (i32::MIN as i64 as u64),
        };
        if !last_ok {
            return Err(SnapshotError::InvalidPlacement(format!(
                "snapshot end byte {last:#x} is outside canonical address space"
            )));
        }
        Ok(Self {
            base,
            len,
            arch_context,
            target,
        })
    }

    /// Concrete base virtual address.
    pub const fn base(self) -> u64 {
        self.base
    }

    /// Length of the frozen code span in bytes.
    pub const fn len(self) -> usize {
        self.len
    }

    /// Always `false` because empty placements are rejected.
    pub const fn is_empty(self) -> bool {
        false
    }

    /// Checked fetch extent `[base, base + len)`.
    pub const fn extent(self) -> FetchExtent {
        FetchExtent {
            start: self.base,
            len: self.len,
        }
    }

    /// Architectural execution context (for example ARM vs. Thumb or MIPS FR0 vs. FR1).
    pub const fn arch_context(self) -> ContextId {
        self.arch_context
    }

    /// Target ISA/ABI identity.
    pub const fn target(self) -> MachineTarget {
        self.target
    }

    /// Minimum instruction fetch alignment in bytes for `(target, arch_context)`.
    pub fn alignment(self) -> u8 {
        match (self.target.profile().isa(), self.arch_context.0) {
            (Isa::X86_64, _) => 1,
            (Isa::Gba, 1) => 2,
            (Isa::Gba, _) | (Isa::MipsO32, _) => 4,
        }
    }

    /// Starting machine address (`arch_context`, `base`).
    pub const fn start_address(self) -> Address {
        Address {
            context: self.arch_context,
            pc: self.base,
        }
    }

    /// Relative byte offset inside this placement for lookup and display only.
    pub fn relative_offset(self, addr: u64) -> Option<usize> {
        self.extent().offset_of(addr)
    }
}

/// Lifting and observation policy committed into a [`SnapshotKey`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SnapshotLiftPolicy {
    pub policy_version: u32,
    pub include_exceptions: bool,
    pub default_mxcsr: bool,
    pub aligned_loads: bool,
    pub commits: CommitPoint,
}

impl SnapshotLiftPolicy {
    /// Lossless default policy for `target`.
    pub const fn default_for(_target: MachineTarget) -> Self {
        Self {
            policy_version: SNAPSHOT_LIFT_POLICY_VERSION,
            include_exceptions: true,
            default_mxcsr: false,
            aligned_loads: false,
            commits: CommitPoint::Exit,
        }
    }

    /// Return a copy selecting the requested commit point.
    pub const fn with_commits(mut self, commits: CommitPoint) -> Self {
        self.commits = commits;
        self
    }

    /// Return a copy opting in to or out of x86 default MXCSR controls.
    pub const fn with_default_mxcsr(mut self, default_mxcsr: bool) -> Self {
        self.default_mxcsr = default_mxcsr;
        self
    }

    /// Return a copy opting in to or out of N64 naturally aligned dynamic loads.
    pub const fn with_aligned_loads(mut self, aligned_loads: bool) -> Self {
        self.aligned_loads = aligned_loads;
        self
    }

    /// Return a copy retaining or omitting x86 canonical-address exception guards.
    pub const fn with_exceptions(mut self, include_exceptions: bool) -> Self {
        self.include_exceptions = include_exceptions;
        self
    }

    /// Validate policy flags against `target`.
    pub fn validate(self, target: MachineTarget) -> Result<(), SnapshotError> {
        if self.policy_version != SNAPSHOT_LIFT_POLICY_VERSION {
            return Err(SnapshotError::InvalidPlacement(format!(
                "unsupported snapshot lift policy version {}",
                self.policy_version
            )));
        }
        if self.default_mxcsr && target.profile().isa() != Isa::X86_64 {
            return Err(SnapshotError::InvalidPlacement(
                "default_mxcsr applies only to x86-64 targets".into(),
            ));
        }
        if self.aligned_loads && target.profile().isa() != Isa::MipsO32 {
            return Err(SnapshotError::InvalidPlacement(
                "aligned_loads applies only to N64 MIPS targets".into(),
            ));
        }
        Ok(())
    }

    /// Return the static observation contract matching [`Self::commits`].
    pub fn observation_contract(self) -> &'static ir_core::observation::ObservationContract {
        static TERMINATORS: ir_core::observation::ObservationContract =
            ir_core::observation::ObservationContract::observing_terminators(
                ir_core::MemoryContract::Normal,
                ir_core::observation::HostBus::GenericBus,
            );
        match self.commits {
            CommitPoint::Exit => &ir_passes::CANONICAL,
            CommitPoint::Terminator => &TERMINATORS,
            CommitPoint::Instruction => &view::INSTRUCTION,
        }
    }

    fn commit_tag(self) -> u8 {
        match self.commits {
            CommitPoint::Exit => 0,
            CommitPoint::Terminator => 1,
            CommitPoint::Instruction => 2,
        }
    }
}

/// A borrowed member of a sparse snapshot. Read-only here describes the
/// captured mapping, not a constant-folding premise. Discovery and proof
/// remain bounded to a single selected executable window.
#[derive(Clone, Copy, Debug)]
pub enum SnapshotRegion<'a> {
    Executable(&'a CodeSnapshot),
    ReadOnly { start: u64, bytes: &'a [u8] },
}

impl SnapshotRegion<'_> {
    fn extent(self, target: MachineTarget) -> Result<FetchExtent, SnapshotError> {
        let extent = match self {
            Self::Executable(code) => {
                if code.placement().target() != target {
                    return Err(SnapshotError::InvalidPlacement("inconsistent snapshot target".into()));
                }
                code.placement().extent()
            }
            Self::ReadOnly { start, bytes } => FetchExtent::new(start, bytes.len())?,
        };
        let start = extent.start();
        let len = extent.len();
        if extent.end_checked().is_none() {
            return Err(SnapshotError::AddressOverflow { start, len });
        }
        if target.profile().canonicalize_data_span(start, len as u64).ok() != Some(start) {
            return Err(SnapshotError::InvalidPlacement(format!("non-canonical snapshot range at {start:#x}")));
        }
        Ok(extent)
    }
}

/// Collapse hardware mirrors before testing for overlap. A region crossing
/// a mirror boundary cannot be represented as one contiguous physical extent.
fn bus_extent(isa: Isa, extent: FetchExtent) -> Result<FetchExtent, SnapshotError> {
    let start = extent.start();
    let last = extent.last_inclusive();
    let (base, mask) = match isa {
        Isa::X86_64 => return Ok(extent),
        Isa::MipsO32 => {
            const KSEG0: u64 = 0xffff_ffff_8000_0000;
            const KSEG2: u64 = 0xffff_ffff_c000_0000;
            if start >= KSEG2 || last < KSEG0 { return Ok(extent); }
            (KSEG0, 0x1fff_ffff)
        }
        Isa::Gba => match start >> 24 {
            2 => (0x0200_0000, 0x3_ffff),
            3 => (0x0300_0000, 0x7fff),
            5 => (0x0500_0000, 0x3ff),
            // Each 128 KiB VRAM window maps 96 KiB followed by a repeat
            // of its last 32 KiB. Neither the fold nor the wrap is contiguous.
            6 if start & 0x1_ffff >= 0x1_8000 => (0x0601_0000, 0x7fff),
            6 if last & 0x1_ffff >= 0x1_8000 => {
                return Err(SnapshotError::InvalidPlacement("snapshot crosses GBA VRAM fold".into()));
            }
            6 => (0x0600_0000, 0x1_ffff),
            7 => (0x0700_0000, 0x3ff),
            8..=13 => (0x0800_0000, 0x1ff_ffff),
            14..=15 => (0x0e00_0000, 0xffff),
            _ if start >> 24 == last >> 24 => return Ok(extent),
            _ => return Err(SnapshotError::InvalidPlacement("snapshot crosses GBA bus regions".into())),
        },
    };
    if start & !mask != last & !mask {
        return Err(SnapshotError::InvalidPlacement("snapshot crosses a physical mirror boundary".into()));
    }
    FetchExtent::new(base | (start & mask), extent.len())
}

/// Deterministic SHA-256 content key for a [`CodeSnapshot`].
///
/// Commits to the exact code bytes, target/ABI, concrete placement (`base`,
/// `len`, `arch_context`), lift policy/semantics version, execution mode, and
/// the empty immutable-data view. Contains zero session-local epoch counters.
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(transparent)]
pub struct SnapshotKey([u8; 32]);

impl SnapshotKey {
    /// Check a sorted sparse capture and bind every executable and data byte.
    /// Session-local lifetimes and coverage are provenance, not content keys.
    /// This separate domain does not change any single-window v1 digest.
    pub fn for_regions<'a>(
        target: MachineTarget,
        regions: impl ExactSizeIterator<Item = SnapshotRegion<'a>>,
    ) -> Result<Self, SnapshotError> {
        let mut e = Encoder::domain(b"custom-ir-sparse-snapshot-v1\0");
        e.len(regions.len());
        let mut executable = false;
        let mut end = 0;
        let mut bus = Vec::new();
        for region in regions {
            let extent = region.extent(target)?;
            if extent.start() < end {
                return Err(SnapshotError::InvalidPlacement("unsorted or overlapping snapshot regions".into()));
            }
            end = extent.end_checked().ok_or(SnapshotError::AddressOverflow {
                start: extent.start(), len: extent.len(),
            })?;
            if target.profile().isa() != Isa::X86_64 {
                bus.push(bus_extent(target.profile().isa(), extent)?);
            }
            match region {
                SnapshotRegion::Executable(code) => {
                    executable = true;
                    e.tag(0);
                    e.bytes(code.key().as_bytes());
                }
                SnapshotRegion::ReadOnly { start, bytes } => {
                    e.tag(1);
                    e.u64(start);
                    e.bytes(bytes);
                }
            }
        }
        if !executable { return Err(SnapshotError::EmptySpan); }
        bus.sort_unstable();
        if bus.windows(2).any(|pair| pair[0].last_inclusive() >= pair[1].start()) {
            return Err(SnapshotError::InvalidPlacement("snapshot regions alias physical bytes".into()));
        }
        Ok(Self(e.digest()))
    }

    fn compute(placement: PlacementBinding, bytes: &[u8], policy: SnapshotLiftPolicy) -> Self {
        let mut e = Encoder::domain(b"custom-ir-code-snapshot-v1\0");
        e.u32(policy.policy_version);
        e.tag(u8::from(policy.include_exceptions));
        e.tag(u8::from(policy.default_mxcsr));
        e.tag(u8::from(policy.aligned_loads));
        e.tag(policy.commit_tag());
        let profile = placement.target.profile();
        e.bytes(profile.isa().as_str().as_bytes());
        e.bytes(profile.format().as_str().as_bytes());
        e.bytes(placement.target.abi_id().as_str().as_bytes());
        e.endian(profile.endian());
        e.u64(placement.base);
        e.len(placement.len);
        e.u32(placement.arch_context.0);
        // Commit explicitly to the empty immutable-data view.
        e.u64(0);
        e.bytes(bytes);
        Self(e.digest())
    }

    /// Borrow the raw 32-byte SHA-256 digest.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }

    /// Format as lowercase hexadecimal.
    pub fn to_hex(&self) -> String {
        use fmt::Write as _;
        let mut out = String::with_capacity(64);
        for b in self.0 {
            let _ = write!(out, "{b:02x}");
        }
        out
    }
}

impl fmt::Debug for SnapshotKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "SnapshotKey({})", self.to_hex())
    }
}

impl fmt::Display for SnapshotKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_hex())
    }
}

/// Immutable frozen code snapshot with concrete placement, deterministic
/// [`SnapshotKey`], and an explicitly empty immutable-data view.
#[derive(Clone, Debug)]
pub struct CodeSnapshot {
    placement: PlacementBinding,
    bytes: Arc<[u8]>,
    key: SnapshotKey,
    policy: SnapshotLiftPolicy,
}

impl CodeSnapshot {
    /// Construct a frozen code snapshot from validated concrete placement and exact bytes.
    pub fn new(
        placement: PlacementBinding,
        bytes: impl Into<Arc<[u8]>>,
        policy: SnapshotLiftPolicy,
    ) -> Result<Self, SnapshotError> {
        policy.validate(placement.target)?;
        let bytes: Arc<[u8]> = bytes.into();
        if bytes.len() != placement.len {
            return Err(SnapshotError::LengthMismatch {
                expected: placement.len,
                actual: bytes.len(),
            });
        }
        let key = SnapshotKey::compute(placement, &bytes, policy);
        Ok(Self {
            placement,
            bytes,
            key,
            policy,
        })
    }

    /// Concrete virtual placement and execution context.
    pub const fn placement(&self) -> PlacementBinding {
        self.placement
    }

    /// Exact frozen code bytes.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Shared immutable backing handle (never used to share lifted IR across VAs).
    pub fn shared_bytes(&self) -> Arc<[u8]> {
        Arc::clone(&self.bytes)
    }

    /// Deterministic SHA-256 content key covering bytes, placement, target, and policy.
    pub const fn key(&self) -> SnapshotKey {
        self.key
    }

    /// Lifting and observation policy committed into [`Self::key`].
    pub const fn policy(&self) -> SnapshotLiftPolicy {
        self.policy
    }

    /// Explicitly empty immutable-data view so loads targeting frozen code bytes
    /// are never silently folded as constants.
    pub fn empty_readonly(&self) -> ReadOnlyImage<'static> {
        ReadOnlyImage::new(&[]).expect("empty readonly image")
    }

    /// Empty immutable-data slice view.
    pub const fn readonly_spans(&self) -> &'static [(u64, &'static [u8])] {
        &[]
    }

    /// Build a single-span [`ExecutableMap`] strictly bounded to this snapshot.
    pub fn executable_map(&self) -> Result<ExecutableMap<'_>, SnapshotError> {
        ExecutableMap::from_contiguous(
            self.placement.start_address(),
            &self.bytes,
            self.placement.alignment(),
        )
        .map_err(SnapshotError::DiscoveryFailed)
    }

    /// Decode a single instruction window strictly inside this snapshot.
    ///
    /// Fails closed on out-of-extent addresses, context mismatch, misalignment,
    /// dangling Thumb `BL` prefixes crossing past the span end, and decoder
    /// errors. Never zero-pads past the end of the frozen span.
    pub fn decode_at(
        &self,
        address: Address,
        lifter: &dyn Lifter,
    ) -> Result<Lifted, SnapshotError> {
        let extent = self.placement.extent();
        if address.context != self.placement.arch_context {
            return Err(SnapshotError::InvalidContext {
                target: self.placement.target,
                context: address.context,
            });
        }
        let alignment = u64::from(self.placement.alignment());
        if !address.pc.is_multiple_of(alignment) {
            return Err(SnapshotError::InvalidEntry(format!(
                "address {:#x}/ctx{} is not {alignment}-byte aligned",
                address.pc, address.context.0
            )));
        }
        let Some(offset) = extent.offset_of(address.pc) else {
            return Err(SnapshotError::OutOfExtent { address, extent });
        };
        let window_bytes = &self.bytes[offset..];
        let isa = self.placement.target.profile().isa();
        if window_bytes.len() < alignment as usize {
            return Err(SnapshotError::TruncatedInstruction {
                address,
                available: window_bytes.len(),
                detail: "incomplete instruction fetch at snapshot boundary".into(),
            });
        }
        // `arch-gba` treats a lone Thumb BL prefix halfword (0xf000..=0xf7ff)
        // without a complete 4-byte pair (2- or 3-byte trailing slice) as a
        // 2-byte prefix instruction rather than failing. Reject it explicitly
        // so snapshot fetch never truncates a 4-byte pair.
        if isa == Isa::Gba && address.context.0 == 1 && (2..4).contains(&window_bytes.len()) {
            let first = u16::from_le_bytes([window_bytes[0], window_bytes[1]]);
            if first & 0xf800 == 0xf000 {
                return Err(SnapshotError::TruncatedInstruction {
                    address,
                    available: window_bytes.len(),
                    detail: "Thumb BL prefix crosses outside frozen snapshot extent".into(),
                });
            }
        }
        let unit = lifter
            .lift(Window {
                address,
                bytes: window_bytes,
            })
            .map_err(|detail| classify_decode_error(isa, address, window_bytes.len(), detail))?;
        if unit.len == 0
            || unit.len > window_bytes.len()
            || !extent.contains_range(address.pc, unit.len)
        {
            return Err(SnapshotError::TruncatedInstruction {
                address,
                available: window_bytes.len(),
                detail: format!(
                    "decoded instruction length {} crosses outside frozen snapshot extent",
                    unit.len
                ),
            });
        }
        Ok(unit)
    }
}

fn classify_decode_error(isa: Isa, address: Address, available: usize, detail: String) -> SnapshotError {
    // The Lifter boundary still returns text. Only recognize the decoder's
    // specific exhaustion discriminant, not prose such as "invalid or truncated".
    let truncated = match isa {
        Isa::X86_64 => detail.ends_with(": NoMoreBytes"),
        Isa::MipsO32 => available < 8 && detail == "truncated MIPS instruction or delay slot",
        // Incomplete halfwords, words and BL pairs were checked before lifting.
        Isa::Gba => false,
    };
    if truncated {
        SnapshotError::TruncatedInstruction { address, available, detail }
    } else {
        SnapshotError::DecodeFailed { address, detail }
    }
}

/// Snapshot-local discovery result isolated from all static image indexes.
pub struct SnapshotDiscovery {
    snapshot: CodeSnapshot,
    entry: Address,
    discovery: Discovery,
    body: Arc<CanonicalBody>,
    readonly: ReadOnlyImage<'static>,
}

impl SnapshotDiscovery {
    /// Borrow the underlying [`CodeSnapshot`].
    pub const fn snapshot(&self) -> &CodeSnapshot {
        &self.snapshot
    }

    /// Validated entry address inside the snapshot.
    pub const fn entry(&self) -> Address {
        self.entry
    }

    /// Snapshot-local [`Discovery`] graph.
    pub const fn discovery(&self) -> &Discovery {
        &self.discovery
    }

    /// Decoded canonical entry body.
    pub const fn body(&self) -> &Arc<CanonicalBody> {
        &self.body
    }

    /// Explicitly empty immutable-data view paired with this snapshot.
    pub const fn readonly(&self) -> &ReadOnlyImage<'static> {
        &self.readonly
    }
}

/// Discover a function strictly inside `snapshot`, passing an explicitly empty
/// immutable-data view to [`discover::discover_scoped_observed`] so data loads
/// targeting frozen code bytes are never folded as constants.
///
/// Fails closed if decoding fails, truncates, or leaves the snapshot extent.
/// Unresolved indirect transfers (`DiagnosticKind::ResidualIndirect`) are
/// permitted in the returned [`SnapshotDiscovery`] until `check_snapshot`
/// evaluates control closure.
pub fn discover_snapshot(
    snapshot: &CodeSnapshot,
    entry: Address,
    limits: Limits,
    lifter: &dyn Lifter,
) -> Result<SnapshotDiscovery, SnapshotError> {
    let extent = snapshot.placement.extent();
    if entry.context != snapshot.placement.arch_context {
        return Err(SnapshotError::InvalidContext {
            target: snapshot.placement.target,
            context: entry.context,
        });
    }
    let alignment = u64::from(snapshot.placement.alignment());
    if !entry.pc.is_multiple_of(alignment) {
        return Err(SnapshotError::InvalidEntry(format!(
            "entry {:#x}/ctx{} is not {alignment}-byte aligned",
            entry.pc, entry.context.0
        )));
    }
    if !extent.contains_range(entry.pc, 1) {
        return Err(SnapshotError::OutOfExtent {
            address: entry,
            extent,
        });
    }
    let code_map = snapshot.executable_map()?;
    let observation = snapshot.policy.observation_contract();
    let mut first_decode_error: Option<SnapshotError> = None;
    let discovery = discover::discover_scoped_observed(
        &[entry],
        snapshot.placement.target.abi(),
        snapshot.readonly_spans(),
        limits,
        |_root, at| {
            if !code_map.contains_address(at) {
                let err = if at.context != snapshot.placement.arch_context {
                    SnapshotError::InvalidContext {
                        target: snapshot.placement.target,
                        context: at.context,
                    }
                } else {
                    SnapshotError::OutOfExtent {
                        address: at,
                        extent,
                    }
                };
                if first_decode_error.is_none() {
                    first_decode_error = Some(err.clone());
                }
                return Err(err.to_string());
            }
            match snapshot.decode_at(at, lifter) {
                Ok(unit) => Ok(Some(unit)),
                Err(err) => {
                    if first_decode_error.is_none() {
                        first_decode_error = Some(err.clone());
                    }
                    Err(err.to_string())
                }
            }
        },
        None,
        discover::Tails::REFUSED,
        observation,
    );
    // Prefer the typed fetch failure even if discovery itself rejected the
    // entry. No second decode or fallible string round-trip is necessary.
    if let Some(err) = first_decode_error {
        return Err(err);
    }
    let mut discovery = discovery.map_err(SnapshotError::DiscoveryFailed)?;
    for diag in &discovery.graph.diagnostics {
        match &diag.kind {
            DiagnosticKind::MachineReturn
            | DiagnosticKind::MxcsrControlGuard
            | DiagnosticKind::ResidualIndirect => {}
            DiagnosticKind::Unavailable => {
                let address = diag.target.unwrap_or(diag.source);
                return Err(SnapshotError::OutOfExtent { address, extent });
            }
            DiagnosticKind::DecodeFailed(detail) => {
                let address = diag.target.unwrap_or(diag.source);
                return Err(SnapshotError::DecodeFailed {
                    address,
                    detail: detail.clone(),
                });
            }
            DiagnosticKind::InvalidLift(detail) => {
                return Err(SnapshotError::DiscoveryFailed(format!(
                    "invalid lift at {:#x}/ctx{}: {detail}",
                    diag.source.pc, diag.source.context.0
                )));
            }
            DiagnosticKind::InvalidTarget => {
                let address = diag.target.unwrap_or(diag.source);
                return Err(SnapshotError::OutOfExtent { address, extent });
            }
            DiagnosticKind::UnsupportedInstruction
            | DiagnosticKind::FunctionLimit
            | DiagnosticKind::BlockLimit
            | DiagnosticKind::IndirectLimit
            | DiagnosticKind::IndirectAnalysisLimit
            | DiagnosticKind::ReadOnlyBytesUnavailable
            | DiagnosticKind::ValueBudgetExceeded
            | DiagnosticKind::ValueAnalysisFailed(_)
            | DiagnosticKind::ResolverFailed(_)
            | DiagnosticKind::ResolverStopped(_)
            | DiagnosticKind::ObservedGuard
            | DiagnosticKind::ObservedExternalEntry => {
                return Err(SnapshotError::DiscoveryFailed(format!(
                    "snapshot discovery diagnostic {:?} at {:#x}/ctx{}",
                    diag.kind, diag.source.pc, diag.source.context.0
                )));
            }
        }
    }
    // Bind every decoded peer, not just the requested entry. Discovery::single
    // and canonical module projections both retain this owner restriction.
    for body in discovery.bodies.values_mut() {
        CanonicalBody::bind_snapshot(body);
    }
    let body = discovery
        .bodies
        .get(&entry)
        .filter(|b| b.origin() == crate::body::BodyOrigin::Decoded)
        .cloned()
        .ok_or_else(|| {
            SnapshotError::DiscoveryFailed("missing decoded snapshot entry body".into())
        })?;
    let readonly = snapshot.empty_readonly();
    if !readonly.is_empty() {
        return Err(SnapshotError::ImmutableDataRejected(
            "snapshot readonly view must remain empty".into(),
        ));
    }
    Ok(SnapshotDiscovery {
        snapshot: snapshot.clone(),
        entry,
        discovery,
        body,
        readonly,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::ast::Op;

    #[test]
    fn sparse_gba_snapshot_rejects_mirrors_and_noncontiguous_bus_folds() -> Result<(), SnapshotError> {
        let target = MachineTarget::GBA;
        let code = CodeSnapshot::new(
            PlacementBinding::new(0x0200_0000, 4, ContextId(0), target)?,
            &[0x1e, 0xff, 0x2f, 0xe1][..],
            SnapshotLiftPolicy::default_for(target),
        )?;
        let key = |starts: &[u64]| {
            let mut regions = vec![SnapshotRegion::Executable(&code)];
            regions.extend(starts.iter().map(|&start| SnapshotRegion::ReadOnly { start, bytes: &[1, 2] }));
            SnapshotKey::for_regions(target, regions.into_iter())
        };
        for (original, alias) in [
            (0x0500_0000, 0x0500_0400), (0x0601_0000, 0x0601_8000),
            (0x0601_7ffe, 0x0603_fffe), (0x0600_0000, 0x0602_0000),
            (0x0700_0000, 0x0700_0400), (0x0e00_0000, 0x0e01_0000),
            (0x0e00_0000, 0x0f00_0000),
        ] {
            assert!(matches!(key(&[original, alias]), Err(SnapshotError::InvalidPlacement(_))), "{alias:#x}");
        }
        for start in [0x0500_03ff, 0x0601_7fff, 0x0601_ffff, 0x0603_7fff, 0x0700_03ff, 0x0eff_ffff] {
            assert!(matches!(key(&[start]), Err(SnapshotError::InvalidPlacement(_))), "{start:#x}");
        }
        key(&[0x0500_03fe, 0x0600_ffff, 0x0601_7ffe, 0x0601_8002, 0x0700_03fe, 0x0e00_fffe])?;
        Ok(())
    }

    #[test]
    fn key_binds_concrete_va_context_bytes_and_policy() -> Result<(), SnapshotError> {
        let bytes = [0x8d, 0x05, 0x00, 0x00, 0x00, 0x00, 0xc3]; // lea eax, [rip+0]; ret
        let policy = SnapshotLiftPolicy::default_for(MachineTarget::X86_SYSV);
        let p_a = PlacementBinding::new(
            0x50_0000,
            bytes.len(),
            ContextId(0),
            MachineTarget::X86_SYSV,
        )?;
        let p_b = PlacementBinding::new(
            0x60_0000,
            bytes.len(),
            ContextId(0),
            MachineTarget::X86_SYSV,
        )?;
        let s_a = CodeSnapshot::new(p_a, bytes.as_slice(), policy)?;
        let s_a2 = CodeSnapshot::new(p_a, bytes.as_slice(), policy)?;
        let s_b = CodeSnapshot::new(p_b, bytes.as_slice(), policy)?;
        let s_mxcsr = CodeSnapshot::new(p_a, bytes.as_slice(), policy.with_default_mxcsr(true))?;
        assert_eq!(s_a.key(), s_a2.key());
        assert_ne!(s_a.key(), s_b.key());
        assert_ne!(s_a.key(), s_mxcsr.key());
        assert_eq!(p_a.relative_offset(0x50_0006), Some(6));
        assert_eq!(p_a.relative_offset(0x60_0000), None);
        assert!(s_a.empty_readonly().is_empty());
        Ok(())
    }

    #[test]
    fn x86_rip_relative_data_load_is_never_folded() -> Result<(), SnapshotError> {
        // mov eax, dword ptr [rip + 1]; ret; dd 0x11223344
        let bytes = [
            0x8b, 0x05, 0x01, 0x00, 0x00, 0x00, 0xc3, 0x44, 0x33, 0x22, 0x11,
        ];
        let placement = PlacementBinding::new(
            0x50_0000,
            bytes.len(),
            ContextId(0),
            MachineTarget::X86_SYSV,
        )?;
        let policy = SnapshotLiftPolicy::default_for(MachineTarget::X86_SYSV);
        let snap = CodeSnapshot::new(placement, bytes.as_slice(), policy)?;
        let discovered = discover_snapshot(
            &snap,
            placement.start_address(),
            Limits::default(),
            &arch_x86::X86,
        )?;
        assert!(discovered.readonly().is_empty());
        let owner = discovered.body();
        assert!(owner.is_snapshot_bound());
        let restored = owner.seal().restore(owner.function().clone(), owner.provenance().clone())
            .map_err(|e| SnapshotError::DiscoveryFailed(e.to_string()))?;
        assert_eq!(restored.id(), owner.id());
        assert!(restored.is_snapshot_bound());
        let insts: Vec<_> = discovered
            .body()
            .function()
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .collect();
        let has_dword_self_load = insts.iter().any(|inst| {
            matches!(
                inst.op,
                Op::ReadMem(access) if access.width == ir_core::ast::Width::B32
            ) && inst.args.iter().any(|arg| match arg {
                ir_core::ast::Operand::Imm(bits) => bits.low_u64() == 0x50_0007,
                ir_core::ast::Operand::Value(id) => insts.iter().any(|def| {
                    matches!(&def.op, Op::Const(bits) if bits.low_u64() == 0x50_0007)
                        && def.results.iter().any(|r| r.id == *id)
                }),
            })
        });
        assert!(
            has_dword_self_load,
            "dword load targeting 0x500007 was unexpectedly folded: {}",
            discovered.body().function()
        );
        let folded_const = insts.iter().any(|inst| {
            matches!(&inst.op, Op::Const(bits) if bits.low_u64() == 0x1122_3344)
                || inst.args.iter().any(|arg| {
                    matches!(arg, ir_core::ast::Operand::Imm(bits) if bits.low_u64() == 0x1122_3344)
                })
        });
        assert!(
            !folded_const,
            "frozen code bytes 0x11223344 were folded as a constant"
        );
        Ok(())
    }

    #[test]
    fn truncated_x86_thumb_bl_and_mips_delay_slot_fail_closed() -> Result<(), SnapshotError> {
        // Truncated x86 mov eax, imm32 (missing final 2 bytes).
        let x86_p = PlacementBinding::new(0x50_0000, 3, ContextId(0), MachineTarget::X86_SYSV)?;
        let x86_s = CodeSnapshot::new(
            x86_p,
            [0xb8u8, 0x01, 0x02].as_slice(),
            SnapshotLiftPolicy::default_for(MachineTarget::X86_SYSV),
        )?;
        assert!(matches!(
            discover_snapshot(
                &x86_s,
                x86_p.start_address(),
                Limits::default(),
                &arch_x86::X86
            ),
            Err(SnapshotError::TruncatedInstruction { .. })
        ));

        // 1-byte Thumb window must return TruncatedInstruction without panicking.
        let thumb1_p = PlacementBinding::new(0x0300_0000, 1, ContextId(1), MachineTarget::GBA)?;
        let thumb1_s = CodeSnapshot::new(
            thumb1_p,
            [0x00u8].as_slice(),
            SnapshotLiftPolicy::default_for(MachineTarget::GBA),
        )?;
        assert!(matches!(
            discover_snapshot(
                &thumb1_s,
                thumb1_p.start_address(),
                Limits::default(),
                &arch_gba::Gba
            ),
            Err(SnapshotError::TruncatedInstruction { available: 1, .. })
        ));

        // Dangling 2-byte Thumb BL prefix halfword at end of snapshot.
        let thumb_p = PlacementBinding::new(0x0300_0000, 2, ContextId(1), MachineTarget::GBA)?;
        let thumb_s = CodeSnapshot::new(
            thumb_p,
            [0x00u8, 0xf0].as_slice(),
            SnapshotLiftPolicy::default_for(MachineTarget::GBA),
        )?;
        assert!(matches!(
            discover_snapshot(
                &thumb_s,
                thumb_p.start_address(),
                Limits::default(),
                &arch_gba::Gba
            ),
            Err(SnapshotError::TruncatedInstruction { available: 2, .. })
        ));

        // Dangling 3-byte Thumb BL prefix window (still missing the final byte of the pair).
        let thumb3_p = PlacementBinding::new(0x0300_0000, 3, ContextId(1), MachineTarget::GBA)?;
        let thumb3_s = CodeSnapshot::new(
            thumb3_p,
            [0x00u8, 0xf0, 0xaa].as_slice(),
            SnapshotLiftPolicy::default_for(MachineTarget::GBA),
        )?;
        assert!(matches!(
            discover_snapshot(
                &thumb3_s,
                thumb3_p.start_address(),
                Limits::default(),
                &arch_gba::Gba
            ),
            Err(SnapshotError::TruncatedInstruction { available: 3, .. })
        ));

        // MIPS O32 placement rejects un-sign-extended addresses and gap-crossing spans.
        assert!(
            PlacementBinding::new(0x8000_0000, 4, ContextId(0), MachineTarget::MIPS_O32).is_err()
        );
        assert!(
            PlacementBinding::new(0x7fff_fffc, 8, ContextId(0), MachineTarget::MIPS_O32).is_err()
        );

        // MIPS jr $ra missing its delay slot.
        let mips_p = PlacementBinding::new(
            0xffff_ffff_8010_0000,
            4,
            ContextId(0),
            MachineTarget::MIPS_O32,
        )?;
        let mips_s = CodeSnapshot::new(
            mips_p,
            0x03e0_0008u32.to_be_bytes().as_slice(),
            SnapshotLiftPolicy::default_for(MachineTarget::MIPS_O32),
        )?;
        assert!(matches!(
            discover_snapshot(
                &mips_s,
                mips_p.start_address(),
                Limits::default(),
                &arch_mips::Vr4300
            ),
            Err(SnapshotError::TruncatedInstruction { .. } | SnapshotError::DecodeFailed { .. })
        ));
        Ok(())
    }

    #[test]
    fn out_of_extent_fallthrough_fails_closed() -> Result<(), SnapshotError> {
        // nop; (no ret, falls off end of 1-byte frozen span)
        let p = PlacementBinding::new(0x50_0000, 1, ContextId(0), MachineTarget::X86_SYSV)?;
        let s = CodeSnapshot::new(
            p,
            [0x90u8].as_slice(),
            SnapshotLiftPolicy::default_for(MachineTarget::X86_SYSV),
        )?;
        assert!(matches!(
            discover_snapshot(&s, p.start_address(), Limits::default(), &arch_x86::X86),
            Err(SnapshotError::OutOfExtent { .. })
        ));
        Ok(())
    }

    #[test]
    fn u64_max_single_byte_snapshot_lifts_without_overflow() -> Result<(), SnapshotError> {
        // 1-byte INT3 at u64::MAX is a valid canonical x86-64 extent ending at the top of memory.
        let p = PlacementBinding::new(u64::MAX, 1, ContextId(0), MachineTarget::X86_SYSV)?;
        let s = CodeSnapshot::new(
            p,
            [0xccu8].as_slice(),
            SnapshotLiftPolicy::default_for(MachineTarget::X86_SYSV),
        )?;
        let discovered =
            discover_snapshot(&s, p.start_address(), Limits::default(), &arch_x86::X86)?;
        assert_eq!(discovered.entry().pc, u64::MAX);
        Ok(())
    }

    #[test]
    fn x86_placement_rejects_span_crossing_noncanonical_hole() {
        // Both 0 and u64::MAX are individually canonical, yet [0, u64::MAX] spans
        // the non-canonical hole between 0x0000_7fff_ffff_ffff and 0xffff_8000_0000_0000.
        assert!(PlacementBinding::new(0, usize::MAX, ContextId(0), MachineTarget::X86_SYSV).is_err());
    }

    #[test]
    fn x86_invalid_opcode_is_distinct_from_truncated_input() -> Result<(), SnapshotError> {
        // `lock nop` (0xf0 0x90) is a complete invalid x86-64 encoding (`InvalidInstruction`),
        // even with trailing bytes available in the window.
        let inv_p = PlacementBinding::new(0x50_0000, 4, ContextId(0), MachineTarget::X86_SYSV)?;
        let inv_s = CodeSnapshot::new(
            inv_p,
            [0xf0u8, 0x90, 0xc3, 0xc3].as_slice(),
            SnapshotLiftPolicy::default_for(MachineTarget::X86_SYSV),
        )?;
        let inv_err = discover_snapshot(
            &inv_s,
            inv_p.start_address(),
            Limits::default(),
            &arch_x86::X86,
        )
        .err()
        .expect("lock nop must fail in 64-bit mode");
        assert!(
            matches!(inv_err, SnapshotError::DecodeFailed { .. }),
            "expected DecodeFailed for lock nop, got {inv_err:?}"
        );

        // 0xb8 0x01 0x02 is a truncated `mov eax, imm32` (`NoMoreBytes`).
        let trunc_p = PlacementBinding::new(0x50_0000, 3, ContextId(0), MachineTarget::X86_SYSV)?;
        let trunc_s = CodeSnapshot::new(
            trunc_p,
            [0xb8u8, 0x01, 0x02].as_slice(),
            SnapshotLiftPolicy::default_for(MachineTarget::X86_SYSV),
        )?;
        let trunc_err = discover_snapshot(
            &trunc_s,
            trunc_p.start_address(),
            Limits::default(),
            &arch_x86::X86,
        )
        .err()
        .expect("truncated mov must fail");
        assert!(
            matches!(trunc_err, SnapshotError::TruncatedInstruction { .. }),
            "expected TruncatedInstruction for truncated mov, got {trunc_err:?}"
        );
        Ok(())
    }
}
