//! Visibility is part of reversible execution state, not the optional cache of
//! decoded units. The bus translation below is shared by fetch, data, DMA and
//! maintenance; unknown timing and unsupported buses are never coherent RAM.

use std::borrow::Cow;

use arch_common::{
    MachineTarget,
    registers::{gba, mips, x86},
};
use ir_core::{
    ast::{BarrierReason, ContextId},
    provenance::Address,
};

use super::{
    CacheOp, DynamicExecError, Execution, InstructionJournal, MemoryAccess, MemoryError,
    PhysicalAddress, Result, memory::Span, n64::Caches,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CoherenceProfile {
    /// A single instruction stream. Foreign writes require publication plus serialization.
    X86Coherent,
    /// ARM7TDMI internal/external work RAM, including its hardware mirrors.
    GbaCoherence,
    /// VR4300 unmapped cached and uncached segments, without a TLB.
    N64Coherence,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GbaMode {
    Arm,
    Thumb,
}

/// Timing relative to the modeled instruction boundary. This is not a
/// cycle-accurate bus arbiter; transfers racing a pipeline fill are unknown.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DmaTiming {
    BetweenInstructions,
    Unspecified,
}

/// Reasons for refusing to guess what a processor can observe.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnknownVisibility {
    UnpublishedWrite,
    UnsupportedBus,
    UnsupportedDmaTiming,
    UnsupportedCacheOperation,
    ChangedCacheLine,
    UnsupportedBarrier,
    UnsupportedTransition,
}

impl CoherenceProfile {
    pub(super) fn target(self) -> MachineTarget {
        match self {
            Self::X86Coherent => MachineTarget::X86_SYSV,
            Self::GbaCoherence => MachineTarget::GBA,
            Self::N64Coherence => MachineTarget::MIPS_O32,
        }
    }

    /// Mirrored buses share one mapping and therefore one set of permissions.
    /// Reject a span crossing a mirror boundary, not just an unsupported start.
    pub(super) fn span(self, start: u64, len: usize) -> Result<Span> {
        let unsupported = || DynamicExecError::unknown(start, UnknownVisibility::UnsupportedBus);
        let (base, mask) = match self {
            Self::X86Coherent => return Ok(Span::new(start, len)?),
            Self::GbaCoherence => match start >> 24 {
                2 => (0x0200_0000, 0x3_ffff),
                3 => (0x0300_0000, 0x7fff),
                _ => return Err(unsupported()),
            },
            Self::N64Coherence => {
                let word = self
                    .target()
                    .profile()
                    .canonicalize_data(start)
                    .map_err(|_| unsupported())? as u32;
                if !(0x8000_0000..=0xbfff_ffff).contains(&word) {
                    return Err(unsupported());
                }
                (0x8000_0000, 0x1fff_ffff)
            }
        };
        let span = Span::new(base | (start & mask), len)?;
        if span.last > base | mask {
            return Err(unsupported());
        }
        Ok(span)
    }
}

fn cached(address: u64) -> bool {
    address & 0x2000_0000 == 0
}

/// At an instruction boundary only the two younger stages survive. Store
/// individual physical lanes so split mappings and partial DMA are precise.
pub(super) type Prefetch = [Option<(PhysicalAddress, u8)>; 8];

#[derive(Clone, Default)]
pub(super) enum Coherence {
    #[default]
    X86,
    Gba(Box<Prefetch>),
    N64(Caches),
}

impl Coherence {
    pub fn profile(&self) -> CoherenceProfile {
        match self {
            Self::X86 => CoherenceProfile::X86Coherent,
            Self::Gba(_) => CoherenceProfile::GbaCoherence,
            Self::N64(_) => CoherenceProfile::N64Coherence,
        }
    }

    pub fn retained_bytes(&self) -> usize {
        match self {
            Self::X86 => 0,
            Self::Gba(_) => size_of::<Prefetch>(),
            Self::N64(caches) => caches.retained_bytes(),
        }
    }

    pub fn check_remap(&self, span: Span) -> Result<()> {
        if let Self::N64(caches) = self {
            caches.check_remap(span)?;
        }
        Ok(())
    }

    pub fn flush_pipeline(&mut self) {
        if let Self::Gba(pipeline) = self {
            **pipeline = [None; 8];
        }
    }
}

impl Execution {
    pub(super) fn target(&self) -> MachineTarget {
        self.coherence.profile().target()
    }

    pub(super) fn context(&self) -> ContextId {
        match self.coherence {
            Coherence::X86 => x86::LONG,
            Coherence::Gba(_) => {
                if self.registers[&gba::T].low_u64() == 0 {
                    gba::ARM
                } else {
                    gba::THUMB
                }
            }
            Coherence::N64(_) => mips::MIPS,
        }
    }

    pub(super) fn span(&self, start: u64, len: usize) -> Result<Span> {
        self.coherence.profile().span(start, len)
    }

    /// Consult the same view for detached inspection and retirement. A peek
    /// neither allocates a line nor advances the pipeline.
    pub(super) fn fetch_byte(&self, address: u64) -> Result<(PhysicalAddress, u8)> {
        let bus = self.span(address, 1)?.start;
        let (at, bytes) = self.ram.resolve(bus, MemoryAccess::Execute)?;
        let value = match &self.coherence {
            Coherence::X86 => bytes[0],
            Coherence::Gba(pipeline) => pipeline
                .iter()
                .flatten()
                .find(|(p, _)| *p == at)
                .map_or(bytes[0], |(_, b)| *b),
            Coherence::N64(caches) if cached(address) => caches.instruction(bus, at, bytes[0])?,
            Coherence::N64(_) => bytes[0],
        };
        Ok((at, value))
    }

    /// Fill before guest stores. A failed lookahead cannot fault the current
    /// instruction; its own access is checked when it reaches execution.
    pub(super) fn begin_fetch(
        &mut self,
        address: Address,
        len: usize,
        log: &mut InstructionJournal,
    ) -> Result<Option<Prefetch>> {
        let span = self.span(address.pc, len)?;
        match &mut self.coherence {
            Coherence::Gba(_) => {
                let mut next = [None; 8];
                for (i, slot) in next.iter_mut().take(2 * len).enumerate() {
                    let Some(pc) = address.pc.checked_add((len + i) as u64) else {
                        break;
                    };
                    let Ok(lane) = self.fetch_byte(pc) else { break };
                    *slot = Some(lane);
                }
                return Ok(Some(next));
            }
            Coherence::N64(caches) if cached(address.pc) => {
                caches.fetch(span, &mut self.ram, &mut log.stores, &mut log.caches);
            }
            Coherence::X86 | Coherence::N64(_) => {}
        }
        Ok(None)
    }

    pub(super) fn retire_fetch(&mut self, next: Option<Prefetch>, sequential: bool) {
        if let (Coherence::Gba(pipeline), Some(next)) = (&mut self.coherence, next) {
            **pipeline = if sequential { next } else { [None; 8] };
        }
    }

    pub(super) fn peek(&self, address: u64, len: usize) -> Result<Cow<'_, [u8]>> {
        let span = self.span(address, len)?;
        if let Coherence::N64(caches) = &self.coherence
            && cached(address)
        {
            return Ok(Cow::Owned(caches.peek(span, &self.ram)?));
        }
        self.ram.read(span)
    }

    pub(super) fn load(
        &mut self,
        address: u64,
        len: usize,
        log: &mut InstructionJournal,
    ) -> Result<Cow<'_, [u8]>> {
        let span = self.span(address, len)?;
        if let Coherence::N64(caches) = &mut self.coherence
            && cached(address)
        {
            return Ok(Cow::Owned(caches.load(
                span,
                &mut self.ram,
                &mut log.stores,
                &mut log.caches,
            )?));
        }
        self.ram.read(span)
    }

    pub(super) fn write(
        &mut self,
        address: u64,
        bytes: &[u8],
        log: &mut InstructionJournal,
    ) -> Result<()> {
        let span = self.span(address, bytes.len())?;
        if let Coherence::N64(caches) = &mut self.coherence
            && cached(address)
        {
            return caches.write(span, bytes, &mut self.ram, &mut log.stores, &mut log.caches);
        }
        self.ram.write(span, bytes, &mut log.stores)
    }

    // GBA IR models the CPU rotation after an aligned work-RAM bus transfer.
    pub(super) fn data_address(&self, address: u64, len: usize) -> Result<u64> {
        if matches!(self.coherence, Coherence::Gba(_)) {
            if !matches!(len, 1 | 2 | 4) {
                return Err(DynamicExecError::unknown(
                    address,
                    UnknownVisibility::UnsupportedBus,
                ));
            }
            return Ok(address & !(len as u64 - 1));
        }
        Ok(address)
    }

    pub(super) fn maintain(
        &mut self,
        address: u64,
        op: CacheOp,
        log: &mut InstructionJournal,
    ) -> Result<()> {
        let bus = self.span(address, 1)?.start;
        if let Coherence::N64(caches) = &mut self.coherence
            && cached(address)
        {
            return caches.maintain(bus, op, &mut self.ram, &mut log.stores, &mut log.caches);
        }
        Err(DynamicExecError::unknown(
            address,
            UnknownVisibility::UnsupportedCacheOperation,
        ))
    }

    pub(super) fn barrier(
        &mut self,
        pc: u64,
        reason: BarrierReason,
        log: &mut InstructionJournal,
    ) -> Result<()> {
        match (self.coherence.profile(), reason) {
            // Ordering is not cross-agent publication, nor does SYNC perform
            // CACHE writeback or instruction invalidation.
            (
                CoherenceProfile::X86Coherent | CoherenceProfile::N64Coherence,
                BarrierReason::Fence,
            ) => Ok(()),
            (CoherenceProfile::N64Coherence, BarrierReason::Arch(word)) => {
                let (op, address) = CacheOp::decode(word, self, pc)?;
                self.maintain(address, op, log)
            }
            (CoherenceProfile::X86Coherent, BarrierReason::Arch(_))
            | (CoherenceProfile::GbaCoherence, _) => Err(DynamicExecError::unknown(
                pc,
                UnknownVisibility::UnsupportedBarrier,
            )),
        }
    }

    pub(super) fn dma_write(
        &mut self,
        address: u64,
        bytes: &[u8],
        timing: DmaTiming,
        log: &mut InstructionJournal,
    ) -> Result<()> {
        if timing != DmaTiming::BetweenInstructions {
            return Err(DynamicExecError::unknown(
                address,
                UnknownVisibility::UnsupportedDmaTiming,
            ));
        }
        if !matches!(self.coherence, Coherence::Gba(_))
            || !address.is_multiple_of(2)
            || !bytes.len().is_multiple_of(2)
        {
            return Err(DynamicExecError::unknown(
                address,
                UnknownVisibility::UnsupportedBus,
            ));
        }
        if bytes.is_empty() {
            return Err(MemoryError::InvalidSpan {
                start: address,
                len: 0,
            }
            .into());
        }
        self.write(address, bytes, log)
    }
}
