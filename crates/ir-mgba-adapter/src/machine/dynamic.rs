//! V9 observations for fixed GBA banks. A dirty bit is positive evidence of
//! a store, not a guarantee that the value changed or every store was seen.
//! No coverage window ever includes a partial frame or a discarded branch.
use std::collections::{BTreeMap, VecDeque};

use ir_protocol::{
    AddrSpan, CapturedSpan, CodeSnapshotCapture, CodeSnapshotRequest, Coord, CoverageBitmap,
    CoverageHit, CoverageKind, CoverageWindow, DirtyRegion, Epoch, MAX_COVERAGE_HITS, Mapping,
    MappingBatch, MappingChange, MappingEvent, MappingPermissions, RuntimeError, SharingEvidence,
    StateDelta,
};

use super::{
    GBA_EWRAM_BASE, GBA_EWRAM_SIZE, GBA_IWRAM_BASE, GBA_IWRAM_SIZE, GBA_ROM_BASE, MgbaCore,
    MgbaMachine,
};

const PAGE: u64 = 4096;
const MAX_FRAMES: usize = 1024;

struct Frame {
    number: u32,
    // The aligned address leaves bit 0 for Thumb, including in the C loop.
    hits: Vec<(u32, u32)>,
}

pub(super) struct Observations {
    banks: [Mapping; 5],
    seed: bool,
    next_sequence: u64,
    host_dirty: [u64; 2],
    frames: VecDeque<Frame>,
    rows: usize,
    frame: u32,
    entries: Vec<u32>,
    partial: bool,
    started: bool,
}

pub(super) fn run_frame(core: &mut MgbaCore, observations: Option<&mut Observations>) {
    if let Some(obs) = observations {
        obs.partial |= !core.record_frame(&mut obs.entries);
        obs.finish(core.frame_counter());
    } else {
        core.run_frame();
    }
}

impl Observations {
    pub fn new(core: &mut MgbaCore, rom_size: u32, partial: bool) -> Self {
        core.track_wram();
        let bank = |start: u32, len: u32, id, permissions| Mapping {
            span: AddrSpan {
                start: start.into(),
                len: len.into(),
            },
            backing_incarnation_id: id,
            backing_offset: 0,
            permissions,
            sharing_evidence: SharingEvidence::Anonymous,
        };
        let rom = |start| Mapping {
            sharing_evidence: SharingEvidence::SharedBacking { backing_id: 3 },
            ..bank(start, rom_size, 3, MappingPermissions::RX)
        };
        Self {
            banks: [
                bank(GBA_EWRAM_BASE, GBA_EWRAM_SIZE, 1, MappingPermissions::RWX),
                bank(GBA_IWRAM_BASE, GBA_IWRAM_SIZE, 2, MappingPermissions::RWX),
                rom(GBA_ROM_BASE),
                rom(0x0a00_0000),
                rom(0x0c00_0000),
            ],
            seed: true,
            next_sequence: 1,
            host_dirty: [0; 2],
            frames: VecDeque::new(),
            rows: 0,
            frame: core.frame_counter(),
            entries: Vec::with_capacity(MAX_COVERAGE_HITS),
            partial,
            started: false,
        }
    }

    pub fn at_boundary(&self) -> bool {
        !self.partial && !self.started
    }

    pub fn restored(&mut self, core: &mut MgbaCore, at_boundary: bool) {
        self.frames.clear();
        self.rows = 0;
        self.entries.clear();
        self.partial = !at_boundary;
        self.started = false;
        self.frame = core.frame_counter();
        self.seed = true;
        core.take_dirty();
        // Restoring a savestate writes both physical RAM banks.
        self.host_dirty = [u64::MAX, 0xff];
    }

    pub fn applied(&mut self, core: &mut MgbaCore, delta: &StateDelta) {
        self.seed = true;
        // A fork cannot turn the prefix on the old branch into a full frame.
        self.partial |= self.started;
        core.take_dirty();
        self.host_dirty = [0; 2];
        for (start, bytes) in &delta.mem {
            for (bank, mask) in self.banks.iter().zip(&mut self.host_dirty) {
                if bank.span.contains(*start) && !bytes.is_empty() {
                    let offset = start - bank.span.start;
                    let first = offset / PAGE;
                    let last = (offset + bytes.len() as u64 - 1) / PAGE;
                    *mask |= (u64::MAX << first) & (u64::MAX >> (63 - last));
                }
            }
        }
    }

    pub fn drain(
        &mut self,
        core: &mut MgbaCore,
        epoch: Epoch,
    ) -> Result<MappingBatch, RuntimeError> {
        let mut events = Vec::new();
        if std::mem::take(&mut self.seed) {
            events.extend(self.banks.map(|m| MappingEvent {
                epoch,
                change: MappingChange::MappingAdded(m),
            }));
        }
        for ((bank, cpu), host) in self
            .banks
            .iter()
            .zip(core.take_dirty())
            .zip(std::mem::take(&mut self.host_dirty))
        {
            let mut mask = cpu | host;
            while mask != 0 {
                let page = mask.trailing_zeros();
                let region = DirtyRegion {
                    address_space: 0,
                    span: AddrSpan {
                        start: bank.span.start + u64::from(page) * PAGE,
                        len: PAGE,
                    },
                    backing_incarnation_id: Some(bank.backing_incarnation_id),
                };
                events.push(MappingEvent {
                    epoch,
                    change: MappingChange::DirtyRegion(region),
                });
                mask &= mask - 1;
            }
        }
        let first_sequence = self.next_sequence;
        self.next_sequence = first_sequence
            .checked_add(events.len() as u64)
            .ok_or(RuntimeError::IdExhausted)?;
        Ok(MappingBatch {
            first_sequence,
            coverage: CoverageKind::JournalObserved,
            events,
        })
    }

    pub fn capture(
        &self,
        machine: &MgbaMachine,
        request: &CodeSnapshotRequest,
    ) -> Result<CodeSnapshotCapture, RuntimeError> {
        request.validate(machine.contract.target)?;
        let mut spans = Vec::with_capacity(request.spans.len());
        let mut coverage = CoverageKind::JournalObserved;
        for range in &request.spans {
            let span = range.span;
            let (bank, offset) = match span.start >> 24 {
                // RAM mirrors are readable but not exhaustively enumerated in
                // the topology stream. Preserve their physical coordinates.
                2 | 3 => {
                    let bank = self.banks[(span.start >> 24) as usize - 2];
                    if !bank.span.contains(span.start) {
                        coverage = CoverageKind::StopBoundaryOnly;
                    }
                    (bank, span.start % bank.span.len)
                }
                8..=13 => {
                    let bank = self.banks[(span.start >> 25) as usize - 2];
                    (bank, span.start - bank.span.start)
                }
                _ => return Err(RuntimeError::MissingMemorySpan(span)),
            };
            let physical = AddrSpan {
                start: offset,
                len: span.len,
            };
            if offset + span.len > bank.span.len
                || !range.kind.accepts(bank.permissions)
                || (bank.span.start >= u64::from(GBA_ROM_BASE)
                    && machine.core.has_gpio()
                    && physical.overlaps(AddrSpan {
                        start: 0xc4,
                        len: 6,
                    }))
            {
                return Err(RuntimeError::MissingMemorySpan(span));
            }
            let mapping = Mapping {
                span,
                backing_offset: offset,
                ..bank
            };
            let canonical = if bank.span.start >= u64::from(GBA_ROM_BASE) {
                u64::from(GBA_ROM_BASE)
            } else {
                bank.span.start
            };
            let bytes = machine
                .read_checked(canonical + offset, span.len)
                .map_err(RuntimeError::MissingMemorySpan)?;
            spans.push(CapturedSpan {
                mapping,
                kind: range.kind,
                bytes,
            });
        }
        Ok(CodeSnapshotCapture {
            epoch: machine.epoch,
            coverage,
            spans,
        })
    }

    pub fn step(&mut self, pc: u32, retired: bool, frame: u32) {
        self.started = true;
        if retired {
            if self.entries.len() == MAX_COVERAGE_HITS {
                self.partial = true;
            } else {
                self.entries.push(pc);
            }
        }
        if self.frame != frame {
            self.finish(frame);
        }
    }

    fn finish(&mut self, next: u32) {
        if next == self.frame {
            // The core exhausted its cycle budget before a video boundary.
            self.partial = true;
            self.entries.clear();
            return;
        }
        if !self.partial && self.frame.checked_add(1) == Some(next) {
            self.entries.sort_unstable();
            let hits: Vec<_> = self
                .entries
                .chunk_by(|a, b| a == b)
                .map(|run| (run[0], run.len() as u32))
                .collect();
            self.rows += hits.len();
            self.frames.push_back(Frame {
                number: self.frame,
                hits,
            });
            while self.rows > MAX_COVERAGE_HITS || self.frames.len() > MAX_FRAMES {
                self.rows -= self
                    .frames
                    .pop_front()
                    .expect("over history bound")
                    .hits
                    .len();
            }
        } else {
            // Keep only a contiguous suffix. Never turn lost PCs into zeros.
            self.frames.clear();
            self.rows = 0;
        }
        self.entries.clear();
        self.partial = false;
        self.started = false;
        self.frame = next;
    }

    pub fn bitmap(&self, window: CoverageWindow) -> Result<CoverageBitmap, RuntimeError> {
        window.validate()?;
        let end = window.first_frame + u64::from(window.frame_count);
        if end > u64::from(self.frame)
            || self
                .frames
                .front()
                .is_none_or(|frame| window.first_frame < u64::from(frame.number))
        {
            return Err(RuntimeError::Trace(
                "coverage window is partial, future or evicted".into(),
            ));
        }
        let mut counts = BTreeMap::<Coord, u64>::new();
        for frame in &self.frames {
            if (window.first_frame..end).contains(&u64::from(frame.number)) {
                for &(packed, n) in &frame.hits {
                    let pc = Coord {
                        context: packed & 1,
                        addr: u64::from(packed & !1),
                    };
                    *counts.entry(pc).or_default() += u64::from(n);
                }
            }
        }
        let hits = counts
            .into_iter()
            .map(|(pc, count)| CoverageHit { pc, count })
            .collect();
        Ok(CoverageBitmap { window, hits })
    }
}
