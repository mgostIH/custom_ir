//! Bounded candidate joins by exact cell, or by an observed structural field.
//! Shape matches are not heap aliases or statements about when a store ran.
use crate::IndirectReason;
use std::{cell::Cell, collections::{BTreeMap, BTreeSet, VecDeque}};

use ir_analysis::{Analysis, codeptr::{IndirectSite, InitialDispatch, InitialRead, Location, Origin}, model::{Strength, Tag}};
use ir_core::{ast::{Access, Binary, BlockId, Endian, Function, Op, Operand, ValueId, Width}, provenance::{Address, Site}};
use ir_passes::ReadOnlyImage;

use super::Collected;
use crate::{CodePtrConditions, DispatchSlot, FieldWriter, Pc};

const MAX_SHAPE_FIELDS: usize = 32;
const MAX_ALTERNATIVES: usize = 16;
const MAX_SHAPE_BUCKET: usize = 128;
const JOIN_WORK: usize = 1 << 20;
const MAX_INITIAL_WORDS: u64 = 64;
const MAX_INITIAL_DEPTH: u8 = 8;
const MAX_INITIAL_NODES: usize = 32;

fn cell_access(loc: Location, align: u16) -> Option<Access> {
    let width = Width::try_from(u16::from(loc.bytes) * 8).ok()?;
    Some(Access { width, endian: if loc.big_endian { Endian::Big } else { Endian::Little }, align })
}

fn table_word(image: &ReadOnlyImage<'_>, base: u64, offset: i64, access: Access) -> Option<u64> {
    let width = u64::from(access.width.bits() / 8);
    let delta = u64::try_from(offset).ok()?;
    if base == 0 || width == 0 || !delta.is_multiple_of(width) || delta / width >= MAX_INITIAL_WORDS
        || !base.is_multiple_of(width)
    { return None; }
    let i = image.ranges().partition_point(|&(start, _)| start <= base).checked_sub(1)?;
    let (start, bytes) = image.ranges()[i];
    let at = base.checked_add(delta)?;
    let last = at.checked_add(width - 1)?;
    if last - start >= bytes.len() as u64 || u128::from(last) >= 1u128 << access.width.bits() {
        return None;
    }
    image.read(at, access).map(|bits| bits.low_u64())
}

pub(super) fn initialized_word(
    images: (Option<&ReadOnlyImage<'_>>, Option<&ReadOnlyImage<'_>>), base: u64, read: InitialRead,
) -> Option<(u64, bool)> {
    images.1.and_then(|data| table_word(data, base, read.offset, read.access)).map(|raw| (raw, true))
        .or_else(|| images.0.and_then(|image| table_word(image, base, read.offset, read.access)).map(|raw| (raw, false)))
}

use crate::ownership::{ShapeField as Field, Signature};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
enum Key {
    Cell(Location),
    Shape { field: Field, features: Vec<(Field, u8)> },
}

#[derive(Clone, Debug, Default, PartialEq, serde::Serialize, serde::Deserialize)]
pub(super) struct Facts {
    stores: Vec<(Site, Key, u64, bool)>,
    loads: Vec<(BlockId, Key)>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    initial_alignments: Vec<(BlockId, u16)>,
}

impl Facts {
    pub(super) fn is_empty(&self) -> bool {
        self.stores.is_empty() && self.loads.is_empty() && self.initial_alignments.is_empty()
    }

    pub(super) fn shape(&self, block: BlockId, instruction: Option<usize>, offset: i64) -> Option<Signature> {
        let key = if let Some(i) = instruction {
            &self.stores.iter().find(|(site,_,_,table)| *site == Site::Inst(block,i) && !table)?.1
        } else { &self.loads.iter().find(|(b,_)| *b == block)?.1 };
        let Key::Shape { field, features } = key else { return None };
        (field.offset == offset).then(|| Signature { field:*field, features:features.clone() })
    }

    pub(super) fn initial_alignment(&self, block: BlockId) -> Option<u16> {
        let i = self.initial_alignments.binary_search_by_key(&block, |&(block, _)| block).ok()?;
        Some(self.initial_alignments[i].1)
    }

    pub(super) fn validate(&self) -> Result<(), String> {
        let valid = |key: &Key| match key {
            Key::Cell(loc) => (1..=8).contains(&loc.bytes) && (loc.stride == 0 || loc.count != Some(0)),
            Key::Shape { field, features } => {
                !features.is_empty() && features.len() <= MAX_SHAPE_FIELDS
                    && features.is_sorted_by(|a, b| a.0 < b.0)
                    && features.iter().all(|&(other, tag)| tag < 16 && !overlaps(*field, other))
            }
        };
        if !self.loads.is_sorted_by(|a, b| a.0 < b.0)
            || !self.initial_alignments.is_sorted_by(|a, b| a.0 < b.0)
            || self.initial_alignments.iter().any(|&(_, align)| !align.is_power_of_two())
            || self.loads.iter().any(|(_, key)| !valid(key))
            || self.stores.iter().any(|(site, key, ..)| !matches!(site, Site::Inst(..)) || !valid(key))
        {
            return Err("invalid callback join evidence".into());
        }
        Ok(())
    }

    pub(super) fn collect(owner: Address, f: &Function, a: &Analysis, facts: &ir_analysis::codeptr::Facts) -> Self {
        if facts.callback_stores.is_empty() && facts.callback_loads.is_empty() { return Self::default(); }
        let defs: BTreeMap<_, _> = f.blocks.iter().flat_map(|b| b.insts.iter())
            .flat_map(|i| i.results.iter().map(move |r| (r.id, i))).collect();
        let site = |site: Site| {
            let Site::Inst(block, n) = site else { return None };
            f.blocks.get(block.0 as usize)?.insts.get(n)
        };
        let frame = &a.frames[&owner];
        let frame_sites: BTreeSet<_> = frame.slots.values().chain(frame.realigned_slots.values())
            .flat_map(|slot| slot.reads.iter().chain(&slot.writes).copied()).collect();
        let key = |at: Site| {
            let inst = site(at)?;
            let (Op::ReadMem(access) | Op::WriteMem(access), Some(addr)) = (&inst.op, inst.args.first()) else { return None };
            if !(8..=64).contains(&access.width.bits()) || !access.width.bits().is_multiple_of(8) { return None; }
            let big = access.endian == Endian::Big;
            if frame_sites.contains(&at) || a.strided.contains_key(&(owner, at)) { return None; }
            let address = match addr {
                Operand::Imm(bits) => Some(bits.low_u64()),
                Operand::Value(_) => a.constant_accesses.get(&(owner, at)).map(|access| access.address),
            };
            if let Some(base) = address {
                return Some(Key::Cell(Location::cell(base, (access.width.bits() / 8) as u8, big)));
            }
            let (base, offset) = split(addr, &defs)?;
            let node = a.values.get(&(owner, base))?;
            let field = Field { offset, width: access.width, big };
            let shape = a.types.get(node.0)?;
            let mut features = BTreeMap::<Field, u8>::new();
            for (observed, targets) in shape.fields() {
                let other = Field { offset: observed.offset, width: observed.width, big: observed.big_endian };
                if overlaps(field, other) { continue; }
                let tags = targets.iter().flat_map(|node| a.types[node.0].evidence.keys()).fold(0, |mask, claim| {
                    if claim.strength != Strength::Strong { return mask; }
                    mask | match claim.tag {
                        Tag::Pointer => 1,
                        Tag::CodePointer => 2,
                        Tag::Float32 | Tag::Float64 => 4,
                        Tag::Signed | Tag::Unsigned | Tag::Boolean => 8,
                        Tag::Integer => 0,
                    }
                });
                *features.entry(other).or_default() |= tags;
                if features.len() > MAX_SHAPE_FIELDS { return None; }
            }
            (!features.is_empty()).then(|| Key::Shape { field, features: features.into_iter().collect() })
        };
        let stores = facts.callback_stores.iter().filter_map(|s| {
            let key = s.cell.map(Key::Cell).or_else(|| if s.lane == 0 { key(s.site) } else { None })?;
            Some((s.site, key, s.value, s.table))
        }).collect();
        let loads = facts.callback_loads.iter().filter_map(|&(block, target, table)| Some((block, key(table.unwrap_or(target))?))).collect();
        let initial_alignments = facts.callback_loads.iter().filter_map(|&(block, target, table)| {
            let Op::ReadMem(access) = site(table.unwrap_or(target))?.op else { return None };
            Some((block, access.align))
        }).collect();
        Self { stores, loads, initial_alignments }
    }
}

fn overlaps(a: Field, b: Field) -> bool {
    let (a_start, b_start) = (i128::from(a.offset), i128::from(b.offset));
    a_start < b_start + i128::from(b.width.bits().div_ceil(8)) && b_start < a_start + i128::from(a.width.bits().div_ceil(8))
}

fn split(op: &Operand, defs: &BTreeMap<ValueId, &ir_core::ast::Inst>) -> Option<(ValueId, i64)> {
    let Operand::Value(id) = op else { return None };
    if let Some(inst) = defs.get(id) {
        let signed = |k: &ir_core::ast::Bits, negative| {
            let n = 64 - k.width().bits().min(64);
            let raw = if negative { k.low_u64().wrapping_neg() } else { k.low_u64() };
            ((raw << n) as i64) >> n
        };
        match (&inst.op, inst.args.as_slice()) {
            (Op::Binary(Binary::Add), [Operand::Value(base), Operand::Imm(k)] | [Operand::Imm(k), Operand::Value(base)]) => return Some((*base, signed(k, false))),
            (Op::Binary(Binary::Sub), [Operand::Value(base), Operand::Imm(k)]) => return Some((*base, signed(k, true))),
            _ => {}
        }
    }
    Some((*id, 0))
}

impl Signature {
    pub(crate) fn matches(&self, other: &Self) -> bool {
        let valid = |s: &Self| !s.features.is_empty() && s.features.len() <= MAX_SHAPE_FIELDS
            && s.features.is_sorted_by(|a,b| a.0 < b.0)
            && s.features.iter().all(|&(other,tag)| tag < 16 && !overlaps(s.field,other));
        self.field == other.field && valid(self) && valid(other) && compatible(&self.features,&other.features)
    }
}

fn compatible(reader: &[(Field, u8)], writer: &[(Field, u8)]) -> bool {
    // Missing observations are not proof of incompatibility. Require an
    // independent exact coordinate; block copies and narrower scalar views
    // can overlap other fields without implying a different layout.
    let mut matched = false;
    for &(from, kinds) in reader {
        let exact = writer.binary_search_by_key(&from, |&(f, _)| f).ok();
        if let Some(i) = exact {
            let stored = writer[i].1;
            if kinds != 0 && stored != 0 && kinds & stored == 0 { return false; }
            matched = true;
        }
    }
    matched
}

#[derive(Clone, Copy)]
struct Writer {
    function: Address,
    site: Site,
    source: Option<Pc>,
    value: u64,
    table: bool,
    conditions: CodePtrConditions,
}

type ShapeWriters<'a> = BTreeMap<&'a [(Field, u8)], Vec<Writer>>;

#[derive(Default)]
pub(super) struct Index<'a> {
    cells: BTreeMap<Location, Vec<Writer>>,
    shapes: BTreeMap<Field, ShapeWriters<'a>>,
    spent: Cell<usize>,
    scan_incomplete: Cell<bool>,
    target_set_incomplete: Cell<bool>,
    refused_slot: Cell<Option<DispatchSlot>>,
}

pub(super) struct Answer {
    pub(super) targets: BTreeSet<Address>,
    pub(super) initial: BTreeSet<Address>,
    pub(super) abi_targets: BTreeSet<Address>,
    pub(super) writers: Vec<FieldWriter>,
    pub(super) writerless: bool,
    pub(super) slot: Option<DispatchSlot>,
    pub(super) conditions: CodePtrConditions,
    keys: BTreeSet<(Pc, u32, usize, u64, Pc)>,
    pub(super) reason: IndirectReason,
}

impl Answer {
    fn new(reason: IndirectReason) -> Self {
        Self { targets: BTreeSet::new(), initial: BTreeSet::new(), writers: Vec::new(), slot: None,
            abi_targets: BTreeSet::new(), writerless: false,
            conditions: CodePtrConditions::default(), keys: BTreeSet::new(), reason }
    }

    fn record_writer(&mut self, writer: &Writer, target: Address, base: u64, mut conditions: CodePtrConditions) {
        super::join_conditions(&mut self.conditions, writer.conditions);
        super::join_conditions(&mut conditions, writer.conditions);
        let Site::Inst(block, instruction) = writer.site else { self.writerless = true; return };
        let witness = FieldWriter {
            function: writer.function.into(), source: writer.source, block: block.0, instruction, target: target.into(),
            base, stride: 0, count: Some(1), parameter: None, conditions,
        };
        self.insert(witness);
    }

    // These local searches are bounded by the shape and path limits. Apply
    // the site allowance only after merging their overlapping placements.
    fn insert(&mut self, w: FieldWriter) {
        if self.keys.insert((w.function, w.block, w.instruction, w.base, w.target)) {
            self.writers.push(w);
        }
    }
}

impl<'a> Index<'a> {
    pub(super) fn new(collected: &'a BTreeMap<Address, Collected>, premises: &dyn Fn(Address) -> CodePtrConditions) -> Self {
        let mut index = Self::default();
        for (&function, item) in collected {
            for (site, key, value, table) in &item.callbacks.stores {
                let writers = match key {
                    Key::Cell(loc) => index.cells.entry(*loc).or_default(),
                    Key::Shape { field, features } => index.shapes.entry(*field).or_default().entry(features).or_default(),
                };
                if writers.len() > MAX_SHAPE_BUCKET { continue; }
                writers.push(Writer { function, site: *site, value: *value, table: *table,
                    source: item.writer_sources.get(site).copied(), conditions: premises(function) });
            }
        }
        index
    }

    pub(super) fn charge(&self, steps: usize) -> bool {
        let Some(consumed) = self.spent.get().checked_add(steps).filter(|&n| n <= JOIN_WORK) else {
            self.scan_incomplete.set(true);
            return false;
        };
        self.spent.set(consumed);
        true
    }

    /// Report this operation's work refusal independently of earlier scans.
    pub(super) fn take_limits(&self, evidence: &mut crate::IndirectEvidence) -> bool {
        let capped = self.scan_incomplete.take();
        evidence.scan_incomplete |= capped;
        evidence.target_set_incomplete |= self.target_set_incomplete.take();
        if let Some(slot) = self.refused_slot.take() { evidence.slot.get_or_insert(slot); }
        capped
    }

    fn scan_limit<T>(&self) -> Option<T> {
        self.scan_incomplete.set(true);
        None
    }

    fn target_limit<T>(&self) -> Option<T> {
        self.target_set_incomplete.set(true);
        None
    }

    /// Inspect only cells selected by the observed load. No unconstrained
    /// index, section scan, or synthetic store witness for the initial bytes.
    pub(super) fn initial_field(
        &self, loc: Location, align: u16, initial_data: &ReadOnlyImage<'_>, decode: &dyn Fn(u64) -> Option<Address>,
    ) -> Option<BTreeSet<Address>> {
        let count = if loc.stride == 0 { 1 } else { loc.count? };
        if count > MAX_INITIAL_WORDS || !self.charge(count as usize) { return self.scan_limit(); }
        let access = cell_access(loc, align)?;
        let mut targets = BTreeSet::new();
        for i in 0..count {
            let at = loc.base.checked_add(i.checked_mul(loc.stride)?)?;
            if let Some(target) = initial_data.read(at, access).and_then(|bits| decode(bits.low_u64())) {
                targets.insert(target);
                if targets.len() > MAX_ALTERNATIVES { return self.target_limit(); }
            }
        }
        (!targets.is_empty()).then_some(targets)
    }

    fn initial_dispatch(
        &self, path: &InitialDispatch, images: (Option<&ReadOnlyImage<'_>>, Option<&ReadOnlyImage<'_>>),
        decode: &dyn Fn(u64) -> Option<Address>,
    ) -> Option<Answer> {
        let mut answer = Answer::new(IndirectReason::RuntimeHeadCallbackTableSlot);
        let mut strict_targets = BTreeSet::new();
        let mut remaining = MAX_INITIAL_NODES;
        let mut seen = BTreeSet::new();
        let mut pending = VecDeque::new();
        let [conditional_heads, conditional_links] = path.open_call_paths.unwrap_or([0; 2]);
        let [frame_heads, frame_links] = path.stack_frame_paths.unwrap_or([0; 2]);
        for (i, head) in path.heads.iter().enumerate() {
            let access = cell_access(head.cell, head.align)?;
            if !head.cell.base.is_multiple_of(u64::from(access.align)) {
                continue;
            }
            let bucket = self.cells.get(&head.cell);
            if bucket.is_some_and(|writers| writers.len() > MAX_SHAPE_BUCKET) { return self.scan_limit(); }
            let writers = bucket.into_iter().flatten().filter(|writer| writer.table);
            let file = images.1.and_then(|data| data.read(head.cell.base, access))
                .map(|bits| (bits.low_u64(), None));
            for (base, writer) in file.into_iter().chain(writers.map(|writer| (writer.value, Some(writer)))) {
                if !self.charge(1) { return None; }
                if base == 0 { continue; }
                seen.clear();
                let conditional = conditional_heads & (1 << i) != 0
                    || path.open_call_paths.is_none() && path.conditions.open_call_preservation;
                let stack_frame = frame_heads & (1 << i) != 0
                    || path.stack_frame_paths.is_none() && path.conditions.stack_frame;
                pending.push_back((head.node, base, 0, writer.is_none(), conditional, stack_frame));
                while let Some((node, base, depth, writable, conditional, stack_frame)) = pending.pop_front() {
                    if !self.charge(1) { return None; }
                    if !seen.insert((node, base, writable, conditional, stack_frame)) { continue; }
                    if remaining == 0 { return self.scan_limit(); }
                    remaining -= 1;
                    if node == 0
                        && let Some((raw, from_data)) = initialized_word(images, base, path.target)
                        && let Some(target) = decode(raw)
                    {
                        answer.targets.insert(target);
                        answer.conditions.open_call_preservation |= conditional;
                        answer.conditions.stack_frame |= stack_frame;
                        if conditional || stack_frame || writer.is_some_and(|writer| writer.conditions.abi()) {
                            answer.abi_targets.insert(target);
                        } else {
                            strict_targets.insert(target);
                        }
                        if writable || from_data { answer.initial.insert(target); }
                        answer.writerless |= writer.is_none();
                        if answer.targets.len() > MAX_ALTERNATIVES { return self.target_limit(); }
                        if let Some(writer) = writer {
                            let at = base.checked_add_signed(path.target.offset)?;
                            answer.record_writer(writer, target, at, CodePtrConditions {
                                open_call_preservation: conditional, stack_frame, ..Default::default()
                            });
                        }
                    }
                    if !self.charge(path.links.len()) { return None; }
                    for (i, link) in path.links.iter().enumerate().filter(|(_, link)| link.from == node) {
                        let conditional = conditional || conditional_links & (1 << i) != 0;
                        let stack_frame = stack_frame || frame_links & (1 << i) != 0;
                        if let Some(read) = link.read {
                            if depth >= MAX_INITIAL_DEPTH { self.scan_incomplete.set(true); continue; }
                            if let Some((next, from_data)) = initialized_word(images, base, read)
                                && next != 0
                            {
                                pending.push_back((link.to, next, depth + 1, writable || from_data, conditional, stack_frame));
                            }
                        } else {
                            pending.push_front((link.to, base, depth, writable, conditional, stack_frame));
                        }
                    }
                }
            }
        }
        if answer.targets.is_empty() { return None; }
        answer.abi_targets.retain(|target| !strict_targets.contains(target));
        if !answer.initial.is_empty() {
            answer.conditions.initial_data_section = true;
            answer.reason = IndirectReason::InitialDataCallbackTableSlot;
        }
        Some(answer)
    }

    pub(super) fn query(
        &self, item: &Collected, site: &IndirectSite, image: Option<&ReadOnlyImage<'_>>,
        decode: &dyn Fn(u64) -> Option<Address>, initial_data: Option<&ReadOnlyImage<'_>>,
    ) -> Option<Answer> {
        let paths = &item.facts.initial_dispatches;
        let path = paths.binary_search_by_key(&site.block, |&(block, _)| block).ok().map(|i| &paths[i].1);
        let mut initialized = path.and_then(|path| self.initial_dispatch(path, (image, initial_data), decode));
        let shape = self.query_keys(item, site, (image, initial_data), decode);
        if let Some(path) = path && (shape.is_none() || site.origin.is_some()) && path.links.iter().all(|link| link.read.is_none()) {
            let slot = DispatchSlot { offset: path.target.offset, vptr: None };
            if let Some(answer) = &mut initialized { answer.slot = Some(slot); }
            else if shape.is_none() && (self.scan_incomplete.get() || self.target_set_incomplete.get()) {
                self.refused_slot.set(Some(slot));
            }
        }
        match (initialized, shape) {
            (Some(mut answer), Some(shape)) => {
                if !self.charge(shape.targets.len()) { return None; }
                answer.abi_targets.retain(|target| !shape.targets.contains(target) || shape.abi_targets.contains(target));
                for &target in &shape.abi_targets {
                    if !answer.targets.contains(&target) { answer.abi_targets.insert(target); }
                }
                answer.targets.extend(shape.targets);
                if answer.targets.len() > MAX_ALTERNATIVES { return self.target_limit(); }
                answer.initial.extend(shape.initial);
                answer.writerless |= shape.writerless;
                for writer in shape.writers { answer.insert(writer); }
                super::join_conditions(&mut answer.conditions, shape.conditions);
                Some(answer)
            }
            (answer, None) | (None, answer) => answer,
        }
    }

    fn query_keys(
        &self, item: &Collected, site: &IndirectSite, (image, initial_data): (Option<&ReadOnlyImage<'_>>, Option<&ReadOnlyImage<'_>>),
        decode: &dyn Fn(u64) -> Option<Address>,
    ) -> Option<Answer> {
        let slot = match site.origin {
            Some(Origin::Slot { offset, access, linked_table: None, .. }) => Some((offset, access)),
            None => None,
            Some(Origin::ParameterTable(table)) if table.stride == 0 => None,
            _ => return None,
        };
        let at = item.callbacks.loads.binary_search_by_key(&site.block, |&(block, _)| block).ok()?;
        let (_, key) = &item.callbacks.loads[at];
        if let Key::Cell(loc) = key
            && item.callbacks.initial_alignment(site.block)
                .is_some_and(|align| !loc.base.is_multiple_of(u64::from(align)))
        {
            return None;
        }
        let reason = match (key, slot) {
            (Key::Cell(_), Some(_)) => IndirectReason::MutableGlobalDispatchSlot,
            (Key::Cell(_), None) => return None,
            (Key::Shape { .. }, Some(_)) => IndirectReason::ShapeScopedCallbackTableSlot,
            (Key::Shape { .. }, None) => IndirectReason::ShapeScopedCallbackField,
        };
        let charge = |steps| self.charge(steps).then_some(());
        let mut answer = Answer::new(reason);
        if let (Key::Cell(loc), Some((offset, access)), Some(data)) = (key, slot, initial_data)
            && loc.stride == 0 && u16::from(loc.bytes) * 8 == access.width.bits()
            && self.charge(2)
            && let Some(base) = item.callbacks.initial_alignment(site.block)
                .and_then(|align| cell_access(*loc, align)).and_then(|access| data.read(loc.base, access))
            && let Some(raw) = table_word(data, base.low_u64(), offset, access)
                .or_else(|| table_word(image?, base.low_u64(), offset, access))
            && let Some(target) = decode(raw)
        {
            answer.targets.insert(target);
            answer.initial.insert(target);
            answer.conditions.initial_data_section = true;
            answer.writerless = true;
            answer.reason = IndirectReason::InitialDataCallbackTableSlot;
        }
        let mut add = |writer: &Writer| -> Option<()> {
            charge(1)?;
            let (base, raw, initialized) = match slot {
                Some((offset, access)) if writer.table && offset >= 0 => {
                    let width = u64::from(access.width.bits() / 8);
                    if width == 0 || !offset.unsigned_abs().is_multiple_of(width) || offset.unsigned_abs() / width >= 64 { return Some(()); }
                    let Some(base) = writer.value.checked_add_signed(offset) else { return Some(()) };
                    let word = Access { align: width as u16, ..access };
                    let valid_prefix = |image: &ReadOnlyImage<'_>| -> Option<bool> {
                        for i in 0..offset.unsigned_abs() / width {
                            charge(1)?;
                            let at = writer.value + i * width;
                            if !image.read(at, word).is_some_and(|bits| {
                                let raw = bits.low_u64();
                                raw == 0 || decode(raw).is_some() || i == 0 && u32::try_from(raw).is_ok()
                            }) { return Some(false); }
                        }
                        Some(true)
                    };
                    let (raw, initialized) = if let Some(data) = initial_data
                        && let Some(raw) = table_word(data, writer.value, offset, access)
                    {
                        if !valid_prefix(data)? { return Some(()); }
                        (raw, true)
                    } else {
                        let Some(image) = image else { return Some(()) };
                        let Some(raw) = image.read(base, access) else { return Some(()) };
                        if !valid_prefix(image)? { return Some(()); }
                        (raw.low_u64(), false)
                    };
                    (base, raw, initialized)
                }
                None if !writer.table => {
                    let Key::Shape { field, .. } = key else { return Some(()) };
                    (field.offset as u64, writer.value, false)
                }
                _ => return Some(()),
            };
            let Some(target) = decode(raw) else { return Some(()) };
            answer.targets.insert(target);
            if initialized {
                answer.initial.insert(target);
                answer.conditions.initial_data_section = true;
                answer.reason = IndirectReason::InitialDataCallbackTableSlot;
            }
            if answer.targets.len() > MAX_ALTERNATIVES { return self.target_limit(); }
            answer.record_writer(writer, target, base, CodePtrConditions::default());
            Some(())
        };
        match key {
            Key::Cell(loc) => {
                if let Some(writers) = self.cells.get(loc) {
                    if writers.len() > MAX_SHAPE_BUCKET { return self.scan_limit(); }
                    for writer in writers { add(writer)?; }
                }
            }
            Key::Shape { field, features } => {
                let shapes = self.shapes.get(field)?;
                if shapes.len() > MAX_SHAPE_BUCKET { return self.scan_limit(); }
                for (other, writers) in shapes {
                    charge(features.len() * other.len())?;
                    if compatible(features, other) {
                        if writers.len() > MAX_SHAPE_BUCKET { return self.scan_limit(); }
                        for writer in writers { add(writer)?; }
                    }
                }
            }
        }
        if answer.conditions.abi() { answer.abi_targets.extend(answer.targets.iter().copied()); }
        (!answer.targets.is_empty()).then_some(answer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Completeness, EdgeKind};
    use ir_analysis::codeptr::{Evaluations, Transfer};
    use ir_core::ast::ContextId;

    fn at(pc: u64) -> Address { Address { context: ContextId(0), pc } }

    #[test]
    fn writable_cycle_deduplicates_witnesses_before_the_cap() -> Result<(), String> {
        use ir_analysis::codeptr::{InitialHead, InitialLink};
        let cell = Location::cell(0x700, 8, false);
        let access = Access { width: Width::B64, endian: Endian::Little, align: 8 };
        let read = Some(InitialRead { offset: 0, access });
        let path = InitialDispatch {
            target: InitialRead { offset: 8, access },
            heads: vec![InitialHead { node: 0, cell, align: 8 }],
            links: vec![InitialLink { from: 0, to: 1, read }, InitialLink { from: 1, to: 0, read }],
            conditions: Default::default(),
            open_call_paths: None,
            stack_frame_paths: None,
        };
        let index = Index { cells: BTreeMap::from([(cell, (0..2).map(|i| Writer {
            function: at(0x500), site: Site::Inst(BlockId(0), i), source: None,
            value: 0x800, table: true, conditions: CodePtrConditions::default(),
        }).collect())]), ..Default::default() };
        let table = [0x900u64, 0x100].map(u64::to_le_bytes).concat();
        let back = 0x800u64.to_le_bytes();
        let ro = [(0x800, table.as_slice())];
        let rw = [(0x900, back.as_slice())];
        let answer = index.initial_dispatch(&path, (Some(&ReadOnlyImage::new(&ro)?), Some(&ReadOnlyImage::new(&rw)?)),
            &|raw| (raw == 0x100).then(|| at(raw))).ok_or("missing callback")?;
        assert_eq!(answer.initial, BTreeSet::from([at(0x100)]));
        assert_eq!(answer.writers.iter().map(|w| w.instruction).collect::<Vec<_>>(), [0, 1]);
        assert!(!index.scan_incomplete.get());
        Ok(())
    }

    #[test]
    fn initial_fields_do_not_scan_unbounded_or_oversized_patterns() -> Result<(), String> {
        let bytes = [0x100u64; MAX_INITIAL_WORDS as usize + 1].map(u64::to_le_bytes).concat();
        let spans = [(0x200, bytes.as_slice())];
        let data = ReadOnlyImage::new(&spans)?;
        let index = Index::default();
        let decode = |raw| (raw == 0x100).then(|| at(raw));
        let loc = |count| Location { base: 0x200, stride: 8, count, bytes: 8, big_endian: false };
        assert_eq!(index.initial_field(loc(Some(MAX_INITIAL_WORDS)), 8, &data, &decode), Some(BTreeSet::from([at(0x100)])));
        assert_eq!(index.initial_field(loc(Some(MAX_INITIAL_WORDS + 1)), 8, &data, &decode), None);
        assert_eq!(index.initial_field(loc(None), 8, &data, &decode), None);
        assert_eq!(table_word(&data, 0x200, MAX_INITIAL_WORDS as i64 * 8,
            Access { width: Width::B64, endian: Endian::Little, align: 8 }), None);
        Ok(())
    }

    #[test]
    fn runtime_global_head_reads_immutable_struct_without_a_code_prefix() -> Result<(), String> {
        use ir_analysis::codeptr::{InitialHead, InitialDispatch, InitialRead};
        let word = Access { width: Width::B64, endian: Endian::Big, align: 8 };
        let cell = Location::cell(0x701, 8, true);
        let owner = at(0x300);
        let writer = at(0x400);
        let target = at(0x500);
        let site = IndirectSite { forwarded: false, block: BlockId(0), transfer: Some(Transfer::Context(ContextId(0))),
            origin: Some(Origin::Slot { offset: 0x70, access: word, vptr: None, linked_table: None }),
            conditions: ir_analysis::codeptr::Conditions { stack_frame: true, ..Default::default() }, extension: None };
        let write = Site::Inst(BlockId(0), 0);
        let collected = BTreeMap::from([
            (writer, Collected { callbacks: Facts { stores: vec![(write, Key::Cell(cell), 0x800, true)], ..Default::default() },
                facts: Default::default(), sources: BTreeMap::new(), writer_sources: BTreeMap::new(), discovery: Default::default() }),
            (owner, Collected { facts: ir_analysis::codeptr::Facts {
                sites: vec![site], initial_dispatches: vec![(BlockId(0), InitialDispatch {
                    target: InitialRead { offset: 0x70, access: word }, heads: vec![InitialHead { node: 0, cell, align: 1 }],
                    links: Vec::new(), conditions: Default::default(),
                    open_call_paths: None,
                    stack_frame_paths: None,
                })], ..Default::default() },
                callbacks: Default::default(), sources: BTreeMap::from([(BlockId(0), owner.into())]),
                writer_sources: BTreeMap::new(), discovery: Default::default() }),
        ]);
        let mut bytes = [0xff; 0x78];
        bytes[0x70..].copy_from_slice(&target.pc.to_be_bytes());
        let spans = [(0x800, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let mut mixed_premises = collected.clone();
        let reader = mixed_premises.get_mut(&owner).ok_or("missing reader")?;
        reader.facts.sites[0].conditions = Default::default();
        let path = &mut reader.facts.initial_dispatches[0].1;
        path.heads.push(InitialHead { node: 0, cell: Location::cell(0xa00, 8, true), align: 8 });
        path.conditions.open_call_preservation = true;
        path.open_call_paths = Some([2, 0]);
        path.conditions.stack_frame = true;
        path.stack_frame_paths = Some([2, 0]);
        let null = [0; 8];
        let null_span = [(0xa00, null.as_slice())];
        let null_data = ReadOnlyImage::new(&null_span)?;
        let strict = super::super::join(None, &mixed_premises, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry == target, &|pc| pc == target.pc, Some(&image),
            &|_| Default::default(), &BTreeMap::new(), None, Some(&null_data));
        assert_eq!(strict.edges[&owner][0].kind, EdgeKind::IndirectTableRun);
        assert!(!strict.records[&owner][0].evidence.conditions.open_call_preservation);
        assert!(!strict.records[&owner][0].evidence.conditions.stack_frame);
        let other = at(0x600);
        let mut other_bytes = bytes;
        other_bytes[0x70..].copy_from_slice(&other.pc.to_be_bytes());
        let spans = [(0x800, bytes.as_slice()), (0x900, other_bytes.as_slice())];
        let image_both = ReadOnlyImage::new(&spans)?;
        mixed_premises.get_mut(&writer).ok_or("missing writer")?.callbacks.stores
            .push((write, Key::Cell(Location::cell(0xa00, 8, true)), 0x900, true));
        let mixed = super::super::join(None, &mixed_premises, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry == target || entry == other, &|pc| pc == target.pc || pc == other.pc,
            Some(&image_both), &|_| Default::default(), &BTreeMap::new(), None, None);
        let calls = &mixed.edges[&owner];
        assert!(calls.iter().any(|e| e.target == target.into() && e.kind == EdgeKind::IndirectTableRun));
        assert!(calls.iter().any(|e| e.target == other.into() && e.kind == EdgeKind::IndirectAbi));
        let index = crate::Index { functions: vec![{
            let mut fixture = crate::PublishedSummary::fixture();
            fixture.edit_identity().entry = owner.into();
            fixture.edit_identity().name = "mixed_reader".into();
            fixture.edit_joined().calls = calls.clone();
            fixture.edit_joined().indirect_sites = Some(mixed.records[&owner].clone());
            fixture
        }], ..Default::default() };
        for (addr, conditional) in [("0x500", false), ("0x600", true)] {
            let mut out = Vec::new();
            index.query("--xrefs", Some(addr), &mut out)?;
            let text = String::from_utf8_lossy(&out);
            let call_line = text.lines().find(|l| l.contains("mixed_reader") && l.contains("indirect call"))
                .expect("indirect call edge line");
            assert_eq!(call_line.contains("open-call preservation"), conditional, "{text}");
            assert_eq!(call_line.contains("stack frame"), conditional, "{text}");
        }
        let run = |collected: &BTreeMap<Address, Collected>| super::super::join(None, collected, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry == target, &|pc| pc == target.pc, Some(&image),
            &|addr| CodePtrConditions { declared_body: addr == writer, ..Default::default() },
            &BTreeMap::new(), None, None);
        let joined = run(&collected);
        let row = &joined.records[&owner][0];
        assert_eq!((row.completeness, row.targets.as_slice()), (Completeness::Corroborated, &[target.into()][..]));
        assert!(!row.evidence.conditions.initial_data_section && row.evidence.conditions.stack_frame
            && row.evidence.conditions.declared_body);
        assert!(!joined.edges[&owner].iter().any(|edge| edge.kind == EdgeKind::IndirectInitialData));
        let index = crate::Index { functions: vec![{
            let mut fixture = crate::PublishedSummary::fixture();
            fixture.edit_identity().entry = owner.into();
            fixture.edit_identity().name = "reader".into();
            fixture.edit_joined().calls = joined.edges[&owner].clone();
            fixture.edit_joined().indirect_sites = Some(vec![row.clone()]);
            fixture
        }], ..Default::default() };
        let mut text = Vec::new();
        index.query("--indirect-sites", Some("reader"), &mut text)?;
        assert!(!String::from_utf8_lossy(&text).contains("writable"));
        let mut unclassified = collected.clone();
        unclassified.get_mut(&owner).ok_or("missing reader")?.facts.sites[0].origin = None;
        unclassified.get_mut(&writer).ok_or("missing writer")?.writer_sources.insert(write, at(0x410).into());
        let writable = super::super::join(None, &unclassified, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry == target, &|pc| pc == target.pc, None, &|_| Default::default(),
            &BTreeMap::new(), None, Some(&image));
        assert_eq!(writable.edges[&owner][0].kind, EdgeKind::IndirectInitialData);
        let row_writable = &writable.records[&owner][0];
        assert_eq!(row_writable.completeness, Completeness::Corroborated);
        assert!(row_writable.evidence.conditions.initial_data_section);
        let slot = row_writable.evidence.slot.ok_or("missing initializer slot")?;
        assert_eq!(slot.offset, 0x70);
        let witness = &row_writable.evidence.writers[0];
        assert_eq!((witness.function, witness.source), (writer.into(), Some(at(0x410).into())));
        assert_eq!((witness.base, slot.table(witness.base)), (0x870, Some(0x800)));

        // The initialized head and a runtime installation name different
        // tables with the same method. Only the runtime store has a PC.
        let head = 0x900u64.to_be_bytes();
        let aligned = Location::cell(0x700, 8, true);
        let mut heads = unclassified.clone();
        heads.get_mut(&owner).ok_or("reader")?.facts.initial_dispatches[0].1.heads[0].cell = aligned;
        heads.get_mut(&writer).ok_or("writer")?.callbacks.stores[0].1 = Key::Cell(aligned);
        let spans = [(aligned.base, head.as_slice()), (0x900, bytes.as_slice())];
        let initialized = ReadOnlyImage::new(&spans)?;
        let both = super::super::join(None, &heads, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry == target, &|pc| pc == target.pc, Some(&image), &|_| Default::default(),
            &BTreeMap::new(), None, Some(&initialized));
        let mixed_head = &both.records[&owner][0];
        assert_eq!(mixed_head.targets, [target.into()]);
        assert_eq!(mixed_head.evidence.writers.len(), 1);
        assert!(mixed_head.evidence.installation_witnesses_coalesced);
        assert_eq!(mixed_head.virtual_word(), None);

        // With no syntactic origin, refusing the entire initializer union
        // still identifies the demand as a slot, not a bare field.
        let mut capped = unclassified.clone();
        let stores = &mut capped.get_mut(&writer).ok_or("missing writer")?.callbacks.stores;
        let mut words = vec![0; 0x70];
        for n in 0..=MAX_ALTERNATIVES {
            stores.push((Site::Inst(BlockId(0), n + 1), Key::Cell(cell), 0x1000 + n as u64 * 8, true));
            words.extend_from_slice(&(0x500 + n as u64).to_be_bytes());
        }
        let spans = [(0x1000, words.as_slice())];
        let many = ReadOnlyImage::new(&spans)?;
        let refused = super::super::join(None, &capped, &Evaluations::new(&BTreeMap::new(), 0),
            &|_| true, &|_| true, Some(&many), &|_| Default::default(), &BTreeMap::new(), None, None);
        let open = &refused.records[&owner][0];
        assert_eq!(open.completeness, Completeness::Open);
        assert_eq!(open.evidence.slot, Some(slot));
        assert!(open.evidence.target_set_incomplete && !open.evidence.scan_incomplete);

        // A generic slot result can mask initializer provenance in the row's
        // reason, but neither result may replace a closed discovery proof.
        let mut protected = collected.clone();
        protected.get_mut(&owner).ok_or("missing reader")?.discovery.calls
            .insert(BlockId(0), BTreeMap::from([(owner, true)]));
        protected.get_mut(&writer).ok_or("missing writer")?.facts.table_stores.push((write, 0x900));
        let prefix = [target.pc; 15].map(u64::to_be_bytes).concat();
        let spans = [(0x800, bytes.as_slice()), (0x900, prefix.as_slice())];
        let image_with_prefix = ReadOnlyImage::new(&spans)?;
        let proved = super::super::join(None, &protected, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry == target || entry == owner, &|pc| pc == target.pc || pc == owner.pc,
            Some(&image_with_prefix), &|_| Default::default(), &BTreeMap::new(), None, None);
        let proved_row = &proved.records[&owner][0];
        assert_eq!(proved_row.completeness, Completeness::Exhaustive);
        assert_eq!(proved_row.targets, [owner.into()]);
        assert!(proved_row.evidence.slot.is_none() && proved_row.evidence.writers.is_empty());
        assert!(!proved_row.evidence.conditions.initial_data_section);
        assert!(!proved.edges.contains_key(&owner));

        let reader = unclassified.get_mut(&owner).ok_or("missing reader")?;
        let mut tail = reader.facts.sites.pop().ok_or("missing site")?;
        tail.conditions = Default::default();
        reader.facts.tail_sites.push(tail);
        reader.discovery.jumps.push(super::super::DiscoveredJump {
            block: Some(BlockId(0)), residual: Some(BlockId(0)), source: Some(owner.into()),
            proof: Default::default(),
            table: None, constant: false, closed: false, targets: BTreeSet::new(),
            static_targets: BTreeSet::new(),
        });
        let tail = run(&unclassified);
        assert_eq!(tail.records[&owner][0].completeness, Completeness::Corroborated);
        assert_eq!(tail.records[&owner][0].origin, crate::SiteOrigin::TableRun);
        assert_eq!(tail.edges[&owner][0].kind, EdgeKind::IndirectTableRun);
        let mut crowded = collected.clone();
        let reader = crowded.get_mut(&owner).ok_or("missing reader")?;
        let targets: Vec<_> = (0x1000..0x1400).map(at).collect();
        for n in 1..=4 {
            reader.facts.sites.push(IndirectSite { forwarded: false, block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))), extension: None,
            conditions: Default::default(), origin: Some(Origin::Table {
                location: Location::cell(0x900, 8, true), targets: targets.clone(), exhaustive: true,
            }), });
        }
        let full = super::super::join(None, &crowded, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry == target || (0x1000..0x1400).contains(&entry.pc), &|pc| pc == target.pc,
            None, &|_| Default::default(), &BTreeMap::new(), None, Some(&image));
        let rows = &full.records[&owner];
        assert_eq!(rows[0].reason, Some(IndirectReason::TargetBudgetCapped));
        assert!(rows[1..].iter().all(|row| row.completeness == Completeness::Exhaustive && row.targets.len() == 1024));
        let reader = crowded.get_mut(&owner).ok_or("missing reader")?;
        for site in &mut reader.facts.sites[1..] {
            if let Some(Origin::Table { targets, .. }) = &mut site.origin { targets[0] = targets[1]; }
        }
        let run_budget = |collected: &BTreeMap<Address, Collected>| super::super::join(None, collected, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry == target || (0x1000..0x1400).contains(&entry.pc), &|pc| pc == target.pc,
            None, &|_| Default::default(), &BTreeMap::new(), None, Some(&image));
        assert_eq!(run_budget(&crowded).records[&owner][0].targets, [target.into()]);
        let reader = crowded.get_mut(&owner).ok_or("missing reader")?;
        reader.facts.sites[4].transfer = None;
        reader.facts.sites[4].origin = None;
        reader.discovery.calls.insert(BlockId(4), (0..1027).map(|i| (Address {
            context: ContextId(i % 2), pc: 0x1000 + u64::from(i),
        }, true)).collect());
        let mixed_contexts = run_budget(&crowded);
        assert!(mixed_contexts.records[&owner][0].targets.is_empty());
        assert_eq!(mixed_contexts.records[&owner][4].completeness, Completeness::Exhaustive);
        assert_eq!(mixed_contexts.records[&owner][4].targets.len(), 1027);
        let mut mixed = collected.clone();
        mixed.get_mut(&owner).ok_or("missing reader")?.callbacks.loads.push((BlockId(0), Key::Cell(cell)));
        mixed.get_mut(&writer).ok_or("missing writer")?.callbacks.stores.push((write, Key::Cell(cell), 0x900, true));
        let other = at(0x600);
        let head = [0; 0x70];
        let slot_bytes = other.pc.to_be_bytes();
        let spans = [(0x900, head.as_slice()), (0x970, slot_bytes.as_slice())];
        let ro = ReadOnlyImage::new(&spans)?;
        let merged = super::super::join(None, &mixed, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry == target || entry == other, &|pc| pc == target.pc || pc == other.pc,
            Some(&ro), &|_| Default::default(), &BTreeMap::new(), None, Some(&image));
        assert_eq!(merged.records[&owner][0].targets, [target.into(), other.into()]);
        assert_eq!(merged.records[&owner][0].evidence.writers.len(), 2);
        let index = crate::Index { functions: vec![{
            let mut fixture = crate::PublishedSummary::fixture();
            fixture.edit_identity().entry = owner.into();
            fixture.edit_identity().name = "mixed_reader".into();
            fixture.edit_joined().calls = merged.edges[&owner].clone();
            fixture.edit_joined().indirect_sites = Some(merged.records[&owner].clone());
            fixture
        }], ..Default::default() };
        for (addr, writable) in [("0x500", true), ("0x600", false)] {
            let mut out = Vec::new();
            index.query("--xrefs", Some(addr), &mut out)?;
            let text = String::from_utf8_lossy(&out);
            let call_line = text.lines().find(|l| l.contains("mixed_reader") && l.contains("indirect call"))
                .expect("indirect call edge line");
            assert!(call_line.contains("corroborated"), "{text}");
            assert_eq!(call_line.contains("initial_data_section_not_exhaustive"), writable, "{text}");
        }
        let mut capped = collected.clone();
        let reader = capped.get_mut(&owner).ok_or("missing reader")?;
        reader.callbacks.loads.push((BlockId(0), Key::Cell(cell)));
        let path = &mut reader.facts.initial_dispatches[0].1;
        // An unsupported graph offset must not discard the separately observed slot.
        path.target.offset = MAX_INITIAL_WORDS as i64 * 8;
        let mut prefix = [0; 0x78];
        prefix[0x70..].copy_from_slice(&target.pc.to_be_bytes());
        let ranges = [(0x800, prefix.as_slice())];
        let readonly = ReadOnlyImage::new(&ranges)?;
        let fallback = super::super::join(None, &capped, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry == target, &|pc| pc == target.pc, Some(&readonly), &|_| Default::default(),
            &BTreeMap::new(), None, None);
        assert_eq!(fallback.records[&owner][0].targets, [target.into()]);
        assert_eq!(fallback.records[&owner][0].evidence.writers[0].base, 0x870);
        assert_eq!(row.evidence.writers[0].base, 0x870);
        let mut wrong_endian = collected;
        wrong_endian.get_mut(&owner).ok_or("missing reader")?.facts.initial_dispatches[0].1.target.access.endian = Endian::Little;
        assert!(run(&wrong_endian).records[&owner][0].targets.is_empty());
        Ok(())
    }

    #[test]
    fn initializers_respect_alignment_of_the_observed_load() -> Result<(), String> {
        use ir_analysis::codeptr::{self, Context};
        use ir_core::text::parse;

        let owner = at(0x1000);
        let target = at(0x2000);
        let entry = |address| address == target;
        let entry_pc = |pc| pc == target.pc;
        let bytes = [0, target.pc, 0, 0x230, 0, 0, target.pc].map(u64::to_le_bytes).concat();
        let spans = [(0x200, bytes.as_slice())];
        let data = ReadOnlyImage::new(&spans)?;
        let trampolines = BTreeMap::new();
        let evaluations = Evaluations::new(&trampolines, 0);
        let abi = &arch_common::abi::WIN64;
        for align in [8, 16] {
            let body = parse(&format!("fn @reader() -> () {{
            entry:
                %direct: bv64 = read_mem[bv64, le, align={align}] 0x208:bv64
                call 0:bv32, %direct, next
            next:
                %table: bv64 = read_mem[bv64, le, align={align}] 0x218:bv64
                %method: bv64 = read_mem[bv64, le, align=8] %table
                call 0:bv32, %method, done
            done:
                ret
            }}"))?;
            let fs = BTreeMap::from([(owner, body)]);
            let a = ir_analysis::analyze(&fs, abi)?;
            let cx = Context {
                abi, image: None, entry: &entry, entry_pc: &entry_pc, trampolines: &evaluations,
                frame: a.frames.get(&owner), closed_writes: &a.closed_writes, returns: &|_| None,
                indexed: &|_| None, constant: &|_| None, dispatch_loads: None,
            };
            let facts = codeptr::collect(&fs[&owner], &a.ranges[&owner], &cx);
            let callbacks = Facts::collect(owner, &fs[&owner], &a, &facts);
            let collected = BTreeMap::from([(owner, Collected {
                facts, callbacks, sources: BTreeMap::from([(BlockId(0), owner.into()), (BlockId(1), at(owner.pc + 4).into())]),
                writer_sources: BTreeMap::new(),
                discovery: Default::default(),
            })]);
            let joined = super::super::join(None, &collected, &evaluations, &entry, &entry_pc, None, &|_| Default::default(),
                &BTreeMap::new(), None, Some(&data));
            let sites = &joined.records[&owner];
            assert_eq!(sites.len(), 2);
            // Direct cells require catalog closure. The independent
            // descriptor load still observes the initializer's alignment.
            assert!(sites[0].targets.is_empty() && sites[0].completeness == Completeness::Open);
            assert_eq!(sites[1].targets.as_slice(), &[target.into()][..usize::from(align == 8)]);
            assert_eq!(sites[1].evidence.conditions.initial_data_section, align == 8);
            let edges = joined.edges.get(&owner).map_or(&[][..], Vec::as_slice);
            assert_eq!(edges.len(), usize::from(align == 8));
            assert!(edges.iter().all(|edge| edge.target == target.into() && edge.kind == EdgeKind::IndirectInitialData));
            if align == 8 {
                let mut collected = collected;
                let owner_facts = collected.get_mut(&owner).ok_or("missing fixture owner")?;
                owner_facts.discovery.calls.insert(BlockId(0), BTreeMap::from([(target, true)]));
                owner_facts.discovery.calls.insert(BlockId(1), BTreeMap::from([(owner, true)]));
                let joined = super::super::join(None, &collected, &evaluations, &entry, &entry_pc, None, &|_| Default::default(),
                    &BTreeMap::new(), None, Some(&data));
                let sites = &joined.records[&owner];
                assert_eq!(sites[0].completeness, Completeness::Exhaustive);
                assert!(!sites[0].evidence.conditions.initial_data_section);
                assert_eq!(sites[1].completeness, Completeness::Exhaustive);
                assert_eq!(sites[1].targets, [owner.into()]);
                assert!(!sites[1].evidence.conditions.initial_data_section);
            }
        }
        Ok(())
    }

    #[test]
    fn callback_join_preserves_scope_writers_and_epistemic_bound() -> Result<(), String> {
        let field = |offset, width| Field { offset, width, big: false };
        let shape = |offset, tag| Key::Shape {
            field: field(offset, Width::B64), features: vec![(field(16, Width::B32), tag)],
        };
        let cell = |pc| Key::Cell(Location::cell(pc, 8, false));
        let direct = |n| IndirectSite { forwarded: false, block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
            origin: None, extension: None, conditions: Default::default() };
        let slot = |n| IndirectSite { forwarded: false, origin: Some(Origin::Slot {
            offset: 8, access: ir_core::ast::Access { width: Width::B64, endian: Endian::Little, align: 8 },
            vptr: Some(24), linked_table: None,
        }), ..direct(n) };
        let write = Site::Inst(BlockId(7), 3);
        let wider_view = Key::Shape {
            field: field(24, Width::B64),
            features: vec![(field(8, Width::try_from(128)?), 0), (field(16, Width::B32), 1)],
        };
        let stores = vec![
            (write, shape(24, 1), 0x100, false),
            (write, shape(24, 4), 0x108, false),
            (write, shape(32, 1), 0x110, false),
            (write, wider_view, 0x200, true),
            (write, cell(0x500), 0x200, true),
        ];
        let mut collected = BTreeMap::from([
            (at(0xa0), Collected { callbacks: Facts { stores, ..Default::default() },
                facts: Default::default(), sources: BTreeMap::new(),
                writer_sources: BTreeMap::from([(write, at(0xb0).into())]), discovery: Default::default() }),
            (at(0xc0), Collected { callbacks: Facts { stores: Vec::new(), loads: vec![
                (BlockId(0), shape(24, 1)), (BlockId(1), shape(24, 1)),
                (BlockId(2), cell(0x500)), (BlockId(3), cell(0x508)),
            ], ..Default::default() }, facts: ir_analysis::codeptr::Facts { sites: vec![direct(0), slot(1), slot(2), slot(3)], ..Default::default() },
                sources: (0..4).map(|i| (BlockId(i), at(0xc0 + u64::from(i)).into())).collect(),
                writer_sources: BTreeMap::new(), discovery: Default::default() }),
        ]);
        let bytes: Vec<_> = [1u64, 0x118].into_iter().flat_map(u64::to_le_bytes).collect();
        let spans = [(0x200, bytes.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let run = |collected: &BTreeMap<Address, Collected>| super::super::join(None, collected, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry.pc >= 0x100, &|pc| pc >= 0x100, Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        let joined = run(&collected);
        let rows = &joined.records[&at(0xc0)];
        assert_eq!(rows[0].targets, [at(0x100).into()]);
        assert_eq!(rows[1].targets, [at(0x118).into()]);
        assert_eq!(rows[2].targets, rows[1].targets);
        assert_eq!(rows[2].evidence.writers[0].source, Some(at(0xb0).into()));
        assert!(rows[..3].iter().all(|r| r.completeness == Completeness::Corroborated));
        assert_eq!(rows[3].completeness, Completeness::Open);
        assert_eq!(joined.edges[&at(0xc0)][0].kind, EdgeKind::IndirectField);
        let writable = super::super::join(None, &collected, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| entry.pc >= 0x100, &|pc| pc >= 0x100, None, &|_| Default::default(), &BTreeMap::new(), None, Some(&image));
        for row in &writable.records[&at(0xc0)][1..3] {
            assert_eq!(row.targets, [at(0x118).into()]);
            assert_eq!(row.completeness, Completeness::Corroborated);
            assert!(row.evidence.conditions.initial_data_section);
        }
        assert_eq!(writable.edges[&at(0xc0)].iter().filter(|edge| edge.kind == EdgeKind::IndirectInitialData).count(), 2);

        let stores = &mut collected.get_mut(&at(0xa0)).ok_or("missing writer")?.callbacks.stores;
        stores.extend((0..MAX_ALTERNATIVES).rev().map(|n| (write, shape(24, 1), 0x300 + n as u64, false)));
        assert_eq!(run(&collected).records[&at(0xc0)][0].completeness, Completeness::Open);
        collected.get_mut(&at(0xa0)).ok_or("missing writer")?.callbacks.stores.pop();
        let retained = &run(&collected).records[&at(0xc0)][0].targets;
        let expected: Vec<_> = std::iter::once(at(0x100).into())
            .chain((1..MAX_ALTERNATIVES).map(|n| at(0x300 + n as u64).into())).collect();
        assert_eq!(*retained, expected);
        Ok(())
    }

    #[test]
    fn shape_alone_cannot_certify_a_veneer() -> Result<(),String> {
        let image = ReadOnlyImage::new(&[])?;
        let owner = at(0x100);
        let target = at(0x200);
        let field = |offset| Field { offset,width:Width::B64,big:false };
        let shape = Key::Shape { field:field(24),features:vec![(field(8),1),(field(16),1)] };
        let block = BlockId(0);
        let write = Site::Inst(block,1);
        let mut items = BTreeMap::from([(owner,Collected {
            callbacks:Facts { stores:vec![(write,shape.clone(),target.pc,false)],loads:vec![(block,shape)],..Default::default() },
            facts:ir_analysis::codeptr::Facts { sites:vec![IndirectSite { block,forwarded:false,transfer:Some(Transfer::Context(owner.context)),
                origin:None, extension:None, conditions:Default::default() }],..Default::default() },
            sources:BTreeMap::from([(block,owner.into())]),writer_sources:BTreeMap::new(),discovery:Default::default(),
        })]);
        for veneer in [false,true] {
            let mut joined = super::super::join(None,&items,&Evaluations::new(&BTreeMap::new(),0),
                &|a| a == target,&|pc| pc == target.pc,Some(&image),&|_| Default::default(),&BTreeMap::new(),None,None);
            let row = &mut joined.records.get_mut(&owner).expect("reader")[0];
            assert_eq!(row.targets,[target.into()]);
            if veneer {
                row.kind = crate::SiteKind::TrampolineCall;
                items.get_mut(&owner).expect("reader").facts.sites[0].transfer = Some(Transfer::Trampoline(at(0x300)));
            }
            super::super::flow::resolve(&[],&items,&mut joined,&arch_common::abi::WIN64,&image,None,None,&|_| Default::default(),Default::default());
            assert_eq!(joined.records[&owner][0].evidence.writer_accounting.is_some(),!veneer);
            assert_eq!(joined.callback_checks.contains_key(&owner),!veneer);
        }
        Ok(())
    }

    #[test]
    fn callback_join_preserves_parameter_and_shape_evidence_on_calls_and_partial_tail_jumps() -> Result<(), String> {
        use super::super::{AddressArithmetic, Discovered, DiscoveredJump};
        use ir_analysis::codeptr::ParameterTable;
        use ir_core::ast::{Access, RegId};

        let access = Access { width: Width::B64, endian: Endian::Little, align: 8 };
        let field = |offset, width| Field { offset, width, big: false };
        let shape = |width| Key::Shape {
            field: field(24, Width::B64),
            features: vec![(field(8, Width::B32), 1), (field(16, width), 1)],
        };
        let cell = Key::Cell(Location::cell(0x500, 8, false));
        let write = Site::Inst(BlockId(7), 3);
        let table_write = Site::Inst(BlockId(7), 4);
        let site = |n, origin| IndirectSite { forwarded: false, block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
            origin, extension: None, conditions: Default::default() };
        let parameter = || Origin::ParameterTable(ParameterTable {
            register: RegId(0), offset: 0, stride: 0, base_extension: None, arithmetic: AddressArithmetic::Native,
            access, address_width: Width::B64, bounds: None,
        });
        let slot = || Origin::Slot { offset: 8, access, vptr: Some(24), linked_table: None };
        let collected = BTreeMap::from([
            (at(0xa0), Collected {
                callbacks: Facts { stores: vec![(write, shape(Width::B32), 0x108, false), (write, cell.clone(), 0x200, true)],
                    ..Default::default() },
                facts: ir_analysis::codeptr::Facts {
                    table_stores: vec![(table_write, 0x240)], table_store_offsets: vec![(table_write, 24)],
                    table_arguments: vec![(at(0xc0), RegId(0), 0x248)], ..Default::default()
                },
                sources: BTreeMap::new(), writer_sources: BTreeMap::new(), discovery: Default::default(),
            }),
            (at(0xc0), Collected {
                callbacks: Facts { stores: Vec::new(), loads: vec![
                    (BlockId(0), cell.clone()), (BlockId(1), shape(Width::B8)), (BlockId(2), shape(Width::B8)),
                    (BlockId(3), cell), (BlockId(4), shape(Width::B8)),
                ], ..Default::default() },
                facts: ir_analysis::codeptr::Facts {
                    sites: vec![site(0, Some(slot())), site(1, Some(parameter()))],
                    tail_sites: vec![site(2, Some(parameter())), site(3, Some(slot())), site(4, None)],
                    ..Default::default()
                },
                sources: (0..5).map(|i| (BlockId(i), at(0xc0 + u64::from(i)).into())).collect(),
                writer_sources: BTreeMap::new(),
                discovery: Discovered { jumps: (2..5).map(|block| DiscoveredJump {
                    block: Some(BlockId(block)), residual: Some(BlockId(block)), source: Some(at(0xc0 + u64::from(block)).into()),
                    proof: Default::default(),
                    table: None, constant: false, closed: false,
                    static_targets: BTreeSet::new(),
                    targets: BTreeSet::from([at(if block == 2 { 0x110 } else { 0x100 }), at(0x118)]),
                }).collect(), ..Default::default() },
            }),
        ]);
        let callback = [0u64, 0x110].map(u64::to_le_bytes).concat();
        let generic = [0u64, 0x118].map(u64::to_le_bytes).concat();
        let spans = [(0x200, callback.as_slice()), (0x240, generic.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let joined = super::super::join(None, &collected, &Evaluations::new(&BTreeMap::new(), 0),
            &|entry| (0x100..0x120).contains(&entry.pc), &|pc| (0x100..0x120).contains(&pc),
            Some(&image), &|_| Default::default(), &BTreeMap::new(), None, None);
        let rows = &joined.records[&at(0xc0)];
        let row = |block| rows.iter().find(|r| r.block == Some(block)).expect("site");
        assert_eq!(row(0).targets, [at(0x110).into(), at(0x118).into()]);
        let witness_targets: BTreeSet<_> = row(0).evidence.writers.iter().map(|w| w.target).collect();
        assert_eq!(witness_targets, BTreeSet::from([at(0x110).into(), at(0x118).into()]));
        assert_eq!(row(1).targets, [at(0x108).into(), at(0x118).into()]);
        assert!(row(1).evidence.parameter_table.is_some());
        assert_eq!(row(2).targets, [at(0x108).into(), at(0x110).into(), at(0x118).into()]);
        assert_eq!(row(2).evidence.writers[0].target, at(0x108).into());
        assert_eq!(row(3).targets, [at(0x100).into(), at(0x110).into(), at(0x118).into()]);
        assert!(row(3).evidence.writers.iter().any(|w| w.target == at(0x110).into() && w.base == 0x208));
        assert_eq!(row(4).targets, [at(0x100).into(), at(0x108).into(), at(0x118).into()]);
        assert_eq!(row(4).evidence.writers[0].target, at(0x108).into());
        // Both table joins independently derive 0x118. The third jump
        // only discovers it, so it must have no such corroborating edge.
        for (source, expected) in [(0xc2, &[0x108, 0x118][..]), (0xc3, &[0x110, 0x118]), (0xc4, &[0x108])] {
            let tail_edges: Vec<_> = joined.edges[&at(0xc0)].iter().filter(|e| e.source == Pc::from(at(source)))
                .map(|e| e.target).collect();
            assert_eq!(tail_edges, expected.iter().map(|&pc| Pc::from(at(pc))).collect::<Vec<_>>());
        }
        assert_eq!((joined.profile.sites, joined.profile.parameter, joined.profile.parameter_tables,
            joined.profile.slots, joined.profile.field, joined.profile.tail_jumps), (2, 1, 1, 1, 0, 2));
        assert!(rows.iter().all(|r| r.completeness == Completeness::Corroborated));

        let index = crate::Index {
            functions: vec![{
                let mut fixture = crate::PublishedSummary::fixture();
                fixture.edit_identity().entry = at(0xc0).into();
                fixture.edit_identity().name = "mixed_reader".into();
                fixture.edit_identity().blocks = 5;
                fixture.edit_joined().indirect_sites = Some(rows.clone());
                fixture
            }],
            ..Default::default()
        };
        let mut rendered = Vec::new();
        index.query("--indirect-sites", Some("mixed_reader"), &mut rendered)?;
        let rendered = String::from_utf8(rendered).map_err(|e| e.to_string())?;
        assert!(rendered.contains("immutable_table_from_known_callers_only"), "{rendered}");
        assert_eq!(rendered.matches("writing shape field +0x18").count(), 3, "{rendered}");
        assert!(!rendered.contains("writing 0x18"), "{rendered}");
        Ok(())
    }
}
