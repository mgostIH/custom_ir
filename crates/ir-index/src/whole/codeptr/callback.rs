//! Bounded candidate joins by exact cell, or by an observed structural field.
//! Shape matches are not heap aliases or statements about when a store ran.
use std::{cell::Cell, collections::{BTreeMap, BTreeSet}};

use ir_analysis::{Analysis, codeptr::{IndirectSite, Location, Origin}, model::{Strength, Tag}};
use ir_core::{ast::{Access, Binary, BlockId, Endian, Function, Op, Operand, ValueId, Width}, provenance::{Address, Site}};
use ir_passes::ReadOnlyImage;

use super::Collected;
use crate::{CodePtrConditions, FieldWriter, Pc};

const MAX_SHAPE_FIELDS: usize = 32;
const MAX_ALTERNATIVES: usize = 16;
const MAX_SHAPE_BUCKET: usize = 128;
const JOIN_WORK: usize = 1 << 20;
const MAX_INITIAL_WORDS: u64 = 64;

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

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
struct Field {
    offset: i64,
    width: Width,
    big: bool,
}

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
}

pub(super) struct Answer {
    pub(super) targets: BTreeSet<Address>,
    pub(super) initial_only: Option<Address>,
    pub(super) writers: Vec<FieldWriter>,
    pub(super) conditions: CodePtrConditions,
    pub(super) truncated: bool,
    pub(super) reason: &'static str,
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
        let Some(consumed) = self.spent.get().checked_add(steps).filter(|&n| n <= JOIN_WORK) else { return false };
        self.spent.set(consumed);
        true
    }

    /// Inspect only cells selected by the observed load. No unconstrained
    /// index, section scan, or synthetic store witness for the initial bytes.
    pub(super) fn initial_field(
        &self, loc: Location, align: u16, initial_data: &ReadOnlyImage<'_>, decode: &dyn Fn(u64) -> Option<Address>,
    ) -> Option<BTreeSet<Address>> {
        let count = if loc.stride == 0 { 1 } else { loc.count? };
        if count > MAX_INITIAL_WORDS || !self.charge(count as usize) { return None; }
        let access = cell_access(loc, align)?;
        let mut targets = BTreeSet::new();
        for i in 0..count {
            let at = loc.base.checked_add(i.checked_mul(loc.stride)?)?;
            if let Some(target) = initial_data.read(at, access).and_then(|bits| decode(bits.low_u64())) {
                targets.insert(target);
                if targets.len() > MAX_ALTERNATIVES { return None; }
            }
        }
        (!targets.is_empty()).then_some(targets)
    }

    pub(super) fn query(
        &self, item: &Collected, site: &IndirectSite, image: Option<&ReadOnlyImage<'_>>,
        cap: usize, decode: &dyn Fn(u64) -> Option<Address>, initial_data: Option<&ReadOnlyImage<'_>>,
    ) -> Option<Answer> {
        let slot = match site.origin {
            Some(Origin::Slot { offset, access, linked_table: None, .. }) => Some((offset, access)),
            None => None,
            Some(Origin::ParameterTable(table)) if table.stride == 0 => None,
            _ => return None,
        };
        let at = item.callbacks.loads.binary_search_by_key(&site.block, |&(block, _)| block).ok()?;
        let (_, key) = &item.callbacks.loads[at];
        let reason = match (key, slot) {
            (Key::Cell(_), Some(_)) => "mutable_global_dispatch_slot",
            (Key::Cell(_), None) => return None,
            (Key::Shape { .. }, Some(_)) => "shape_scoped_callback_table_slot",
            (Key::Shape { .. }, None) => "shape_scoped_callback_field",
        };
        let charge = |steps| self.charge(steps).then_some(());
        let mut answer = Answer { targets: BTreeSet::new(), initial_only: None, writers: Vec::new(), conditions: CodePtrConditions::default(), truncated: false, reason };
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
            answer.initial_only = Some(target);
            answer.conditions.initial_data_section = true;
            answer.reason = "initial_data_callback_table_slot";
        }
        let mut add = |writer: &Writer| -> Option<()> {
            charge(1)?;
            let (base, raw) = match slot {
                Some((offset, access)) if writer.table && offset >= 0 => {
                    let width = u64::from(access.width.bits() / 8);
                    if width == 0 || !offset.unsigned_abs().is_multiple_of(width) || offset.unsigned_abs() / width >= 64 { return Some(()); }
                    let Some(base) = writer.value.checked_add_signed(offset) else { return Some(()) };
                    let Some(image) = image else { return Some(()) };
                    let word = ir_core::ast::Access { align: width as u16, ..access };
                    for i in 0..offset.unsigned_abs() / width {
                        charge(1)?;
                        let at = writer.value + i * width;
                        if !image.read(at, word).is_some_and(|bits| {
                            let raw = bits.low_u64();
                            raw == 0 || decode(raw).is_some() || i == 0 && u32::try_from(raw).is_ok()
                        }) { return Some(()); }
                    }
                    let Some(raw) = image.read(base, access) else { return Some(()) };
                    (base, raw.low_u64())
                }
                None if !writer.table => {
                    let Key::Shape { field, .. } = key else { return Some(()) };
                    (field.offset as u64, writer.value)
                }
                _ => return Some(()),
            };
            let Some(target) = decode(raw) else { return Some(()) };
            answer.targets.insert(target);
            if answer.initial_only == Some(target) { answer.initial_only = None; }
            if answer.targets.len() > MAX_ALTERNATIVES { return None; }
            super::join_conditions(&mut answer.conditions, writer.conditions);
            let Site::Inst(block, instruction) = writer.site else { return Some(()) };
            if answer.writers.len() < cap {
                answer.writers.push(FieldWriter {
                    function: writer.function.into(), source: writer.source, block: block.0, instruction, target: target.into(),
                    base, stride: 0, count: Some(1), parameter: None, conditions: writer.conditions,
                });
            } else {
                answer.truncated = true;
            }
            Some(())
        };
        match key {
            Key::Cell(loc) => {
                if let Some(writers) = self.cells.get(loc) {
                    if writers.len() > MAX_SHAPE_BUCKET { return None; }
                    for writer in writers { add(writer)?; }
                }
            }
            Key::Shape { field, features } => {
                let shapes = self.shapes.get(field)?;
                if shapes.len() > MAX_SHAPE_BUCKET { return None; }
                for (other, writers) in shapes {
                    charge(features.len() * other.len())?;
                    if compatible(features, other) {
                        if writers.len() > MAX_SHAPE_BUCKET { return None; }
                        for writer in writers { add(writer)?; }
                    }
                }
            }
        }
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
        let abi = &arch_x86::WIN64;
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
            let joined = super::super::join(&collected, &evaluations, &entry, &entry_pc, None, &|_| Default::default(),
                &BTreeMap::new(), None, Some(&data));
            let sites = &joined.records[&owner];
            assert_eq!(sites.len(), 2);
            for site in sites {
                assert_eq!(site.targets.as_slice(), &[target.into()][..usize::from(align == 8)]);
                assert_eq!(site.evidence.conditions.initial_data_section, align == 8);
            }
            let edges = joined.edges.get(&owner).map_or(&[][..], Vec::as_slice);
            assert_eq!(edges.len(), if align == 8 { 2 } else { 0 });
            assert!(edges.iter().all(|edge| edge.target == target.into() && edge.kind == EdgeKind::IndirectInitialData));
            if align == 8 {
                let mut collected = collected;
                let owner_facts = collected.get_mut(&owner).ok_or("missing fixture owner")?;
                owner_facts.discovery.calls.insert(BlockId(0), BTreeMap::from([(target, true)]));
                owner_facts.discovery.calls.insert(BlockId(1), BTreeMap::from([(owner, true)]));
                let joined = super::super::join(&collected, &evaluations, &entry, &entry_pc, None, &|_| Default::default(),
                    &BTreeMap::new(), None, Some(&data));
                let sites = &joined.records[&owner];
                assert_eq!(sites[0].completeness, Completeness::Exhaustive);
                assert!(!sites[0].evidence.conditions.initial_data_section);
                assert_eq!(sites[1].completeness, Completeness::Corroborated);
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
        let direct = |n| IndirectSite { block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
            origin: None, extension: None, conditions: Default::default() };
        let slot = |n| IndirectSite { origin: Some(Origin::Slot {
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
        let run = |collected: &BTreeMap<Address, Collected>| super::super::join(collected, &Evaluations::new(&BTreeMap::new(), 0),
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
        let site = |n, origin| IndirectSite { block: BlockId(n), transfer: Some(Transfer::Context(ContextId(0))),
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
                    constant: false, closed: false,
                    targets: BTreeSet::from([at(if block == 2 { 0x110 } else { 0x100 }), at(0x118)]),
                }).collect(), ..Default::default() },
            }),
        ]);
        let callback = [0u64, 0x110].map(u64::to_le_bytes).concat();
        let generic = [0u64, 0x118].map(u64::to_le_bytes).concat();
        let spans = [(0x200, callback.as_slice()), (0x240, generic.as_slice())];
        let image = ReadOnlyImage::new(&spans)?;
        let joined = super::super::join(&collected, &Evaluations::new(&BTreeMap::new(), 0),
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
        for (source, target) in [(0xc2, 0x108), (0xc3, 0x110), (0xc4, 0x108)] {
            let tail_edges: Vec<_> = joined.edges[&at(0xc0)].iter().filter(|e| e.source == Pc::from(at(source)))
                .map(|e| e.target).collect();
            assert_eq!(tail_edges, [at(target).into()]);
        }
        assert_eq!((joined.profile.sites, joined.profile.parameter, joined.profile.parameter_tables,
            joined.profile.slots, joined.profile.field, joined.profile.tail_jumps), (2, 1, 1, 1, 0, 2));
        assert!(rows.iter().all(|r| r.completeness == Completeness::Corroborated));

        let index = crate::Index {
            functions: vec![crate::FunctionSummary {
                entry: at(0xc0).into(), name: "mixed_reader".into(), blocks: 5,
                indirect_sites: Some(rows.clone()), ..Default::default()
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
