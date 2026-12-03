use super::{Access, DelegatedAccess, FunctionSummary, Index, ObjectName};
use ir_analysis::solve::Disjoint;
use std::{collections::BTreeMap, ops::Range};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Form {
    Native,
    SignExtended { word: u16, outer: i64 },
}

impl Form {
    pub(super) fn validate(access: &Access) -> Result<Self, &'static str> {
        if !(1..=64).contains(&access.address_bits) || access.width == 0 {
            return Err("invalid address or access width");
        }
        if u128::from(access.base) >= 1u128 << access.address_bits {
            return Err("base outside its address space");
        }
        if access.bounds.is_some_and(|(lo, hi)| lo > hi || access.stride == 0) {
            return Err("invalid index bounds");
        }
        if access.index_kind.as_deref().is_some_and(|kind| !matches!(kind, "value" | "iteration") || access.stride == 0) {
            return Err("invalid index kind");
        }
        if access.cell_width.is_some_and(|width| !access.cell || width != access.address_bits) {
            return Err("invalid pointer-cell width");
        }
        if access.arithmetic == "native" {
            return Ok(Self::Native);
        }
        if let Some((word, outer)) = access.arithmetic.strip_prefix("sext_word:").and_then(|expr| expr.split_once(':'))
            && let (Ok(word), Ok(outer)) = (word.parse::<u16>(), outer.parse::<i64>())
            && (1..access.address_bits).contains(&word)
        {
            return Ok(Self::SignExtended { word, outer });
        }
        Err("invalid address arithmetic")
    }

    fn coordinate(self, access: &Access, offset: i64) -> u64 {
        let sum = i128::from(access.base) + i128::from(offset);
        let full = match self {
            Self::Native => sum,
            Self::SignExtended { word, outer } => signed(sum, word) + i128::from(outer),
        };
        full.rem_euclid(1i128 << access.address_bits) as u64
    }

    /// A single monotone progression when neither modular arithmetic step wraps over the bound.
    fn progression(self, access: &Access) -> Option<Progression> {
        let (lo, hi) = access.bounds?;
        let low_base = match self {
            Self::Native => i128::from(access.base),
            Self::SignExtended { word, .. } => i128::from(access.base) % (1i128 << word),
        };
        let bias = low_base + i128::from(access.offset);
        let step = i128::from(access.stride);
        let mut a = (step * i128::from(lo)).checked_add(bias)?;
        let mut b = (step * i128::from(hi)).checked_add(bias)?;
        if let Self::SignExtended { word, outer } = self {
            let modulus = 1i128 << word;
            let shift = modulus / 2;
            if a.checked_add(shift)?.div_euclid(modulus) != b.checked_add(shift)?.div_euclid(modulus) {
                return None;
            }
            a = signed(a, word) + i128::from(outer);
            b = signed(b, word) + i128::from(outer);
        }
        let modulus = 1i128 << access.address_bits;
        if a.div_euclid(modulus) != b.div_euclid(modulus) {
            return None;
        }
        let a = a.rem_euclid(modulus) as u128;
        let b = b.rem_euclid(modulus) as u128;
        Some(Progression {
            first: a.min(b),
            last: a.max(b),
            step: u128::from(access.stride.unsigned_abs()),
            width: byte_width(access.width),
            limit: modulus as u128,
        })
    }
}

fn signed(value: i128, bits: u16) -> i128 {
    let modulus = 1i128 << bits;
    let low = value.rem_euclid(modulus);
    if low >= modulus / 2 { low - modulus } else { low }
}

fn byte_width(bits: u16) -> u128 {
    u128::from(bits.div_ceil(8))
}

fn byte_range(base: u64, width: u16, address_bits: u16) -> Range<u128> {
    let start = u128::from(base);
    start..(start + byte_width(width)).min(1u128 << address_bits)
}

#[derive(Clone, Copy)]
pub(super) struct Progression {
    first: u128,
    last: u128,
    step: u128,
    width: u128,
    limit: u128,
}

impl Progression {
    pub(super) fn envelope(self) -> Range<u128> {
        self.first..(self.last + self.width).min(self.limit)
    }

    pub(super) fn intersects(self, range: &Range<u128>) -> bool {
        let lo = (range.start + 1).saturating_sub(self.width).max(self.first);
        let hi = (range.end - 1).min(self.last);
        lo <= hi && self.first + (lo - self.first).div_ceil(self.step) * self.step <= hi
    }
}

pub(super) fn intersects(left: &Range<u128>, right: &Range<u128>) -> bool {
    left.start < right.end && right.start < left.end
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Extent(pub u64, pub u64);

impl Extent {
    pub(super) fn bytes(self) -> Range<u128> {
        u128::from(self.0)..(u128::from(self.0) + u128::from(self.1.max(1)))
    }
}

/// Interval lookup without assuming that ELF symbols form a disjoint partition.
struct Symbols {
    keys: Vec<Extent>,
    max_end: Vec<u128>,
}

impl Symbols {
    fn new(objects: &[ObjectName]) -> Self {
        let mut keys: Vec<_> = objects.iter().map(|object| Extent(object.base, object.size)).collect();
        keys.sort_unstable();
        keys.dedup();
        let mut max = 0;
        let max_end = keys
            .iter()
            .map(|&key| {
                max = max.max(key.bytes().end);
                max
            })
            .collect();
        Self { keys, max_end }
    }

    fn unique(&self, addr: u64) -> Option<Extent> {
        let point = u128::from(addr);
        let start = self.max_end.partition_point(|&end| end <= point);
        let end = self.keys.partition_point(|key| key.0 <= addr);
        let mut candidates = self.keys[start..end].iter().copied().filter(|key| key.bytes().end > point);
        let first = candidates.next()?;
        candidates.next().is_none().then_some(first)
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Cell(pub u64, pub u16, pub u16);

impl Cell {
    pub(super) fn storage(self) -> Range<u128> {
        byte_range(self.0, self.1, self.2)
    }
}

#[derive(Clone, Copy)]
pub(super) enum Coordinate {
    Cell(Cell),
    Direct { start: u64 },
    Table { zero: u64, field: u64, table: u64 },
}

pub(super) struct Observation<'a> {
    pub(super) function: &'a FunctionSummary,
    pub(super) access: &'a Access,
    pub(super) via_call: Option<&'a DelegatedAccess>,
    pub(super) coordinate: Coordinate,
    form: Form,
}

impl Observation<'_> {
    pub(super) fn bytes(&self) -> Option<Range<u128>> {
        match self.coordinate {
            Coordinate::Direct { start } => Some(byte_range(start, self.access.width, self.access.address_bits)),
            Coordinate::Cell(_) | Coordinate::Table { .. } => None,
        }
    }

    pub(super) fn progression(&self) -> Option<Progression> {
        match self.coordinate {
            Coordinate::Table { .. } => self.form.progression(self.access),
            Coordinate::Cell(_) | Coordinate::Direct { .. } => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Field {
    pub(super) stride: i64,
    /// A nonzero-stride absolute table has a zero-index grouping origin, not a byte claim.
    pub(super) table: Option<u64>,
    pub(super) offset: i128,
    pub(super) width: u16,
}

pub(super) struct Layout<'a> {
    pub(super) base: u64,
    pub(super) extent: Option<Extent>,
    pub(super) cell: Option<Cell>,
    pub(super) anchors: Vec<u64>,
    pub(super) direct_bytes: Vec<Range<u128>>,
    pub(super) fields: BTreeMap<Field, Vec<Observation<'a>>>,
}

#[derive(serde::Serialize)]
pub(super) struct Counts {
    pub observed_globals: usize,
    pub pointer_cells: usize,
    pub delegated_pointer_cells: usize,
    pub strided_tables: usize,
}

pub(super) fn counts(layouts:&[Layout<'_>]) -> Counts {
    let mut counts = Counts { observed_globals: 0, pointer_cells: 0, delegated_pointer_cells: 0, strided_tables: 0 };
    for layout in layouts {
        if layout.cell.is_some() {
            counts.pointer_cells += usize::from(layout.observations().any(|site| site.via_call.is_none()));
            counts.delegated_pointer_cells += usize::from(layout.observations().any(|site| site.via_call.is_some()));
        } else {
            counts.observed_globals += usize::from(!layout.fields.is_empty());
        }
        let mut last = None;
        counts.strided_tables += layout.fields.keys()
            .filter(|f| f.stride != 0 && last.replace((f.stride, f.table)) != Some((f.stride, f.table))).count();
    }
    counts
}

impl<'a> Layout<'a> {
    fn new(base: u64, extent: Option<Extent>, cell: Option<Cell>) -> Self {
        Self { base, extent, cell, anchors: vec![base], direct_bytes: Vec::new(), fields: BTreeMap::new() }
    }

    fn add(&mut self, site: Observation<'a>) {
        let access = site.access;
        if self.cell.is_none() {
            self.anchors.push(site.form.coordinate(access, 0));
        }
        let (table, offset) = match site.coordinate {
            Coordinate::Cell(_) => (None, i128::from(access.field_offset.unwrap_or(access.offset))),
            Coordinate::Direct { start } => (None, i128::from(start) - i128::from(self.base)),
            Coordinate::Table { field, table, .. } => (Some(table), i128::from(field) - i128::from(table)),
        };
        if let Some(bytes) = site.bytes() {
            self.direct_bytes.push(bytes);
        }
        self.fields.entry(Field { stride: access.stride, table, offset, width: access.width }).or_default().push(site);
    }

    pub(super) fn observations(&self) -> impl Iterator<Item = &Observation<'a>> {
        self.fields.values().flatten()
    }

    pub(super) fn coordinate_matches(&self, range: &Range<u128>) -> bool {
        let point = u128::from(self.base);
        range.contains(&point)
            || self.anchors.iter().any(|&anchor| range.contains(&u128::from(anchor)))
            || self.extent.is_some_and(|extent| intersects(&extent.bytes(), range))
            || self.cell.is_some_and(|cell| intersects(&cell.storage(), range))
            || self.direct_bytes.iter().any(|bytes| intersects(bytes, range))
    }
}

pub(super) fn synthesize(index: &Index) -> Result<Vec<Layout<'_>>, String> {
    let symbols = Symbols::new(&index.objects);
    let mut groups = BTreeMap::new();
    for &key in &symbols.keys {
        groups.insert(key, Layout::new(key.0, Some(key), None));
    }
    let mut cells = BTreeMap::new();
    let mut absolute = Vec::new();
    let mut functions: Vec<_> = index.functions.iter().collect();
    functions.sort_unstable_by_key(|f| f.entry);
    for function in functions {
        for access in &function.accesses {
            let form = Form::validate(access).map_err(|e| format!("access in {}: {e}", function.entry))?;
            let coordinate = if access.cell {
                Coordinate::Cell(Cell(access.base, access.cell_width.unwrap_or(access.address_bits), access.address_bits))
            } else if access.stride == 0 {
                Coordinate::Direct { start: form.coordinate(access, access.offset) }
            } else {
                let zero = form.coordinate(access, access.offset);
                let field = access.field_offset.map_or(zero, |offset| form.coordinate(access, offset));
                Coordinate::Table { zero, field, table: field }
            };
            let site = Observation { function, access, via_call: None, coordinate, form };
            match coordinate {
                Coordinate::Cell(cell) => cells.entry(cell).or_insert_with(|| Layout::new(cell.0, symbols.unique(cell.0), Some(cell))).add(site),
                Coordinate::Direct { start } => {
                    if let Some(key) = symbols.unique(start) {
                        groups.get_mut(&key).expect("symbol group").add(site);
                    } else {
                        absolute.push((None, site));
                    }
                }
                Coordinate::Table { field, .. } => absolute.push((symbols.unique(field), site)),
            }
        }
        for delegated in &function.delegated_accesses {
            delegated.validate_geometry().map_err(|e| format!("delegated access in {}: {e}", function.entry))?;
            let access = &delegated.access;
            let cell = Cell(access.base, access.cell_width.unwrap_or(access.address_bits), access.address_bits);
            let site = Observation { function, access, via_call: Some(delegated), coordinate: Coordinate::Cell(cell), form: Form::Native };
            cells.entry(cell).or_insert_with(|| Layout::new(cell.0, symbols.unique(cell.0), Some(cell))).add(site);
        }
    }

    let mut sets = Disjoint::new(absolute.len());
    let mut bases = BTreeMap::new();
    let mut direct = Vec::new();
    let mut tables = Vec::new();
    for (n, &(owner, ref site)) in absolute.iter().enumerate() {
        let bits = site.access.address_bits;
        if owner.is_none() {
            let actual = match site.coordinate {
                Coordinate::Direct { start } => start,
                Coordinate::Table { field, .. } => field,
                Coordinate::Cell(_) => unreachable!(),
            };
            // Do not join unlabeled layouts via a coordinate already anchored by ELF.
            for addr in [actual, site.form.coordinate(site.access, 0)] {
                if symbols.unique(addr).is_none() && let Some(previous) = bases.insert((bits, addr), n) {
                    sets.join(previous, n);
                }
            }
        }
        match site.coordinate {
            Coordinate::Direct { start } => direct.push((bits, start, n)),
            Coordinate::Table { field, .. } => tables.push((owner, bits, site.form, site.access.stride, field, n)),
            Coordinate::Cell(_) => unreachable!(),
        }
    }
    direct.sort_unstable();
    let mut active = None;
    for (bits, start, n) in direct {
        let end = absolute[n].1.bytes().expect("direct access span").end;
        active = match active {
            Some((other_bits, other, other_end)) if bits == other_bits && u128::from(start) <= other_end => {
                sets.join(n, other);
                Some((bits, other, end.max(other_end)))
            }
            _ => Some((bits, n, end)),
        };
    }
    tables.sort_unstable();
    let mut active = None;
    for (owner, bits, form, stride, field, n) in tables {
        let magnitude = stride.unsigned_abs();
        let key = (bits, form, stride);
        let table = if let Some(Extent(base, _)) = owner {
            base + (field - base) / magnitude * magnitude
        } else if let Some((other, first, member)) = active
            && key == other && field - first < magnitude
        {
            sets.join(n, member);
            first
        } else {
            active = Some((key, field, n));
            field
        };
        if let Coordinate::Table { table: origin, .. } = &mut absolute[n].1.coordinate {
            *origin = table;
        }
    }

    // Choose the minimum observed coordinate in each unlabeled component, not a
    // low arithmetic anchor, as the displayed origin of the component.
    let mut unlabelled = BTreeMap::<_, Layout<'_>>::new();
    for (n, (owner, site)) in absolute.iter().enumerate() {
        if owner.is_none() {
            let start = match site.coordinate {
                Coordinate::Direct { start } => start,
                Coordinate::Table { table, .. } => table,
                Coordinate::Cell(_) => unreachable!(),
            };
            let layout = unlabelled.entry(sets.find(n)).or_insert_with(|| Layout::new(start, None, None));
            layout.base = layout.base.min(start);
        }
    }
    for (n, (owner, site)) in absolute.into_iter().enumerate() {
        if let Some(owner) = owner {
            groups.get_mut(&owner).expect("symbol group").add(site);
        } else {
            unlabelled.get_mut(&sets.find(n)).expect("unlabelled group").add(site);
        }
    }
    let mut layouts: Vec<_> = groups.into_values().chain(cells.into_values()).chain(unlabelled.into_values()).collect();
    for layout in &mut layouts {
        layout.anchors.sort_unstable();
        layout.anchors.dedup();
        layout.direct_bytes.sort_unstable_by_key(|span| (span.start, span.end));
        let mut kept = 0;
        for n in 0..layout.direct_bytes.len() {
            if kept > 0 && layout.direct_bytes[n].start <= layout.direct_bytes[kept - 1].end {
                layout.direct_bytes[kept - 1].end = layout.direct_bytes[kept - 1].end.max(layout.direct_bytes[n].end);
            } else {
                layout.direct_bytes.swap(n, kept);
                kept += 1;
            }
        }
        layout.direct_bytes.truncate(kept);
        for sites in layout.fields.values_mut() {
            sites.sort_unstable_by_key(|site| (site.function.entry, site.access, site.via_call));
        }
    }
    layouts.sort_by_key(|layout| (layout.base, layout.cell, layout.extent));
    Ok(layouts)
}
