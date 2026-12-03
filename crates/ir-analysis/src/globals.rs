//! Aggregate memory observations in one guest address space, not C objects or alias classes.
use crate::{
    AccessKind, Analysis, Node, StridedAccess,
    effects::Effects,
    model::{Affine, AffineKind},
    solve::Disjoint,
    value::AbsVal,
};
use ir_core::{
    ast::{Binary, Bits, BlockId, Function, Op, Operand, ValueId, Width},
    provenance::{Address, Site},
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    ops::Range,
};

/// Exact IR sites, ordered first by the function in which the operation occurs.
pub type Sites<P> = BTreeMap<(Address, Site), P>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Payload {
    /// A node in the input analysis, retaining its individual type evidence.
    Node(Node),
    /// An immediate store not represented in the constant/strided access tables.
    Immediate(Bits),
}

#[derive(Debug, Eq, PartialEq)]
pub struct Accesses<P> {
    pub reads: Sites<P>,
    pub writes: Sites<P>,
}

/// Fields indexed by (absolute address or relative offset, access width).
pub type Fields<O, P> = BTreeMap<(O, Width), Accesses<P>>;

impl<P> Default for Accesses<P> {
    fn default() -> Self {
        Self {
            reads: BTreeMap::new(),
            writes: BTreeMap::new(),
        }
    }
}

impl<P> Accesses<P> {
    fn record(&mut self, kind: AccessKind, site: (Address, Site), payload: P) {
        match kind {
            AccessKind::Load => &mut self.reads,
            AccessKind::Store => &mut self.writes,
        }
        .insert(site, payload);
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct DirectAccess {
    pub payload: Payload,
    /// A known arithmetic base in this address expression, when retained by L1.
    pub anchor: Option<u64>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct StrideKey {
    pub base: u64,
    pub stride: i64,
}

#[derive(Debug, Eq, PartialEq)]
pub struct IndexedAccess {
    pub observation: StridedAccess,
    /// An envelope for this site's index bound, if nonwrapping. This does not imply
    /// that every index, or every byte between elements, is accessed.
    pub byte_envelope: Option<Range<u128>>,
}

/// Connected observations, either by adjacent/overlapping direct bytes or by a known base.
#[derive(Debug, Default, Eq, PartialEq)]
pub struct Cluster {
    /// Separate direct byte intervals, in address order. Anchored gaps remain gaps.
    pub direct_bytes: Vec<Range<u128>>,
    /// Keys are (absolute byte address, access width).
    pub direct: Fields<u64, DirectAccess>,
    /// Inner keys are (offset from base, access width); indices and bounds remain site-local.
    pub strided: BTreeMap<StrideKey, Fields<i64, IndexedAccess>>,
}

/// The exact address and width of a cell read, not a claim about storage mutability.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct CellKey {
    pub address: u64,
    pub width: Width,
}

#[derive(Debug, Default, Eq, PartialEq)]
pub struct PointerCell {
    /// All observed reads of this cell; some may not be used as pointers.
    pub loads: Sites<Node>,
    /// Keys are (relative offset from the loaded pointer, access width).
    pub fields: Fields<i64, Payload>,
    /// Outer keys are strides; inner keys are (offset from the loaded pointer, width).
    /// Each site retains its original SSA base and offset.
    pub strided: BTreeMap<i64, Fields<i64, StridedAccess>>,
}

#[derive(Debug, Default, Eq, PartialEq)]
pub struct Globals {
    pub clusters: Vec<Cluster>,
    pub pointer_cells: BTreeMap<CellKey, PointerCell>,
}

#[derive(Clone, Copy)]
struct Memory<'a> {
    site: (Address, Site),
    width: Width,
    address_width: Width,
    address_node: Option<Node>,
    address: Option<u64>,
    anchor: Option<u64>,
    kind: AccessKind,
    payload: Result<Node, &'a Bits>,
    indexed: Option<&'a StridedAccess>,
}

impl Memory<'_> {
    fn payload(self) -> Payload {
        match self.payload {
            Ok(node) => Payload::Node(node),
            Err(bits) => Payload::Immediate(bits.clone()),
        }
    }

    fn cell(self) -> Option<(CellKey, Node)> {
        if self.kind != AccessKind::Load || self.width != self.address_width {
            return None;
        }
        Some((
            CellKey {
                address: self.address?,
                width: self.width,
            },
            self.payload.ok()?,
        ))
    }

    fn direct_bytes(self, address: u64) -> Range<u128> {
        let span = bytes(address, self.width);
        span.start..span.end.min(1u128 << self.address_width.bits())
    }
}

fn constant(value: AbsVal) -> Option<u64> {
    let (lo, hi) = value.unsigned()?;
    (lo == hi).then_some(lo)
}

fn identity_rotation(amount: AbsVal, width: Width) -> bool {
    let bits = u64::from(width.bits());
    constant(amount).is_some_and(|n| n.is_multiple_of(bits))
        || bits.is_power_of_two()
            && amount
                .known_bits()
                .is_some_and(|(zero, _)| zero & (bits - 1) == bits - 1)
}

fn displacement(width: Width, value: u64) -> i64 {
    let shift = 64 - width.bits();
    ((value << shift) as i64) >> shift
}

fn bytes(start: u64, width: Width) -> Range<u128> {
    let start = u128::from(start);
    start..start + u128::from(width.bits().div_ceil(8))
}

fn collect<'a>(
    analysis: &'a Analysis,
    functions: &'a BTreeMap<Address, Function>,
    effects: &BTreeMap<Address, Effects>,
) -> (Vec<Memory<'a>>, BTreeSet<Node>, Vec<Affine>) {
    let mut memory = Vec::new();
    let mut nonidentity = BTreeSet::new();
    let mut additional = Vec::new();
    for (&function, f) in functions {
        let values = &analysis.ranges[&function];
        let constants = &effects[&function].exact_values;
        let origin = |arg: &Operand| match arg {
            Operand::Value(id) => constants.get(id).copied(),
            Operand::Imm(_) => None,
        };
        let node = |v| analysis.values[&(function, v)];
        let mut anchors = HashMap::<ValueId, u64>::new();
        let anchor = |anchors: &HashMap<ValueId, u64>, arg: &Operand| match arg {
            Operand::Value(id) => anchors.get(id).copied(),
            Operand::Imm(_) => None,
        };
        for &b in values.rpo() {
            let block = BlockId(b as u32);
            for (index, inst) in f.blocks[b].insts.iter().enumerate() {
                let site = (function, Site::Inst(block, index));
                let fact = |arg| {
                    let value = values.operand(block, arg)?;
                    Some(origin(arg).map_or(value, |n| AbsVal::constant(value.width(), n)))
                };
                let exact = |arg| constant(fact(arg)?);
                let mut observe = |anchors: &HashMap<ValueId, u64>, width, kind| {
                    let arg = &inst.args[0];
                    let Some(fact) = fact(arg) else {
                        return;
                    };
                    let indexed = analysis.strided.get(&site);
                    let payload = match kind {
                        AccessKind::Load => Ok(node(inst.results[0].id)),
                        AccessKind::Store => match &inst.args[1] {
                            Operand::Value(id) => Ok(node(*id)),
                            Operand::Imm(bits) => analysis
                                .constant_accesses
                                .get(&site)
                                .map(|a| a.payload)
                                .or_else(|| indexed.map(|a| a.payload))
                                .ok_or(bits),
                        },
                    };
                    let address = constant(fact);
                    memory.push(Memory {
                        site,
                        width,
                        address_width: fact.width(),
                        address_node: match arg {
                            Operand::Value(id) => Some(node(*id)),
                            Operand::Imm(_) => None,
                        },
                        address,
                        anchor: anchor(anchors, arg).filter(|&base| Some(base) != address),
                        kind,
                        payload,
                        indexed,
                    });
                };
                let mut additive = |anchors: &mut HashMap<ValueId, u64>, sub: bool, carry: bool| {
                    if carry && exact(&inst.args[2]) != Some(0) {
                        return;
                    }
                    let result = inst.results[0];
                    let (lhs, rhs) = (&inst.args[0], &inst.args[1]);
                    let (left, right) = (exact(lhs), exact(rhs));
                    let (base, offset) = match (left, right, lhs, rhs) {
                        (Some(k), None, _, Operand::Value(id)) if !sub => (Some(*id), k),
                        (None, Some(k), Operand::Value(id), _) => (Some(*id), k),
                        (Some(_), Some(k), _, _) => (None, k),
                        _ => return,
                    };
                    let offset = i128::from(displacement(result.width, offset));
                    let delta = if sub { -offset } else { offset };
                    if let Some(base) = base {
                        let relation = Affine {
                            base: node(base),
                            result: node(result.id),
                            delta: delta as i64,
                            width: result.width,
                            kind: AffineKind::Exact,
                        };
                        if !analysis.constraints.affines.contains(&relation) {
                            additional.push(relation);
                        }
                    } else if let Some(base) = left
                        && (sub
                            || (matches!(lhs, Operand::Value(_))
                                && anchor(anchors, rhs).is_none()))
                        && (0..(1i128 << result.width.bits())).contains(&(i128::from(base) + delta))
                    {
                        anchors.insert(result.id, anchor(anchors, lhs).unwrap_or(base));
                    }
                };
                match &inst.op {
                    Op::ReadMem(_) if analysis.immutable_literals.contains_key(&site) => {}
                    Op::ReadMem(access) => observe(&anchors, access.width, AccessKind::Load),
                    Op::WriteMem(access) => observe(&anchors, access.width, AccessKind::Store),
                    Op::Const(bits) => {
                        if bits.width().bits() <= 64 {
                            anchors.insert(inst.results[0].id, bits.low_u64());
                        }
                    }
                    Op::Binary(Binary::Add) => additive(&mut anchors, false, false),
                    Op::Binary(Binary::Sub) => additive(&mut anchors, true, false),
                    Op::Adc => additive(&mut anchors, false, true),
                    Op::Sbb => additive(&mut anchors, true, true),
                    Op::Binary(Binary::Rol | Binary::Ror) => {
                        // Shape extraction recognizes ARM word-load rotations even if the
                        // value changes. Such rotations are not exact pointer flows.
                        let result = inst.results[0];
                        let to = node(result.id);
                        if fact(&inst.args[1])
                            .is_some_and(|amount| identity_rotation(amount, result.width))
                        {
                            if let Operand::Value(id) = inst.args[0] {
                                let from = node(id);
                                if !analysis.constraints.subtypes.contains(&(from, to)) {
                                    additional.push(Affine {
                                        base: from,
                                        result: to,
                                        delta: 0,
                                        width: result.width,
                                        kind: AffineKind::Exact,
                                    });
                                }
                            }
                        } else {
                            nonidentity.insert(to);
                        }
                    }
                    Op::Unary(_) | Op::Binary(_) | Op::Select | Op::Extract { .. } | Op::Concat
                    | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect
                    | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadInput(..)
                    | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {}
                }
            }
        }
    }
    (memory, nonidentity, additional)
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Ground {
    Pending,
    Cell(CellKey, i64),
    Unknown,
}

impl Ground {
    fn shift(self, delta: i64) -> Self {
        match self {
            Self::Cell(cell, offset) => Self::Cell(cell, offset_add(cell.width, offset, delta)),
            Self::Pending | Self::Unknown => self,
        }
    }
}

fn offset_add(width: Width, offset: i64, delta: i64) -> i64 {
    displacement(width, offset.wrapping_add(delta) as u64)
}

fn propagate(incoming: Ground, to: Node, ground: &mut [Ground], work: &mut Vec<Node>) {
    let current = &mut ground[to.0];
    if *current == Ground::Unknown || *current == incoming {
        return;
    }
    *current = if *current == Ground::Pending {
        incoming
    } else {
        Ground::Unknown
    };
    work.push(to);
}

fn ground_cells(
    analysis: &Analysis,
    memory: &[Memory<'_>],
    nonidentity: &BTreeSet<Node>,
    additional: &[Affine],
) -> Vec<Ground> {
    if !memory.iter().any(|access| access.cell().is_some()) {
        return Vec::new();
    }
    // Use generating flows, not solved subtype/shape classes: those classes include
    // inherited type evidence and must not identify addresses or contents of cells.
    // Stack webs summarize reaching stores without proving initialization or byte
    // order, and ABI interfaces summarize calls without proving a returned value.
    let graph = &analysis.constraints;
    let opaque = analysis
        .calls
        .values()
        .flat_map(|call| call.signature.outputs.values().copied())
        .chain(
            analysis
                .signatures
                .values()
                .flat_map(|signature| signature.inputs.values().copied()),
        )
        .chain(analysis.scoped_nodes.values().copied())
        .collect::<BTreeSet<_>>();
    let mut outgoing = vec![Vec::new(); graph.count];
    let mut incoming = vec![false; graph.count];
    let mut edge = |from: Node, to: Node, delta| {
        let Some(width) = analysis.widths.get(&from) else {
            return; // summary transit and shape-only nodes have no local value width
        };
        if opaque.contains(&to) || analysis.widths.get(&to) != Some(width) {
            return;
        }
        outgoing[from.0].push((to, delta));
        incoming[to.0] = true;
    };
    for &(from, to) in &graph.subtypes {
        if !nonidentity.contains(&to) {
            edge(from, to, 0);
        }
    }
    for &relation in graph.affines.iter().chain(additional) {
        if relation.kind == AffineKind::Exact {
            edge(relation.base, relation.result, relation.delta);
        }
    }
    let mut ground = vec![Ground::Pending; graph.count];
    let mut work = Vec::new();
    for (cell, load) in memory.iter().filter_map(|m| m.cell()) {
        propagate(Ground::Cell(cell, 0), load, &mut ground, &mut work);
    }
    for (i, &has_source) in incoming.iter().enumerate() {
        if !has_source && ground[i] == Ground::Pending {
            propagate(Ground::Unknown, Node(i), &mut ground, &mut work);
        }
    }
    let drain = |ground: &mut [Ground], work: &mut Vec<Node>| {
        while let Some(node) = work.pop() {
            for &(to, delta) in &outgoing[node.0] {
                propagate(ground[node.0].shift(delta), to, ground, work);
            }
        }
    };
    drain(&mut ground, &mut work);
    // Synthetic register versions may form source cycles without a root value.
    for i in 0..ground.len() {
        if ground[i] == Ground::Pending {
            propagate(Ground::Unknown, Node(i), &mut ground, &mut work);
        }
    }
    drain(&mut ground, &mut work);
    ground
}

fn pointer_cells(
    analysis: &Analysis,
    memory: &[Memory<'_>],
    nonidentity: &BTreeSet<Node>,
    additional: &[Affine],
) -> BTreeMap<CellKey, PointerCell> {
    let ground = ground_cells(analysis, memory, nonidentity, additional);
    let mut cells = BTreeMap::<CellKey, PointerCell>::new();
    let at = |node: Node| ground.get(node.0).copied();
    for &m in memory {
        // A known absolute access is not also an access at an unknown loaded pointer.
        if m.address.is_none()
            && let Some(Ground::Cell(cell, offset)) = m.address_node.and_then(at)
            && cell.width == m.address_width
        {
            cells
                .entry(cell)
                .or_default()
                .fields
                .entry((offset, m.width))
                .or_default()
                .record(m.kind, m.site, m.payload());
        }
        if let Some(&observation) = m.indexed
            && observation.constant_base.is_none()
            && observation.arithmetic == crate::stride::AddressArithmetic::Native
            && let Some(Ground::Cell(cell, offset)) = at(observation.base)
            && cell.width == m.address_width
        {
            let offset = offset_add(cell.width, offset, observation.offset);
            cells
                .entry(cell)
                .or_default()
                .strided
                .entry(observation.stride)
                .or_default()
                .entry((offset, m.width))
                .or_default()
                .record(m.kind, m.site, observation);
        }
    }
    for &m in memory {
        if let Some((cell, load)) = m.cell()
            && let Some(entry) = cells.get_mut(&cell)
        {
            entry.loads.insert(m.site, load);
        }
    }
    cells
}

fn envelope(m: Memory<'_>, base: u64, access: StridedAccess) -> Option<Range<u128>> {
    // A word wrap or sign transition can split the address range. The native
    // unsigned linear envelope below does not model either transition.
    if m.address_width.bits() > 64 || access.arithmetic != crate::stride::AddressArithmetic::Native {
        return None;
    }
    let (lo, hi) = access.count_bound?;
    let at = |index| {
        (i128::from(access.stride) * i128::from(index))
            .checked_add(i128::from(base) + i128::from(access.offset))
    };
    let (a, b) = (at(lo)?, at(hi)?);
    let start = u64::try_from(a.min(b)).ok()?;
    let end = bytes(u64::try_from(a.max(b)).ok()?, m.width).end;
    (end <= 1u128 << m.address_width.bits()).then_some(u128::from(start)..end)
}

fn clusters(memory: &[Memory<'_>]) -> Vec<Cluster> {
    let mut groups = Disjoint::new(memory.len());
    let mut bases = BTreeMap::new();
    let mut direct = Vec::new();
    for (i, m) in memory.iter().enumerate() {
        let mut join = |base| {
            if let Some(other) = bases.insert(base, i) {
                groups.join(i, other);
            }
        };
        if let Some(addr) = m.address {
            join(addr);
            if let Some(anchor) = m.anchor {
                join(anchor);
            }
            direct.push((addr, i));
        }
        if let Some(base) = m.indexed.and_then(|a| a.constant_base) {
            join(base);
        }
    }
    // Only the actual direct intervals take part in the adjacency sweep. A shared
    // base or a strided envelope must not turn a gap into an observed interval.
    direct.sort_unstable();
    let mut active = None;
    for &(addr, i) in &direct {
        let span = memory[i].direct_bytes(addr);
        if let Some((other, end)) = active
            && span.start <= end
        {
            groups.join(i, other);
            active = Some((other, span.end.max(end)));
        } else {
            active = Some((i, span.end));
        }
    }

    let mut result = BTreeMap::<usize, Cluster>::new();
    for (addr, i) in direct {
        let m = memory[i];
        let cluster = result.entry(groups.find(i)).or_default();
        let span = m.direct_bytes(addr);
        if let Some(last) = cluster.direct_bytes.last_mut()
            && span.start <= last.end
        {
            last.end = last.end.max(span.end);
        } else {
            cluster.direct_bytes.push(span);
        }
        cluster.direct.entry((addr, m.width)).or_default().record(
            m.kind,
            m.site,
            DirectAccess {
                payload: m.payload(),
                anchor: m.anchor,
            },
        );
    }
    for (i, &m) in memory.iter().enumerate() {
        if let Some(&observation) = m.indexed
            && let Some(base) = observation.constant_base
        {
            result
                .entry(groups.find(i))
                .or_default()
                .strided
                .entry(StrideKey {
                    base,
                    stride: observation.stride,
                })
                .or_default()
                .entry((observation.field.offset, m.width))
                .or_default()
                .record(
                    m.kind,
                    m.site,
                    IndexedAccess {
                        observation,
                        byte_envelope: envelope(m, base, observation),
                    },
                );
        }
    }
    let mut clusters: Vec<_> = result.into_values().collect();
    clusters.sort_unstable_by_key(|c| {
        c.direct
            .first_key_value()
            .map(|(&(addr, _), _)| addr)
            .into_iter()
            .chain(c.strided.first_key_value().map(|(key, _)| key.base))
            .min()
    });
    clusters
}

/// Aggregate reachable memory operations in the exact verified functions used for both
/// `analysis` and `effects`, using the additional local SSA constants proved by the latter.
/// Numeric addresses share one guest address space, even across code modes. Exact
/// immutable literal sites are reported separately by `analysis`. Other pointer cells
/// pool observations, not the values of their loads; only a proven L1 value can ground
/// a further absolute access.
pub fn aggregate(
    analysis: &Analysis,
    functions: &BTreeMap<Address, Function>,
    effects: &BTreeMap<Address, Effects>,
) -> Globals {
    let (memory, nonidentity, additional) = collect(analysis, functions, effects);
    Globals {
        clusters: clusters(&memory),
        pointer_cells: pointer_cells(analysis, &memory, &nonidentity, &additional),
    }
}
