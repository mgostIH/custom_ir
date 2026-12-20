//! Bounded backward slices of store payloads, never the address operand.
//! References are row ordinals, not PCs (one PC can lift to several loads).
use crate::{ComponentSummary, summary::LocalFacts};
use ir_analysis::value::ValueAnalysis;
use ir_core::{ast::{Binary, BlockId, Function, Inst, Op, Operand, ValueId}, memory::{MemoryContract, RegisterEffect}};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_FIELD_DEPS: usize = 1024;
type Site = (u32, u32);

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FieldRef { Global(u32), Parameter(u32) }

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum Mutation { DirectCopy, AffineInc, AffineDec, Zero, ConstWrite, Clamp, Masked, Computed }

impl Mutation {
    fn affine(self) -> bool { matches!(self, Self::AffineInc | Self::AffineDec) }

    /// Opaque payloads have no proof excluding modular arithmetic.
    pub fn may_wrap(self) -> bool { self.affine() || self == Self::Computed }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FieldDep {
    pub write: FieldRef,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub read: Option<FieldRef>,
    pub effect: Mutation,
    /// Unsigned constant payload, or maximum magnitude of the modular step.
    #[serde(default, skip_serializing_if = "crate::is_zero")]
    pub amount: u64,
}

impl FieldRef {
    pub(crate) fn geometry(self, row: &LocalFacts) -> Option<(Site, bool, u16, Option<crate::Pc>)> {
        match self {
            Self::Global(i) => { let a = row.accesses.get(i as usize)?; Some((a.site?, a.write, a.width, a.source)) }
            Self::Parameter(i) => { let p = row.param_fields.get(i as usize)?; Some((p.site, p.write, p.width, p.source)) }
        }
    }
}

impl ComponentSummary {
    pub(crate) fn validate_dependencies(&self) -> Result<(), String> {
        // Multiple placements of an instruction share a single operation.
        // Count each block's minimum prefix once across *both* inventories.
        let mut sites = BTreeMap::new();
        let mut prefixes = BTreeMap::<u32,u32>::new();
        let globals = self.local().accesses.iter().filter_map(|a| Some((a.site?, (a.write,a.width,a.source))));
        let params = self.local().param_fields.iter().map(|p| (p.site, (p.write,p.width,p.source)));
        for (site @ (b,i), geometry) in globals.chain(params) {
            if b >= self.blocks || i >= self.ops || geometry.1 == 0
                || sites.insert(site,geometry).is_some_and(|prior| prior != geometry) {
                return Err(format!("invalid memory operation inventory at {}", self.entry));
            }
            let prefix = prefixes.entry(b).or_default();
            *prefix = (*prefix).max(i + 1);
        }
        if prefixes.values().copied().map(u64::from).sum::<u64>() > u64::from(self.ops)
            || self.failure().is_some() && (!self.local().field_deps.is_empty() || self.local().field_deps_truncated || self.local().field_payload_incomplete)
            || self.local().field_deps_truncated && !self.local().param_fields_truncated
                && !self.local().accesses.iter().any(|a| a.write && a.site.is_some()) && !self.local().param_fields.iter().any(|p| p.write)
            || self.local().field_deps.len() > MAX_FIELD_DEPS || !self.local().field_deps.is_sorted_by(|a,b| a.write < b.write
                || a.write == b.write && a.read.is_some() && a.read < b.read && !a.effect.affine()
                    && a.effect == b.effect && a.amount == b.amount) {
            return Err(format!("invalid field dependency inventory at {}", self.entry));
        }
        if !self.local().field_deps_truncated {
            let writers = self.local().accesses.iter().enumerate().filter(|(_,a)| a.site.is_some() && a.write)
                .map(|(i,_)| FieldRef::Global(i as u32))
                .chain(self.local().param_fields.iter().enumerate().filter(|(_,p)| p.write).map(|(i,_)| FieldRef::Parameter(i as u32)));
            if !writers.eq(self.local().field_deps.chunk_by(|a,b| a.write == b.write).map(|group| group[0].write)) {
                return Err(format!("missing field dependency writer at {}",self.entry));
            }
        }
        for d in &self.local().field_deps {
            let Some((site, true, width, _)) = d.write.geometry(self.local()) else { return Err("invalid field dependency write".into()) };
            if width == 0 || (width < 64 && d.amount >> width != 0)
                || (d.amount != 0) != (d.effect.affine() || d.effect == Mutation::ConstWrite)
                || d.effect.affine() && (width > 64 || d.amount > (u64::MAX >> (64 - width)) / 2)
                || match d.read {
                    None => !matches!(d.effect, Mutation::Zero | Mutation::ConstWrite | Mutation::Computed),
                    Some(r) => matches!(d.effect, Mutation::Zero | Mutation::ConstWrite)
                        || r.geometry(self.local()).is_none_or(|(s,w,b,_)| w || s == site
                            || (d.effect.affine() || matches!(d.effect, Mutation::DirectCopy | Mutation::Clamp)) && width != b),
                } { return Err(format!("invalid field dependency effect at {}", self.entry)); }
        }
        Ok(())
    }
}

struct Slice<'a> {
    f: &'a Function,
    ranges: &'a ValueAnalysis,
    defs: BTreeMap<ValueId, Site>,
    phis: BTreeMap<ValueId, Vec<&'a Operand>>,
    parents: Vec<Vec<usize>>,
    reads: BTreeMap<Site, Vec<FieldRef>>,
    budget: usize,
    payload_incomplete: bool,
}

impl<'a> Slice<'a> {
    fn instruction(&self, arg: &Operand) -> Option<(Site, &'a Inst)> {
        let Operand::Value(id) = arg else { return None };
        let site = *self.defs.get(id)?;
        Some((site, &self.f.blocks[site.0 as usize].insts[site.1 as usize]))
    }

    fn constant(&self, arg: &Operand) -> Option<u64> {
        let bits = match arg {
            Operand::Imm(bits) => bits,
            Operand::Value(_) => { let Op::Const(bits) = &self.instruction(arg)?.1.op else { return None }; bits }
        };
        (bits.width().bits() <= 64).then(|| bits.low_u64())
    }

    fn classify(&self, value: &Operand, width: u16) -> (Mutation, u64, Option<Site>) {
        use Mutation::*;
        if let Some(n) = self.constant(value) { return (if n == 0 { Zero } else { ConstWrite }, n, None); }
        let mut arg = value;
        for _ in 0..16 {
            let Some((site @ (block,_), inst)) = self.instruction(arg) else { break };
            match (&inst.op, inst.args.as_slice()) {
                (Op::ReadMem(a), _) if a.width.bits() == width => return (DirectCopy, 0, Some(site)),
                (Op::Binary(Binary::And), [x,y]) if self.constant(x).is_some() || self.constant(y).is_some() => {
                    let input = if self.constant(x).is_some() { y } else { x };
                    if let Some(base) = self.load_site(input, width) { return (Masked, 0, Some(base)); }
                    break;
                }
                (Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::Extract { lo: 0, .. }, [x])
                    if inst.results[0].width.bits() >= width => arg = x,
                (Op::Binary(op @ (Binary::Add | Binary::Sub)), [x, y])
                    if width <= 64 && inst.results[0].width.bits() >= width => {
                    let (input, step) = if *op == Binary::Add && self.constant(x).is_some() { (y,x) } else { (x,y) };
                    let Some(base) = self.load_site(input,width) else { break };
                    let Some((lo,hi)) = self.ranges.operand(BlockId(block), step).and_then(|v| v.unsigned()) else { break };
                    let mask = u64::MAX >> (64 - width);
                    if lo == hi {
                        let delta = if *op == Binary::Sub { lo.wrapping_neg() } else { lo } & mask;
                        if delta > mask / 2 + 1 { return (AffineDec, delta.wrapping_neg() & mask, Some(base)); }
                        if (1..=mask / 2).contains(&delta) { return (AffineInc, delta, Some(base)); }
                    } else if hi <= mask / 2 { return (if *op == Binary::Sub { AffineDec } else { AffineInc }, hi, Some(base)); }
                    break;
                }
                (Op::Select, [test, yes, no]) if arg == value && inst.results[0].width.bits() == width => {
                    if let Some((_,cmp)) = self.instruction(test)
                        && matches!(cmp.op, Op::Binary(Binary::ULt | Binary::ULe | Binary::SLt | Binary::SLe))
                        && let [a,b] = cmp.args.as_slice() && ((a == yes && b == no) || (a == no && b == yes))
                        && let Some(input) = if self.constant(yes).is_some() { Some(no) }
                            else { self.constant(no).map(|_| yes) }
                        && let Some((base,load)) = self.instruction(input)
                        && matches!(&load.op, Op::ReadMem(access) if access.width.bits() == width) {
                        return (Clamp, 0, Some(base));
                    }
                    break;
                }
                _ => break,
            }
        }
        (Computed, 0, None)
    }

    fn load_site(&self, mut arg: &'a Operand, width: u16) -> Option<Site> {
        for _ in 0..8 {
            let (site, inst) = self.instruction(arg)?;
            match (&inst.op, inst.args.as_slice()) {
                (Op::ReadMem(a), _) => return (a.width.bits() == width).then_some(site),
                (Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::Extract { lo: 0, .. }, [x])
                    if inst.results[0].width.bits() >= width => arg = x,
                _ => return None,
            }
        }
        None
    }

    fn sources(&mut self, value: &'a Operand) -> Option<BTreeSet<FieldRef>> {
        let mut pending = vec![value];
        let mut seen = BTreeSet::new();
        let mut found = BTreeSet::new();
        while let Some(arg) = pending.pop() {
            self.budget = self.budget.checked_sub(1)?;
            let Operand::Value(id) = arg else { continue };
            if !seen.insert(id) { continue; }
            let Some((site, inst)) = self.instruction(arg) else {
                if let Some(inputs) = self.phis.get(id) { pending.extend(inputs); }
                else { self.payload_incomplete = true; }
                continue;
            };
            match &inst.op {
                Op::ReadMem(_) => {
                    if let Some(refs) = self.reads.get(&site) { found.extend(refs); }
                    else { self.payload_incomplete = true; }
                }
                Op::ReadReg(reg, _) => {
                    let mut work = vec![(site.0 as usize, site.1 as usize)];
                    let mut visited = BTreeSet::new();
                    'path: while let Some((b,end)) = work.pop() {
                        self.budget = self.budget.checked_sub(1)?;
                        if !visited.insert((b,end)) { continue; }
                        for op in self.f.blocks[b].insts[..end].iter().rev() {
                            self.budget = self.budget.checked_sub(1)?;
                            if matches!(op.op, Op::WriteReg(dst,_) if dst == *reg) {
                                pending.extend(&op.args);
                                continue 'path;
                            }
                            if MemoryContract::Normal.register_effect(&op.op) == RegisterEffect::Clobber {
                                self.payload_incomplete = true;
                                continue 'path;
                            }
                        }
                        // Entry is a predecessor even in a loop with a back edge.
                        if b == 0 { self.payload_incomplete = true; }
                        for &parent in &self.parents[b] {
                            let block = &self.f.blocks[parent];
                            if matches!(block.term, ir_core::ast::Term::Call { .. }) {
                                // A getter's result may carry a memory payload. Do
                                // not silently treat that call as a source-free write.
                                self.payload_incomplete = true;
                            } else { work.push((parent, block.insts.len())); }
                        }
                    }
                }
                Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::DeviceRead(..) | Op::WriteReg(..) | Op::WriteMem(_)
                | Op::Trap(_) | Op::Barrier(_) | Op::DeviceWrite(..) => {}
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. }
                | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) => pending.extend(&inst.args),
            }
        }
        Some(found)
    }
}

pub(crate) fn collect(row: &mut LocalFacts, f: &Function, ranges: &ValueAnalysis) {
    row.field_deps_truncated = row.param_fields_truncated;
    if !row.accesses.iter().any(|a| a.write) && !row.param_fields.iter().any(|a| a.write) { return; }
    let mut slice = Slice { f, ranges, defs: BTreeMap::new(), phis: BTreeMap::new(), parents: vec![Vec::new(); f.blocks.len()],
        reads: BTreeMap::new(), budget: 65_536, payload_incomplete: false };
    let mut writes = Vec::new();
    for r in (0..row.accesses.len() as u32).map(FieldRef::Global).chain((0..row.param_fields.len() as u32).map(FieldRef::Parameter)) {
        let Some((site, write, width, _)) = r.geometry(row) else { continue };
        if write { writes.push((r, site, width)); } else { slice.reads.entry(site).or_default().push(r); }
    }
    for (b, body) in f.blocks.iter().enumerate() {
        for (i, inst) in body.insts.iter().enumerate() {
            for result in &inst.results { slice.defs.insert(result.id, (b as u32,i as u32)); }
        }
        for edge in body.term.edges() {
            let to = edge.block.0 as usize;
            slice.parents[to].push(b);
            for (p, arg) in f.blocks[to].params.iter().zip(&edge.args) { slice.phis.entry(p.id).or_default().push(arg); }
        }
    }
    for (write,(block,i),width) in writes {
        let inst = &f.blocks[block as usize].insts[i as usize];
        let (Op::WriteMem(_), [_,value]) = (&inst.op, inst.args.as_slice()) else { continue };
        let Some(sources) = slice.sources(value) else { row.field_deps_truncated = true; break };
        row.field_payload_incomplete |= slice.payload_incomplete;
        let (mut effect, amount, base) = slice.classify(value, width);
        if sources.is_empty() && !matches!(effect, Mutation::Zero | Mutation::ConstWrite)
            || base.is_some_and(|site| sources.iter().any(|r| r.geometry(row).is_none_or(|g| g.0 != site)))
            || effect.affine() && sources.len() != 1 {
            effect = Mutation::Computed;
        }
        for read in sources.is_empty().then_some(None).into_iter().chain(sources.into_iter().map(Some)) {
            if row.field_deps.len() == MAX_FIELD_DEPS { row.field_deps_truncated = true; return; }
            row.field_deps.push(FieldDep { write, read, effect, amount: if effect == Mutation::Computed { 0 } else { amount } });
        }
    }
}
