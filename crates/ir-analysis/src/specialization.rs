//! Bounded demand planning and proof-only slicing of canonical analysis CFGs.
use crate::{
    extract::destination,
    frame::Frame,
    module::{self, AnalysisTimes, Scheme},
    timing::Timer,
    value::{self, ValueAnalysis},
};
use arch_common::Abi;
use ir_core::{ast::*, provenance::{Address, Provenance, Site}, verify::verify};
use ir_passes::ReadOnlyImage;
use std::{collections::{BTreeMap, BTreeSet, HashMap}, time::Duration};

const MAX_KEYS: usize = 24;
const MAX_CANDIDATES: usize = 4 * MAX_KEYS;
const MAX_BLOCKS: usize = 768;
const MAX_OPS: usize = 12_000;
const MAX_HELD_NODES: usize = 24_000;
const MAX_SOLVE_NODES: usize = 12_000;
const MAX_WITNESSES: usize = 128;

#[derive(Clone, Copy)]
pub(crate) struct RegisterContext<'a, 'image> {
    pub abi: &'a Abi<'a>,
    pub image: Option<&'a ReadOnlyImage<'image>>,
}

impl RegisterContext<'_, '_> {
    pub(crate) fn analyze(self, f: &Function, key: Option<Key>, frame: Option<&Frame>) -> Result<ValueAnalysis, String> {
        let entry = key.map(|Key(reg, width, value)| (reg, width, value));
        if let Some(frame) = frame {
            value::analyze_guarded_registers(f, self.image, self.abi, entry, frame)
        } else {
            value::analyze_registers(f, self.image, self.abi, entry)
        }
    }
}

/// One exact bitvector at the callee's external entry, not a path predicate that
/// can be reused at another call, or naming metadata that implies a parameter.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct Key(pub RegId, pub Width, pub u64);

impl Key {
    pub(crate) fn at(ranges: &ValueAnalysis, block: BlockId, reg: RegId) -> Option<Self> {
        let (width, bits) = ranges.register_constant(block, reg)?;
        Some(Self(reg, width, bits))
    }
}

#[derive(Default)]
pub(crate) struct Counts {
    pub built: usize,
    pub used: usize,
    pub fallback: usize,
    pub solver_nodes: usize,
    pub peak_held_nodes: usize,
    pub kernel_solve: Duration,
    pub witnesses: Vec<Applied>,
}

pub(crate) struct Applied {
    pub caller: Address,
    pub callee: Address,
    pub source: Address,
    pub key: Key,
}

impl Counts {
    pub(crate) fn witness(&mut self, caller: Address, callee: Address, source: Option<Address>, key: Key) {
        if self.witnesses.len() < MAX_WITNESSES && let Some(source) = source {
            self.witnesses.push(Applied { caller, callee, source, key });
        }
    }
}

// Schedule at most the first 16 ABI argument lanes. Dependency information
// here is deliberately only a scheduling hint: no variant is ever selected by
// these masks. In particular a forwarded key may be transformed or clobbered.
type Mask = u16;
fn lane(abi: &Abi<'_>, reg: RegId) -> Mask {
    abi.args.iter().take(Mask::BITS as usize).position(|&r| r == reg).map_or(0, |i| 1 << i)
}

struct Call {
    target: Address,
    constants: Vec<Key>,
    forwarded: [Mask; Mask::BITS as usize],
}

#[derive(Default)]
pub(crate) struct Catalog {
    branches: Mask,
    eligible: bool,
    calls: Vec<Call>,
}

impl Catalog {
    pub(crate) fn inspect(f: &Function, context: RegisterContext<'_, '_>) -> Self {
        let mut out = Self::default();
        if f.blocks.len() > MAX_BLOCKS
            || f.blocks.iter().map(|b| b.insts.len()).sum::<usize>() > MAX_OPS
        {
            return out;
        }
        let mut sites: Vec<_> = f.blocks.iter().enumerate()
            .filter_map(|(i, b)| Some((i, destination(&b.term)?))).collect();
        if sites.is_empty() && !f.blocks.iter().any(|b| matches!(b.term, Term::BranchIf { .. })) {
            return out;
        }
        if verify(f).is_err() {
            return out;
        }
        // Canonical IR normally flushes a direct site's dirty versions as final
        // writes. The full value analysis is needed for SSA expressions, joins,
        // implicit unmodified registers, and guard-refined versions.
        let ranges = (!sites.is_empty()).then(|| value::analyze_registers(f, context.image, context.abi, None).ok()).flatten();
        let abi = context.abi;
        let mut defs = HashMap::<ValueId, Mask>::new();
        let mut regs = HashMap::<RegId, Mask>::new();
        let deps = |defs: &HashMap<ValueId, Mask>, arg: &Operand| match arg {
            Operand::Imm(_) => 0,
            Operand::Value(id) => defs.get(id).copied().unwrap_or_default(),
        };
        let add = |value: &mut Mask, bits: Mask| {
            let appended = bits & !*value != 0;
            *value |= bits;
            appended
        };
        // A bounded may-depend sweep recognizes selectors through copies,
        // arithmetic, table addressing and callee-saved spills across calls.
        // It intentionally does not try to prove identity forwarding here.
        for _ in 0..4 {
            let mut changed = false;
            for block in &f.blocks {
                for inst in &block.insts {
                    let mut bits = inst.args.iter().fold(0, |bits, arg| bits | deps(&defs, arg));
                    if let Op::ReadReg(reg, _) = inst.op {
                        bits |= lane(abi, reg) | regs.get(&reg).copied().unwrap_or_default();
                    }
                    if bits == 0 { continue; }
                    if let Op::WriteReg(reg, _) = inst.op {
                        changed |= add(regs.entry(reg).or_default(), bits);
                    }
                    for result in &inst.results {
                        changed |= add(defs.entry(result.id).or_default(), bits);
                    }
                }
                for edge in block.term.edges() {
                    for (param, arg) in f.blocks[edge.block.0 as usize].params.iter().zip(&edge.args) {
                        let bits = deps(&defs, arg);
                        if bits != 0 { changed |= add(defs.entry(param.id).or_default(), bits); }
                    }
                }
            }
            if !changed { break; }
        }
        out.eligible = true;
        for block in &f.blocks {
            if let Term::BranchIf { cond, .. } = &block.term {
                out.branches |= deps(&defs, cond);
            }
        }
        out.calls = sites.drain(..).map(|(i, target)| {
            let mut forwarded = [0; Mask::BITS as usize];
            let mut constants = Vec::new();
            for (j, &reg) in abi.args.iter().take(Mask::BITS as usize).enumerate() {
                if let Some(key) = ranges.as_ref().and_then(|r| Key::at(r, BlockId(i as u32), reg)) {
                    constants.push(key);
                } else {
                    forwarded[j] = f.blocks[i].insts.iter().rev().find_map(|inst| {
                        if matches!(inst.op, Op::WriteReg(r, _) if r == reg) {
                            Some(deps(&defs, &inst.args[0]))
                        } else {
                            (ir_core::MemoryContract::Normal.register_effect(&inst.op)
                                == ir_core::memory::RegisterEffect::Clobber).then_some(0)
                        }
                    }).unwrap_or_else(|| lane(abi, reg) | regs.get(&reg).copied().unwrap_or_default());
                }
            }
            Call { target, constants, forwarded }
        }).collect();
        out
    }
}

#[derive(Default)]
pub(crate) struct Demand {
    interested: Mask,
    counts: BTreeMap<Key, usize>,
}

impl Demand {
    pub(crate) fn candidate(&self) -> bool { self.interested != 0 }

    pub(crate) fn requested(&self) -> bool { !self.counts.is_empty() }

    pub(crate) fn keys(&self) -> impl Iterator<Item = Key> {
        let mut keys: Vec<_> = self.counts.iter().map(|(&key, &n)| (std::cmp::Reverse(n), key)).collect();
        keys.sort_unstable();
        keys.into_iter().take(MAX_KEYS).map(|(_, key)| key)
    }

    fn record(&mut self, abi: &Abi<'_>, key: Key, weight: usize) {
        if self.interested & lane(abi, key.0) != 0
            && (self.counts.len() < MAX_CANDIDATES || self.counts.contains_key(&key))
        {
            let count = self.counts.entry(key).or_default();
            *count = count.saturating_add(weight);
        }
    }
}

pub(crate) fn plan(
    catalog: impl Iterator<Item = Option<Catalog>>,
    addresses: &BTreeMap<Address, usize>,
    components: &[Vec<usize>],
    component: &[usize],
    abi: &Abi<'_>,
) -> Vec<Demand> {
    let catalog: Vec<_> = catalog.collect();
    let mut demands: Vec<_> = (0..catalog.len()).map(|_| Demand::default()).collect();
    for (id, &i) in components.iter().enumerate().flat_map(|(id, m)| m.iter().map(move |i| (id, i))) {
        let Some(item) = &catalog[i] else { continue };
        if !item.eligible { continue; }
        let mut interested = item.branches;
        for call in &item.calls {
            let Some(&j) = addresses.get(&call.target) else { continue };
            if component[j] == id { continue; }
            for (bit, &from) in call.forwarded.iter().enumerate() {
                if demands[j].interested & (1 << bit) != 0 { interested |= from; }
            }
        }
        demands[i].interested = interested;
    }
    for (i, item) in catalog.iter().enumerate() {
        let Some(item) = item else { continue };
        for call in &item.calls {
            let Some(&j) = addresses.get(&call.target) else { continue };
            if component[i] == component[j] { continue; }
            for &key in &call.constants { demands[j].record(abi, key, 1); }
        }
    }
    // Request keys for forwarded constants before the child SCC is solved.
    // At most a caller's own admitted keys can seed this bounded search.
    for (id, &i) in components.iter().enumerate().rev().flat_map(|(id, m)| m.iter().map(move |i| (id, i))) {
        let Some(item) = &catalog[i] else { continue };
        let keys: Vec<_> = demands[i].keys().map(|key| (key, demands[i].counts[&key])).collect();
        if keys.is_empty() { continue; }
        for call in &item.calls {
            let Some(&j) = addresses.get(&call.target) else { continue };
            if component[j] == id || !demands[j].candidate() { continue; }
            for &(Key(reg, width, bits), weight) in &keys {
                for (n, &source) in call.forwarded.iter().enumerate().take(abi.args.len()) {
                    if source & lane(abi, reg) != 0 {
                        demands[j].record(abi, Key(abi.args[n], width, bits), weight);
                    }
                }
            }
        }
    }
    demands
}

pub(crate) struct Slice {
    pub function: Function,
    pub provenance: Provenance,
    pub canonical_blocks: Vec<BlockId>,
}

/// Same operations/SSA names as canonical L1, with only proven-impossible CFG
/// edges removed. No branch targets are decoded or inferred by this operation.
pub(crate) fn slice(f: &Function, values: &ValueAnalysis, source: &Provenance) -> Option<Slice> {
    let mut mapped = vec![None; f.blocks.len()];
    let mut reachable = vec![[false; 2]; f.blocks.len()];
    let mut pending = vec![0];
    mapped[0] = Some(BlockId(0));
    for n in 0..f.blocks.len() {
        let Some(&i) = pending.get(n) else { break; };
        let id = BlockId(i as u32);
        if !values.reachable(id) { return None; }
        for (k, edge) in f.blocks[i].term.edges().enumerate() {
            if !values.reachable_edge(f, id, k) { continue; }
            reachable[i][k] = true;
            let to = edge.block.0 as usize;
            if mapped[to].is_none() {
                mapped[to] = Some(BlockId(pending.len() as u32));
                pending.push(to);
            }
        }
    }
    let mut blocks = Vec::with_capacity(pending.len());
    for &i in &pending {
        let mut b = f.blocks[i].clone();
        if let Term::BranchIf { yes, no, .. } = &b.term {
            b.term = match reachable[i] {
                [true, false] => Term::Jump(yes.clone()),
                [false, true] => Term::Jump(no.clone()),
                [false, false] => return None,
                [true, true] => b.term,
            };
        }
        for edge in b.term.edges_mut() { edge.block = mapped[edge.block.0 as usize]?; }
        blocks.push(b);
    }
    let provenance = source.iter().filter_map(|(&site, bundle)| {
        let site = match site {
            Site::Term(block) => Site::Term((*mapped.get(block.0 as usize)?)?),
            Site::Inst(block, i) => {
                let old = block.0 as usize;
                f.blocks.get(old)?.insts.get(i)?;
                Site::Inst(mapped[old]?, i)
            }
        };
        Some((site, bundle.clone()))
    }).collect();
    let function = Function { name: f.name.clone(), params: f.params.clone(), returns: f.returns.clone(), blocks };
    let canonical_blocks = pending.into_iter().map(|i| BlockId(i as u32)).collect();
    Some(Slice { function, provenance, canonical_blocks })
}

pub(crate) fn discriminates(f: &Function, base: &ValueAnalysis, guarded: &ValueAnalysis) -> bool {
    f.blocks.iter().enumerate().any(|(i, block)| {
        let id = BlockId(i as u32);
        matches!(block.term, Term::BranchIf { .. }) && guarded.reachable(id)
            && (0..2).any(|k| base.reachable_edge(f, id, k) && !guarded.reachable_edge(f, id, k))
    })
}

pub(crate) struct Build<'a, 'image> {
    pub addr: Address,
    pub function: &'a Function,
    pub source: &'a Provenance,
    pub context: RegisterContext<'a, 'image>,
    pub frame: &'a Frame,
    pub private_stack_values: bool,
    pub demand: &'a Demand,
    pub imports: &'a BTreeMap<Address, Scheme>,
}

/// Build only against already retained child schemes. Variants are attached to
/// their generic scheme so the regular cross-region use count releases both.
pub(crate) fn build(
    Build { addr, function: f, source, context, frame, private_stack_values, demand, imports }: Build<'_, '_>,
    export: &mut Scheme,
    times: &mut AnalysisTimes,
    counts: &mut Counts,
    held: &mut usize,
) {
    export.mark_candidate(demand.candidate());
    if !demand.requested() {
        return;
    }
    let stack = private_stack_values.then_some(frame);
    let wanted = BTreeSet::from([addr]);
    let base = {
        let _timer = Timer::new(Some(&mut times.functions.entry(addr).or_default().abstract_analysis));
        context.analyze(f, None, stack)
    };
    let Ok(base) = base else { return };
    for key in demand.keys() {
        let limit = MAX_SOLVE_NODES.min(MAX_HELD_NODES - *held);
        if limit == 0 { break; }
        let slice = {
            let _timer = Timer::new(Some(&mut times.functions.entry(addr).or_default().abstract_analysis));
            if f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op,
                Op::ReadReg(reg, width) | Op::WriteReg(reg, width) if reg == key.0 && width != key.1))
            {
                continue;
            }
            let Ok(values) = context.analyze(f, Some(key), stack) else { continue };
            if !discriminates(f, &base, &values) && !f.blocks.iter().enumerate().any(|(i, b)| {
                let id = BlockId(i as u32);
                destination(&b.term).and_then(|a| imports.get(&a))
                    .is_some_and(|s| s.applies(&values, id) && !s.applies(&base, id))
            }) {
                continue;
            }
            let Some(slice) = slice(f, &values, source) else { continue };
            // Intra-SCC calls have no independently solved scheme. A guard may
            // specialize a generic SCC member only by ruling out all such calls.
            if slice.function.blocks.iter().any(|block|
                destination(&block.term).is_some_and(|target| !imports.contains_key(&target)))
            {
                continue;
            }
            slice
        };
        let fs = BTreeMap::from([(addr, slice.function)]);
        let provenance = BTreeMap::from([(addr, slice.provenance)]);
        let mut variants = BTreeMap::new();
        let (used, fallback) = (counts.used, counts.fallback);
        let kernel_before = times.kernel_solve;
        let result = module::analyze_region(&fs, context.abi, limit, &provenance, context.image,
            module::Region {
                imports, wanted: &wanted, exports: &mut variants, times, frame_contract: frame.contract(),
                guard: Some(export.guard(key, &slice.canonical_blocks, private_stack_values)), counts,
            });
        counts.kernel_solve += times.kernel_solve - kernel_before;
        if result.is_ok() && let Some(scheme) = variants.remove(&addr) {
            *held += export.install(key, scheme);
            counts.built += 1;
            counts.peak_held_nodes = counts.peak_held_nodes.max(*held);
        } else {
            // Failed variants didn't publish any call decisions. Actual solver
            // work, including failed attempts, stays in the timing/node totals.
            counts.used = used;
            counts.fallback = fallback;
        }
    }
}

#[cfg(test)]
mod tests;
