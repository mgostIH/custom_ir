//! Sparse certificates emitted by the L1 walks, independently of display
//! evidence. Bind a whole path to its consumer, including absent barriers.
use super::*;
mod coordinates;
pub use coordinates::*;
use crate::{CodePtrConditions, Completeness, FreshStore, IndirectRecord};

fn seal(value: impl Serialize) -> [u8;32] {
    let mut sha = crate::session::sha256::Sha256::new();
    serde_json::to_writer(&mut sha, &value).expect("serializable ownership proof");
    sha.finish()
}

/// A dispatch on a different receiver can still consume the protected
/// object in another lane. Require an independent resolution for every
/// observed target and follow that lane through every body. Never borrow
/// the protected table or credit a delta from an alternative receiver.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoundMethod {
    pub source: Pc,
    pub target: Pc,
    pub table: u64,
    pub offset: i64,
    pub receiver: i64,
    writer: (Pc, u32, usize, Pc),
    pub conditions: CodePtrConditions,
}

impl BoundMethod {
    pub(crate) fn from_site(s: &IndirectRecord) -> Option<Vec<Self>> {
        if s.targets.is_empty() || s.targets.len() > s.evidence.writers.len() { return None; }
        s.targets.iter().map(|&target| Self::witness(s, target)).collect()
    }

    fn witness(s: &IndirectRecord, target: Pc) -> Option<Self> {
        let slot = s.evidence.slot?;
        let w = s.evidence.writers.iter().find(|w| w.target == target)?;
        if s.completeness == Completeness::Open || w.parameter.is_some() || w.stride != 0 || w.count != Some(1)
            || s.evidence.writer_accounting.is_some() || !s.evidence.linked_exports.is_empty()
            || s.evidence.vptr_immutable_post_ctor.is_some() || s.evidence.fresh.is_some() { return None; }
        Some(Self { source: s.source?, target, table: w.base.checked_add_signed(slot.offset.checked_neg()?)?,
            offset: slot.offset, receiver: slot.vptr?, writer: (w.function, w.block, w.instruction, w.source?),
            conditions: s.evidence.conditions })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all="snake_case", deny_unknown_fields)]
pub enum CounterValue { Constant(u64), Adjust(i8, Option<u32>) }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CounterStore {
    pub block: u32,
    pub instruction: usize,
    pub source: Pc,
    pub bits: u16,
    pub value: CounterValue,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all="snake_case", deny_unknown_fields)]
pub enum VptrCall {
    Return { owner: Pc, exit: u32, block: u32, source: Pc, target: Pc, tail: bool },
    Initialize { owner: Pc, block: u32, source: Pc, target: Pc, tail: bool },
    Direct { owner: Pc, block: u32, source: Pc, target: Pc, tail: bool, receiver: Option<i64>, table: Option<u64> },
    Virtual { owner: Pc, block: u32, source: Pc, target: Pc, table: u64, slot: u16 },
    Member { target: Pc, table: u64, slot: u16, reserved: [Pc;2] },
    Guard { owner: Pc, block: u32, instruction: usize, source: Pc, retire: u32, relative: i64, bits: u16 },
    Counter { owner: Pc, store: CounterStore, relative: i64, offset: i64, bits: u16 },
    Bound { owner: Pc, block: u32, method: BoundMethod },
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct VptrTrace(Vec<VptrCall>);

impl VptrTrace {
    pub fn direct(owner: Pc, ((block, source), target): ((u32, Pc), Pc)) -> Self {
        Self(vec![VptrCall::Direct { owner, block, source, target, tail: false, receiver: Some(0), table: None }])
    }

    pub(crate) fn push(&mut self, step: VptrCall) -> Option<()> {
        if !self.0.contains(&step) {
            if self.0.len() >= 128 { return None; }
            self.0.push(step);
        }
        Some(())
    }

    pub(crate) fn dependencies(&self, mut add: impl FnMut(Pc)) {
        for &step in &self.0 {
            match step {
                VptrCall::Return { owner, target, .. } | VptrCall::Direct { owner, target, .. }
                | VptrCall::Initialize { owner, target, .. }
                | VptrCall::Virtual { owner, target, .. } => { add(owner); add(target); }
                VptrCall::Guard { owner, .. } | VptrCall::Counter { owner, .. } => add(owner),
                VptrCall::Bound { owner, method, .. } => { add(owner); add(method.target); add(method.writer.0); }
                VptrCall::Member { target, reserved, .. } => { add(target); reserved.into_iter().for_each(&mut add); }
            }
        }
    }

    pub(crate) fn has_direct(&self, caller: Pc, id: u32, pc: Pc, callee: Pc) -> bool {
        self.0.iter().any(|&s| matches!(s, VptrCall::Direct { owner, block, source, target, tail:false, .. }
            if (owner,block,source,target) == (caller,id,pc,callee)))
    }

    pub(crate) fn required_slots(&self, required: &mut crate::RequiredSlots) {
        for &s in &self.0 {
            match s {
                VptrCall::Member { target,table,slot,reserved } => {
                    required.words.insert((target,table,slot));
                    for (i,t) in reserved.into_iter().enumerate() { required.words.insert((t,table,i as u16)); }
                }
                VptrCall::Virtual { target,table,slot,.. } => {
                    required.words.insert((target,table,slot));
                    required.complete.insert(target);
                }
                VptrCall::Direct { target,.. } | VptrCall::Initialize { target,.. } => { required.complete.insert(target); }
                VptrCall::Bound { method,.. } => { required.complete.insert(method.target); }
                VptrCall::Return { .. } | VptrCall::Guard { .. } | VptrCall::Counter { .. } => {}
            }
        }
    }

    pub(crate) fn virtual_targets(&self, id: u32) -> impl Iterator<Item = (Pc,Pc)> + '_ {
        self.0.iter().filter_map(move |&s| {
            let VptrCall::Virtual { owner,block,target,.. } = s else { return None };
            (block == id).then_some((owner,target))
        })
    }

    pub(crate) fn counters(&self) -> impl Iterator<Item = (Pc, CounterStore)> + '_ {
        self.0.iter().filter_map(|&step| if let VptrCall::Counter { owner, store, .. } = step { Some((owner,store)) } else { None })
    }

    fn valid<'a>(&self, lookup: &impl Fn(Pc) -> Option<&'a FunctionSummary>) -> bool {
        let eligible = |target, table: Option<u64>| lookup(target).is_some_and(|row| {
            let member = table.and_then(|t| self.0.iter().find_map(|&s| {
                let VptrCall::Member { target:pc,table,slot,reserved } = s else { return None };
                (pc == target && table == t).then_some((table,slot,reserved))
            }));
            row.method_eligible(member)
        });
        self.0.len() <= 128 && self.0.iter().all(|&step| match step {
            VptrCall::Return { owner, block, source, target, tail, exit } => lookup(owner).is_some_and(|row|
                row.failure.is_none() && !row.unmodeled_here && !row.declared_here && !row.proved_receipt_here
                && row.effects_mode.is_none() && row.returns_mode.is_none() && exit < row.blocks
                && tail == (exit == block) && row.bound_call(block, source, target, tail)),
            VptrCall::Initialize { owner,block,source,target,tail } => lookup(owner).is_some_and(|row|
                row.immutable_constructor() && row.bound_call(block,source,target,tail))
                && lookup(target).is_some_and(FunctionSummary::immutable_constructor),
            VptrCall::Direct { owner, block, source, target, tail, receiver, table } =>
                (table.is_none() || receiver == Some(0)) && eligible(target,table)
                    && lookup(owner).is_some_and(|row| row.bound_call(block,source,target,tail)),
            VptrCall::Virtual { owner, block, source, target, table, slot } => slot >= 2 && lookup(owner).is_some_and(|row|
                row.indirect_sites.iter().flatten().any(|s| s.block == Some(block) && s.source == Some(source)))
                && eligible(target,Some(table)) && lookup(target).is_some_and(|row| row.method_slots.contains(&(table, slot))),
            VptrCall::Member { target, table, slot, reserved } => lookup(target).is_some_and(|r|
                r.method_eligible(Some((table,slot,reserved))))
                && reserved.iter().enumerate().all(|(i,&t)| t != target && lookup(t).is_some_and(|r|
                    r.failure.is_none() && r.method_slots.contains(&(table,i as u16)))),
            VptrCall::Bound { owner, block, method } => eligible(method.target,Some(method.table))
                && lookup(owner).is_some_and(|r| r.indirect_sites.iter().flatten().any(|s|
                    s.block == Some(block) && s.targets.contains(&method.target) && BoundMethod::witness(s, method.target) == Some(method)
                    && s.targets.iter().all(|&target| BoundMethod::witness(s, target).is_some_and(|candidate|
                        self.0.contains(&VptrCall::Bound { owner, block, method: candidate }))))),
            VptrCall::Guard { owner, block, instruction, source, retire, bits, relative } => {
                let store = CounterStore { block, instruction, source, bits, value: CounterValue::Adjust(-1, Some(retire)) };
                self.0.contains(&VptrCall::Counter { owner, store, relative, offset: 0, bits })
            }
            VptrCall::Counter { owner, store, offset, bits, .. } => matches!(bits, 8 | 16 | 32 | 64)
                && lookup(owner).is_some_and(|r| r.failure.is_none() && r.counter_stores.binary_search(&store).is_ok())
                && match store.value {
                    CounterValue::Constant(_) => offset <= 0 && offset >= (i64::from(bits) - i64::from(store.bits)) / 8,
                    CounterValue::Adjust(..) => offset == 0 && store.bits == bits,
                },
        })
    }

    fn derives(&self, owner: Pc, writer: Pc) -> bool {
        // None marks an active node. Shared subgraphs are evaluated once;
        // a back edge cannot certify its own derivation.
        fn height(trace: &VptrTrace, owner: Pc, writer: Pc, seen: &mut std::collections::BTreeMap<Pc,Option<usize>>) -> Option<usize> {
            if owner == writer { return Some(0); }
            if let Some(h) = seen.get(&owner) { return *h; }
            seen.insert(owner,None);
            let mut depth = 0;
            for &step in &trace.0 {
                if let VptrCall::Return { owner: caller,target,.. } = step && caller == owner {
                    depth = depth.max(1 + height(trace,target,writer,seen)?);
                }
            }
            if !(1..=5).contains(&depth) { return None; }
            seen.insert(owner,Some(depth));
            Some(depth)
        }
        self.0.len() <= 128 && height(self,owner,writer,&mut Default::default()).is_some()
    }
}

impl FunctionSummary {
    // Tail witnesses are facts of their owner, independent of where the
    // reader's RTTI came from (or whether the consumer is a callback).
    pub(crate) fn record_returning_tails(&mut self, body: &ir_analysis::codeptr::flow::Body) {
        self.returning_tails.extend(body.direct_tails.iter().filter_map(|&id| {
            let b = &body.blocks[id.0 as usize];
            Some((id.0,b.call_source?.into(),b.callee?.into()))
        }));
    }

    fn bound_call(&self, block: u32, source: Pc, target: Pc, tail: bool) -> bool {
        self.failure.is_none() && block < self.blocks && source.0 == self.entry.0 && if tail {
            self.returning_tails.contains(&(block, source, target))
        } else { self.has_call(block, target, Some(source)) }
    }

    pub(crate) fn proof_dependencies(&self, mut add: impl FnMut(Pc)) {
        for check in &self.vptr_checks { check.trace.dependencies(&mut add); }
        if let Some(check) = &self.factory_check { check.trace.dependencies(&mut add); add(check.stamp.writer); }
        for check in &self.callback_checks { check.dependencies(&mut add); }
        if let Some(proof) = &self.confined_return { for stamp in &proof.stamps { add(stamp.writer); } }
    }

    pub(crate) fn validate_proof_inventory(&self, header: &Header) -> Result<(),String> {
        if !self.callback_bindings.is_empty() || !self.callback_actuals.is_empty() {
            let (_,abi) = crate::query::register_model(header).ok_or("missing callback ABI")?;
            if !self.callback_bindings.is_sorted_by(|a,b| a < b) || self.callback_bindings.iter().any(|b| !b.valid(self,abi))
                || self.callback_actuals.iter().any(|a| !abi.args.iter().any(|r| r.0 == a.formal)
                    || matches!(a.payload, Payload::Formal(reg) if !abi.args.iter().any(|r| r.0 == reg))) {
                return Err("invalid callback binding".into());
            }
        }
        let key = |a: &Actual| (a.caller,a.block,a.source,a.callee,a.tail,a.formal);
        if !self.callback_actuals.is_sorted_by(|a,b| key(a) < key(b) && a < b) || self.callback_actuals.iter().any(|arg|
            arg.caller != self.entry || !self.bound_call(arg.block,arg.source,arg.callee,arg.tail)) {
            return Err("unbound callback argument".into());
        }
        if !self.counter_stores.is_sorted_by(|a,b| (a.block,a.instruction) < (b.block,b.instruction)) || self.counter_stores.iter().any(|s|
            s.source.0 != self.entry.0 || s.block >= self.blocks || s.instruction >= self.ops as usize
            || !matches!(s.bits, 8 | 16 | 32 | 64) || matches!(s.value, CounterValue::Adjust(d,_) if !matches!(d, -1 | 1))
            || matches!(s.value, CounterValue::Constant(v) if s.bits < 64 && v >= 1u64 << s.bits)
            || matches!(s.value, CounterValue::Adjust(_,Some(z)) if z == s.block || z >= self.blocks)) {
            return Err("invalid counter operation".into());
        }
        Ok(())
    }

    pub(crate) fn validate_proofs<'a>(&self, header: &Header, lookup: &impl Fn(Pc) -> Option<&'a FunctionSummary>) -> Result<(), String> {
        if let Some(check) = &self.factory_check {
            let (_,abi) = crate::query::register_model(header).ok_or("missing factory ABI")?;
            if !check.valid(self.entry,check.stamp,abi,lookup) { return Err("invalid factory derivation".into()); }
        }
        let mut vptr = self.vptr_checks.iter();
        let mut callbacks = self.callback_checks.iter();
        for site in self.indirect_sites.iter().flatten() {
            if (site.evidence.vptr_immutable_post_ctor.is_some() || site.evidence.linked_exports.iter().any(|l| l.vptr_immutable_post_ctor))
                && !vptr.next().is_some_and(|c| c.matches(self, site, lookup)) {
                return Err(format!("missing immutable receiver proof in {}", self.entry));
            }
            if site.observed_callback() && !callbacks.next().is_some_and(|c| c.matches(header, self, site, lookup)) {
                return Err(format!("missing callback derivation in {}", self.entry));
            }
        }
        if vptr.next().is_some() || callbacks.next().is_some() { return Err("unbound ownership proof".into()); }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FactoryCheck {
    pub stamp: Stamp,
    pub store: FreshStore,
    pub trace: VptrTrace,
    digest: [u8;32],
}

impl FactoryCheck {
    pub(crate) fn new(entry: Pc, stamp: Stamp, block: u32, instruction: usize, trace: VptrTrace) -> Self {
        let store = FreshStore { block, instruction, source: stamp.store, table: stamp.table, receiver_offset: stamp.offset };
        Self { stamp, store, digest: seal((entry, stamp, store, &trace)), trace }
    }

    pub(crate) fn valid<'a>(&self, owner: Pc, stamp: Stamp, abi: &arch_common::Abi<'_>, lookup: impl Fn(Pc) -> Option<&'a FunctionSummary>) -> bool {
        self.stamp == stamp && owner != stamp.writer && self.trace.derives(owner, stamp.writer) && self.trace.valid(&lookup)
            && self.digest == seal((owner, stamp, self.store, &self.trace)) && abi.results.first().is_some_and(|r| r.0 == stamp.register)
            && lookup(stamp.writer).is_some_and(|row| row.immutable_constructor() && row.receiver_stores.contains(&self.store)
                && row.receiver_stamps.iter().any(|w| !w.returned && abi.args.first().is_some_and(|r| w.register == r.0)
                    && w.writer == stamp.writer && w.store == stamp.store && w.table == stamp.table && w.offset == stamp.offset
                    && (!w.stack_frame || stamp.stack_frame)))
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VptrCheck {
    call: (u32, Pc),
    pub(crate) trace: VptrTrace,
    digest: [u8;32],
}

impl VptrCheck {
    pub fn new(owner: Pc, site: &IndirectRecord, call: (u32,Pc), trace: VptrTrace) -> Self {
        let e = &site.evidence;
        let digest = seal((owner, site.block, site.source, site.kind, &site.targets, e.slot, e.conditions,
            e.vptr_immutable_post_ctor, &e.linked_exports, &e.writers, call, &trace));
        Self { call, trace, digest }
    }

    fn matches<'a>(&self, row: &FunctionSummary, site: &IndirectRecord, lookup: &impl Fn(Pc) -> Option<&'a FunctionSummary>) -> bool {
        let e = &site.evidence;
        let digest = seal((row.entry, site.block, site.source, site.kind, &site.targets, e.slot, e.conditions,
            e.vptr_immutable_post_ctor, &e.linked_exports, &e.writers, self.call, &self.trace));
        self.digest == digest && self.trace.valid(lookup) && match (e.vptr_immutable_post_ctor, e.linked_exports.as_slice()) {
            (Some(p), []) => p.origin_call == self.call && p.factory.is_none_or(|f| f != p.installation.writer
                && self.trace.derives(f, p.installation.writer))
                && p.barrier.is_none_or(|((block, source), target)| self.trace.has_direct(row.entry,block,source,target)),
            (None, [link]) => row.bound_call(self.call.0, self.call.1, link.binding, false) && site.block != Some(self.call.0),
            _ => false,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all="snake_case", deny_unknown_fields)]
pub enum Payload { Constant(u64), Formal(u16) }

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Actual {
    pub caller: Pc, pub block: u32, pub source: Pc, pub callee: Pc, pub formal: u16, pub payload: Payload,
    pub conditions: CodePtrConditions,
    #[serde(default, skip_serializing_if="std::ops::Not::not")]
    pub tail: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallbackCheck {
    pub basis: CallbackBasis,
    pub coverage: WriterCoverage,
    block: Option<u32>,
    source: Option<Pc>,
    pub actuals: Vec<Actual>,
    digest: [u8;32],
}

impl IndirectRecord {
    pub(crate) fn observed_callback(&self) -> bool {
        self.reason.as_deref() == Some("callback_forwarded_by_known_callers")
            || self.evidence.writer_accounting.is_some_and(|a| a.coverage == WriterCoverage::OpaqueOrExternal)
    }
}

impl CallbackCheck {
    fn seal(owner: Pc, site: &IndirectRecord, basis: &CallbackBasis, actuals: &[Actual]) -> [u8;32] {
        seal((owner, site.block, site.source, site.kind, site.origin, &site.targets, site.evidence.conditions,
            &site.evidence.writers, site.evidence.writer_accounting, basis, actuals))
    }

    pub(crate) fn new(owner: Pc, site: &IndirectRecord, basis: CallbackBasis, actuals: Vec<Actual>) -> Self {
        let digest = Self::seal(owner, site, &basis, &actuals);
        Self { basis, block:site.block, source:site.source, coverage: WriterCoverage::OpaqueOrExternal, digest, actuals }
    }

    fn matches<'a>(&self, header: &Header, owner: &FunctionSummary, site: &IndirectRecord,
        lookup: &impl Fn(Pc) -> Option<&'a FunctionSummary>) -> bool {
        let Some((_, abi)) = crate::query::register_model(header) else { return false };
        let param = |r| abi.args.iter().any(|reg| reg.0 == r);
        if self.digest != Self::seal(owner.entry, site, &self.basis, &self.actuals) || self.actuals.len() > 128
            || self.coverage != WriterCoverage::OpaqueOrExternal
            || self.block != site.block || self.source != site.source
            || site.completeness != crate::Completeness::Corroborated || !(1..=16).contains(&site.targets.len())
            || self.actuals.iter().any(|a| !param(a.formal) || lookup(a.caller).is_none_or(|r|
                !r.bound_call(a.block, a.source, a.callee, a.tail) || r.callback_actuals.binary_search(a).is_err())
                || matches!(a.payload, Payload::Formal(r) if !param(r))) { return false; }
        let decode = |raw| (abi.code_pointer)(raw).map(Pc::from);
        match self.basis {
            CallbackBasis::Forwarded(reg) => {
                if !param(reg) || site.origin != crate::SiteOrigin::Param || site.evidence.writer_accounting.is_some()
                    || !site.evidence.writers.is_empty() { return false; }
                let mut pending = vec![(owner.entry,reg)];
                let mut seen = std::collections::BTreeSet::new();
                let mut targets = std::collections::BTreeSet::new();
                while let Some(key) = pending.pop() {
                    if !seen.insert(key) { continue; }
                    for arg in self.actuals.iter().filter(|a| (a.callee,a.formal) == key) {
                        match arg.payload {
                            Payload::Formal(r) => pending.push((arg.caller,r)),
                            Payload::Constant(v) => { if let Some(t) = decode(v) { targets.insert(t); } },
                        }
                    }
                }
                targets.iter().eq(&site.targets)
            }
            CallbackBasis::Grounded { .. } | CallbackBasis::Layout { .. } | CallbackBasis::StackArgument { .. }
            | CallbackBasis::Shape { .. } => self.coordinates_match(owner,site,abi,lookup),
        }
    }
}
