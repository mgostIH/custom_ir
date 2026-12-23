//! Sparse certificates emitted by the L1 walks, independently of display
//! evidence. Bind a whole path to its consumer, including absent barriers.
use super::*;
mod coordinates;
pub use coordinates::*;
use crate::{CodePtrConditions, IndirectRecord};

fn seal(value: impl Serialize) -> [u8;32] {
    let mut sha = arch_common::sha256::Sha256::new();
    serde_json::to_writer(&mut sha, &value).expect("serializable ownership proof");
    sha.finish()
}

impl PublishedSummary {
    // Tail witnesses are facts of their owner, independent of where the
    // reader's RTTI came from (or whether the consumer is a callback).
    pub(crate) fn record_returning_tails(&mut self, body: &ir_analysis::codeptr::flow::Body) {
        self.joined_mut().returning_tails.extend(body.direct_tails.iter().filter_map(|&id| {
            let b = &body.blocks[id.0 as usize];
            Some((id.0,b.call_source?.into(),b.callee?.into()))
        }));
    }

    fn bound_call(&self, block: u32, source: Pc, target: Pc, tail: bool) -> bool {
        self.failure().is_none() && block < self.blocks && source.0 == self.entry.0 && if tail {
            self.joined().returning_tails.contains(&(block, source, target))
        } else { self.has_call(block, target, Some(source)) }
    }

    pub(crate) fn proof_dependencies(&self, mut add: impl FnMut(Pc)) {
        if let Some(p) = &self.joined().installed_return {
            for a in &p.origin.chain { add(a.owner); }
            for w in &p.stamps { add(w.writer); }
        }
        for site in self.joined().indirect_sites.iter().flatten() {
            if let Some(load) = &site.evidence.installed {
                if site.evidence.linked_exports.is_empty() {
                    add(load.binding);
                    for target in &site.targets { add(*target); }
                }
                for call in load.live_crossings() {
                    if let crate::LiveCall::Virtual {target,..} = *call { add(target); }
                }
                for call in load.captured_crossings() {
                    match *call {
                        crate::CapturedCrossing::Direct { target, .. } => add(target),
                        crate::CapturedCrossing::LinkedImport { .. } => {}
                    }
                }
                if let crate::InstalledMode::CapturedTarget { path, .. } = &load.evidence
                    && let Some(load_pos) = path.iter().position(|&b| b == load.load.0)
                    && let Some(pre) = path.get(load_pos + 1..path.len().saturating_sub(1))
                {
                    for &(block, target, _) in &self.call_facts().direct {
                        if pre.contains(&block) {
                            add(target);
                        }
                    }
                }
            }
            for w in &site.evidence.secondary_rtti {
                add(w.constructor);
                add(w.target);
            }
        }
        for check in &self.joined().callback_checks { check.dependencies(&mut add); }
        if let Some(proof) = &self.joined().confined_return { for stamp in &proof.stamps { add(stamp.writer); } }
    }

    pub(crate) fn validate_proof_inventory(&self, header: &Header) -> Result<(),String> {
        if !self.joined().callback_bindings.is_empty() || !self.joined().callback_actuals.is_empty() {
            let (_,abi) = crate::query::register_model(header).ok_or("missing callback ABI")?;
            // Geometry sorts by owner and write first. One instruction
            // cannot have different sources in different invocations.
            if !self.joined().callback_bindings.is_sorted_by(|a,b| a < b && !matches!((a,b),
                (Binding::CopyGeometry { write:x,.. }, Binding::CopyGeometry { write:y,.. }) if x == y))
                || self.joined().callback_bindings.iter().any(|b| !b.valid(self,abi))
                || self.joined().callback_actuals.iter().any(|a| !abi.args.iter().any(|r| r.0 == a.formal)
                    || matches!(a.payload, Payload::Formal(reg) if !abi.args.iter().any(|r| r.0 == reg))) {
                return Err("invalid callback binding".into());
            }
        }
        let key = |a: &Actual| (a.caller,a.block,a.source,a.callee,a.tail,a.formal);
        if !self.joined().callback_actuals.is_sorted_by(|a,b| key(a) < key(b) && a < b) || self.joined().callback_actuals.iter().any(|arg|
            arg.caller != self.entry || !self.bound_call(arg.block,arg.source,arg.callee,arg.tail)) {
            return Err("unbound callback argument".into());
        }
        Ok(())
    }

    pub(crate) fn validate_proofs<'a>(&self, header: &Header, lookup: &impl Fn(Pc) -> Option<&'a PublishedSummary>) -> Result<(), String> {
        let mut callbacks = self.joined().callback_checks.iter();
        for site in self.joined().indirect_sites.iter().flatten() {
            if site.observed_callback() && !callbacks.next().is_some_and(|c| c.matches(header, self, site, lookup)) {
                return Err(format!("missing callback derivation in {}", self.entry));
            }
        }
        if callbacks.next().is_some() { return Err("unbound ownership proof".into()); }
        Ok(())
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
        self.reason == Some(IndirectReason::CallbackForwardedByKnownCallers)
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

    fn matches<'a>(&self, header: &Header, owner: &PublishedSummary, site: &IndirectRecord,
        lookup: &impl Fn(Pc) -> Option<&'a PublishedSummary>) -> bool {
        let Some((_, abi)) = crate::query::register_model(header) else { return false };
        let param = |r| abi.args.iter().any(|reg| reg.0 == r);
        if self.digest != Self::seal(owner.entry, site, &self.basis, &self.actuals) || self.actuals.len() > 128
            || self.coverage != WriterCoverage::OpaqueOrExternal
            || self.block != site.block || self.source != site.source
            || site.kind != crate::SiteKind::TrampolineCall && site.block.is_some_and(|block|
                owner.call_facts().direct.binary_search_by_key(&block, |c| c.0).is_ok())
            || site.completeness != crate::Completeness::Corroborated || !(1..=16).contains(&site.targets.len())
            || self.actuals.iter().any(|a| !param(a.formal) || lookup(a.caller).is_none_or(|r|
                !r.bound_call(a.block, a.source, a.callee, a.tail) || r.joined().callback_actuals.binary_search(a).is_err())
                || matches!(a.payload, Payload::Formal(r) if !param(r))) { return false; }
        let decode = |raw| abi.code_pointer.decode(raw).map(Pc::from);
        match self.basis {
            CallbackBasis::Forwarded(reg) => {
                if site.kind == crate::SiteKind::TrampolineCall { return false; }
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
