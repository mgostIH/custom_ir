//! Numeric projections of the SCC value lattice. The solver already imports
//! `Scheme::return_values` at continuations, including link-mode checks. Keep
//! a single source of truth: the wire ABI projection must agree with it.
use crate::{CallArgValue, PublishedSummary, Pc, RegisterFact};
use arch_common::{Abi, Lifter};
use ir_analysis::value::AbsVal;
use ir_core::{ast::{RegId, Width}, provenance::Address};
use ir_passes::ReadOnlyImage;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Positive coverage of the loader entry set and initial pointer bytes. The
/// reader independently removes indirect targets, exports and escaped PCs.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all="snake_case")]
pub enum EntryCoverage { Root, AddressTaken, Internal }

/// Inputs to the coverage join, collected from the loader, code/data
/// literals and foreign local windows, not the classification. Every member
/// carries the same commitment to the complete, ordered catalog.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EntryWitness {
    root: bool,
    escaped: bool,
    catalog: [u8;32],
}

fn catalog_digest(rows: &[PublishedSummary]) -> [u8;32] {
    let mut hash = arch_common::sha256::Sha256::new();
    for row in rows {
        let w = row.joined().entry_witness.expect("complete witness inventory");
        serde_json::to_writer(&mut hash,&(row.entry,w.root,w.escaped,row.joined().entry_coverage,
            &row.joined().calls,row.call_facts(),row.call_observations(),&row.transfers().returns,&row.transfers().return_range,
            &row.local().data_refs,&row.local().field_deps,&row.joined().indirect_sites,&row.joined().method_slots))
            .expect("catalog evidence serializes");
    }
    hash.finish()
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReturnRange {
    pub registers: Vec<RegisterFact>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub link_mode: Option<bool>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CallerRanges {
    pub callers_closed: bool,
    pub sites: u32,
    pub registers: Vec<RegisterFact>,
}

impl RegisterFact {
    pub fn domain(self) -> Option<AbsVal> {
        self.validate().ok()?;
        AbsVal::top(Width::new(self.bits)?)
            .restrict_unsigned(self.unsigned.0, self.unsigned.1)?
            .restrict_signed(self.signed.0, self.signed.1)?
            .restrict_known_bits(self.known_zero, self.known_one)
    }
}

impl ReturnRange {
    pub(crate) fn project(machine: &crate::summary::RetainedMachineEvidence, local: &crate::summary::LocalFacts,
        transfers: &crate::summary::Transfers, abi: &Abi<'_>) -> Option<Self> {
        if machine.local_unresolved || local.unmodeled || machine.effects.unknown_call
            || machine.effects.unresolved_indirect && transfers.returns_mode.is_none_or(|bit|
                local.effects_mode.is_none_or(|mode| mode.unresolved_indirect || mode.bit != bit))
            || local.linked_library { return None; }
        let registers: Vec<_> = transfers.returns.iter().copied()
            .filter(|f| abi.is_result_register(RegId(f.register))).collect();
        (!registers.is_empty()).then_some(Self { registers, link_mode: transfers.returns_mode })
    }
}

impl CallerRanges {
    /// A partial model is not a match unless all constrained lanes are present.
    pub fn matches(&self, mut lookup: impl FnMut(u16) -> Option<u64>) -> Option<bool> {
        let mut result = Some(true);
        for fact in &self.registers {
            match lookup(fact.register) {
                Some(n) if !fact.admits(n) => return Some(false),
                None => result = None,
                Some(_) => {}
            }
        }
        result
    }

    /// Closed propagation can fill an untracked lane via a wrapper, but
    /// cannot change a directly observed join or introduce another lane.
    /// Both inventories are ordered by register, including any ABI gaps.
    fn agrees_with_arguments(&self, joined: &crate::JoinedEvidence, abi: &Abi<'_>) -> bool {
        let mut ranges = self.registers.iter().peekable();
        for arg in &joined.caller_arguments {
            if arg.sites != self.sites { return false; }
            if !abi.is_arg_register(RegId(arg.register)) { continue; }
            let claimed = ranges.next_if(|f| f.register == arg.register);
            if let Some(value) = arg.value {
                let observed = value.domain().filter(|v| *v != AbsVal::top(v.width())).map(|_| value);
                if claimed.copied() != observed { return false; }
            } else if claimed.is_some_and(|f| arg.constants.iter().any(|&v| !f.admits(v))) {
                return false;
            }
        }
        ranges.next().is_none()
    }

    fn project(joined: &crate::JoinedEvidence, abi: &Abi<'_>, closed: bool) -> Option<Self> {
        let sites = joined.caller_arguments.iter().map(|a| a.sites).max()?;
        let registers: Vec<_> = joined.caller_arguments.iter().filter(|a| a.sites == sites && abi.is_arg_register(RegId(a.register)))
            .filter_map(|a| a.value).filter(|f| f.domain().is_some_and(|v| v != AbsVal::top(v.width()))).collect();
        (!registers.is_empty()).then_some(Self { sites, registers, callers_closed: closed })
    }
}

impl crate::ComponentSummary {
    pub(crate) fn validate_numeric(&self, joined: &crate::JoinedEvidence, model: Option<(&dyn Lifter, &Abi<'_>)>) -> Result<(), String> {
        if joined.caller_ranges.is_none() && self.transfers().return_range.is_none() && self.call_observations().is_empty()
            && joined.entry_coverage.is_none() && joined.entry_witness.is_none() { return Ok(()); }
        if joined.entry_coverage.is_some() != joined.entry_witness.is_some() {
            return Err(format!("missing loader or coverage witness at {}",self.entry));
        }
        if let (Some(coverage), Some(w)) = (joined.entry_coverage, joined.entry_witness)
            && (w.root != (coverage == EntryCoverage::Root)
                || !w.root && w.escaped && coverage != EntryCoverage::AddressTaken) {
            return Err(format!("unbound entry coverage at {}", self.entry));
        }
        let (lifter, abi) = model.ok_or("unknown scalar register model")?;
        let invalid = |facts: &[RegisterFact]| facts.is_empty() || facts.len() > 32
            || !facts.is_sorted_by_key(|f| f.register) || facts.iter().any(|f| {
                lifter.register(RegId(f.register)).is_none_or(|d| d.width.bits() != f.bits)
                    || f.domain().is_none_or(|v| v == AbsVal::top(v.width()))
            });
        if !self.call_observations().is_sorted_by(|a,b| (a.0,a.2) < (b.0,b.2))
            || self.call_observations().iter().any(|&(block,target,r,value)| {
                !self.has_call(block,target,None) || !abi.is_arg_register(RegId(r)) || lifter.register(RegId(r)).is_none()
                    || value.is_some_and(|v| v.register != r || invalid(&[v]))
            }) { return Err(format!("invalid numeric call-site evidence at {}", self.entry)); }
        if let Some(r) = &self.transfers().return_range && (invalid(&r.registers) || ReturnRange::project(self.machine(), self.local(), self.transfers(), abi).as_ref() != Some(r)) {
            return Err(format!("invalid return range at {}", self.entry));
        }
        if let Some(c) = &joined.caller_ranges && (self.failure().is_some() || c.sites == 0 || invalid(&c.registers)
            || c.callers_closed == joined.unknown_callers || c.callers_closed && (joined.caller_arguments_incomplete
                || self.local().unmodeled || self.local().direct_inputs_incomplete || self.machine().declared || self.local().proved_receipt || self.local().linked_library
                || self.machine().effects.unknown_call || self.machine().local_unresolved || self.machine().effects.unresolved_indirect
                || !joined.method_slots.is_empty() || joined.method_slots_truncated)
            || c.callers_closed && (joined.entry_coverage != Some(EntryCoverage::Internal) || !c.agrees_with_arguments(joined, abi))
            || !c.callers_closed && CallerRanges::project(joined, abi, false).as_ref() != Some(c)) {
            return Err(format!("invalid caller ranges at {}", self.entry));
        }
        Ok(())
    }
}

/// A control destination is not an address-taken use. Non-control immediates
/// (including canonical folded constants) and edge payloads may be.
pub(crate) fn data_literals(f: &ir_core::ast::Function, abi: &Abi<'_>) -> Vec<u64> {
    use ir_core::ast::{Op, Operand, Term};
    let mut values = Vec::new();
    // Classify uses, not definitions. A shared SSA constant consumed by
    // both the PC flush and a store is still a data literal.
    let constants: BTreeMap<_,_> = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|inst| {
        let Op::Const(v) = &inst.op else { return None };
        Some((inst.results[0].id,v))
    }).collect();
    let mut record = |arg:&Operand| {
        let bits = match arg {
            Operand::Imm(v) => Some(v),
            Operand::Value(id) => constants.get(id).copied(),
        };
        if let Some(v) = bits && v.width().bits() <= 64 { values.push(v.low_u64()); }
    };
    for b in &f.blocks {
        let mut flush = match &b.term {
            Term::Call { target,.. } | Term::IndirectJump { target,.. } => Some(Some(target)),
            Term::Jump(_) => Some(None),
            Term::Return(args) => { args.iter().for_each(&mut record); None }
            Term::BranchIf { cond,.. } => { record(cond); None }
            Term::TrapExit(_) => None,
        };
        for inst in b.insts.iter().rev() {
            if matches!(inst.op, Op::WriteReg(reg,_) if Some(reg) == abi.program_counter)
                && flush.take().is_some_and(|target| target.is_none_or(|t| inst.args.first() == Some(t))) {
                continue;
            }
            if matches!(inst.op, Op::ReadReg(reg,_) if Some(reg) == abi.program_counter) { flush = None; }
            inst.args.iter().for_each(&mut record);
        }
        b.term.edges().flat_map(|e| &e.args).for_each(&mut record);
    }
    values.sort_unstable();
    values.dedup();
    values
}

fn complete_rows(rows: &[PublishedSummary]) -> bool {
    rows.iter().all(|f| f.failure().is_none() && !f.local().unmodeled && !f.machine().local_unresolved
        && !f.machine().effects.unknown_call && !f.machine().effects.unresolved_indirect && !f.local().linked_library
        && !f.machine().declared && !f.local().proved_receipt && !f.local().data_refs_truncated && !f.local().call_args_truncated
        && !f.machine().effects.arch_host_observer && !f.machine().effects.host_observer && !f.local().direct_inputs_incomplete
        && !f.joined().method_slots_truncated && !f.local().field_deps_truncated && !f.local().param_fields_truncated
        && f.joined().calls.iter().all(|e| e.kind != crate::EdgeKind::DirectExternal)
        && f.joined().indirect_sites.iter().flatten().all(|s| s.completeness == crate::Completeness::Exhaustive))
}

fn exposures<'a>(f: &'a PublishedSummary, abi: &Abi<'_>) -> impl Iterator<Item=Pc> + 'a {
    let values = f.joined().calls.iter().flat_map(|e| &e.args).filter_map(|a| match a.value {
        CallArgValue::Const { v } => Some(v),
        CallArgValue::Frame { .. } | CallArgValue::GlobalWord { .. } | CallArgValue::Param { .. } => None,
    }).chain(f.local().data_refs.iter().map(|r| r.addr))
        .chain(f.local().field_deps.iter().filter(|d| d.effect == crate::Mutation::ConstWrite).map(|d| d.amount))
        .chain(f.transfers().returns.iter().filter(|r| r.unsigned.0 == r.unsigned.1).map(|r| r.unsigned.0));
    // Control targets already carry the decoded execution context.
    let code_pointer = abi.code_pointer;
    values.filter_map(move |v| code_pointer.decode(v)).map(Pc::from)
        .chain(f.joined().calls.iter().filter(|e| !e.kind.is_direct()).map(|e| e.target))
        .chain(f.joined().indirect_sites.iter().flatten().flat_map(|s| s.targets.iter().copied()))
        .chain(f.joined().entry_witness.filter(|w| w.escaped).map(|_| f.entry))
}

fn catalog_exposures<'a>(index: &'a crate::Index, abi: &'a Abi<'_>) -> impl Iterator<Item=Pc> + 'a {
    index.functions.iter().flat_map(move |f| exposures(f,abi))
        .chain(index.exports.iter().flat_map(|e| &e.symbols).filter_map(|s| s.entry))
}

fn coverage(f: &PublishedSummary, exposed: &BTreeSet<Pc>) -> EntryCoverage {
    if f.joined().entry_witness.is_some_and(|w| w.root) { EntryCoverage::Root }
    else if exposed.contains(&f.entry) { EntryCoverage::AddressTaken }
    else { EntryCoverage::Internal }
}

/// Certified reverse exposure facts, independent of the claimed classification.
/// Keep only catalog destinations, not every literal in the image.
#[derive(Default, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Directory {
    pub(crate) enabled: bool,
    covered: bool,
    pub(crate) exposed: BTreeSet<Pc>,
}

impl Directory {
    pub(crate) fn build(index: &crate::Index, ordinals: &[usize], abi: Option<&Abi<'_>>) -> Self {
        let covered = index.functions.iter().any(|f| f.joined().entry_coverage.is_some());
        let enabled = covered || index.functions.iter().any(has_evidence);
        let mut exposed = BTreeSet::new();
        if covered && let Some(abi) = abi {
            exposed.extend(catalog_exposures(index,abi).filter(|pc|
                ordinals.binary_search_by_key(pc,|&i| index.functions[i].entry).is_ok()));
        }
        Self { enabled,covered,exposed }
    }

    pub(crate) fn validate_admission(&self, header: &crate::Header) -> Result<(),String> {
        if header.semantic_contract.admission.split_views_sha256.is_some() && (self.covered || !self.exposed.is_empty()) {
            return Err("split executable cannot certify numeric exposure coverage".into());
        }
        Ok(())
    }

    pub(crate) fn check(&self, row: &PublishedSummary, header: &crate::Header, indexed: impl Fn(Pc)->bool) -> Result<(),String> {
        if self.covered != row.joined().entry_coverage.is_some() || !self.enabled && has_evidence(row) {
            return Err(format!("inconsistent numeric directory at {}",row.entry));
        }
        if let Some(claim) = row.joined().entry_coverage {
            let (_,abi) = crate::query::register_model(header).ok_or("missing numeric ABI")?;
            if claim != coverage(row,&self.exposed)
                || exposures(row,abi).any(|pc| !self.exposed.contains(&pc) && indexed(pc)) {
                return Err(format!("unbound numeric exposure at {}",row.entry));
            }
        }
        Ok(())
    }
}

fn forwarded_lane(f: &PublishedSummary, block: u32, target: Pc, r: u16, abi: &Abi<'_>) -> Option<u16> {
    let i = f.call_facts().direct.binary_search_by_key(&block, |s| s.0).ok()?;
    let pc = f.call_facts().direct[i].2?;
    let call = f.joined().calls.iter().find(|c| c.kind.is_direct() && c.target == target && c.source == pc)?;
    let CallArgValue::Param { reg,off:0,arithmetic:crate::AddressArithmetic::Native } =
        call.args.iter().find(|a| a.register == r)?.value else { return None };
    abi.is_arg_register(RegId(reg)).then_some(reg)
}

/// Start with independent per-site facts, never the serialized closed bit.
/// Only an all-sites, closed lane can be substituted into a forwarding call.
/// Each unresolved input contributes Top until *every* predecessor is known;
/// unseeded cycles widen to Top rather than assuming a recursive precondition.
fn projections<'a>(rows: impl Iterator<Item=&'a PublishedSummary> + Clone, abi: &Abi<'_>, exposed: &BTreeSet<Pc>) -> BTreeMap<Pc,CallerRanges> {
    let mut result = BTreeMap::new();
    let mut sites = BTreeMap::<Pc,u32>::new();
    let mut sealed = BTreeMap::new();
    for f in rows.clone() {
        for &(_,target,_) in &f.call_facts().direct { *sites.entry(target).or_default() += 1; }
        if let Some(c) = CallerRanges::project(f.joined(),abi,false) { result.insert(f.entry,c); }
    }
    for f in rows.clone() {
        if can_forward(f) && !exposed.contains(&f.entry)
            && let Some(&count) = sites.get(&f.entry) && f.joined().caller_arguments.iter().all(|a| a.sites == count) {
            sealed.insert(f.entry,&f.joined().caller_arguments);
            if let Some(c) = result.get_mut(&f.entry) { c.callers_closed = true; }
        }
    }
    if sealed.is_empty() { return result; }
    type Lane = (Pc,u16);
    let mut pending = BTreeMap::<Lane,(u32,Option<AbsVal>)>::new();
    let mut uses = BTreeMap::<Lane,Vec<Lane>>::new();
    for f in rows {
        for &(block,target,r,value) in f.call_observations() {
            if !sealed.get(&target).is_some_and(|args| args.iter().any(|arg| arg.register == r)) { continue; }
            let dest = (target,r);
            let (remaining,joined) = pending.entry(dest).or_insert((sites[&target],None));
            if let Some(v) = value.and_then(RegisterFact::domain) {
                *joined = Some(joined.map_or(v,|old| old.join(v)));
                *remaining -= 1;
            } else if sealed.contains_key(&f.entry) && let Some(reg) = forwarded_lane(f,block,target,r,abi) {
                uses.entry((f.entry,reg)).or_default().push(dest);
            }
        }
    }
    let mut ready: BTreeSet<_> = pending.iter().filter_map(|(&k,&(n,_))| (n == 0).then_some(k)).collect();
    while let Some(lane @ (entry,r)) = ready.pop_first() {
        let Some(value) = pending[&lane].1 else { continue };
        if value == AbsVal::top(value.width()) { continue; }
        let c = result.entry(entry).or_insert_with(|| CallerRanges { sites:sites[&entry], callers_closed:true, registers:Vec::new() });
        if let Err(i) = c.registers.binary_search_by_key(&r, |f| f.register) {
            c.registers.insert(i,RegisterFact::new(r,value).expect("scalar observation"));
        }
        for &dest in uses.get(&lane).into_iter().flatten() {
            let (remaining,joined) = pending.get_mut(&dest).expect("observed lane");
            *joined = Some(joined.map_or(value,|old| old.join(value)));
            *remaining -= 1;
            if *remaining == 0 { ready.insert(dest); }
        }
    }
    result
}

type Observations = BTreeMap<(Pc,u16),(u32,Option<AbsVal>)>;

fn observe(evidence: &mut Observations, f: &PublishedSummary) -> Result<(),String> {
    for &(block,target,r,value) in f.call_observations() {
        let v = value.and_then(RegisterFact::domain);
        let (n,joined) = evidence.entry((target,r)).or_default();
        *joined = if *n == 0 { v } else { joined.zip(v).map(|(a,b)| a.join(b)) };
        *n += 1;
        if let Some(value) = v && let Ok(i) = f.call_facts().direct.binary_search_by_key(&block, |s| s.0)
            && let Some(pc) = f.call_facts().direct[i].2 && f.joined().calls.iter().any(|e| e.kind.is_direct() && e.source == pc
                && e.target == target && e.args.iter().any(|a| a.register == r && matches!(a.value,CallArgValue::Const { v } if !value.contains(v)))) {
            return Err("numeric observation contradicts direct call arguments".into());
        }
    }
    Ok(())
}

fn check_observations(f: &PublishedSummary, abi: &Abi<'_>, evidence: &Observations) -> Result<(),String> {
    for arg in f.joined().caller_arguments.iter().filter(|a| abi.is_arg_register(RegId(a.register))) {
        if evidence.get(&(f.entry,arg.register)).is_none_or(|&(n,v)| n != arg.sites
            || v.and_then(|v| RegisterFact::new(arg.register,v)) != arg.value) {
            return Err(format!("unbound caller observations at {}",f.entry));
        }
    }
    Ok(())
}

fn can_forward(f: &PublishedSummary) -> bool {
    f.joined().entry_coverage == Some(EntryCoverage::Internal) && f.joined().method_slots.is_empty() && !f.joined().caller_arguments_incomplete
}

fn has_evidence(f: &PublishedSummary) -> bool {
    f.joined().entry_coverage.is_some() || f.joined().caller_ranges.is_some() || f.transfers().return_range.is_some() || !f.call_observations().is_empty()
}

/// Follow only unknown observations on identity-forwarded ABI lanes. Neither
/// the presence nor the value of a serialized range guides this traversal.
pub(crate) fn forwarding_inputs(f: &PublishedSummary, target: &PublishedSummary, lane: Option<u16>,
    abi: &Abi<'_>, mut add: impl FnMut(u16)) {
    if !can_forward(target) || !can_forward(f) { return; }
    for &(block,entry,r,value) in f.call_observations() {
        if entry == target.entry && value.is_none() && lane.is_none_or(|reg| r == reg)
            && target.joined().caller_arguments.iter().any(|a| a.register == r)
            && let Some(input) = forwarded_lane(f,block,entry,r,abi)
            && f.joined().caller_arguments.iter().any(|a| a.register == input) {
            add(input);
        }
    }
}

/// A targeted cone includes every predecessor of each claimed lane. Other
/// lanes on intermediate rows may have predecessors outside that cone.
pub(crate) fn validate_projections<'a>(rows: impl Iterator<Item=&'a PublishedSummary> + Clone,
    claims: impl Iterator<Item=(&'a PublishedSummary,Option<u16>)>, abi: &Abi<'_>, exposed: &BTreeSet<Pc>) -> Result<(),String> {
    let mut evidence = Observations::new();
    for f in rows.clone() { observe(&mut evidence, f)?; }
    let expected = projections(rows,abi,exposed);
    for (f,lane) in claims {
        let projected = expected.get(&f.entry);
        let claimed = f.joined().caller_ranges.as_ref();
        let agrees = if let Some(r) = lane {
            let at = |c: &CallerRanges| c.registers.iter().find(|v| v.register == r).map(|v| (c.sites,c.callers_closed,*v));
            projected.and_then(at) == claimed.and_then(at)
        } else { projected == claimed };
        if !agrees { return Err(format!("unbound caller ranges at {}",f.entry)); }
        if claimed.is_some() || f.joined().entry_coverage.is_some() { check_observations(f, abi, &evidence)?; }
    }
    Ok(())
}

pub(crate) fn validate(index: &crate::Index, abi: &Abi<'_>) -> Result<(),String> {
    let rows = &index.functions;
    if !rows.iter().any(has_evidence) { return Ok(()); }
    let mut exposed = BTreeSet::new();
    if rows.iter().any(|f| f.joined().entry_coverage.is_some()) {
        if index.header.semantic_contract.admission.split_views_sha256.is_some()
            || !complete_rows(rows) || !rows.is_sorted_by_key(|r| r.entry)
            || rows.iter().any(|f| f.joined().entry_witness.is_none())
            || !rows.iter().any(|f| f.joined().entry_witness.is_some_and(|w| w.root)) {
            return Err("incomplete loader or exposure coverage".into());
        }
        let catalog = catalog_digest(rows);
        exposed.extend(catalog_exposures(index,abi));
        for f in rows {
            let w = f.joined().entry_witness.expect("checked above");
            if w.catalog != catalog || f.joined().entry_coverage != Some(coverage(f,&exposed)) {
                return Err(format!("unbound entry coverage at {}",f.entry));
            }
            let calls: BTreeSet<_> = f.call_facts().direct.iter().filter_map(|&(_,target,pc)| Some((target,pc?))).collect();
            if f.joined().calls.iter().any(|e| e.kind.is_direct() && !calls.contains(&(e.target,e.source))) {
                return Err(format!("missing incoming direct call evidence at {}",f.entry));
            }
        }
    }
    validate_projections(rows.iter(),rows.iter().map(|f| (f,None)),abi,&exposed)
}

/// Dropping optional call or exposure facts during record fitting breaks
/// the whole-image premise, including proofs in otherwise untouched rows.
pub(crate) fn refit(rows: &mut [PublishedSummary], abi: &Abi<'_>) {
    if rows.iter().any(|f| f.joined().entry_coverage.is_some()) && !complete_rows(rows) {
        open_partition(rows,abi);
    }
}

pub(crate) fn open_partition(rows: &mut [PublishedSummary], abi: &Abi<'_>) {
    for f in rows {
        f.joined_mut().entry_coverage = None;
        f.joined_mut().entry_witness = None;
        f.joined_mut().caller_ranges = CallerRanges::project(f.joined(),abi,false);
        f.joined_mut().unknown_callers = true;
    }
}

/// Section fences constrain typed loads, not the existence of pointer bytes.
/// Merge the two ordered, disjoint mappings and carry a rolling word across
/// adjacent fragments, even when a word spans more than two sections.
pub(crate) fn pointer_words(rom: &ReadOnlyImage<'_>, data: Option<&ReadOnlyImage<'_>>, bits: u16, mut mark: impl FnMut(u64)) {
    let shift = 64 - bits;
    let mut word = 0u64;
    let mut next = None;
    let mut skip = 0;
    let mut scan = |base: u64, region: &[u8]| {
        if next != Some(base) { skip = bits / 8 - 1; }
        for &byte in region {
            word = (word << 8) | u64::from(byte);
            if skip != 0 { skip -= 1; continue; }
            mark(word.swap_bytes() >> shift);
            mark(word & (u64::MAX >> shift));
        }
        next = base.checked_add(region.len() as u64);
    };
    let mut writable = data.into_iter().flat_map(|d| d.ranges()).peekable();
    for &(base,region) in rom.ranges() {
        while let Some(&(at,bytes)) = writable.next_if(|&&(at,_)| at < base) { scan(at,bytes); }
        scan(base,region);
    }
    for &(at,bytes) in writable { scan(at,bytes); }
}

pub(crate) fn join(rows: &mut [PublishedSummary], abi: &Abi<'_>, roots: &BTreeMap<Address, String>,
    exports: Option<&BTreeSet<Address>>, complete: bool, (rom,data): (&ReadOnlyImage<'_>,Option<&ReadOnlyImage<'_>>),
    mut exposed: BTreeSet<Pc>) {
    if complete && !roots.is_empty() && complete_rows(rows) && rows.len() > roots.len()
        && roots.keys().all(|root| rows.binary_search_by_key(&Pc::from(*root),|f| f.entry).is_ok()) {
        let addresses: BTreeSet<_> = rows.iter().map(|f| f.entry).collect();
        pointer_words(rom,data,abi.pointer_displacement.word_width(abi.pointer_width).bits(),|v| {
            if let Some(pc) = abi.code_pointer.decode(v).map(Pc::from).filter(|pc| addresses.contains(pc)) { exposed.insert(pc); }
        });
        exposed.extend(exports.into_iter().flatten().copied().map(Pc::from));
        for f in rows.iter_mut() {
            f.joined_mut().entry_witness = Some(EntryWitness { root:roots.contains_key(&f.entry.into()),
                escaped:exposed.contains(&f.entry),catalog:[0;32] });
        }
        for f in rows.iter() { exposed.extend(exposures(f,abi)); }
        for f in rows.iter_mut() { f.joined_mut().entry_coverage = Some(coverage(f,&exposed)); }
        let catalog = catalog_digest(rows);
        for f in rows.iter_mut() { f.joined_mut().entry_witness.as_mut().expect("installed above").catalog = catalog; }
    }
    let mut expected = projections(rows.iter(),abi,&exposed);
    for f in rows {
        f.joined_mut().caller_ranges = expected.remove(&f.entry);
        f.joined_mut().unknown_callers = !f.joined().caller_ranges.as_ref().is_some_and(|c| c.callers_closed);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stored_o32_code_word_exposes_sign_extended_entry() -> Result<(),String> {
        let word = 0x8000_1000u32.to_be_bytes();
        let ranges = [(0x2000,word.as_slice())];
        let image = ReadOnlyImage::new(&ranges)?;
        let root = Pc(arch_common::registers::mips::MIPS.0,0xffff_ffff_8000_0800);
        let entry = Pc(root.0,0xffff_ffff_8000_1000);
        let mut rows = [{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = root;
            fixture
        },{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = entry;
            fixture
        }];
        let roots = BTreeMap::from([(root.into(),"root".into())]);
        join(&mut rows,&arch_common::abi::O32,&roots,None,true,(&image,None),BTreeSet::new());
        assert_eq!(rows[1].joined().entry_coverage,Some(EntryCoverage::AddressTaken));
        let mut forged = crate::Index { functions:rows.to_vec(),..Default::default() };
        forged.functions[1].edit_joined().entry_coverage = Some(EntryCoverage::Internal);
        assert!(validate(&forged,&arch_common::abi::O32).is_err());
        forged.functions[1].edit_joined().entry_witness.as_mut().expect("witness").escaped = false;
        assert!(validate(&forged,&arch_common::abi::O32).is_err());
        let mut rows = [{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = root;
            fixture
        },{
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = entry;
            fixture
        }];
        join(&mut rows,&arch_common::abi::O32,&BTreeMap::from([(Address::from(Pc(root.0,12)),"missing".into())]),
            None,true,(&image,None),BTreeSet::new());
        assert!(rows.iter().all(|r| r.joined().entry_coverage.is_none()));
        Ok(())
    }
}
