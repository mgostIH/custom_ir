//! Numeric projections of the SCC value lattice. The solver already imports
//! `Scheme::return_values` at continuations, including link-mode checks. Keep
//! a single source of truth: the wire ABI projection must agree with it.
use crate::{CallArgValue, FunctionSummary, Pc, RegisterFact};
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

fn catalog_digest(rows: &[FunctionSummary]) -> [u8;32] {
    let mut hash = crate::session::sha256::Sha256::new();
    for row in rows {
        let w = row.entry_witness.expect("complete witness inventory");
        serde_json::to_writer(&mut hash,&(row.entry,w.root,w.escaped,row.entry_coverage,
            &row.calls,&row.call_facts,&row.call_observations,&row.returns,&row.return_range,
            &row.data_refs,&row.field_deps,&row.indirect_sites,&row.method_slots))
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
    pub(crate) fn project(row: &FunctionSummary, abi: &Abi<'_>) -> Option<Self> {
        if row.failure.is_some() || row.local_unresolved || row.unmodeled || row.effects.unknown_call
            || row.effects.unresolved_indirect && row.returns_mode.is_none_or(|bit|
                row.effects_mode.is_none_or(|mode| mode.unresolved_indirect || mode.bit != bit))
            || row.linked_library { return None; }
        let registers: Vec<_> = row.returns.iter().copied()
            .filter(|f| abi.is_result_register(RegId(f.register))).collect();
        (!registers.is_empty()).then_some(Self { registers, link_mode: row.returns_mode })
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
    fn agrees_with_arguments(&self, row: &FunctionSummary, abi: &Abi<'_>) -> bool {
        let mut ranges = self.registers.iter().peekable();
        for arg in &row.caller_arguments {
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

    fn project(row: &FunctionSummary, abi: &Abi<'_>, closed: bool) -> Option<Self> {
        let sites = row.caller_arguments.iter().map(|a| a.sites).max()?;
        let registers: Vec<_> = row.caller_arguments.iter().filter(|a| a.sites == sites && abi.is_arg_register(RegId(a.register)))
            .filter_map(|a| a.value).filter(|f| f.domain().is_some_and(|v| v != AbsVal::top(v.width()))).collect();
        (!registers.is_empty()).then_some(Self { sites, registers, callers_closed: closed })
    }
}

impl FunctionSummary {
    pub(crate) fn validate_numeric(&self, model: Option<(&dyn Lifter, &Abi<'_>)>) -> Result<(), String> {
        if self.caller_ranges.is_none() && self.return_range.is_none() && self.call_observations.is_empty()
            && self.entry_coverage.is_none() && self.entry_witness.is_none() { return Ok(()); }
        if self.entry_coverage.is_some() != self.entry_witness.is_some() {
            return Err(format!("missing loader or coverage witness at {}",self.entry));
        }
        if let (Some(coverage), Some(w)) = (self.entry_coverage, self.entry_witness)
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
        if !self.call_observations.is_sorted_by(|a,b| (a.0,a.2) < (b.0,b.2))
            || self.call_observations.iter().any(|&(block,target,r,value)| {
                !self.has_call(block,target,None) || !abi.is_arg_register(RegId(r)) || lifter.register(RegId(r)).is_none()
                    || value.is_some_and(|v| v.register != r || invalid(&[v]))
            }) { return Err(format!("invalid numeric call-site evidence at {}", self.entry)); }
        if let Some(r) = &self.return_range && (invalid(&r.registers) || ReturnRange::project(self, abi).as_ref() != Some(r)) {
            return Err(format!("invalid return range at {}", self.entry));
        }
        if let Some(c) = &self.caller_ranges && (self.failure.is_some() || c.sites == 0 || invalid(&c.registers)
            || c.callers_closed == self.unknown_callers || c.callers_closed && (self.caller_arguments_incomplete
                || self.unmodeled || self.direct_inputs_incomplete || self.declared || self.proved_receipt || self.linked_library
                || self.effects.unknown_call || self.local_unresolved || self.effects.unresolved_indirect
                || !self.method_slots.is_empty() || self.method_slots_truncated)
            || c.callers_closed && (self.entry_coverage != Some(EntryCoverage::Internal) || !c.agrees_with_arguments(self, abi))
            || !c.callers_closed && CallerRanges::project(self, abi, false).as_ref() != Some(c)) {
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

fn complete_rows(rows: &[FunctionSummary]) -> bool {
    rows.iter().all(|f| f.failure.is_none() && !f.unmodeled && !f.local_unresolved
        && !f.effects.unknown_call && !f.effects.unresolved_indirect && !f.linked_library
        && !f.declared && !f.proved_receipt && !f.data_refs_truncated && !f.call_args_truncated
        && !f.effects.arch_host_observer && !f.effects.host_observer && !f.direct_inputs_incomplete
        && !f.method_slots_truncated && !f.field_deps_truncated && !f.param_fields_truncated
        && f.calls.iter().all(|e| e.kind != crate::EdgeKind::DirectExternal)
        && f.indirect_sites.iter().flatten().all(|s| s.completeness == crate::Completeness::Exhaustive))
}

fn exposures(rows: &[FunctionSummary], abi: &Abi<'_>, exposed: &mut BTreeSet<Pc>) {
    for f in rows {
        let values = f.calls.iter().flat_map(|e| &e.args).filter_map(|a| match a.value {
            CallArgValue::Const { v } => Some(v),
            CallArgValue::Frame { .. } | CallArgValue::GlobalWord { .. } | CallArgValue::Param { .. } => None,
        }).chain(f.data_refs.iter().map(|r| r.addr))
            .chain(f.field_deps.iter().filter(|d| d.effect == crate::Mutation::ConstWrite).map(|d| d.amount))
            .chain(f.returns.iter().filter(|r| r.unsigned.0 == r.unsigned.1).map(|r| r.unsigned.0));
        exposed.extend(values.filter_map(abi.code_pointer).map(Pc::from));
        // Control targets already carry the decoded execution context.
        exposed.extend(f.calls.iter().filter(|e| !e.kind.is_direct()).map(|e| e.target));
        exposed.extend(f.indirect_sites.iter().flatten().flat_map(|s| s.targets.iter().copied()));
    }
}

fn forwarded_lane(f: &FunctionSummary, block: u32, target: Pc, r: u16, abi: &Abi<'_>) -> Option<u16> {
    let i = f.call_facts.direct.binary_search_by_key(&block, |s| s.0).ok()?;
    let pc = f.call_facts.direct[i].2?;
    let call = f.calls.iter().find(|c| c.kind.is_direct() && c.target == target && c.source == pc)?;
    let CallArgValue::Param { reg,off:0,arithmetic:crate::AddressArithmetic::Native } =
        call.args.iter().find(|a| a.register == r)?.value else { return None };
    abi.is_arg_register(RegId(reg)).then_some(reg)
}

/// Start with independent per-site facts, never the serialized closed bit.
/// Only an all-sites, closed lane can be substituted into a forwarding call.
/// Each unresolved input contributes Top until *every* predecessor is known;
/// unseeded cycles widen to Top rather than assuming a recursive precondition.
fn projections(rows: &[FunctionSummary], abi: &Abi<'_>, exposed: &BTreeSet<Pc>) -> BTreeMap<Pc,CallerRanges> {
    let mut result = BTreeMap::new();
    let mut sites = BTreeMap::<Pc,u32>::new();
    let mut sealed = BTreeMap::new();
    for f in rows {
        for &(_,target,_) in &f.call_facts.direct { *sites.entry(target).or_default() += 1; }
        if let Some(c) = CallerRanges::project(f,abi,false) { result.insert(f.entry,c); }
    }
    for f in rows {
        if f.entry_coverage == Some(EntryCoverage::Internal) && !exposed.contains(&f.entry)
            && f.method_slots.is_empty() && !f.caller_arguments_incomplete
            && let Some(&count) = sites.get(&f.entry) && f.caller_arguments.iter().all(|a| a.sites == count) {
            sealed.insert(f.entry,&f.caller_arguments);
            if let Some(c) = result.get_mut(&f.entry) { c.callers_closed = true; }
        }
    }
    if sealed.is_empty() { return result; }
    type Lane = (Pc,u16);
    let mut pending = BTreeMap::<Lane,(u32,Option<AbsVal>)>::new();
    let mut uses = BTreeMap::<Lane,Vec<Lane>>::new();
    for f in rows {
        for &(block,target,r,value) in &f.call_observations {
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

fn observe(evidence: &mut Observations, f: &FunctionSummary, only: Option<Pc>) -> Result<(),String> {
    for &(block,target,r,value) in &f.call_observations {
        if only.is_some_and(|entry| entry != target) { continue; }
        let v = value.and_then(RegisterFact::domain);
        let (n,joined) = evidence.entry((target,r)).or_default();
        *joined = if *n == 0 { v } else { joined.zip(v).map(|(a,b)| a.join(b)) };
        *n += 1;
        if let Some(value) = v && let Ok(i) = f.call_facts.direct.binary_search_by_key(&block, |s| s.0)
            && let Some(pc) = f.call_facts.direct[i].2 && f.calls.iter().any(|e| e.kind.is_direct() && e.source == pc
                && e.target == target && e.args.iter().any(|a| a.register == r && matches!(a.value,CallArgValue::Const { v } if !value.contains(v)))) {
            return Err("numeric observation contradicts direct call arguments".into());
        }
    }
    Ok(())
}

fn check_observations(f: &FunctionSummary, abi: &Abi<'_>, evidence: &Observations) -> Result<(),String> {
    for arg in f.caller_arguments.iter().filter(|a| abi.is_arg_register(RegId(a.register))) {
        if evidence.get(&(f.entry,arg.register)).is_none_or(|&(n,v)| n != arg.sites
            || v.and_then(|v| RegisterFact::new(arg.register,v)) != arg.value) {
            return Err(format!("unbound caller observations at {}",f.entry));
        }
    }
    Ok(())
}

pub(crate) fn validate_incoming<'a>(row: &FunctionSummary, abi: &Abi<'_>,
    callers: impl Iterator<Item = &'a FunctionSummary>) -> Result<(), String> {
    let mut evidence = Observations::new();
    let mut sites = 0usize;
    let ranges = row.caller_ranges.as_ref().expect("targeted numeric query");
    // Open projections are already completely determined by caller_arguments.
    // Closed projections may additionally use a zero-bias forwarded lane.
    let mut forwarded = BTreeMap::<u16,(u32,Option<AbsVal>)>::new();
    if ranges.callers_closed {
        for arg in &row.caller_arguments {
            if arg.value.is_none() && abi.is_arg_register(RegId(arg.register)) {
                forwarded.insert(arg.register,(0,None));
            }
        }
    }
    for caller in callers {
        observe(&mut evidence, caller, Some(row.entry))?;
        sites += caller.call_facts.direct.iter().filter(|s| s.1 == row.entry).count();
        if forwarded.is_empty() { continue; }
        for &(block,target,r,value) in &caller.call_observations {
            if target != row.entry { continue; }
            let Some((count,join)) = forwarded.get_mut(&r) else { continue };
            if let Some(v) = value.or_else(|| {
                let input = caller.caller_ranges.as_ref().filter(|c| c.callers_closed)?;
                let lane = forwarded_lane(caller,block,target,r,abi)?;
                input.registers.iter().find(|f| f.register == lane).copied()
            }).and_then(RegisterFact::domain) {
                *count += 1;
                *join = Some(join.map_or(v,|old| old.join(v)));
            }
        }
    }
    if ranges.callers_closed && sites != ranges.sites as usize {
        return Err(format!("unbound closed caller inventory at {}",row.entry));
    }
    for (r,(n,join)) in forwarded {
        let expected = join.filter(|v| n == ranges.sites && *v != AbsVal::top(v.width()))
            .and_then(|v| RegisterFact::new(r,v));
        if ranges.registers.iter().find(|f| f.register == r).copied() != expected {
            return Err(format!("unbound forwarded caller range at {}",row.entry));
        }
    }
    check_observations(row, abi, &evidence)
}

pub(crate) fn validate(index: &crate::Index, abi: &Abi<'_>) -> Result<(),String> {
    let rows = &index.functions;
    if !rows.iter().any(|f| f.entry_coverage.is_some() || f.caller_ranges.is_some() || f.return_range.is_some()
        || !f.call_observations.is_empty()) { return Ok(()); }
    let mut exposed = BTreeSet::new();
    if rows.iter().any(|f| f.entry_coverage.is_some()) {
        if !complete_rows(rows) || !rows.is_sorted_by_key(|r| r.entry)
            || rows.iter().any(|f| f.entry_witness.is_none())
            || !rows.iter().any(|f| f.entry_witness.is_some_and(|w| w.root)) {
            return Err("incomplete loader or exposure coverage".into());
        }
        let catalog = catalog_digest(rows);
        exposures(rows,abi,&mut exposed);
        exposed.extend(index.exports.iter().flat_map(|e| &e.symbols).filter_map(|s| s.entry));
        for f in rows {
            let w = f.entry_witness.expect("checked above");
            if w.escaped { exposed.insert(f.entry); }
            let expected = if w.root { EntryCoverage::Root }
                else if exposed.contains(&f.entry) { EntryCoverage::AddressTaken }
                else { EntryCoverage::Internal };
            if w.catalog != catalog || f.entry_coverage != Some(expected) {
                return Err(format!("unbound entry coverage at {}",f.entry));
            }
            let calls: BTreeSet<_> = f.call_facts.direct.iter().filter_map(|&(_,target,pc)| Some((target,pc?))).collect();
            if f.calls.iter().any(|e| e.kind.is_direct() && !calls.contains(&(e.target,e.source))) {
                return Err(format!("missing incoming direct call evidence at {}",f.entry));
            }
        }
    }
    let mut evidence = Observations::new();
    for f in rows { observe(&mut evidence, f, None)?; }
    let expected = projections(rows,abi,&exposed);
    for f in rows {
        if expected.get(&f.entry) != f.caller_ranges.as_ref() { return Err(format!("unbound caller ranges at {}",f.entry)); }
        if f.caller_ranges.is_some() || f.entry_coverage.is_some() { check_observations(f, abi, &evidence)?; }
    }
    Ok(())
}

/// Dropping optional call or exposure facts during record fitting breaks
/// the whole-image premise, including proofs in otherwise untouched rows.
pub(crate) fn refit(rows: &mut [FunctionSummary], abi: &Abi<'_>) {
    if rows.iter().any(|f| f.entry_coverage.is_some()) && !complete_rows(rows) {
        open_partition(rows,abi);
    }
}

pub(crate) fn open_partition(rows: &mut [FunctionSummary], abi: &Abi<'_>) {
    for f in rows {
        f.entry_coverage = None;
        f.entry_witness = None;
        f.caller_ranges = CallerRanges::project(f,abi,false);
        f.unknown_callers = true;
    }
}

pub(crate) fn join(rows: &mut [FunctionSummary], abi: &Abi<'_>, roots: &BTreeMap<Address, String>,
    exports: Option<&BTreeSet<Address>>, complete: bool, (rom,data): (&ReadOnlyImage<'_>,Option<&ReadOnlyImage<'_>>),
    mut exposed: BTreeSet<Pc>) {
    if complete && !roots.is_empty() && complete_rows(rows) && rows.len() > roots.len()
        && roots.keys().all(|root| rows.binary_search_by_key(&Pc::from(*root),|f| f.entry).is_ok()) {
        let addresses: BTreeSet<_> = rows.iter().map(|f| f.entry).collect();
        let mut mark = |v| {
            if let Some(pc) = (abi.code_pointer)(v).map(Pc::from).filter(|pc| addresses.contains(pc)) { exposed.insert(pc); }
        };
        let bytes = usize::from(abi.pointer_displacement.word_width(abi.pointer_width).bits() / 8);
        for region in rom.ranges().iter().map(|r| r.1).chain(data.into_iter().flat_map(|d| d.ranges().iter().map(|r|r.1))) {
            for word in region.windows(bytes) {
                let mut raw = [0; 8];
                raw[..bytes].copy_from_slice(word);
                mark(u64::from_le_bytes(raw));
                raw[..bytes].reverse();
                mark(u64::from_le_bytes(raw));
            }
        }
        exposed.extend(exports.into_iter().flatten().copied().map(Pc::from));
        for f in rows.iter_mut() {
            f.entry_witness = Some(EntryWitness { root:roots.contains_key(&f.entry.into()),
                escaped:exposed.contains(&f.entry),catalog:[0;32] });
        }
        exposures(rows,abi,&mut exposed);
        for f in rows.iter_mut() {
            f.entry_coverage = Some(if roots.contains_key(&f.entry.into()) { EntryCoverage::Root }
                else if exposed.contains(&f.entry) { EntryCoverage::AddressTaken }
                else { EntryCoverage::Internal });
        }
        let catalog = catalog_digest(rows);
        for f in rows.iter_mut() { f.entry_witness.as_mut().expect("installed above").catalog = catalog; }
    }
    let mut expected = projections(rows,abi,&exposed);
    for f in rows {
        f.caller_ranges = expected.remove(&f.entry);
        f.unknown_callers = !f.caller_ranges.as_ref().is_some_and(|c| c.callers_closed);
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
        let root = Pc(arch_mips::MIPS.0,0xffff_ffff_8000_0800);
        let entry = Pc(root.0,0xffff_ffff_8000_1000);
        let mut rows = [FunctionSummary { entry:root,..Default::default() },FunctionSummary {entry,..Default::default()}];
        let roots = BTreeMap::from([(root.into(),"root".into())]);
        join(&mut rows,&arch_mips::O32,&roots,None,true,(&image,None),BTreeSet::new());
        assert_eq!(rows[1].entry_coverage,Some(EntryCoverage::AddressTaken));
        let mut forged = crate::Index { functions:rows.to_vec(),..Default::default() };
        forged.functions[1].entry_coverage = Some(EntryCoverage::Internal);
        assert!(validate(&forged,&arch_mips::O32).is_err());
        forged.functions[1].entry_witness.as_mut().expect("witness").escaped = false;
        assert!(validate(&forged,&arch_mips::O32).is_err());
        let mut rows = [FunctionSummary { entry:root,..Default::default() },FunctionSummary {entry,..Default::default()}];
        join(&mut rows,&arch_mips::O32,&BTreeMap::from([(Address::from(Pc(root.0,12)),"missing".into())]),
            None,true,(&image,None),BTreeSet::new());
        assert!(rows.iter().all(|r| r.entry_coverage.is_none()));
        Ok(())
    }
}
