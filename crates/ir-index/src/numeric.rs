//! Numeric projections of the SCC value lattice. The solver already imports
//! `Scheme::return_values` at continuations, including link-mode checks. Keep
//! a single source of truth: the wire ABI projection must agree with it.
use crate::{FunctionSummary, RegisterFact};
use arch_common::{Abi, Lifter};
use ir_analysis::value::AbsVal;
use ir_core::{ast::{RegId, Width}, provenance::Address};
use ir_passes::ReadOnlyImage;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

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
            || row.effects.unresolved_indirect || row.linked_library { return None; }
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

    fn project(row: &FunctionSummary, abi: &Abi<'_>, closed: bool) -> Option<Self> {
        let sites = row.caller_arguments.iter().map(|a| a.sites).max()?;
        let registers: Vec<_> = row.caller_arguments.iter().filter(|a| a.sites == sites && abi.is_arg_register(RegId(a.register)))
            .filter_map(|a| a.value).filter(|f| f.domain().is_some_and(|v| v != AbsVal::top(v.width()))).collect();
        (!registers.is_empty()).then_some(Self { sites, registers, callers_closed: closed })
    }
}

impl FunctionSummary {
    pub(crate) fn validate_numeric(&self, model: Option<(&dyn Lifter, &Abi<'_>)>) -> Result<(), String> {
        if self.accesses.iter().any(|a| a.index_register.is_some() && (a.write || a.cell || a.stride <= 0
            || a.index_kind.as_deref() != Some("value") || a.site.is_none()
            || a.index_register.is_some_and(|r| model.is_some_and(|(l,_)| l.register(RegId(r)).is_none()))))
            || self.delegated_accesses.iter().any(|d| d.access.index_register.is_some() || d.access.site.is_some()) {
            return Err("invalid table entry-register provenance".into());
        }
        if self.caller_ranges.is_none() && self.return_range.is_none() { return Ok(()); }
        let (lifter, abi) = model.ok_or("unknown scalar register model")?;
        let invalid = |facts: &[RegisterFact]| facts.is_empty() || facts.len() > 32
            || !facts.is_sorted_by_key(|f| f.register) || facts.iter().any(|f| {
                lifter.register(RegId(f.register)).is_none_or(|d| d.width.bits() != f.bits)
                    || f.domain().is_none_or(|v| v == AbsVal::top(v.width()))
            });
        if let Some(r) = &self.return_range && (invalid(&r.registers) || ReturnRange::project(self, abi).as_ref() != Some(r)) {
            return Err(format!("invalid return range at {}", self.entry));
        }
        if let Some(c) = &self.caller_ranges && (self.failure.is_some() || c.sites == 0 || invalid(&c.registers)
            || c.callers_closed == self.unknown_callers || c.callers_closed && (self.caller_arguments_incomplete
                || self.unmodeled || self.direct_inputs_incomplete || self.declared || self.proved_receipt || self.linked_library
                || self.effects.unknown_call || self.local_unresolved || self.effects.unresolved_indirect
                || !self.method_slots.is_empty() || self.method_slots_truncated)
            || CallerRanges::project(self, abi, c.callers_closed).as_ref() != Some(c)) {
            return Err(format!("invalid caller ranges at {}", self.entry));
        }
        Ok(())
    }
}

/// A control destination is not an address-taken use. Non-control immediates
/// (including canonical folded constants) and edge payloads may be.
pub(crate) fn data_literals(f: &ir_core::ast::Function) -> Vec<u64> {
    use ir_core::ast::{Op, Operand};
    let mut values = Vec::new();
    for b in &f.blocks {
        for inst in &b.insts {
            if let Op::Const(v) = &inst.op && v.width().bits() <= 64 { values.push(v.low_u64()); }
        }
        let args = b.insts.iter().flat_map(|inst| &inst.args).chain(b.term.edges().flat_map(|e| &e.args));
        for arg in args {
            if let Operand::Imm(v) = arg && v.width().bits() <= 64 { values.push(v.low_u64()); }
        }
    }
    values.sort_unstable();
    values.dedup();
    values
}

/// A closed classification needs complete entry coverage and no outstanding
/// transfer that could call back into the image. Never infer it from indegree.
pub(crate) fn join(rows: &mut [FunctionSummary], abi: &Abi<'_>, roots: &BTreeMap<Address, String>,
    exports: Option<&BTreeSet<Address>>, complete: bool, (rom,data): (&ReadOnlyImage<'_>,Option<&ReadOnlyImage<'_>>),
    mut exposed: BTreeSet<u64>) {
    let closed = complete && rows.iter().all(|f| f.failure.is_none() && !f.unmodeled && !f.local_unresolved
        && !f.effects.unknown_call && !f.effects.unresolved_indirect && !f.linked_library
        && !f.declared && !f.proved_receipt && !f.data_refs_truncated && !f.call_args_truncated
        && !f.effects.arch_host_observer && !f.effects.host_observer && !f.direct_inputs_incomplete
        && f.calls.iter().all(|e| e.kind != crate::EdgeKind::DirectExternal)
        && f.indirect_sites.iter().flatten().all(|s| s.completeness == crate::Completeness::Exhaustive));
    if closed && rows.len() > roots.len() {
        let addresses: BTreeSet<_> = rows.iter().map(|f| f.entry.1 & !1).collect();
        let mut mark = |v: u64| { if addresses.contains(&(v & !1)) { exposed.insert(v & !1); } };
        for f in rows.iter() {
            for e in &f.calls {
                if !e.kind.is_direct() { mark(e.target.1); }
                for a in &e.args { if let crate::CallArgValue::Const { v } = a.value { mark(v); } }
            }
            for site in f.indirect_sites.iter().flatten() { for t in &site.targets { mark(t.1); } }
            for r in &f.data_refs { mark(r.addr); }
            for d in &f.field_deps { if d.effect == crate::Mutation::ConstWrite { mark(d.amount); } }
            for r in &f.returns { if r.unsigned.0 == r.unsigned.1 { mark(r.unsigned.0); } }
        }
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
    }
    for row in rows {
        let entry = row.entry.into();
        let sealed = closed && !row.caller_arguments_incomplete && !roots.contains_key(&entry)
            && !exports.is_some_and(|x| x.contains(&entry)) && !exposed.contains(&(row.entry.1 & !1))
            && row.method_slots.is_empty() && !row.method_slots_truncated;
        row.caller_ranges = CallerRanges::project(row, abi, sealed);
        if row.caller_ranges.is_some() { row.unknown_callers = !sealed; }
    }
}
