//! V25 stores common evidence once. A reference is only an encoding: its
//! expansion must pass the same pre-join validation and result digest as a
//! standalone component. Never infer SCC facts from the joined row.
use super::*;
use crate::{ExportTable, Pc};
use std::collections::BTreeSet;

// Preserve the distinction between absent evidence, a width-specific top,
// and a positive abstract fact. The validator checks each lane against its
// caller, ABI and independently recorded observation after expansion.
#[derive(Serialize, Deserialize)]
enum Value { Top(ir_core::ast::Width), Fact(AbsVal) }

impl Serialize for Passed {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let value = self.value.map(|v| if v == AbsVal::top(v.width()) { Value::Top(v.width()) } else { Value::Fact(v) });
        (Pc::from(self.caller), self.block, Pc::from(self.callee), self.register, value, &self.place).serialize(s)
    }
}

impl<'de> Deserialize<'de> for Passed {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        type Lane = (Pc, BlockId, Pc, u16, Option<Value>, Option<Place>);
        let (caller, block, callee, register, value, place) = Lane::deserialize(d)?;
        let value = value.map(|v| match v { Value::Top(width) => AbsVal::top(width), Value::Fact(v) => v });
        Ok(Self { caller: caller.into(), block, callee: callee.into(), register, value, place })
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Component<D, I, M, U, P> {
    digest: D,
    inputs: I,
    members: Vec<M>,
    uses: U,
    passed: P,
    summary_digest: [u8; 32],
    variant_nodes: usize,
    trampoline_lookups: usize,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Member<R, E, C, X> {
    row: R,
    returning_saved: u64,
    edges: E,
    code: C,
    export: X,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Evidence<R, S> { Inline(R), Shared(S) }

#[derive(Debug, Serialize)]
struct Notes<'a>(#[serde(with = "crate::compact::diagnostics")] &'a [String]);
#[derive(Debug, Deserialize)]
struct OwnedNotes(#[serde(with = "crate::compact::diagnostics")] Vec<String>);

type Edges = Vec<(Option<BlockId>, CallEdge)>;
#[derive(Debug, Serialize)]
struct Uses<'a>(#[serde(with = "pairs")] &'a BTreeMap<Address, CallerUse>);
#[derive(Debug, Deserialize)]
struct OwnedUses(#[serde(with = "pairs")] BTreeMap<Address, CallerUse>);

type BorrowedMember<'a> = Member<Evidence<&'a FunctionSummary, (Pc, &'a str, Notes<'a>)>, &'a Edges,
    &'a Option<Collected>, Evidence<&'a Option<ExportSummary>, usize>>;
type OwnedMember = Member<Evidence<Box<FunctionSummary>, (Pc, String, OwnedNotes)>, Edges,
    Option<Collected>, Evidence<Option<ExportSummary>, usize>>;
#[derive(Debug, Serialize)]
pub(crate) struct Borrowed<'a>(Component<&'a str, &'a InputDigests, BorrowedMember<'a>, Uses<'a>, &'a [Passed]>);
#[derive(Debug, Deserialize)]
pub(crate) struct Owned(Component<String, InputDigests, OwnedMember, OwnedUses, Vec<Passed>>);

impl SccRecord {
    pub(crate) fn archive<'a>(&'a self, rows: &[&FunctionSummary], exports: &BTreeMap<Pc, (usize, &ExportSummary)>) -> Borrowed<'a> {
        let members = self.members.iter().map(|m| {
            let f = &m.row;
            let row = if rows.binary_search_by_key(&f.entry, |r| r.entry).is_ok_and(|i| f.same_component(rows[i])) {
                Evidence::Shared((f.entry, f.name.as_str(), Notes(&f.diagnostics)))
            } else { Evidence::Inline(f) };
            let export = match (m.export.as_ref(), exports.get(&f.entry)) {
                (Some(summary), Some(&(i, published))) if published == summary => Evidence::Shared(i),
                _ => Evidence::Inline(&m.export),
            };
            Member { row, returning_saved: m.returning_saved, edges: &m.edges, code: &m.code, export }
        }).collect();
        Borrowed(Component { digest: &self.digest, inputs: &self.inputs, members, uses: Uses(&self.uses), passed: &self.passed,
            summary_digest: self.summary_digest, variant_nodes: self.variant_nodes, trampoline_lookups: self.trampoline_lookups })
    }
}

impl Owned {
    pub(crate) fn expand(self, rows: &[FunctionSummary], exports: Option<&ExportTable>, seen: &mut BTreeSet<Pc>) -> Result<SccRecord, String> {
        let data = self.0;
        let mut members = Vec::with_capacity(data.members.len());
        for m in data.members {
            // Bound expansion before cloning. No published row or export may
            // supply more than one member per independently checked partition.
            let entry = match &m.row { Evidence::Inline(row) => row.entry, Evidence::Shared((entry, ..)) => *entry };
            if !seen.insert(entry) { return Err(format!("two component records list member {entry}")); }
            let row = match m.row {
                Evidence::Inline(row) => *row,
                Evidence::Shared((_, name, OwnedNotes(diagnostics))) => {
                    let i = rows.binary_search_by_key(&entry, |r| r.entry).map_err(|_| "missing shared replay row")?;
                    rows[i].pre_join(name, diagnostics)
                }
            };
            let export = match m.export {
                Evidence::Inline(summary) => summary,
                Evidence::Shared(i) => Some(exports.and_then(|table| table.symbols.get(i))
                    .filter(|symbol| symbol.entry == Some(entry)).and_then(|symbol| symbol.summary.clone())
                    .ok_or("missing shared replay export")?),
            };
            members.push(MemberRecord { row, returning_saved: m.returning_saved, edges: m.edges, code: m.code, export });
        }
        Ok(SccRecord { digest: data.digest, inputs: data.inputs, members, uses: data.uses.0, passed: data.passed,
            summary_digest: data.summary_digest, variant_nodes: data.variant_nodes, trampoline_lookups: data.trampoline_lookups })
    }
}
