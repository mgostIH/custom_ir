//! Stable evaluation metrics extracted from typed index evidence, independent of
//! the snapshot's wire representation. The index reader still enforces its own
//! supported schema. A change to metric semantics requires a scorecard version bump.

use std::{cell::OnceCell, collections::BTreeSet};

use ir_analysis::Pc;
use serde::Serialize;

use crate::{CURRENT_SCHEMA_VERSION, Completeness, EdgeKind, PublishedSummary, Index, SiteKind};

pub const SCORECARD_VERSION: u32 = 1;

#[derive(Debug, Serialize)]
pub struct Scorecard<'a> {
    pub scorecard_version: u32,
    pub index: IndexMetadata<'a>,
    pub totals: Metrics,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub functions: Option<Vec<FunctionScore<'a>>>,
}

#[derive(Debug, Serialize)]
pub struct IndexMetadata<'a> {
    pub schema_version: u32,
    pub sha1: &'a str,
    pub isa: &'a str,
    pub abi: &'a str,
    pub view: &'a str,
    pub function_count: usize,
    pub object_count: usize,
}

#[derive(Debug, Serialize)]
pub struct FunctionScore<'a> {
    /// Address identity, encoded as `[context, pc]`.
    pub entry: Pc,
    pub name: &'a str,
    pub metrics: Metrics,
}

/// Counts of evidence, not estimates of ground truth. Missing site inventories
/// contribute no sites. Unknown effects and failures count function rows; they
/// are independent flags, not disjoint categories.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
pub struct Metrics {
    /// Direct call records (including external targets), plus exhaustive
    /// computed/trampoline call sites not already recorded as direct at that PC.
    /// An indirect call contributes one site, not one count per target.
    pub resolved_calls: usize,
    pub closed_indirect: usize,
    pub partial_indirect: usize,
    pub open_indirect: usize,
    /// Partially evidenced sites with a dispatch slot; not distinct slot offsets.
    pub corroborated_slots: usize,
    pub unknown_call: usize,
    pub unknown_read: usize,
    pub unknown_write: usize,
    pub unresolved_local: usize,
    pub out_writes: usize,
    /// One record per register, regardless of the number of alternative places.
    pub return_origins: usize,
    /// Typed input and output registers, counted separately; not shapes.
    pub type_ports: usize,
    pub partial_types: usize,
    pub failures: usize,
}

impl Metrics {
    fn from_row(row: &PublishedSummary) -> Self {
        let direct = row.joined().calls.iter().filter(|edge| matches!(edge.kind, EdgeKind::Direct | EdgeKind::DirectExternal));
        let mut metrics = Self {
            resolved_calls: direct.clone().count(),
            unknown_call: usize::from(row.machine().effects.unknown_call),
            unknown_read: usize::from(row.machine().effects.unknown_read),
            unknown_write: usize::from(row.machine().effects.unknown_write),
            unresolved_local: usize::from(row.machine().local_unresolved),
            out_writes: row.out_writes().len(),
            return_origins: row.transfers().return_origins.len(),
            type_ports: row.local().input_types.len() + row.local().output_types.len(),
            partial_types: usize::from(row.local().partial_types),
            failures: usize::from(row.failure().is_some()),
            ..Self::default()
        };
        let direct_sources = OnceCell::<BTreeSet<Pc>>::new();
        for site in row.joined().indirect_sites.iter().flatten() {
            match site.completeness {
                Completeness::Exhaustive => {
                    metrics.closed_indirect += 1;
                    if matches!(site.kind, SiteKind::ComputedCall | SiteKind::TrampolineCall)
                        && site.source.is_none_or(|source| !direct_sources.get_or_init(|| direct.clone().map(|edge| edge.source).collect()).contains(&source))
                    {
                        metrics.resolved_calls += 1;
                    }
                }
                Completeness::Corroborated => {
                    metrics.partial_indirect += 1;
                    metrics.corroborated_slots += usize::from(site.evidence.slot.is_some());
                }
                Completeness::Open => metrics.open_indirect += 1,
            }
        }
        metrics
    }

    fn accumulate(&mut self, row: Self) {
        self.resolved_calls += row.resolved_calls;
        self.closed_indirect += row.closed_indirect;
        self.partial_indirect += row.partial_indirect;
        self.open_indirect += row.open_indirect;
        self.corroborated_slots += row.corroborated_slots;
        self.unknown_call += row.unknown_call;
        self.unknown_read += row.unknown_read;
        self.unknown_write += row.unknown_write;
        self.unresolved_local += row.unresolved_local;
        self.out_writes += row.out_writes;
        self.return_origins += row.return_origins;
        self.type_ports += row.type_ports;
        self.partial_types += row.partial_types;
        self.failures += row.failures;
    }
}

impl<'a> Scorecard<'a> {
    pub fn from_index(index: &'a Index, per_function: bool) -> Self {
        let mut totals = Metrics::default();
        let mut functions = per_function.then(|| Vec::with_capacity(index.functions.len()));
        for row in &index.functions {
            let metrics = Metrics::from_row(row);
            totals.accumulate(metrics);
            if let Some(functions) = &mut functions {
                functions.push(FunctionScore { entry: row.entry, name: &row.name, metrics });
            }
        }
        if let Some(functions) = &mut functions {
            functions.sort_unstable_by_key(|row| (row.entry.1, row.entry.0));
        }
        let header = &index.header;
        Self {
            scorecard_version: SCORECARD_VERSION,
            index: IndexMetadata {
                schema_version: if index.version == 0 { CURRENT_SCHEMA_VERSION } else { index.version },
                sha1: &header.semantic_contract.sha1, isa: &header.semantic_contract.isa, abi: &header.semantic_contract.abi, view: header.semantic_contract.view.as_str(),
                function_count: index.functions.len(), object_count: index.objects.len(),
            },
            totals,
            functions,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CallEdge, DispatchSlot, EffectFlags, IndirectEvidence, IndirectRecord, OutWrite, PlaceRoot, ReturnOrigin, ReturnPlace, SiteOrigin};

    #[test]
    fn counts_evidence_units_exactly_and_keeps_version_out_of_the_projection() {
        let edge = |source, kind, target| CallEdge { source: Pc(0, source), kind, target: Pc(0, target), reads: None, location: None, args: Vec::new() };
        let site = |kind, completeness, source, slot| IndirectRecord {
            block: None, source, kind, origin: SiteOrigin::TableRun, completeness, location: None,
            reason: None, targets: vec![Pc(0, 0x300), Pc(0, 0x400)],
            evidence: IndirectEvidence { slot, ..Default::default() },
        };
        let slot = Some(DispatchSlot { offset: 8, vptr: Some(0) });
        let place = |offset| ReturnPlace { root: PlaceRoot::EntryRegister, base: 0, register: 1, offset, stride: 0, word: 0,
            loaded_bits: 0, through: None, inner: Vec::new(), bounds: None };
        let mut index = Index { functions: vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(1, 0x100);
                fixture.fixture_failure("budget".into());
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x100);
                fixture.edit_machine().local_unresolved = true;
                fixture.edit_machine().effects = EffectFlags { unknown_call: true, unknown_read: true, unknown_write: true, ..Default::default() };
                fixture.edit_joined().calls = vec![edge(0x108, EdgeKind::TraceCall, 0x999), edge(0x104, EdgeKind::Direct, 0x200),
                    edge(0x110, EdgeKind::DirectExternal, 0x400), edge(0x114, EdgeKind::IndirectTable, 0x400)];
                fixture.edit_joined().indirect_sites = Some(vec![
                    site(SiteKind::ComputedCall, Completeness::Exhaustive, Some(Pc(0, 0x104)), None),
                    site(SiteKind::TrampolineCall, Completeness::Exhaustive, None, None),
                    site(SiteKind::ComputedCall, Completeness::Exhaustive, Some(Pc(0, 0x114)), None),
                    site(SiteKind::IndirectJump, Completeness::Exhaustive, None, None),
                    site(SiteKind::ComputedCall, Completeness::Corroborated, None, slot),
                    site(SiteKind::IndirectJump, Completeness::Corroborated, None, None),
                    site(SiteKind::ComputedCall, Completeness::Open, None, slot),
                ]);
                fixture.edit_local().input_types = [1, 2].map(|reg| (reg, crate::PortType { scalar: crate::PortScalar::Unknown, width: Some(32), ..Default::default() })).into();
                fixture.edit_local().output_types = [(1, crate::PortType { scalar: crate::PortScalar::Unknown, width: Some(32), ..Default::default() })].into();
                fixture.edit_transfers().return_origins = vec![ReturnOrigin { register: 0, places: vec![place(0), place(4)] }];
                fixture.edit_local().shapes = vec![crate::Shape::default()];
                fixture.edit_local().partial_types = true;
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(2, 0x80);
                *fixture.edit_out_writes() = vec![OutWrite { register: 0, offset: 4, bits: 32, big_endian: false,
                    return_min_bytes: None,
                    value: None, places: vec![place(0)], dispatch_table: None }];
                fixture.edit_machine().effects = EffectFlags { unknown_read: true, ..Default::default() };
                fixture
            },
        ], ..Default::default() };
        let expected = Metrics {
            resolved_calls: 4, closed_indirect: 4, partial_indirect: 2, open_indirect: 1, corroborated_slots: 1,
            unknown_call: 2, unknown_read: 3, unknown_write: 2, unresolved_local: 2, out_writes: 1,
            return_origins: 1, type_ports: 3, partial_types: 1, failures: 1,
        };
        let report = Scorecard::from_index(&index, true);
        assert_eq!(report.index.schema_version, CURRENT_SCHEMA_VERSION);
        assert_eq!(report.totals, expected);
        let rows = report.functions.expect("per-function report");
        assert_eq!(rows.iter().map(|row| row.entry).collect::<Vec<_>>(), [Pc(2, 0x80), Pc(0, 0x100), Pc(1, 0x100)]);
        assert_eq!(rows[0].metrics, Metrics { out_writes: 1, unknown_read: 1, ..Metrics::default() });
        assert_eq!(rows[1].metrics, Metrics { out_writes: 0, unknown_call: 1, unknown_read: 1, unknown_write: 1,
            unresolved_local: 1, failures: 0, ..expected });
        assert_eq!(rows[2].metrics, Metrics { unknown_call: 1, unknown_read: 1, unknown_write: 1,
            unresolved_local: 1, failures: 1, ..Metrics::default() });

        let before = serde_json::to_value(Scorecard::from_index(&index, true)).expect("serializable scorecard");
        index.version = CURRENT_SCHEMA_VERSION + 1;
        index.functions.reverse();
        let after = serde_json::to_value(Scorecard::from_index(&index, true)).expect("serializable scorecard");
        assert_eq!(after["index"]["schema_version"], CURRENT_SCHEMA_VERSION + 1);
        assert_eq!(before["totals"], after["totals"]);
        assert_eq!(before["functions"], after["functions"]);
    }
}
