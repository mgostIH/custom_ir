//! Content-addressed reuse of strongly connected components across builds
//! (`--reuse-index`). A component's digest covers what its analysis reads:
//! its members' canonical bodies, provenance and catalog records; the build's
//! options, read-only image, entry set and code-pointer context (through a
//! global digest); and the digests of the components and linked exports it
//! calls. A component whose digest an earlier build recorded takes that
//! build's record in place of its analysis: its rows as it left them, its
//! call edges, its code-pointer facts, and the evidence its call sites gave
//! its callees, replayed where the component falls in the callee-first order.
//! Type schemes and effect summaries are not recorded, so a component that is
//! analyzed again takes every component it calls with it.

use std::collections::{BTreeMap, BTreeSet};

use ir_analysis::effects::{ExportSummary, Place};
use ir_analysis::value::AbsVal;
use ir_core::{ast::BlockId, provenance::Address};
use serde::{Deserialize, Serialize};

use super::{CallerUse, codeptr::Collected};
use crate::{CallEdge, FunctionSummary};

/// A map as a list of pairs, for keys JSON cannot name.
pub(super) mod pairs {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::collections::BTreeMap;

    pub fn serialize<K: Serialize, V: Serialize, S: Serializer>(map: &BTreeMap<K, V>, s: S) -> Result<S::Ok, S::Error> {
        s.collect_seq(map.iter())
    }

    pub fn deserialize<'de, K: Deserialize<'de> + Ord, V: Deserialize<'de>, D: Deserializer<'de>>(d: D) -> Result<BTreeMap<K, V>, D::Error> {
        Ok(Vec::<(K, V)>::deserialize(d)?.into_iter().collect())
    }
}

/// [`pairs`] one level down.
pub(super) mod nested_pairs {
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use std::collections::BTreeMap;

    pub fn serialize<K: Serialize, J: Serialize, V: Serialize, S: Serializer>(
        map: &BTreeMap<K, BTreeMap<J, V>>, s: S,
    ) -> Result<S::Ok, S::Error> {
        s.collect_seq(map.iter().map(|(key, inner)| (key, inner.iter().collect::<Vec<_>>())))
    }

    pub fn deserialize<'de, K, J, V, D>(d: D) -> Result<BTreeMap<K, BTreeMap<J, V>>, D::Error>
    where K: Deserialize<'de> + Ord, J: Deserialize<'de> + Ord, V: Deserialize<'de>, D: Deserializer<'de> {
        Ok(Vec::<(K, Vec<(J, V)>)>::deserialize(d)?.into_iter().map(|(key, inner)| (key, inner.into_iter().collect())).collect())
    }
}

/// What one component's analysis left behind (see the module documentation).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SccRecord {
    /// SHA-1 (hex) of everything the component's analysis read.
    pub digest: String,
    pub(super) members: Vec<MemberRecord>,
    /// What its members' call sites told each callee, merged.
    #[serde(with = "pairs")]
    pub(super) uses: BTreeMap<Address, CallerUse>,
    /// Register contents at its members' call sites, in the order observed.
    pub(super) passed: Vec<Passed>,
    /// Type-variant nodes it installed for its callers.
    pub(super) variant_nodes: usize,
    /// Distinct trampoline evaluations its members' code-pointer collection
    /// looked up: what a replay leaves the shared budget to spend elsewhere.
    pub(super) trampoline_lookups: usize,
}

impl SccRecord {
    /// A replayable record has a digest, members in ascending order, and
    /// valid code-pointer locations.
    pub fn validate(&self) -> Result<(), String> {
        self.validate_with_model(None)
    }

    pub(crate) fn validate_with_model(&self, model: Option<(&dyn arch_common::Lifter, &arch_common::Abi<'_>)>) -> Result<(), String> {
        if self.digest.len() != 40 || !self.digest.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err("a component record's digest is no SHA-1".into());
        }
        if self.members.is_empty() || self.members.windows(2).any(|pair| pair[0].row.entry >= pair[1].row.entry) {
            return Err(format!("component record {} lists no members, or not in order", self.digest));
        }
        for code in self.members.iter().filter_map(|member| member.code.as_ref()) {
            code.validate().map_err(|error| format!("component record {}: {error}", self.digest))?;
        }
        for member in &self.members {
            member.row.validate_out_writes()?;
            member.row.validate_refs()?;
            if member.row.calls.iter().chain(member.edges.iter().map(|(_, edge)| edge))
                .any(|edge| !edge.validate_args(member.row.failure.is_some(), model))
            {
                return Err(format!("invalid direct call-site arguments in component {}", self.digest));
            }
            if let Some(export) = &member.export {
                export.validate_remainder_claims()?;
                // Dispatch windows are checked again after rebuilding the
                // export table; here validate the field's scope and shape.
                export.validate_dispatch_tables(|_, _, _| true)?;
            }
        }
        Ok(())
    }

    /// Members' entries, in the component's order.
    pub fn entries(&self) -> impl Iterator<Item = ir_analysis::Pc> + '_ {
        self.members.iter().map(|member| member.row.entry)
    }
}

/// One member as the component left it, before callers' evidence joins it.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct MemberRecord {
    pub row: FunctionSummary,
    pub edges: Vec<(Option<BlockId>, CallEdge)>,
    pub code: Option<Collected>,
    /// What it exports to other images, where the build exported it.
    pub export: Option<ExportSummary>,
}

/// A register's content at a call site: `callee`'s known-caller evidence.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Passed {
    pub callee: Address,
    pub register: u16,
    pub value: Option<AbsVal>,
    pub place: Option<Place>,
}

/// The digest of a byte string, as lowercase hex.
pub(super) fn hex_sha1(bytes: &[u8]) -> String {
    arch_common::image_sha1(bytes).iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Components analyzed again: those `known` does not mark, and every
/// component they call, transitively. `callees` lists each component's
/// callee components, all of them earlier in the callee-first order.
pub(super) fn analyzed_again(known: &[bool], callees: &[BTreeSet<usize>]) -> Vec<bool> {
    let mut again: Vec<bool> = known.iter().map(|&known| !known).collect();
    for id in (0..known.len()).rev() {
        if again[id] {
            for &callee in &callees[id] {
                again[callee] = true;
            }
        }
    }
    again
}
