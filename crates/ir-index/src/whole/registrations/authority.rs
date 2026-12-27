//! Authority-conflict exclusion and witness/contract annotations for secondary
//! discovery partitions.
use std::collections::{BTreeMap, BTreeSet};

use super::{CallbackWitness, PartitionPlan, plan_partition};
use crate::{EdgeKind, Pc, PublishedSummary, whole};
use arch_common::Abi;
use ir_core::provenance::Address;

const MAX_AUTHORITY_REBUILDS: usize = 4;
const AUTHORITY_NOTE_PREFIX: &str = "import-callback-authority: ";
const MAX_AUTHORITY_PREVIEW: usize = 8;

fn direct_callees(row: &PublishedSummary) -> impl Iterator<Item = Pc> + '_ {
    row.call_facts().direct.iter().map(|s| s.1).chain(
        row.joined()
            .calls
            .iter()
            .filter(|e| matches!(e.kind, EdgeKind::Direct | EdgeKind::DirectExternal))
            .map(|e| e.target),
    )
}

/// Identify secondary callback rows that would violate `validate_static_closure`,
/// `validate_static_components`, or cross-row `evidence_dependencies` against
/// the existing primary/leaf partition, leaving primary and leaf rows untouched.
///
/// The caller still rebuilds surviving entries whenever the returned map is
/// non-empty so whole-program state that is not captured as a direct edge to
/// an excluded row (for example registry catalogs, writer accounting,
/// transitive global footprints, or authority classification) is recomputed
/// strictly from the surviving partition.
fn exclude_authority_conflicts(
    primary: &[PublishedSummary],
    rows: &mut Vec<PublishedSummary>,
) -> BTreeMap<Pc, &'static str> {
    if rows.is_empty() {
        return BTreeMap::new();
    }

    let mut excluded: BTreeMap<Pc, &'static str> = BTreeMap::new();
    loop {
        let mut drop_now: BTreeMap<Pc, &'static str> = BTreeMap::new();
        let restricted: BTreeSet<Pc> = primary
            .iter()
            .chain(rows.iter())
            .filter(|r| r.authority().is_restricted())
            .map(|r| r.entry)
            .collect();
        let callback_restricted: BTreeSet<Pc> = rows
            .iter()
            .filter(|r| r.authority().is_restricted())
            .map(|r| r.entry)
            .collect();
        for p in primary {
            if !p.authority().is_restricted() && !p.authority().is_opaque() {
                for callee in direct_callees(p) {
                    if callback_restricted.contains(&callee) {
                        drop_now
                            .entry(callee)
                            .or_insert("restricted-callee-of-nonrestricted-row");
                    }
                }
            }
        }
        for row in rows.iter() {
            if row.authority().is_opaque() && !direct_callees(row).any(|c| restricted.contains(&c))
            {
                drop_now
                    .entry(row.entry)
                    .or_insert("opaque-without-restricted-callee");
            }
            let redirect_deps = row
                .call_facts()
                .redirects
                .iter()
                .flat_map(|&(_, linked, original)| [linked, original]);
            // Keep `direct_callees` alongside `evidence_dependencies` because
            // `evidence_dependencies` omits `global_callees` on rows whose
            // transitive global footprint is already opaque.
            let mut depends_on_excluded = direct_callees(row)
                .chain(redirect_deps)
                .any(|c| excluded.contains_key(&c) || drop_now.contains_key(&c));
            if !depends_on_excluded {
                row.evidence_dependencies(|c| {
                    if excluded.contains_key(&c) || drop_now.contains_key(&c) {
                        depends_on_excluded = true;
                    }
                });
            }
            if depends_on_excluded {
                drop_now
                    .entry(row.entry)
                    .or_insert("depends-on-excluded-callback");
            }
        }
        let all: Vec<&PublishedSummary> = primary.iter().chain(rows.iter()).collect();
        let by_entry: BTreeMap<Pc, usize> =
            all.iter().enumerate().map(|(i, r)| (r.entry, i)).collect();
        let edges: Vec<Vec<usize>> = all
            .iter()
            .map(|r| {
                direct_callees(r)
                    .filter_map(|pc| by_entry.get(&pc).copied())
                    .collect()
            })
            .collect();
        for members in ir_analysis::module::components::callee_first(&edges) {
            if let [first, rest @ ..] = members.as_slice()
                && !rest.is_empty()
                && rest.iter().any(|&i| {
                    let (a, b) = (all[i].authority(), all[*first].authority());
                    (a.is_restricted() || b.is_restricted()) && a != b
                })
            {
                for &idx in &members {
                    let pc = all[idx].entry;
                    if idx >= primary.len() {
                        drop_now.entry(pc).or_insert("mixed-authority-scc");
                    }
                }
            }
        }
        if drop_now.is_empty() {
            break;
        }
        rows.retain(|row| !drop_now.contains_key(&row.entry));
        for (pc, reason) in drop_now {
            excluded.entry(pc).or_insert(reason);
        }
    }
    excluded
}

fn format_authority_note(excluded: &BTreeMap<Pc, &'static str>) -> Option<String> {
    if excluded.is_empty() {
        return None;
    }
    let preview: Vec<String> = excluded
        .iter()
        .take(MAX_AUTHORITY_PREVIEW)
        .map(|(pc, reason)| format!("{:#x}:{reason}", pc.1))
        .collect();
    let more = excluded.len().saturating_sub(preview.len());
    let suffix = if more == 0 {
        String::new()
    } else {
        format!(",+{more}")
    };
    Some(format!(
        "{AUTHORITY_NOTE_PREFIX}excluded={} sample=[{}{suffix}]",
        excluded.len(),
        preview.join(","),
    ))
}

fn annotate_known_targets(functions: &mut [PublishedSummary], plan: &PartitionPlan) {
    if plan.already_known.is_empty() {
        return;
    }
    for row in functions {
        let target = Address::from(row.entry);
        if let Some(witnesses) = plan.already_known.get(&target) {
            for witness in witnesses {
                row.add_publication_note(witness.format_note());
            }
        }
        if let Some(omitted) = plan.omitted_note(target) {
            row.add_publication_note(omitted);
        }
    }
}

/// Publish only a conflict-free secondary partition. A declined row can have
/// affected the registry, global closure or writer accounting of *any* other
/// row: rebuild the survivors without it rather than filtering a joined result.
pub fn publish_partition(
    functions: &mut Vec<PublishedSummary>,
    profile: &mut whole::RunProfile,
    abi: &Abi<'_>,
    witnesses: Vec<CallbackWitness>,
    remaining: usize,
    mut analyze: impl FnMut(
        &BTreeMap<Address, String>,
    ) -> Result<(Vec<PublishedSummary>, whole::RunProfile), String>,
) -> Result<Vec<String>, String> {
    let known: BTreeSet<Address> = functions
        .iter()
        .map(|row| Address::from(row.entry))
        .collect();

    let plan = plan_partition(witnesses, &known, remaining);
    annotate_known_targets(functions, &plan);
    let mut notes = Vec::new();
    if let Some(budget_note) = plan.budget_note() {
        notes.push(budget_note);
    }
    if plan.selected.is_empty() {
        return Ok(notes);
    }
    let mut entries: BTreeMap<Address, String> = plan
        .selected
        .keys()
        .map(|&at| (at, format!("{:#x}", at.pc)))
        .collect();

    let mut excluded_all = BTreeMap::new();
    for _ in 0..=MAX_AUTHORITY_REBUILDS {
        let (mut rows, run) = analyze(&entries)?;
        profile.absorb_leaf_pass(run);
        let excluded = exclude_authority_conflicts(functions, &mut rows);
        if excluded.is_empty() {
            for row in &mut rows {
                let target = Address::from(row.entry);
                if let Some(witnesses) = plan.selected.get(&target) {
                    for witness in witnesses {
                        row.add_publication_note(witness.format_note());
                    }
                }
                if let Some(omitted) = plan.omitted_note(target) {
                    row.add_publication_note(omitted);
                }
            }
            whole::append_partition(functions, rows, abi);

            entries.clear();
            break;
        }
        for (pc, reason) in excluded {
            entries.remove(&Address::from(pc));
            excluded_all.entry(pc).or_insert(reason);
        }
        if entries.is_empty() {
            break;
        }
    }
    for &addr in entries.keys() {
        excluded_all.insert(Pc::from(addr), "authority-rebuild-limit");
    }
    notes.extend(format_authority_note(&excluded_all));
    Ok(notes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::summary::ReadAuthority;

    #[test]
    fn mixed_authority_cycle_drops_only_secondary_members_and_dependents() {
        let row = |entry, target, authority| {
            let mut row = PublishedSummary::fixture();
            row.edit_identity().entry = Pc(0, entry);
            row.fixture_authority(authority);
            row.edit_call_facts().direct.push((0, Pc(0, target), None));
            row
        };
        let primary = [row(1, 2, ReadAuthority::BoundDispatchOnly)];
        let mut callbacks = vec![
            row(2, 1, ReadAuthority::UnboundStaticOnly),
            row(3, 2, ReadAuthority::UnboundStaticOnly),
            row(4, 5, ReadAuthority::Numeric),
        ];
        let excluded = exclude_authority_conflicts(&primary, &mut callbacks);
        assert_eq!(excluded[&Pc(0, 2)], "mixed-authority-scc");
        assert_eq!(excluded[&Pc(0, 3)], "depends-on-excluded-callback");
        assert_eq!(
            callbacks.iter().map(|r| r.entry).collect::<Vec<_>>(),
            [Pc(0, 4)]
        );
    }
}
