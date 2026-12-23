use super::*;
use super::super::pipeline::PublicationBudget;

struct Allowance {
    targets: PublicationBudget,
    // Pending exhaustive proofs take priority over provisional evidence.
    // These can exceed the limit and do not hold actual reservations.
    pending_proofs: usize,
    written_writers: usize,
}

struct FunctionPublication<'a> {
    profile: &'a mut IndirectProfile,
    uncorroborated: &'a mut BTreeSet<(Address, BlockId)>,
    tables: &'a mut BTreeSet<Location>,
    locations: &'a mut BTreeSet<Location>,
    edges: &'a mut BTreeMap<Address, Vec<CallEdge>>,
    targets_seen: &'a mut BTreeSet<Address>,
    boot_memory: Option<crate::BootMemory>,
    no_targets: &'a BTreeSet<Address>,
    no_discovery: &'a BTreeMap<Address, bool>,
    allowance: Allowance,
}

impl FunctionPublication<'_> {
    fn jumps(&mut self, context: &mut JoinContext<'_, '_, '_>, function: Address, item: &Collected,
        rows: &mut Vec<IndirectRecord>,
    ) {
        let Self { profile, uncorroborated, tables, locations, edges, targets_seen, boot_memory, no_targets, .. } = self;
        let (boot_memory, no_targets) = (*boot_memory, &**no_targets);
        let Allowance { targets: budget, pending_proofs, written_writers } = &mut self.allowance;
        let tail_sites: BTreeMap<BlockId, &IndirectSite> = item.facts.tail_sites.iter().map(|s| (s.block, s)).collect();
        for jump in &item.discovery.jumps {
            let mut row = IndirectRecord {
                block: jump.block.map(|b| b.0), source: jump.source, kind: SiteKind::IndirectJump,
                origin: if jump.constant { SiteOrigin::Constant } else if jump.table.is_some() { SiteOrigin::Table } else { SiteOrigin::Unclassified },
                completeness: Completeness::Open, reason: Some(IndirectReason::ResidualIndirectJump),
                location: jump.table, targets: Vec::new(),
                evidence: IndirectEvidence::default(),
            };
            if !jump.closed && let Some(&site) = jump.residual.and_then(|b| tail_sites.get(&b))
                && (jump.targets.is_empty() || site.forwarded && matches!(site.origin, Some(Origin::Constant(_) | Origin::Table { .. }))
                    || matches!(site.origin, None | Some(Origin::Slot { .. } | Origin::ParameterTable(_)))
                    || site.conditions.open_call_preservation && matches!(site.origin, Some(Origin::Table { .. })))
            {
                row.source = row.source.or_else(|| item.sources.get(&site.block).copied());
                row.evidence.conditions = site.conditions.into();
                join_conditions(&mut row.evidence.conditions, (context.premises)(function));
                let mut conditional = !site.conditions.is_empty();
                let cap = MAX_WRITERS_PER_SITE.min(MAX_WRITERS_PER_FUNCTION - *written_writers);
                let mut initial_only = BTreeSet::new();
                let mut abi_only = BTreeSet::new();
                profile.tail_jumps += usize::from(matches!(site.origin,
                    Some(Origin::Field(_) | Origin::Slot { .. } | Origin::ParameterTable(_))));
                let (kind, targets, location) = match &site.origin {
                    Some(Origin::Constant(target)) if site.forwarded => {
                        row.origin = SiteOrigin::Constant;
                        row.reason = Some(IndirectReason::GuardDispatchRegisterForwarding);
                        targets_seen.insert(*target);
                        (Some(EdgeKind::IndirectAbi), Some(Rc::new(BTreeSet::from([*target]))), None)
                    }
                    Some(Origin::Table { location, targets, .. }) if site.conditions.open_call_preservation => {
                        row.origin = SiteOrigin::TableRun;
                        row.location = Some(location.base);
                        row.reason = Some(if site.forwarded { IndirectReason::GuardDispatchRegisterForwarding }
                            else { IndirectReason::CandidatesNotExhaustive });
                        tables.insert(*location);
                        targets_seen.extend(targets.iter().copied());
                        (Some(EdgeKind::IndirectAbi), Some(Rc::new(targets.iter().copied().collect())), Some(location.base))
                    }
                    Some(Origin::Field(location)) => {
                        row.origin = SiteOrigin::Field;
                        row.location = Some(location.base);
                        locations.insert(*location);
                        if let Some(FieldAnswer { targets, writers, omitted, scan_incomplete, conditions, initial }) =
                            context.stored(location, item, site, cap)
                        {
                            initial_only = initial;
                            conditional |= conditions.abi();
                            join_conditions(&mut row.evidence.conditions, conditions);
                            row.evidence.writers = writers;
                            row.evidence.placement_witnesses_omitted = omitted;
                            row.evidence.scan_incomplete = scan_incomplete;
                            context.callback_index.take_limits(&mut row.evidence);
                            row.reason = Some(if conditions.initial_data_section { IndirectReason::InitialDataCallbackField }
                                else if targets.is_empty() { IndirectReason::NoAdmittedStoredCodePointers }
                                else { IndirectReason::CandidatesNotExhaustive });
                            if targets.is_empty() { uncorroborated.insert((function, site.block)); }
                            targets_seen.extend(targets.iter().copied());
                            (Some(EdgeKind::IndirectField), Some(Rc::new(targets)), Some(location.base))
                        } else {
                            profile.join_limited += 1;
                            row.evidence.scan_incomplete = true;
                            row.reason = Some(IndirectReason::JoinBudgetCapped);
                            (None, None, Some(location.base))
                        }
                    }
                    Some(Origin::Slot { offset, access, vptr, linked_table }) => {
                        row.origin = SiteOrigin::TableRun;
                        let (targets, budget_empty, abi) = context.dispatch_slot(Consumer { function, item, site },
                            Dispatch { offset: *offset, access: *access, linked_table: *linked_table, vptr: *vptr },
                            SlotEvidence { cap, row: &mut row, initial_only: &mut initial_only, abi_only: &mut abi_only }, |targets, leaf| {
                                let count = jump.targets.len() + targets.iter().filter(|a| !jump.targets.contains(a)).count()
                                    + usize::from(!targets.contains(&leaf) && !jump.targets.contains(&leaf));
                                count <= budget.remaining().saturating_sub(*pending_proofs)
                            });
                        conditional |= abi;
                        if budget_empty {
                            row.evidence.scan_incomplete = true;
                            row.reason = Some(IndirectReason::JoinBudgetCapped);
                            profile.join_limited += 1;
                        } else if targets.is_empty() && jump.targets.is_empty() { uncorroborated.insert((function, site.block)); }
                        targets_seen.extend(targets.iter().copied());
                        (if budget_empty { None } else { Some(EdgeKind::IndirectTableRun) }, Some(targets), None)
                    }
                    Some(Origin::ParameterTable(table)) => {
                        let (kind, targets, budget_empty) = context.parameter_table(Consumer { function, item, site }, table, cap, &mut row);
                        conditional |= row.evidence.conditions.abi();
                        if budget_empty {
                            profile.join_limited += 1;
                        } else if targets.is_empty() && jump.targets.is_empty() {
                            uncorroborated.insert((function, site.block));
                        }
                        targets_seen.extend(targets.iter().copied());
                        (kind, Some(targets), None)
                    }
                    None => {
                        if let Some(CallbackAnswer { targets, initial, abi_targets }) = context.callbacks(item, site, cap, None, &mut row, None) {
                            abi_only = abi_targets;
                            initial_only = initial;
                            row.origin = if row.evidence.slot.is_some() { SiteOrigin::TableRun } else { SiteOrigin::Field };
                            targets_seen.extend(targets.iter().copied());
                            let kind = if row.evidence.slot.is_some() { EdgeKind::IndirectTableRun } else { EdgeKind::IndirectField };
                            (Some(kind), Some(targets), None)
                        } else {
                            (None, None, None)
                        }
                    }
                    Some(_) => (None, None, None),
                };
                let kind = if conditional { kind.map(|_| EdgeKind::IndirectAbi) } else { kind };
                let local = targets.as_deref().unwrap_or(no_targets);
                let linked_target = row.evidence.linked_table.and_then(|_| local.first().copied());
                // Discovery may only have observed the target. Preserve the
                // independent join edge even on overlap, as for computed calls.
                let new_targets = || local.iter().filter(|target| !jump.targets.contains(target));
                let added = if jump.targets.len() <= MAX_FUNCTION_EDGES && local.len() <= MAX_FUNCTION_EDGES {
                    if jump.targets.is_empty() { local.len() } else { new_targets().count() }
                } else {
                    local.len()
                };
                let count = jump.targets.len() + added;
                if publish_targets(budget, *pending_proofs, count, profile, &mut row, |targets| {
                    targets.reserve_exact(count);
                    targets.extend(jump.targets.iter().chain(new_targets()).copied().map(Pc::from));
                    targets.sort_unstable();
                }) {
                    *written_writers += row.evidence.writers.len();
                    if count != 0 {
                        if count != 1 && row.evidence.linked_table.take().is_some() {
                            // The layout witnesses only its slot target, not the discovery union.
                            row.reason = Some(IndirectReason::DiscoveryAndLinkedDispatchCandidates);
                        }
                        if count > 1 && row.reason == Some(IndirectReason::ReceiverCorroboratedLeafVtable) {
                            row.reason = Some(IndirectReason::ReceiverCorroboratedLeafVtableNonExcluding);
                        }
                        row.completeness = Completeness::Corroborated;
                        certify(&mut row, |p| local.contains(&p) || jump.static_targets.contains(&p));
                        if let (Some(kind), Some(source)) = (kind, row.source) && !local.is_empty() {
                            profile.edges += local.len();
                            edges.entry(function).or_default().extend(local.iter().copied().map(|target| CallEdge {
                                target: target.into(), source, reads: None, location, args: Vec::new(),
                                kind: joined_edge_kind(if abi_only.contains(&target) { EdgeKind::IndirectAbi } else { kind },
                                    initial_only.contains(&target), Some(target) == linked_target),
                            }));
                        }
                    }
                } else {
                    row.evidence.writers.clear();
                    row.evidence.linked_table = None;
                }
                publish_proof(&mut row, jump.proof, boot_memory);
                rows.push(row);
                continue;
            }
            if jump.closed { *pending_proofs = pending_proofs.saturating_sub(jump.targets.len()); }
            // A folded terminator already has a canonical direct fact. Its
            // companion computed row must retain the matching proof even
            // when a closed jump alone could consume the entire allowance.
            let pending = if jump.closed { item.discovery.folded_calls.len() } else { *pending_proofs };
            if publish_targets(budget, pending, jump.targets.len(), profile, &mut row, |targets| {
                targets.extend(jump.targets.iter().copied().map(Pc::from));
            }) {
                certify(&mut row, |p| jump.static_targets.contains(&p));
                if jump.closed {
                    row.completeness = Completeness::Exhaustive;
                    row.reason = None;
                } else if !row.targets.is_empty() {
                    row.completeness = Completeness::Corroborated;
                    if jump.residual.is_none() { row.reason = Some(IndirectReason::ConflictingResolutionEvidence); }
                }
            }
            publish_proof(&mut row, jump.proof, boot_memory);
            rows.push(row);
        }
    }

    fn folded_calls(&mut self, item: &Collected, rows: &mut Vec<IndirectRecord>) {
        let profile = &mut *self.profile;
        let Allowance { targets: budget, pending_proofs, .. } = &mut self.allowance;
        for &(block, target) in &item.discovery.folded_calls {
            let source = item.sources.get(&block).copied();
            profile.sites += 1;
            profile.constant += 1;
            profile.unsourced += usize::from(source.is_none());
            let mut row = IndirectRecord { block: Some(block.0), source, kind: SiteKind::ComputedCall,
                origin: SiteOrigin::Constant, completeness: Completeness::Open, location: None, targets: Vec::new(), reason: None,
                evidence: IndirectEvidence::default() };
            *pending_proofs = pending_proofs.saturating_sub(1);
            if publish_targets(budget, 0, 1, profile, &mut row, |targets| targets.push(target.into())) {
                row.completeness = Completeness::Exhaustive;
                row.evidence.derivation = Some(crate::TargetDerivation::FoldedCall);
            }
            rows.push(row);
        }
    }

    fn calls(&mut self, context: &mut JoinContext<'_, '_, '_>, function: Address, item: &Collected,
        rows: &mut Vec<IndirectRecord>,
    ) {
        let Self { profile, uncorroborated, tables, locations, edges, targets_seen, boot_memory, no_targets, no_discovery, .. } = self;
        let (boot_memory, no_targets) = (*boot_memory, &**no_targets);
        let no_discovery = &**no_discovery;
        let Allowance { targets: budget, pending_proofs, written_writers } = &mut self.allowance;
        for site in &item.facts.sites {
            let proof = proof_size(item, site);
            *pending_proofs = pending_proofs.saturating_sub(proof);
            profile.sites += 1;
            let origin = match &site.origin {
                Some(Origin::Constant(_)) => SiteOrigin::Constant,
                Some(Origin::Table { exhaustive: true, .. }) if site.conditions.is_empty() => SiteOrigin::Table,
                Some(Origin::Table { .. }) => SiteOrigin::TableRun,
                Some(Origin::Slot { .. }) => SiteOrigin::TableRun,
                Some(Origin::Field(_)) => SiteOrigin::Field,
                Some(Origin::Parameter(_) | Origin::ParameterTable(_)) => SiteOrigin::Param,
                None => SiteOrigin::Unclassified,
            };
            let location = match &site.origin {
                Some(Origin::Field(location) | Origin::Table { location, .. }) => Some(location.base),
                Some(Origin::Constant(_) | Origin::Parameter(_) | Origin::ParameterTable(_) | Origin::Slot { .. }) | None => None,
            };
            // Corroboration cannot change a proved discovery target set. Keep
            // independent local proofs on their normal path, but skip joins.
            if (!matches!(origin, SiteOrigin::Constant | SiteOrigin::Table) || !site.conditions.is_empty())
                && !matches!(site.transfer, Some(Transfer::Trampoline(_)))
                && let Some(proved) = item.discovery.calls.get(&site.block)
                && !proved.is_empty() && proved.values().all(|&proved| proved)
            {
                let mut row = IndirectRecord { block: Some(site.block.0), source: item.sources.get(&site.block).copied(),
                    kind: SiteKind::ComputedCall, origin: SiteOrigin::Unclassified, completeness: Completeness::Open,
                    location: None, targets: Vec::new(), reason: None,
                    evidence: IndirectEvidence { conditions: (context.premises)(function), ..Default::default() } };
                profile.unsourced += usize::from(row.source.is_none());
                if publish_targets(budget, 0, proved.len(), profile, &mut row, |targets| {
                    targets.extend(proved.keys().copied().map(Pc::from));
                }) {
                    row.completeness = Completeness::Exhaustive;
                    row.evidence.derivation = Some(crate::TargetDerivation::All);
                }
                rows.push(row);
                continue;
            }
            let row = rows.push_mut(IndirectRecord { block: Some(site.block.0), source: item.sources.get(&site.block).copied(),
                kind: if matches!(site.transfer, Some(Transfer::Trampoline(_))) {SiteKind::TrampolineCall} else {SiteKind::ComputedCall},
                origin, completeness: Completeness::Open, location, targets: Vec::new(), reason: None,
                // What this row's own analysis concluded rests on whatever the row does.
                evidence: IndirectEvidence {
                    conditions: {
                        let mut conditions = site.conditions.into();
                        join_conditions(&mut conditions, (context.premises)(function));
                        conditions
                    }, ..Default::default()
                } });
            let mut conditional = !site.conditions.is_empty();
            let mut initial_only = BTreeSet::new();
            let mut abi_only = BTreeSet::new();
            let (kind, targets) = match &site.origin {
                Some(Origin::Constant(target)) => {
                    profile.constant += 1;
                    targets_seen.insert(*target);
                    (Some(EdgeKind::IndirectConstant), Some(Rc::new(BTreeSet::from([*target]))))
                }
                Some(Origin::Table { location, targets, exhaustive }) => {
                    tables.insert(*location);
                    if origin == SiteOrigin::Table { profile.table += 1 } else { profile.table_run += 1 }
                    targets_seen.extend(targets.iter().copied());
                    (Some(if *exhaustive { EdgeKind::IndirectTable } else { EdgeKind::IndirectTableRun }),
                        Some(Rc::new(targets.iter().copied().collect())))
                }
                Some(Origin::Field(location)) => {
                    profile.field += 1;
                    locations.insert(*location);
                    let cap = MAX_WRITERS_PER_SITE.min(MAX_WRITERS_PER_FUNCTION - *written_writers);
                    if let Some(FieldAnswer { targets, writers, omitted, scan_incomplete, conditions, initial }) =
                        context.stored(location, item, site, cap)
                    {
                        initial_only = initial;
                        conditional |= conditions.abi();
                        join_conditions(&mut row.evidence.conditions, conditions);
                        row.evidence.writers = writers;
                        row.evidence.placement_witnesses_omitted = omitted;
                        row.evidence.scan_incomplete = scan_incomplete;
                        context.callback_index.take_limits(&mut row.evidence);
                        if conditions.initial_data_section { row.reason = Some(IndirectReason::InitialDataCallbackField); }
                        if targets.is_empty() { uncorroborated.insert((function, site.block)); }
                        targets_seen.extend(targets.iter().copied());
                        (Some(EdgeKind::IndirectField), Some(Rc::new(targets)))
                    } else {
                        profile.join_limited += 1;
                        row.evidence.scan_incomplete = true;
                        row.reason = Some(IndirectReason::JoinBudgetCapped);
                        (None, None)
                    }
                }
                Some(Origin::Parameter(reg)) => {
                    profile.parameter += 1;
                    let targets = context.argument_targets(function, *reg, site, targets_seen);
                    if let Some((targets, premised)) = targets {
                        if targets.is_empty() { uncorroborated.insert((function, site.block)); }
                        join_conditions(&mut row.evidence.conditions, premised);
                        (Some(EdgeKind::IndirectParam), Some(targets))
                    } else {
                        profile.join_limited += 1;
                        row.evidence.scan_incomplete = true;
                        row.reason = Some(IndirectReason::JoinBudgetCapped);
                        (None, None)
                    }
                }
                Some(Origin::ParameterTable(table)) => {
                    profile.parameter += 1;
                    profile.parameter_tables += 1;
                    let cap = MAX_WRITERS_PER_SITE.min(MAX_WRITERS_PER_FUNCTION - *written_writers);
                    let (kind, targets, budget_empty) = context.parameter_table(Consumer { function, item, site }, table, cap, row);
                    conditional |= row.evidence.conditions.abi();
                    if budget_empty {
                        profile.join_limited += 1;
                    } else if targets.is_empty() {
                        uncorroborated.insert((function, site.block));
                    }
                    targets_seen.extend(targets.iter().copied());
                    (kind, Some(targets))
                }
                Some(Origin::Slot { offset, access, vptr, linked_table }) => {
                    profile.table_run += 1;
                    profile.slots += 1;
                    let cap = MAX_WRITERS_PER_SITE.min(MAX_WRITERS_PER_FUNCTION - *written_writers);
                    let (targets, budget_empty, abi) = if linked_table.is_some() && item.discovery.calls.contains_key(&site.block) {
                        (Rc::new(BTreeSet::new()), false, false)
                    } else {
                        let discovered = item.discovery.calls.get(&site.block).unwrap_or(no_discovery);
                        context.dispatch_slot(Consumer { function, item, site },
                            Dispatch { offset: *offset, access: *access, linked_table: *linked_table, vptr: *vptr },
                            SlotEvidence { cap, row, initial_only: &mut initial_only, abi_only: &mut abi_only }, |targets, leaf| {
                                let count = discovered.len() + targets.iter().filter(|a| !discovered.contains_key(a)).count()
                                    + usize::from(!targets.contains(&leaf) && !discovered.contains_key(&leaf));
                                count <= budget.remaining().saturating_sub(*pending_proofs)
                            })
                    };
                    conditional |= abi;
                    if budget_empty {
                        row.evidence.scan_incomplete = true;
                        row.reason = Some(IndirectReason::JoinBudgetCapped);
                        profile.join_limited += 1;
                    } else if targets.is_empty() { uncorroborated.insert((function, site.block)); }
                    targets_seen.extend(targets.iter().copied());
                    (if budget_empty { None } else { Some(EdgeKind::IndirectTableRun) }, Some(targets))
                }
                None => {
                    let cap = MAX_WRITERS_PER_SITE.min(MAX_WRITERS_PER_FUNCTION - *written_writers);
                    if let Some(CallbackAnswer { targets, initial, abi_targets }) = context.callbacks(item, site, cap, None, row, None) {
                        abi_only = abi_targets;
                        initial_only = initial;
                        if row.evidence.slot.is_some() {
                            row.origin = SiteOrigin::TableRun;
                            profile.table_run += 1;
                            profile.slots += 1;
                        } else {
                            row.origin = SiteOrigin::Field;
                            profile.field += 1;
                        }
                        targets_seen.extend(targets.iter().copied());
                        let kind = if row.evidence.slot.is_some() { EdgeKind::IndirectTableRun } else { EdgeKind::IndirectField };
                        (Some(kind), Some(targets))
                    } else {
                        profile.unclassified += 1;
                        (None, None)
                    }
                }
            };
            let mut kind = if conditional { kind.map(|_| EdgeKind::IndirectAbi) } else { kind };
            let local = targets.as_deref().unwrap_or(no_targets);
            let discovered = if row.kind == SiteKind::ComputedCall {
                item.discovery.calls.get(&site.block).unwrap_or(no_discovery)
            } else {
                no_discovery
            };
            let count = local.len() + discovered.keys().filter(|&t| !local.contains(t)).count();
            profile.unsourced += usize::from(row.source.is_none());
            let local_complete = !conditional && matches!(origin, SiteOrigin::Constant | SiteOrigin::Table)
                && count == local.len();
            let discovery_complete = !matches!(row.reason, Some(
                IndirectReason::ReceiverScopedReadonlyDispatchSlotCompleteScan | IndirectReason::ReceiverScopedReadonlyDispatchSlotIncompleteScan
                | IndirectReason::ReceiverScopedReadonlyDispatchSlotNonExcluding))
                && count == discovered.len() && discovered.values().all(|&proved| proved);
            let exhaustive = discovery_complete || local_complete && !row.evidence.conditions.initial_data_section;
            let pending = if exhaustive { 0 } else { *pending_proofs };
            if !publish_targets(budget, pending, count, profile, row, |targets| {
                targets.reserve_exact(count);
                targets.extend(local.iter().chain(discovered.keys().filter(|&t| !local.contains(t))).copied().map(Pc::from));
                targets.sort_unstable();
            }) {
                row.evidence.writers.clear();
                row.evidence.linked_table = None;
                continue;
            }
            *written_writers += row.evidence.writers.len();
            if count == 0 {
                row.reason.get_or_insert(match origin {
                    SiteOrigin::Field => IndirectReason::NoAdmittedStoredCodePointers, SiteOrigin::Param => IndirectReason::NoAdmittedArgumentTargets,
                    SiteOrigin::TableRun | SiteOrigin::Table => IndirectReason::NoAdmittedTableTargets,
                    SiteOrigin::Constant => IndirectReason::NoAdmittedTarget,
                    SiteOrigin::Unclassified => IndirectReason::UnclassifiedOrigin,
                });
                continue;
            }
            if exhaustive {
                if discovery_complete && (!local_complete || row.evidence.conditions.initial_data_section) {
                    *written_writers -= row.evidence.writers.len();
                    row.origin = SiteOrigin::Unclassified;
                    row.location = None;
                    row.evidence = IndirectEvidence {
                        conditions: (context.premises)(function),
                        ..IndirectEvidence::default()
                    };
                    kind = None;
                }
                row.completeness = Completeness::Exhaustive;
                row.reason = None;
            } else {
                row.completeness = Completeness::Corroborated;
                row.reason.get_or_insert(IndirectReason::CandidatesNotExhaustive);
            }
            let computed = row.kind == SiteKind::ComputedCall;
            certify(row, |p| local.contains(&p) || computed && item.discovery.static_calls.contains(&(site.block, p)));
            // Discovery edges already exist in the legacy call graph. Without a
            // machine source, the V5 site row is itself the call witness.
            if boot_memory.is_some() && kind == Some(EdgeKind::IndirectTable) {
                kind = Some(EdgeKind::IndirectTableRun);
            }
            if let (Some(kind), Some(source)) = (kind, row.source)
                && !local.is_empty()
            {
                profile.edges += local.len();
                edges.entry(function).or_default().extend(local.iter().map(|&target| CallEdge {
                    target: target.into(), kind: joined_edge_kind(if abi_only.contains(&target) { EdgeKind::IndirectAbi } else { kind },
                        initial_only.contains(&target), row.evidence.linked_table.is_some()),
                    source, reads: None, location, args: Vec::new(),
                }));
            }
        }
    }

}

pub(super) fn publish(mut context: JoinContext<'_, '_, '_>, boot_memory: Option<crate::BootMemory>,
    collected: &BTreeMap<Address, Collected>,
) -> Joined {
    let mut profile = IndirectProfile::default();
    // Discovery refusals and unclassified sites never entered this count.
    // Keep the actual charged site keys until every post-join pass is done.
    let mut uncorroborated = BTreeSet::new();
    let (mut tables, mut locations) = (BTreeSet::new(), BTreeSet::new());
    let (mut edges, mut targets_seen): (BTreeMap<Address, Vec<CallEdge>>, BTreeSet<Address>) = Default::default();
    let mut records = BTreeMap::new();
    let no_targets = BTreeSet::new();
    let no_discovery = BTreeMap::new();
    for (&function, item) in collected {
        let pending_proofs = item.discovery.jumps.iter().filter(|jump| jump.closed).map(|jump| jump.targets.len())
            .chain(item.facts.sites.iter().map(|site| proof_size(item, site)))
            .fold(item.discovery.folded_calls.len(), usize::saturating_add);
        let rows = records.entry(function).or_insert_with(Vec::new);
        let mut publish = FunctionPublication {
            profile: &mut profile,
            uncorroborated: &mut uncorroborated,
            tables: &mut tables,
            locations: &mut locations,
            edges: &mut edges,
            targets_seen: &mut targets_seen,
            boot_memory, no_targets: &no_targets, no_discovery: &no_discovery,
            allowance: Allowance { targets: PublicationBudget::new(MAX_FUNCTION_EDGES), pending_proofs, written_writers: 0 },
        };
        publish.jumps(&mut context, function, item, rows);
        publish.folded_calls(item, rows);
        publish.calls(&mut context, function, item, rows);
        rows.sort_unstable_by_key(|r| r.block);
        for row in rows.iter_mut() {
            if row.kind != SiteKind::IndirectJump {
                let proof = row.block.and_then(|b| item.discovery.call_proofs.get(&BlockId(b))).copied().unwrap_or_default();
                publish_proof(row, proof, boot_memory);
            }
            if row.evidence.receiver_scan.is_some_and(|scan| !row.supports_receiver_scan(scan)) {
                row.clear_receiver_scan();
            }
            profile.leaf_vtable_sites += usize::from(matches!(row.reason,
                Some(IndirectReason::ReceiverCorroboratedLeafVtable | IndirectReason::ReceiverCorroboratedLeafVtableAssumingVptrUnchanged | IndirectReason::ReceiverCorroboratedLeafVtableNonExcluding)));
            profile.abi_conditional += usize::from(row.evidence.conditions.abi());
            profile.writer_witnesses += row.evidence.writers.len();
            profile.writer_limited += usize::from(row.evidence.placement_witnesses_omitted != 0 || row.evidence.scan_incomplete);
            match row.completeness {
                Completeness::Exhaustive => profile.closed += 1,
                Completeness::Corroborated => profile.partial += 1,
                Completeness::Open => profile.open += 1,
            }
        }
    }
    profile.tables = tables.len();
    profile.fields = locations.len();
    (profile.evaluations, profile.evaluations_refused) = context.decoder.trampolines.counts();
    let JoinContext { leaf_runs, leaf_relays, .. } = context;
    profile.leaf_vtable_roots = leaf_runs.entries.len();
    let leaf_relays = leaf_relays.into_iter().map(|(owner, relays)| {
        let rows = &records[&owner];
        let witnesses = relays.into_iter().filter_map(|(block, relay)| {
            let key = Some(block.0);
            let start = rows.partition_point(|row| row.block < key);
            if !rows[start..].iter().take_while(|row| row.block == key)
                .any(|row| matches!(row.reason, Some(IndirectReason::ReceiverCorroboratedLeafVtable | IndirectReason::ReceiverCorroboratedLeafVtableAssumingVptrUnchanged | IndirectReason::ReceiverCorroboratedLeafVtableNonExcluding)))
            {
                return None;
            }
            Some(format!("pe-vtable-receiver-forward: block={} member={:#x} call={:#x}", block.0, relay.member.pc, relay.call.1))
        }).collect();
        (owner, witnesses)
    }).collect();
    profile.uncorroborated = uncorroborated.len();
    Joined { edges, targets: targets_seen, profile, records, uncorroborated, registry_checks: BTreeMap::new(), leaf_vtables: leaf_runs.entries,
        callback_checks: BTreeMap::new(), reserved_slots: BTreeMap::new(),
        prefixes: leaf_runs.tables, membership_incomplete: leaf_runs.membership_incomplete || leaf_runs.exhausted,
        omitted_members: leaf_runs.omitted_members,
        leaf_relays, losses: BTreeMap::new(), producers: BTreeMap::new(), certified_dispatches: BTreeSet::new() }
}
fn proof_size(item: &Collected, site: &IndirectSite) -> usize {
    let local = match &site.origin {
        Some(Origin::Constant(_)) if site.conditions.is_empty() => 1,
        Some(Origin::Table { exhaustive: true, targets, .. }) if site.conditions.is_empty() => {
            if targets.is_sorted_by(|a, b| a < b) { targets.len() }
            else { targets.iter().collect::<BTreeSet<_>>().len() }
        }
        _ => 0,
    };
    let discovered = if !matches!(site.transfer, Some(Transfer::Trampoline(_))) {
        item.discovery.calls.get(&site.block).filter(|targets| targets.values().all(|&proved| proved))
            .map_or(0, BTreeMap::len)
    } else { 0 };
    local.max(discovered)
}

fn certify(row: &mut IndirectRecord, derived: impl Fn(Address) -> bool) {
    if row.targets.is_empty() { return; }
    row.evidence.derivation = Some(if row.targets.iter().all(|&p| derived(p.into())) {
        crate::TargetDerivation::All
    } else {
        crate::TargetDerivation::Subset(row.targets.iter().copied().filter(|&p| derived(p.into())).collect())
    });
}

fn publish_proof(row: &mut IndirectRecord, proof: ir_analysis::discover::TransferProof, boot: Option<crate::BootMemory>) {
    row.evidence.load_source = proof.load;
    // Table and parameter-table joins may read immutable cells independently
    // of discovery. A syntactically recognized jump alone is not evidence.
    let joined_read = (row.kind != SiteKind::IndirectJump && matches!(row.origin, SiteOrigin::Table | SiteOrigin::TableRun)
        && !row.evidence.conditions.initial_data_section) || row.evidence.parameter_table.is_some();
    if let Some(policy) = boot && !row.targets.is_empty() && (proof.immutable_read || joined_read) {
        row.evidence.boot_memory = Some(policy);
        if row.completeness == Completeness::Exhaustive {
            row.completeness = Completeness::Corroborated;
            row.reason = Some(IndirectReason::ImmutableBootRodataContract);
        }
    }
}

fn publish_targets(budget: &mut PublicationBudget, pending: usize, count: usize, profile: &mut IndirectProfile,
    row: &mut IndirectRecord, publish: impl FnOnce(&mut Vec<Pc>),
) -> bool {
    if count <= budget.remaining().saturating_sub(pending)
        && budget.stage_and_publish(count, || Ok::<_, std::convert::Infallible>(publish),
            |apply| apply(&mut row.targets)).is_ok()
    {
        return true;
    }
    profile.truncated += 1;
    row.evidence.target_set_incomplete = true;
    row.reason = Some(IndirectReason::TargetBudgetCapped);
    false
}
