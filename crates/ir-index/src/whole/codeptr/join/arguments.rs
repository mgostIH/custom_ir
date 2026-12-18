use super::*;

// Imported arguments are shared by all stores of the same entry register.
pub(super) type Values = BTreeMap<(Address, RegId), BTreeSet<u64>>;
type Premises = BTreeMap<(Address, RegId, u64), CodePtrConditions>;
// Sites sharing a transfer decode once, charging the join-wide parameter budget.
type Decoding = (Address, RegId, Option<Transfer>, Option<Extension>);
type Decoded = Option<(Rc<BTreeSet<Address>>, CodePtrConditions)>;

pub(super) struct Arguments {
    table_bases: Values,
    value_premises: Premises,
    base_premises: Premises,
    decoded: BTreeMap<Decoding, Decoded>,
    spent: usize,
}

impl Arguments {
    pub(super) fn new(collected: &BTreeMap<Address, Collected>, has_image: bool,
        premises: &dyn Fn(Address) -> CodePtrConditions,
    ) -> (Values, Self) {
        let mut params: BTreeMap<(Address, RegId), BTreeSet<u64>> = BTreeMap::new();
        let mut table_bases: Values = BTreeMap::new();
        if has_image {
            for (&consumer, item) in collected {
                for site in item.facts.sites.iter().chain(&item.facts.tail_sites) {
                    if let Some(Origin::ParameterTable(table)) = &site.origin {
                        table_bases.entry((consumer, table.register)).or_default();
                    }
                }
            }
        }
        let (mut value_premises, mut base_premises) = (BTreeMap::new(), BTreeMap::new());
        for (&caller, item) in collected {
            let marked = premises(caller);
            for &(callee, reg, base) in &item.facts.table_arguments {
                if let Some(bases) = table_bases.get_mut(&(callee, reg)) {
                    bases.insert(base);
                    if !marked.is_empty() { join_conditions(base_premises.entry((callee, reg, base)).or_default(), marked); }
                }
            }
            for &(callee, reg, value) in &item.facts.arguments {
                params.entry((callee, reg)).or_default().insert(value);
                if !marked.is_empty() { join_conditions(value_premises.entry((callee, reg, value)).or_default(), marked); }
            }
        }
        (params, Self { table_bases, value_premises, base_premises, decoded: BTreeMap::new(), spent: 0 })
    }

    pub(super) fn premises(&self, function: Address, reg: RegId, value: u64) -> Option<CodePtrConditions> {
        self.value_premises.get(&(function, reg, value)).copied()
    }

}

impl JoinContext<'_, '_, '_> {
    pub(super) fn argument_targets(&mut self, function: Address, reg: RegId, site: &IndirectSite,
        targets_seen: &mut BTreeSet<Address>,
    ) -> Decoded {
        let key = (function, reg, site.transfer, site.extension);
        if let Some(targets) = self.arguments.decoded.get(&key) {
            targets.clone()
        } else {
            let values = self.values.get(&(function, reg));
            self.arguments.spent = self.arguments.spent.saturating_add(values.map_or(0, BTreeSet::len));
            let targets = if self.arguments.spent > MAX_FIELD_COMPARISONS {
                None
            } else {
                let mut premised = CodePtrConditions::default();
                let targets: BTreeSet<_> = values.into_iter().flatten().filter_map(|&value| {
                    let target = self.decoder.decode(site, value)?;
                    if let Some(mark) = self.arguments.value_premises.get(&(function, reg, value)) { join_conditions(&mut premised, *mark); }
                    Some(target)
                }).collect();
                targets_seen.extend(targets.iter().copied());
                Some((Rc::new(targets), premised))
            };
            self.arguments.decoded.insert(key, targets.clone());
            targets
        }
    }
    pub(super) fn parameter_table(&mut self, consumer: Consumer<'_>, table: &codeptr::ParameterTable,
        cap: usize, row: &mut IndirectRecord,
    ) -> (Option<EdgeKind>, Rc<BTreeSet<Address>>, bool) {
        let Consumer { function, item, site } = consumer;
        row.origin = SiteOrigin::Param;
        row.evidence.parameter_table = Some(ParameterTable {
            register: table.register.0, offset: table.offset, stride: table.stride,
            base_conversion: table.base_extension.map(|ext| (ext.from.bits(), ext.to.bits(), ext.signed)),
            sign_extended_sum: match table.arithmetic {
                AddressArithmetic::Native => None,
                AddressArithmetic::SignExtended { word, outer_offset } => Some((word.bits(), outer_offset)),
            },
        });
        let mut targets = BTreeSet::new();
        let mut budget_capped = false;
        if let Some(image) = self.image && let Some(bases) = self.arguments.table_bases.get(&(function, table.register)) {
            for &base in bases {
                if self.arguments.spent >= MAX_FIELD_COMPARISONS { budget_capped = true; break; }
                self.arguments.spent += 1;
                let premised = self.arguments.base_premises.get(&(function, table.register, base)).copied().unwrap_or_default();
                for (_, raw) in table.words(base, image) {
                    if self.arguments.spent >= MAX_FIELD_COMPARISONS { budget_capped = true; break; }
                    self.arguments.spent += 1;
                    let Some(target) = self.decoder.decode(site, raw) else {
                        if table.bounds.is_none() { break; }
                        continue;
                    };
                    targets.insert(target);
                    join_conditions(&mut row.evidence.conditions, premised);
                }
            }
        }
        row.evidence.scan_incomplete |= budget_capped;
        if !targets.is_empty() {
            row.reason = Some(IndirectReason::ImmutableTableFromKnownCallersOnly);
        }
        let targets = Rc::new(targets);
        if let Some(CallbackAnswer { targets: matches, .. }) = self.callbacks(item, site, cap, Some(&targets), row, None) {
            if targets.is_empty() {
                row.origin = SiteOrigin::Field;
                row.evidence.parameter_table = None;
                return (Some(EdgeKind::IndirectField), matches, false);
            }
            return (Some(EdgeKind::IndirectParam), matches, false);
        }
        if targets.is_empty() {
            if budget_capped {
                row.reason = Some(IndirectReason::JoinBudgetCapped);
                return (None, targets, true);
            }
            row.reason = Some(IndirectReason::ParameterTableContentsUnknown);
        }
        (Some(EdgeKind::IndirectParam), targets, false)
    }
}
