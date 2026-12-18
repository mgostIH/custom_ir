use super::*;

pub(super) struct CallbackAnswer {
    pub(super) targets: Rc<BTreeSet<Address>>,
    pub(super) initial: BTreeSet<Address>,
    pub(super) abi_targets: BTreeSet<Address>,
}

impl JoinContext<'_, '_, '_> {
    pub(super) fn callbacks(&self, item: &Collected, site: &IndirectSite, cap: usize,
        primary: Option<&Rc<BTreeSet<Address>>>, row: &mut IndirectRecord, placements: Option<&mut Placements>,
    ) -> Option<CallbackAnswer> {
        let answer = self.callback_index.query(item, site, self.image, &|raw| self.decoder.decode(site, raw), self.initial_data);
        self.callback_index.take_limits(&mut row.evidence);
        let mut answer = answer?;
        row.evidence.slot = row.evidence.slot.or(answer.slot);
        let initial = answer.initial;
        let mut abi_targets = answer.abi_targets;
        let targets = if let Some(primary) = primary {
            abi_targets.retain(|target| !primary.contains(target));
            let Some(targets) = union_targets(primary, answer.targets, |work| self.callback_index.charge(work)) else {
                if !self.callback_index.take_limits(&mut row.evidence) {
                    row.evidence.target_set_incomplete = true;
                }
                return None;
            };
            targets
        } else {
            Rc::new(answer.targets)
        };
        if matches!(row.reason, None | Some(IndirectReason::ResidualIndirectJump)) {
            row.reason = Some(answer.reason);
        }
        if let Some(placements) = placements {
            placements.writerless |= answer.writerless;
            for writer in answer.writers { placements.merge(writer); }
        } else if row.evidence.slot.is_some() {
            let mut placements = Placements { writerless: answer.writerless, ..Default::default() };
            for writer in answer.writers { placements.merge(writer); }
            placements.publish(&mut row.evidence, cap);
        } else {
            row.evidence.placement_witnesses_omitted = answer.writers.len().saturating_sub(MAX_WRITERS_PER_SITE) as u32;
            row.evidence.scan_incomplete |= answer.writers.len().min(MAX_WRITERS_PER_SITE) > cap;
            answer.writers.truncate(cap);
            row.evidence.writers = answer.writers;
        }
        join_conditions(&mut row.evidence.conditions, answer.conditions);
        Some(CallbackAnswer { targets, initial, abi_targets })
    }
}
