//! A return-only reaching definition. Never manufacture a slot web: an
//! observer after the load (including an ABI result) still sees the frame.
use super::*;

type Cause = (ReturnRejection, Site);
// None means the implicit stack word at entry; Some is a checked spill.
pub(super) type Capture = Result<Option<Site>, Cause>;

#[derive(Clone, Copy, Default)]
struct State {
    published: Option<Cause>,
    killed: Option<Cause>,
}

impl State {
    fn merge(&mut self, incoming: Self) -> bool {
        let changed = self.published.is_none() && incoming.published.is_some()
            || self.killed.is_none() && incoming.killed.is_some();
        self.published = self.published.or(incoming.published);
        self.killed = self.killed.or(incoming.killed);
        changed
    }

    fn alias(&mut self) {
        #[cfg(test)]
        if oracle_tests::ignoring(oracle_tests::Mutant::Reachability) { return; }
        self.killed = self.killed.or(self.published);
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn captures(
    f: &Function, abi: &Abi<'_>, values: &Values, frame: &Frame, exposure: &Exposure,
    protected: Option<&ProtectedSpills>, stack: &[Option<i64>], loans: Option<&LinkLoans>,
) -> BTreeMap<Site, Capture> {
    let mut out = BTreeMap::new();
    let word = abi.pointer_displacement.word_width(abi.pointer_width);
    let mut budget = 1usize << 20;
    for (&(offset, width), slot) in &frame.slots {
        if slot.lifetime != SlotLifetime::Escaping || slot.reads.is_empty() { continue; }
        let save = match abi.return_address {
            ReturnAddress::Stack { .. } if offset == 0 && width == abi.pointer_width => None,
            ReturnAddress::Link { .. } | ReturnAddress::Interwork { .. }
                if offset < 0 && (width == word || width == abi.pointer_width) => {
                let Some(site) = slot.writes.iter().copied().find(|s| protected.is_some_and(|p| p.link_saves.contains(s))) else { continue };
                Some(site)
            }
            ReturnAddress::Stack { .. } | ReturnAddress::Link { .. } | ReturnAddress::Interwork { .. } | ReturnAddress::None => continue,
        };
        let Some(interval) = Interval::slot(offset, 0, width, word) else { continue };
        if save.is_some() && interval.end() > 0 { continue; }
        // A save lies on the single-entry prologue chain. No path to a
        // subsequent reload can bypass it. Start invalid until that write;
        // it does not revoke a pointer published earlier.
        let mut states = vec![None; f.blocks.len()];
        states[0] = Some(State { published: None, killed: save.map(|s| (ReturnRejection::NoEntryLinkProvenance, s)) });
        let mut pending = VecDeque::from([BlockId(0)]);
        let mut reads = BTreeMap::new();
        while let Some(id) = pending.pop_front() {
            let n = id.0 as usize;
            let block = &f.blocks[n];
            let Some(left) = budget.checked_sub(block.insts.len() + 1) else { return out };
            budget = left;
            let mut state = states[n].expect("queued state");
            for (i, inst) in block.insts.iter().enumerate() {
                let site = Site::Inst(id, i);
                if Some(site) == save {
                    state.killed = None;
                    continue;
                }
                if matches!(inst.op, Op::DeviceWrite(..) | Op::DeviceRead(..) | Op::Barrier(_) | Op::Trap(_)) {
                    state.killed.get_or_insert((ReturnRejection::OpaqueEffect, site));
                    state.published.get_or_insert((ReturnRejection::OpaqueEffect, site));
                    continue;
                }
                let (Op::WriteMem(access) | Op::ReadMem(access)) = inst.op else { continue };
                let addr = operand(values, &inst.args[0]);
                let displacement = match addr {
                    Fact::Stack(address) => address.displacement(abi, frame.contract),
                    Fact::Unknown | Fact::Const(_) | Fact::CanaryXor(_) | Fact::StackUnknown => None,
                };
                if matches!(inst.op, Op::ReadMem(_)) {
                    if displacement == Some(offset) && access.width == width {
                        reads.insert(site, state.killed.map_or(Ok(save), Err));
                    }
                    continue;
                }
                if let Some(off) = displacement {
                    if Span::scalar(off, access.width.bits()).overlaps(Span::scalar(offset, width.bits()), word) {
                        state.killed.get_or_insert((ReturnRejection::Overlap, site));
                    }
                } else if addr.stack_derived() {
                    state.killed.get_or_insert((ReturnRejection::StackUnknown, site));
                } else {
                    // The publishing store itself is through an unrelated
                    // pointer only if no earlier escape reached it. Fixed
                    // addresses are not exempt (including MMIO under Normal).
                    state.alias();
                }
                if exposure.checked_cookie == Some(site) { continue; }
                let payload = operand(values, &inst.args[1]);
                if matches!(payload, Fact::CanaryXor(_)) {
                    state.killed.get_or_insert((ReturnRejection::NonEntryCanary, site));
                } else if payload.stack_derived() {
                    state.published.get_or_insert((ReturnRejection::PointerStoreBeforeLoad, site));
                }
            }
            let site = Site::Term(id);
            let hazard = exposure.term_hazards.get(&id).copied();
            if hazard == Some(ReturnRejection::BranchCondition) {
                state.published.get_or_insert((ReturnRejection::BranchConditionBeforeLoad, site));
            }
            if let Term::Call { continuation, .. } = &block.term {
                state.alias();
                let floor = stack[n].and_then(|sp| checked_coordinate(sp,
                    i64::from(abi.call_return_stack_adjust) + i64::from(abi.call_stack_home), word));
                if let Some(reason) = hazard {
                    state.killed.get_or_insert((reason, site));
                } else if floor.is_none_or(|floor| floor > offset) {
                    state.killed.get_or_insert((if floor.is_some() { ReturnRejection::FloorAboveSlot } else { ReturnRejection::StackPointerLost }, site));
                }
                let start = exposure.arguments.partition_point(|&(block, ..)| block < id);
                for &(_, reg, arg) in exposure.arguments[start..].iter().take_while(|&&(block, ..)| block == id) {
                    if state.killed.is_some() { break; }
                    // Keep the existing ABI lower-local and pushed-word
                    // contract; never infer a bound from an upper link loan.
                    if save.is_none() && (arg < 0 || arg >= interval.end())
                        || protected.is_some_and(|p| p.local_candidates.contains(&(offset, width))
                            && p.local_low.is_some_and(|low| offset >= low && arg < low)) { continue; }
                    let failure = if let Some(proof) = loans {
                        proof.check(f, abi, values, &block.term, continuation.block, reg, arg,
                            floor.expect("checked floor"), interval, &mut budget).err()
                    } else if save.is_none() { Some(ReturnRejection::ArgumentConflict) }
                    else if arg >= interval.end() { Some(ReturnRejection::CallArgumentAboveSpill) }
                    else { Some(ReturnRejection::ArgumentConflict) };
                    if let Some(reason) = failure { state.killed = Some((reason, site)); }
                }
            }
            let taken = if let Term::BranchIf { cond, .. } = &block.term
                && let Fact::Const(bit) = operand(values, cond) {
                Some(usize::from(bit == 0))
            } else { None };
            for (index, edge) in block.term.edges().enumerate() {
                if taken.is_some_and(|k| k != index) { continue; }
                let dest = &mut states[edge.block.0 as usize];
                if let Some(prior) = dest {
                    if !prior.merge(state) { continue; }
                } else { *dest = Some(state); }
                pending.push_back(edge.block);
            }
        }
        out.append(&mut reads);
    }
    out
}
