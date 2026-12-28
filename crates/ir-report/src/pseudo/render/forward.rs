use super::*;

fn success(body: &Function, cfg: &Cfg, guards: &[Option<GuardEdges<'_>>], n: usize) -> Option<usize> {
    let (_, trap, go, _) = guards[n]?;
    let k = index(go.block);
    (k != 0 && cfg.pred[k].as_slice() == [n] && cfg.dominates(n, k)
        && matches!(body.blocks[index(trap.block)].term, Term::TrapExit(_))).then_some(k)
}


/// Visit terminating checks in dominator preorder. Each key has a stack of
/// still-dominating successes. The other edge leads to a private, terminal
/// trap, so it cannot reach any subsequent check. Resuming callbacks never
/// establish a fact. An immutable SSA test survives joins; a fresh register
/// capture additionally needs an all-path proof for the checked bits.
pub(super) fn dominated_guards(m: &Match<'_, '_>, guards: &mut [Option<GuardEdges<'_>>]) -> HashSet<usize> {
    #[derive(Hash, Eq, PartialEq)]
    enum Key<'a> { Alignment(&'a Operand), Control(RegId, u64, u64) }
    let mut order: Vec<_> = guards.iter().enumerate().filter_map(|(n, g)| {
        let (_, trap, _, _) = (*g)?;
        if !matches!(m.body.blocks[index(trap.block)].term, Term::TrapExit(_)) { return None; }
        let (start, end) = m.cfg.dominance_interval(n)?;
        Some((start, end, n))
    }).collect();
    order.sort_unstable();
    let mut checked = HashMap::<_, Vec<(usize, usize)>>::new();
    let mut repeated = HashSet::new();
    for (start, end, n) in order {
        let Some((guard, ..)) = guards[n] else { continue; };
        let key = match guard {
            Guard::Alignment { ptr, .. } => Key::Alignment(ptr),
            Guard::ControlState { model, mask, expected, .. } => Key::Control(model.reg, mask, expected),
            Guard::Fault { .. } => continue,
        };
        let stack = checked.entry(key).or_default();
        while stack.last().is_some_and(|&(until, _)| until <= start) { stack.pop(); }
        let established = stack.iter().rev().any(|&(_, prior)| {
            let earlier = guards[prior].expect("prior invariant").0;
            match (guard, earlier) {
                (Guard::Alignment { bytes, .. }, Guard::Alignment { bytes: known, .. }) => known >= bytes,
                (Guard::ControlState { model, mask, origin, .. }, Guard::ControlState { origin: old, .. }) => {
                    old == origin || m.values.def(origin).is_some_and(|def| {
                        let Site::Inst(b, i) = def.site else { return false; };
                        super::super::facts::current_control(m.input, m.body, m.cfg, m.values, model, old, (index(b), i), mask)
                    })
                }
                _ => false,
            }
        });
        if established && !guard.proved() {
            match &mut guards[n].as_mut().expect("recognized guard").0 {
                Guard::Alignment { proved, .. } | Guard::ControlState { proved, .. } => *proved = true,
                Guard::Fault { .. } => unreachable!(),
            }
            repeated.insert(n);
        }
        stack.push((end, n));
    }
    repeated
}

impl<'a> PseudoPlan<'a> {
    /// A self reference is neutral only on a dominated backedge. All
    /// remaining inputs must agree, including both arms of a parallel edge.
    /// Each successful step removes a parameter; the surviving SSA aliases
    /// point strictly up the dominator tree, never round the loop.
    pub(super) fn forward_parameters(&mut self) {
        if self.live_params.is_empty() { return; }
        let mut incoming = vec![Vec::new(); self.body.blocks.len()];
        let mut owners = HashMap::new();
        let mut pending = VecDeque::new();
        for (n, b) in self.body.blocks.iter().enumerate() {
            for (i, p) in b.params.iter().enumerate() {
                owners.insert(p.id, (n, i));
                if n != 0 && self.cfg.dominates(0, n) && self.live_params.contains(&p.id) {
                    pending.push_back(p.id);
                }
            }
            for e in b.term.edges() { incoming[index(e.block)].push((n, e)); }
        }
        // Watch only the operands preventing agreement. Resolve first so
        // a chain p -> q -> r wakes its users when r changes, not just q.
        let mut waiters = HashMap::<ValueId, HashSet<ValueId>>::new();
        'work: while let Some(id) = pending.pop_front() {
            if self.aliases.contains_key(&id) { continue; }
            let (n, i) = owners[&id];
            let mut watch = |arg: &Operand| {
                if let Some(v) = value(arg) && v != id && owners.contains_key(&v) {
                    waiters.entry(v).or_default().insert(id);
                }
            };
            let mut unique = None;
            for &(pred, edge) in &incoming[n] {
                let arg = &edge.args[i];
                let arg = value(arg).and_then(|v| self.resolve_and_compress(v)).unwrap_or(arg);
                if value(arg) == Some(id) && self.cfg.dominates(n, pred) { continue; }
                if let Some(other) = unique && other != arg {
                    watch(other);
                    watch(arg);
                    continue 'work;
                }
                unique = Some(arg);
            }
            let Some(arg) = unique else { continue; };
            if let Some(v) = value(arg) {
                let owner = self.values.def(arg).map(|d| {
                    let Site::Inst(b, _) = d.site else { unreachable!() };
                    index(b)
                }).or_else(|| owners.get(&v).map(|&(b, _)| b));
                // Function parameters have no block owner.
                if owner.is_some_and(|b| b == n || !self.cfg.dominates(b, n)) {
                    watch(arg);
                    continue;
                }
            }
            self.aliases.insert(id, arg);
            if let Some(users) = waiters.remove(&id) { pending.extend(users); }
        }
    }

    // Fan-out can occur in the worklist itself, before rendering starts.
    fn resolve_and_compress(&mut self, mut id: ValueId) -> Option<&'a Operand> {
        let root = resolve_alias(&self.aliases, self.aliases.get(&id)?);
        while let Some(parent) = self.aliases.get_mut(&id) {
            if *parent == root { break; }
            id = value(std::mem::replace(parent, root)).expect("intermediate alias");
        }
        Some(root)
    }

    /// A later substitution may have extended an earlier alias. Flatten
    /// whole paths once, before each use in a large fan-out is rendered.
    pub(super) fn compress_aliases(&mut self) {
        let indirect: Vec<_> = self.aliases.iter().filter_map(|(&id, arg)| {
            value(arg).is_some_and(|v| self.aliases.contains_key(&v)).then_some(id)
        }).collect();
        for id in indirect { self.resolve_and_compress(id); }
    }

    /// Only private, naturally aligned frame bytes have the requisite
    /// mapped RAM semantics. Other addresses may fault on reads alone or
    /// use a bus that changes transaction width or rounds the address down.
    /// Never traverse a call, join, or resuming trap. Single-entry guard
    /// corridors are the only cross-block extension of the local proof.
    pub(super) fn forward_loads(&mut self, coordinates: &FrameCoordinates<'_, '_>) {
        use ir_analysis::frame::{SlotKind, SlotLifetime};
        let abi = self.input.abi;
        let frame = coordinates.frame;
        let home = i64::from(abi.call_return_stack_adjust);
        let mut offsets = HashMap::new();
        for slot in frame.slots.values() {
            let bytes = u64::from(slot.width.bits() / 8);
            let Some(end) = slot.offset.checked_add(bytes as i64) else { continue; };
            // Link ABIs have home space starting at offset zero. Recovery
            // calls those slots Incoming and a *later* call may escape
            // them; this proof never carries their contents across calls.
            let owned = slot.offset >= home && end <= home + i64::from(abi.call_stack_home);
            let local = slot.kind == SlotKind::Local && slot.lifetime == SlotLifetime::NonEscaping && end <= 0;
            if !(owned || local) || !slot.width.bits().is_multiple_of(8)
                || !abi.entry_stack_congruence().aligned_at(slot.offset, bytes)
            { continue; }
            for &site in slot.writes.iter().chain(&slot.reads) {
                let Site::Inst(b, i) = site else { continue; };
                let inst = &self.body.blocks[index(b)].insts[i];
                let (Op::WriteMem(access) | Op::ReadMem(access)) = inst.op else { continue; };
                if abi.entry_stack_congruence().aligned_at(slot.offset, u64::from(access.align))
                    && (self.input.isa != "gba" || access.endian == Endian::Little && matches!(bytes, 1 | 2 | 4)
                        && (access.align == 1 || u64::from(access.align) == bytes))
                { offsets.insert(site, slot.offset); }
            }
        }
        if offsets.is_empty() { return; }
        let next = |n| success(self.body, &self.cfg, &self.guards, n);
        let mut stores = BTreeMap::<i64, Slot<'a>>::new();
        for start in 0..self.body.blocks.len() {
            if let [p] = self.cfg.pred[start].as_slice() && next(*p) == Some(start) { continue; }
            stores.clear();
            let mut n = start;
            while !coordinates.is_adrift(n) {
                for (i, inst) in self.body.blocks[n].insts.iter().enumerate() {
                    let site = Site::Inst(BlockId(n as u32), i);
                    match (&inst.op, inst.args.as_slice()) {
                        (Op::WriteMem(access), [addr, data]) => {
                            let Some(&start) = offsets.get(&site).filter(|_| !self.dead[n][i]) else {
                                stores.clear();
                                continue;
                            };
                            // All offsets are checked entry-SP coordinates.
                            // At most one earlier interval straddles start.
                            let end = start + i64::from(access.width.bits() / 8);
                            if let Some((&key, slot)) = stores.range(..start).next_back() && slot.end > start {
                                stores.remove(&key);
                            }
                            while let Some((&key, _)) = stores.range(start..end).next() { stores.remove(&key); }
                            stores.insert(start, Slot { addr, access: *access, data, end });
                        }
                        (Op::ReadMem(access), [addr]) => {
                            if !self.dead[n][i] && !self.mechanics.observed_link_reads.contains(&site)
                                && let Some(slot) = offsets.get(&site).and_then(|off| stores.get(off))
                                && slot.addr == addr && slot.access == *access
                            {
                                let data = resolve_alias(&self.aliases, slot.data);
                                self.aliases.insert(inst.results[0].id, data);
                                self.dead[n][i] = true;
                            }
                        }
                        (Op::ReadReg(..) | Op::WriteReg(..), _) => {}
                        (op, _) if op.is_total_pure() => {}
                        _ => stores.clear(),
                    }
                }
                let Some(k) = next(n) else { break; };
                n = k;
            }
        }
    }
}

struct Slot<'a> {
    addr: &'a Operand,
    access: Access,
    data: &'a Operand,
    end: i64,
}
