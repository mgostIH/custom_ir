//! Image-wide registration cells. Failure to place a write is not evidence
//! that it missed a cell. In particular, do not use the heap alias premise.
use super::*;
use ir_analysis::codeptr::flow::CopySource;

#[derive(Default)]
pub(super) struct Cell {
    /// True only when every witness for this PC uses writable initial bytes.
    pub targets: BTreeMap<Address, bool>,
    pub initializer: Option<crate::Pc>,
    pub writers: Vec<FieldWriter>,
    pub conditions: CodePtrConditions,
    pub actuals: Vec<crate::ownership::Actual>,
    pub layouts: Vec<(Address, RegId)>,
    pub destinations: Vec<crate::ownership::Grounding>,
    pub supplies: Vec<crate::ownership::Supply>,
}

#[derive(Default)]
pub(super) struct Registry {
    cells: BTreeMap<u64, Cell>,
    bytes: u8,
    calls: BTreeMap<(Address, BlockId), u64>,
}

impl Registry {
    pub(super) fn lookup(&self, owner: Address, site: &IndirectSite) -> Option<&Cell> {
        let Origin::Field(location) = site.origin.as_ref()? else { return None };
        let &address = self.calls.get(&(owner, site.block))?;
        if *location != ir_analysis::codeptr::Location::cell(address, self.bytes, false)
            || site.extension.is_some() || site.transfer != Some(Transfer::Context(owner.context)) { return None; }
        self.cells.get(&address)
    }

    pub(super) fn build(world: &World<'_, '_, '_>, catalog: &[JoinedEntry],
        collected: &BTreeMap<Address, Collected>, abi: &Abi<'_>) -> Self {
        Self::checked(world, catalog, collected, abi).unwrap_or_default()
    }

    fn checked(world: &World<'_, '_, '_>, catalog: &[JoinedEntry],
        collected: &BTreeMap<Address, Collected>, abi: &Abi<'_>) -> Option<Self> {
        let initial = world.initial?;
        if catalog.len() != world.bodies.len() { return None; }
        let bytes = u64::from(world.width.bits()/8);
        let access = Access { width: world.width, endian: Endian::Little, align: bytes as u16 };
        let mut out = Self { bytes: bytes as u8, ..Default::default() };
        let mut fuel = MAX_IMAGE_WORK / 4;
        let context = catalog.first()?.analysis.entry.0;
        let target = |pc| {
            let addr = Address::from(crate::Pc(context, pc));
            (abi.code_pointer.decode(pc) == Some(addr) && world.bodies.contains_key(&addr)).then_some(addr)
        };
        // Every transfer must either have an admitted body, be a return,
        // or read one of these very cells. Check their write sets together.
        let mut closure = CodePtrConditions::default();
        for (&owner, &(body, row)) in &world.bodies {
            if row.entry.0 != context || row.local().unmodeled_here || row.local().effects_mode.is_some()
                || row.machine().declared || row.local().proved_receipt || row.machine().effects.arch_host_observer { return None; }
            join_conditions(&mut closure, (world.premises)(owner));
            join_conditions(&mut closure, body.frame_conditions.into());
            let mut transfers = BTreeMap::new();
            for site in &collected.get(&owner)?.facts.sites {
                fuel = fuel.checked_sub(1)?;
                if transfers.insert(site.block, site).is_some() { return None; }
            }
            for (i, block) in body.blocks.iter().enumerate() {
                fuel = fuel.checked_sub(1)?;
                let id = BlockId(i as u32);
                if block.clobber.is_some() || block.unresolved_tail
                    || block.machine_exit.is_some() && !body.exits.contains(&id)
                    || block.callee.is_some_and(|a| !world.bodies.contains_key(&a)) { return None; }
                if !block.indirect_call { continue; }
                let site = transfers.remove(&id)?;
                if site.transfer != Some(Transfer::Context(owner.context)) || site.extension.is_some() { return None; }
                join_conditions(&mut closure, site.conditions.into());
                let pointer = block.target?;
                let Base::Load(at) = pointer.base else { return None };
                let &(path, read) = body.reads.get(&at)?;
                let Base::Static(addr) = path.base else { return None };
                let addr = addr.checked_add_signed(path.offset)?;
                let Some(Origin::Field(location)) = &site.origin else { return None };
                if *location != ir_analysis::codeptr::Location::cell(addr, out.bytes, false) { return None; }
                join_conditions(&mut closure, pointer.conditions.into());
                join_conditions(&mut closure, path.conditions.into());
                if pointer.offset != 0 || pointer.index.stride != 0 || path.index.stride != 0 || read.width != world.width || read.endian != Endian::Little
                    || !addr.is_multiple_of(bytes.max(u64::from(read.align))) { return None; }
                let value = initial.read(addr, access)?.low_u64();
                let cell = out.cells.entry(addr).or_default();
                if value != 0 {
                    let initial = target(value)?;
                    cell.initializer = Some(initial.into());
                    cell.targets.insert(initial, true);
                    cell.conditions.initial_data_section = true;
                }
                out.calls.insert((owner, id), addr);
                if out.cells.len() > MAX_SITE_WORK { return None; }
            }
            if !transfers.is_empty() { return None; }
        }
        if out.cells.is_empty() { return None; }
        // A writable initializer is usable only if the entire source
        // lane is untouched, including by writes earlier in catalog order.
        let mut sources = BTreeSet::new();
        let mut writes = Vec::new();
        for (&owner, &(body, _)) in &world.bodies {
            for (i, block) in body.blocks.iter().enumerate() {
                for store in &block.stores {
                    fuel = fuel.checked_sub(1)?;
                    if store.local.is_some() { closure.stack_frame = true; continue; }
                    let addr = store.address?;
                    join_conditions(&mut closure, addr.conditions.into());
                    let Base::Static(base) = addr.base else { return None };
                    let base = base.checked_add_signed(addr.offset)?;
                    if addr.index.stride != 0 { return None; }
                    let end = base.checked_add(u64::from(store.access.width.bits().div_ceil(8)))?;
                    if world.width == Width::B32 && end > 1u64 << 32 { return None; }
                    if writes.len() >= MAX_SITE_WORK { return None; }
                    writes.push((base, end));
                    for (&cell_addr, cell) in out.cells.range_mut(base.saturating_sub(bytes - 1)..end) {
                        fuel = fuel.checked_sub(1)?;
                        if store.access.endian != Endian::Little || cell_addr < base || cell_addr.checked_add(bytes)? > end { return None; }
                        let writer = Writer::new(owner, BlockId(i as u32), store)?;
                        let mut conditions = (world.premises)(owner);
                        join_conditions(&mut conditions, addr.conditions.into());
                        join_conditions(&mut conditions, body.frame_conditions.into());
                        let pc = match body.copies.get(&writer.at) {
                            // Known callers are not a closed set of table sources.
                            Some(CopySource::Parameter { .. }) => return None,
                            Some(CopySource::Memory(source)) => {
                                let lane = source.checked_add(cell_addr - base)?;
                                if !lane.is_multiple_of(bytes) { return None; }
                                if let Some(word) = world.image.read(lane, access) {
                                    word.low_u64()
                                } else {
                                    sources.insert(lane);
                                    conditions.initial_data_section = true;
                                    initial.read(lane, access)?.low_u64()
                                }
                            }
                            Some(CopySource::Literal(bits)) => {
                                let word = (bits >> (8 * (cell_addr - base))) as u64;
                                if world.width == Width::B32 { word & 0xffff_ffff } else { word }
                            }
                            None => {
                                if store.access.width != world.width { return None; }
                                let value = store.value?;
                                join_conditions(&mut conditions, value.conditions.into());
                                let Base::Static(pc) = value.base else { return None };
                                pc
                            }
                        };
                        if pc == 0 { continue; }
                        let target = target(pc)?;
                        cell.targets.entry(target).and_modify(|initial| *initial &= conditions.initial_data_section)
                            .or_insert(conditions.initial_data_section);
                        cell.writers.push(writer.record(cell_addr, target, conditions));
                        join_conditions(&mut cell.conditions, conditions);
                        if cell.targets.len() > MAX_ALTERNATIVES || cell.writers.len() > MAX_WRITERS_PER_SITE { return None; }
                    }
                }
            }
        }
        if writes.iter().any(|&(base, end)| sources.range(base.saturating_sub(bytes - 1)..end).next().is_some()) {
            return None;
        }
        // An always-null cell contributes no in-image successor or evidence.
        out.cells.retain(|_, cell| !cell.targets.is_empty());
        for cell in out.cells.values_mut() { join_conditions(&mut cell.conditions, closure); }
        Some(out)
    }
}
