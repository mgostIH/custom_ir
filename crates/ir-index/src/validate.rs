use super::*;
use ownership::validate_escape;

impl ReturnPlace {
    fn valid(&self) -> bool {
        let rooted = |root, base: u64, register: u16, through: bool, loaded: u16| match root {
            PlaceRoot::Constant => register == 0 && !through && loaded == 0,
            PlaceRoot::LoadedWord => register == 0 && !through && (1..=64).contains(&loaded),
            PlaceRoot::EntryRegister => base == 0 && !through && loaded == 0,
            PlaceRoot::LoadedThrough => base == 0 && register == 0 && through && loaded == 0,
        };
        let loads = self.inner.len() + usize::from(self.through.is_some())
            + usize::from(self.cells().next().is_some_and(|cell| cell.root == PlaceRoot::LoadedWord));
        self.word < 64 && loads <= MAX_PLACE_LOADS
            && rooted(self.root, self.base, self.register, self.through.is_some(), self.loaded_bits)
            && (self.inner.is_empty() || self.through.is_some())
            && self.bounds.is_none_or(|(low, high)| self.stride != 0 && low <= high)
            && self.cells().enumerate().all(|(i, cell)| cell.word < 64 && (1..=64).contains(&cell.bits)
                && rooted(cell.root, cell.base, cell.register, i != 0, cell.loaded_bits))
    }
}

impl RegisterFact {
    pub(super) fn validate(&self) -> Result<(), &'static str> {
        let mask = if (1..=64).contains(&self.bits) { u64::MAX >> (64 - self.bits) } else { return Err("invalid register width") };
        let sign = 1i128 << (self.bits - 1);
        if self.unsigned.0 > self.unsigned.1 || self.unsigned.1 > mask || self.signed.0 > self.signed.1
            || i128::from(self.signed.0) < -sign || i128::from(self.signed.1) >= sign
            || self.known_zero & self.known_one != 0 || (self.known_zero | self.known_one) & !mask != 0
        {
            return Err("inconsistent register bounds");
        }
        // The signed range as unsigned intervals of this width.
        let (low, high) = (self.signed.0 as u64 & mask, self.signed.1 as u64 & mask);
        let intervals = if (self.signed.0 < 0) == (self.signed.1 < 0) { [(low, high), (1, 0)] } else { [(0, high), (low, mask)] };
        let both = intervals.map(|(from, to)| (from.max(self.unsigned.0), to.min(self.unsigned.1)));
        if !both.iter().any(|&(from, to)| from <= to && self.next(from, mask).is_some_and(|value| value <= to)) {
            return Err("register bounds admit no value");
        }
        Ok(())
    }

    /// The least value at or above `from` that has the known bits.
    fn next(&self, from: u64, mask: u64) -> Option<u64> {
        let fixed = self.known_zero | self.known_one;
        let wrong = (from ^ self.known_one) & fixed;
        if wrong == 0 {
            return Some(from);
        }
        // Above the highest disagreeing bit `from` already has the known bits.
        let top = 1u64 << (63 - wrong.leading_zeros());
        if self.known_one & top != 0 {
            return Some(from & !(top - 1) | top | self.known_one & (top - 1));
        }
        // A one where a zero is known: carry into the lowest free zero bit above it.
        let carry = (!from & !fixed & mask & !(top | (top - 1))).isolate_lowest_one();
        (carry != 0).then(|| from & !(carry - 1) | carry | self.known_one & (carry - 1))
    }

    /// Whether `value` satisfies all three bounds.
    pub(super) fn admits(&self, value: u64) -> bool {
        let shift = 64 - self.bits;
        let signed = ((value << shift) as i64) >> shift;
        (self.unsigned.0..=self.unsigned.1).contains(&value) && (self.signed.0..=self.signed.1).contains(&signed)
            && value & self.known_zero == 0 && value & self.known_one == self.known_one
    }
}

impl ReceiverScope {
    pub(super) fn matches(&self, row: &PublishedSummary, site: &IndirectRecord, bits: u16) -> bool {
        let step = i64::from(bits / 8);
        let Some(vptr) = self.slot.vptr else { return false };
        if !site.supports_receiver_scan(self.scan) || self.block >= row.blocks || self.source.0 != row.entry.0
            || Some(self.block) != site.block || Some(self.source) != site.source || self.kind != site.kind
            || Some(self.scan) != site.evidence.receiver_scan || Some(self.slot) != site.evidence.slot
            || dispatch::slot_index(self.slot.offset,bits).is_none() || vptr % step != 0
            || self.words.len() != site.evidence.writers.len() { return false; }
        if let Some(store) = self.installation {
            if store.receiver_offset != vptr || row.joined().receiver_stores.binary_search(&store).is_err() { return false; }
        } else if self.scan != ReceiverScan::Scoped || row.joined().method_slots_truncated || row.joined().method_slots.is_empty() {
            return false;
        }
        self.words.iter().zip(&site.evidence.writers).all(|(&(address,target),w)| {
            let Some(table) = address.checked_sub(self.slot.offset as u64) else { return false };
            w.source.is_some() && w.parameter.is_none() && w.stride == 0 && w.count == Some(1)
                && w.base == address && w.target == target && table != 0 && table.is_multiple_of(step as u64)
                && address.checked_add(step as u64).is_some()
                && match self.installation {
                    Some(store) => table == store.table,
                    None => row.joined().method_slots.binary_search_by_key(&table, |s| s.0).is_ok(),
                }
        })
    }
}

// Opaque summaries cut dependencies only *between* regions. A direct-call
// cycle is solved jointly and therefore cannot contain both kinds of rows.
// Transposing the graph (as in QIDX's caller directory) preserves SCCs.
pub(super) fn validate_static_components<I: Iterator<Item = usize>>(count: usize,
    adjacent: impl Fn(usize) -> I, authority: impl Fn(usize) -> ReadAuthority) -> Result<(), String> {
    let edges: Vec<Vec<_>> = (0..count).map(|i| adjacent(i).collect()).collect();
    for members in ir_analysis::module::components::callee_first(&edges) {
        if let [first, rest @ ..] = members.as_slice() && !rest.is_empty()
            && rest.iter().any(|&i| {
                let (a, b) = (authority(i), authority(*first));
                (a.is_restricted() || b.is_restricted()) && a != b
            }) {
            return Err("mixed static-only and numeric rows in a recursive component".into());
        }
    }
    Ok(())
}

pub(super) fn validate_boundary(entry: Pc, failed: bool, effects: &EffectFlags) -> Result<(), String> {
    if !failed && !(effects.unknown_call && effects.unknown_read && effects.unknown_write && effects.host_observer) {
        return Err(format!("non-opaque effects at split-view boundary {entry}"));
    }
    Ok(())
}

pub(super) fn validate_authority(authority: ReadAuthority, semantic: &SemanticContract) -> Result<(), String> {
    if authority != ReadAuthority::Numeric && (semantic.admission.split_views_sha256.is_none()
        || !authority.is_unbound() && !matches!(semantic.placement, ImagePlacement::Pe32Plus { .. })) {
        return Err("inconsistent split-view read authority".into());
    }
    Ok(())
}

pub(super) fn valid_arithmetic(abi: &arch_common::Abi<'_>, arithmetic: AddressArithmetic, raw: i64) -> bool {
    match arithmetic {
        AddressArithmetic::Native => true,
        AddressArithmetic::SignExtended { word, .. } => {
            matches!(abi.pointer_displacement, arch_common::PointerDisplacement::SignExtended(w) if w == word)
                && word == ir_core::ast::Width::B32 && i32::try_from(raw).is_ok()
        }
    }
}

impl CallEdge {
    pub(super) fn validate_args(&self, failed: bool, model: Option<(&dyn arch_common::Lifter, &arch_common::Abi<'_>)>) -> bool {
        self.args.is_empty() || !failed && self.kind.is_direct()
            && self.args.len() <= MAX_CALL_SITE_ARGS
            && self.args.is_sorted_by(|a, b| a.register < b.register)
            && (model.is_some() || !self.args.iter().any(|a| matches!(a.value,
                CallArgValue::Param { arithmetic: AddressArithmetic::SignExtended { .. }, .. })))
            && model.is_none_or(|(lifter, abi)| self.args.iter().all(|arg| {
                let register = ir_core::ast::RegId(arg.register);
                abi.is_arg_register(register)
                    && match arg.value {
                        CallArgValue::Param { reg, off, arithmetic } => abi.is_arg_register(ir_core::ast::RegId(reg))
                            && valid_arithmetic(abi, arithmetic, off),
                        CallArgValue::Const { v } => lifter.register(register)
                            .is_some_and(|desc| u128::from(v) >> desc.width.bits().min(64) == 0),
                        CallArgValue::Frame { .. } | CallArgValue::GlobalWord { .. } => true,
                    }
            }))
    }
}

impl UnknownSites {
    /// Each list holds at most the cap, in block then position order, of
    /// causes its direction lists, of operations and blocks the row has.
    fn validate(&self, row: &PublishedSummary) -> Result<(), String> {
        for (sites, causes, truncated) in [(&self.read, row.local().unknown_causes.read, self.read_truncated),
            (&self.write, row.local().unknown_causes.write, self.write_truncated)]
        {
            let key = |site: &CauseSite| (site.block, site.op.map_or(u64::MAX, u64::from), site.cause);
            if sites.len() > MAX_CAUSE_SITES || (truncated && sites.len() != MAX_CAUSE_SITES)
                || sites.windows(2).any(|pair| key(&pair[0]) >= key(&pair[1]))
            {
                return Err(format!("cause sites of {} are out of order or over the cap", row.entry));
            }
            if let Some(site) = sites.iter().find(|site| !causes.contains(site.cause) || site.block >= row.blocks
                || site.op.is_some_and(|op| op >= row.ops))
            {
                return Err(format!("cause site {site:?} of {} names a cause or site the row lacks ({} blocks, {} ops, causes {:?})",
                    row.entry, row.blocks, row.ops, causes.iter().collect::<Vec<_>>()));
            }
        }
        Ok(())
    }
}

impl ExportTable {
    pub(super) fn validate(&self, entries: &BTreeMap<Pc, &PublishedSummary>, linked: &[DispatchTable], header: &Header) -> Result<(), String> {
        if !self.summaries_included && (!self.tables.is_empty() || self.symbols.iter().any(|e| e.summary.is_some())) {
            return Err("names-only export table carries summaries or dispatch tables".into());
        }
        let conservative = header.semantic_contract.assumptions.conservative_host_observations();
        let (start, end) = self.image;
        if start >= end {
            return Err("an export table's image range is empty".into());
        }
        if self.tables.len() > dispatch::MAX_TABLES || !self.tables.is_sorted_by(|a, b| {
            a.geometry().zip(b.geometry()).is_some_and(|((_, end), (start, _))| end <= start)
        }) {
            return Err("exported dispatch tables overlap, are unsorted, or exceed the table cap".into());
        }
        let format = query::register_model(header).map(|(_,abi)| dispatch::word_format(abi));
        for table in &self.tables {
            let (base, end) = table.geometry().ok_or("malformed exported dispatch table")?;
            if format != Some((table.bits,table.big_endian)) { return Err("malformed exported dispatch table for ABI".into()); }
            let own = (start..self.image.1).contains(&base);
            let valid = if own {
                end <= self.image.1 && table.targets.iter().all(|target| {
                    (start..self.image.1).contains(&target.1)
                        && entries.get(target).is_some_and(|row| row.failure().is_none())
                })
            } else {
                dispatch::layout(linked, base) == Some(table)
            };
            if !valid || table.targets.iter().any(|target| dispatch::contains_address(&self.tables, target.1)) {
                return Err("exported dispatch layout names an out-of-range table or target".into());
            }
        }
        let out_of_order = |a: &Export, b: &Export| (&a.name, a.ordinal) >= (&b.name, b.ordinal);
        if self.symbols.windows(2).any(|pair| out_of_order(&pair[0], &pair[1])) {
            return Err("export symbols are not sorted by name and ordinal, or repeat".into());
        }
        for export in &self.symbols {
            if export.name.is_none() && export.ordinal.is_none() || export.entry.is_some() && export.forward.is_some()
                || export.summary.is_some() && export.entry.is_none()
            {
                return Err(format!("export {:?}/{:?}: needs a name or ordinal, and at most one function or forwarder", export.name, export.ordinal));
            }
            if let Some(summary) = &export.summary {
                if header.semantic_contract.admission.split_views_sha256.is_some() {
                    let row = export.entry.and_then(|entry| entries.get(&entry)).ok_or("missing split executable export row")?;
                    if row.authority().is_restricted() && query::register_model(header).is_none_or(|(_,abi)| {
                        if row.authority().is_unbound() { !summary.is_dispatch_only(abi) }
                        else { !summary.is_opaque_binding(abi, row.machine().declared) }
                    }) {
                        return Err(format!("semantic export from static-only executable reads at {}", row.entry));
                    }
                }
                summary.validate()?;
                if conservative {
                    summary.validate_conservative_unmodeled()?;
                }
                summary.validate_dispatch_tables(|base, bits, big_endian| {
                    self.tables.binary_search_by_key(&base, |table| table.base).ok()
                        .is_some_and(|i| self.tables[i].matches(bits, big_endian))
                })?;
                if let Some(flow) = &summary.flow && (Some(flow.entry) != export.entry
                    || entries.get(&flow.entry).is_none_or(|row| !row.matches_export(flow, &self.tables))
                    || !(start..end).contains(&flow.entry.1) || entries.get(&flow.entry).is_none_or(|row|
                        row.failure().is_some() || row.machine().declared != flow.fresh.is_some())
                    || flow.fresh.as_ref().is_some_and(|origin| {
                        !header.semantic_contract.exclusive_allocator(origin.allocator)
                            || !(start..end).contains(&origin.allocator.1)
                            || !origin.escape_in_window(start, end)
                            || !entries[&flow.entry].validate_return_escape(origin, &flow.stamps, header, |pc| entries.get(&pc).copied())
                            || query::register_model(header).is_none_or(|(_, abi)| !origin.valid_for(abi))
                    })
                    || flow.stamps.iter().any(|s| !(start..end).contains(&s.store.1) || !(start..end).contains(&s.writer.1)
                        || s.writer.0 != s.store.0 || entries.get(&s.writer).is_none_or(|row| row.failure().is_some())
                        || !(start..end).contains(&s.table) || dispatch::layout(&self.tables, s.table).is_none_or(|layout|
                            !layout.flow_prefix(flow.fresh.as_ref().map_or(layout.bits, |o| o.bits), None)))) {
                    return Err("invalid linked flow entry, witness or table".into());
                }
            }
        }
        Ok(())
    }
}

impl ComponentSummary {
    pub(crate) fn validate_static_only<'a>(&self, joined: &JoinedEvidence, mut calls: impl Iterator<Item=&'a CallEdge>) -> Result<(), String> {
        let authority = self.authority();
        if authority.is_opaque() {
            validate_boundary(self.entry, self.failure().is_some(), &self.machine().effects)?;
            if self.failure().is_some() && !calls.any(|e| e.kind.is_direct()) {
                return Err(format!("failed opaque caller {} lacks a direct machine edge", self.entry));
            }
            return Ok(());
        }
        if !authority.is_restricted() { return Ok(()); }
        if authority.is_unbound() && joined.indirect_sites.iter().flatten().any(|s|
            s.completeness == Completeness::Exhaustive || s.evidence.receiver_scan.is_some())
            || calls.any(|e| !e.args.is_empty() || e.reads.is_some() || authority.is_unbound() && e.kind.exhaustive()) {
            return Err(format!("invalid proof from static-only executable reads at {}", self.entry));
        }
        Ok(())
    }
}

impl PublishedSummary {
    pub(crate) fn has_call(&self, block: u32, target: Pc, source: Option<Pc>) -> bool {
        self.component().has_call(block, target, source)
    }

    pub(crate) fn leaf_certificate(&self, d: &DelegatedAccess) -> Option<usize> {
        self.component().leaf_certificate(d)
    }

    pub(crate) fn validate_delegations<'a>(&'a self, lookup: impl Fn(Pc) -> Option<&'a Self>) -> Result<(), String> {
        self.component().validate_delegations(|pc| lookup(pc).map(Self::component))
    }

    pub(super) fn validate_static_closure(&self, marked: impl Fn(Pc) -> bool) -> Result<(), String> {
        if !self.authority().is_restricted() && self.global_callees().any(marked) != self.authority().is_opaque() {
            return Err(format!("missing static-only executable dependency at {}", self.entry));
        }
        Ok(())
    }

}

impl ComponentSummary {
    /// Return values and caller argument evidence of an analyzed function.
    pub(super) fn validate_values(&self, joined: &JoinedEvidence) -> Result<(), String> {
        let facts = !self.transfers().returns.is_empty() || self.transfers().returns_mode.is_some()
            || !joined.caller_arguments.is_empty() || joined.caller_arguments_incomplete;
        self.validate_places(joined)?;
        self.validate_out_writes()?;
        if !facts && !self.local().unmodeled && !self.local().unmodeled_here {
            return Ok(());
        }
        let invalid = |what: &str| format!("register values of {}: {what}", self.entry);
        if facts && self.failure().is_some() {
            return Err(invalid("a failed function certifies none"));
        }
        if self.local().unmodeled_here && !self.local().unmodeled || self.local().unmodeled && !self.transfers().preserved.is_empty() {
            return Err(invalid("an unmodeled instruction is marked inconsistently"));
        }
        if !self.transfers().returns.is_sorted_by(|a, b| a.register < b.register) || (self.transfers().returns.is_empty() && self.transfers().returns_mode.is_some())
            || (self.local().unmodeled && !self.transfers().returns.is_empty())
        {
            return Err(invalid("returns are not one fact per register"));
        }
        if !joined.caller_arguments.is_sorted_by(|a, b| a.register < b.register)
            || (joined.caller_arguments.is_empty() && joined.caller_arguments_incomplete)
        {
            return Err(invalid("caller arguments are not one summary per register"));
        }
        for fact in self.transfers().returns.iter().chain(joined.caller_arguments.iter().filter_map(|a| a.value.as_ref())) {
            fact.validate().map_err(invalid)?;
        }
        for argument in &joined.caller_arguments {
            let constants = &argument.constants;
            // Each kept constant and each kept origin stands for at least one
            // site of its own kind, cut list or not.
            let listed = u32::try_from(constants.len()).unwrap_or(u32::MAX);
            let traced = argument.origins.iter().fold(0u32, |sum, origin| sum.saturating_add(origin.sites));
            if argument.sites == 0 || argument.nonconstant_sites > argument.sites
                || argument.value.is_some_and(|value| value.register != argument.register
                    || !constants.iter().all(|&constant| value.admits(constant)))
                || constants.len() > MAX_ARGUMENT_CONSTANTS || !constants.is_sorted_by(|a, b| a < b)
                || argument.origins.len() > MAX_ARGUMENT_ORIGINS || !argument.origins.is_sorted_by(|a, b| a < b)
                || traced > argument.nonconstant_sites
                || argument.origins.iter().any(|origin| origin.sites == 0 || origin.word >= 64
                    || origin.bounds.is_some_and(|(lo, hi)| lo > hi || origin.stride == 0))
            {
                return Err(invalid("inconsistent caller argument summary"));
            }
            // Every exact site lists its constant unless the list was cut,
            // which takes more distinct constants than it keeps. A saturated
            // site count no longer gives the number of exact sites.
            let exact = argument.sites - argument.nonconstant_sites;
            if argument.constants_truncated && constants.len() != MAX_ARGUMENT_CONSTANTS
                || argument.sites != u32::MAX && (listed > exact || (listed == 0) != (exact == 0)
                    || argument.constants_truncated && exact <= listed)
            {
                return Err(invalid("inconsistent caller argument summary"));
            }
        }
        Ok(())
    }

    /// Validate return origins, remainders and declared-body marks.
    fn validate_places(&self, joined: &JoinedEvidence) -> Result<(), String> {
        use ir_analysis::value::RemainderTransport;
        if !self.transfers().remainder_uses.is_empty() && (self.failure().is_some() || self.local().unmodeled
            || !self.transfers().remainder_uses.is_sorted_by(|a, b| (a.block, a.claim.register) < (b.block, b.claim.register))
            || self.transfers().remainder_uses.iter().any(|site| site.block >= self.blocks || !site.claim.scoped.valid()
                || matches!(&site.claim.scoped.basis.transport, RemainderTransport::Linked { image_sha1 } if !is_sha1(image_sha1))))
        {
            return Err(format!("invalid scoped remainder uses of {}", self.entry));
        }
        if !self.local().regular_accesses.is_empty() && (self.failure().is_some()
            || !self.local().regular_accesses.is_sorted_by(|a, b| a < b)
            || self.local().regular_accesses.iter().any(|access| access.bits == 0
                || !access.place.valid() || !access.place.cells().any(|cell| cell.repeated)))
        {
            return Err(format!("invalid regular-path accesses of {}", self.entry));
        }
        let marked = self.machine().declared || joined.declared_here || joined.declared_callers;
        if self.transfers().return_origins.is_empty() && self.transfers().return_remainders.is_empty() && !marked {
            return Ok(());
        }
        let invalid = |what: &str| format!("return places of {}: {what}", self.entry);
        if self.failure().is_some() && (!self.transfers().return_origins.is_empty() || !self.transfers().return_remainders.is_empty()) {
            return Err(invalid("a failed function certifies none"));
        }
        if joined.declared_here && !self.machine().declared {
            return Err(invalid("a declared body is marked inconsistently"));
        }
        if self.local().unmodeled && !(self.transfers().return_origins.is_empty() && self.transfers().return_remainders.is_empty()) {
            return Err(invalid("an unmodeled instruction leaves no proved return"));
        }
        if !self.transfers().return_origins.is_sorted_by(|a, b| a.register < b.register)
            || !self.transfers().return_remainders.is_sorted_by(|a, b| a.register < b.register)
        {
            return Err(invalid("not one entry per register"));
        }
        if self.transfers().return_remainders.iter().filter_map(|claim| claim.scoped.as_ref()).any(|scoped| {
            !scoped.valid()
                || matches!(&scoped.basis.transport, RemainderTransport::Linked { image_sha1 } if !self.local().linked_library || !is_sha1(image_sha1))
        }) {
            return Err(invalid("invalid scoped return remainder"));
        }
        for origin in &self.transfers().return_origins {
            if !Self::valid_return_places(&origin.places) {
                return Err(invalid("inconsistent return origin"));
            }
        }
        Ok(())
    }

    fn valid_return_places(places: &[ReturnPlace]) -> bool {
        !places.is_empty() && places.len() <= MAX_RETURN_PLACES && places.is_sorted_by(|a, b| a < b)
            && places.iter().all(ReturnPlace::valid)
    }

    fn validate_out_writes(&self) -> Result<(), String> {
        if self.out_writes().is_empty() { return Ok(()); }
        let invalid = |what: &str| format!("out-writes of {}: {what}", self.entry);
        if self.failure().is_some() || self.local().unmodeled || self.machine().effects.unknown_call
            || self.local().effects_mode.map_or(self.machine().effects.unknown_write || self.machine().effects.unresolved_indirect,
                |mode| mode.unknown_write || mode.unresolved_indirect)
        {
            return Err(invalid("requires a closed write footprint"));
        }
        let key = |w: &OutWrite| (w.return_min_bytes.is_some(), w.register, w.offset, w.bits);
        if self.out_writes().len() > ir_analysis::effects::MAX_OUT_WRITES
            || !self.out_writes().is_sorted_by(|a, b| key(a) < key(b))
        {
            return Err(invalid("fields are not bounded, sorted and unique"));
        }
        for field in self.out_writes() {
            if field.bits == 0 || field.bits > 64 || !field.bits.is_multiple_of(8) || !(field.bits / 8).is_power_of_two()
                || field.places.is_empty() && field.value.is_none() && field.dispatch_table.is_none()
                || field.dispatch_table.is_some() && (!self.local().linked_library || field.value.is_some() || !field.places.is_empty())
                || !field.places.is_empty() && !Self::valid_return_places(&field.places)
                || field.return_min_bytes.is_some_and(|bytes| !self.machine().declared || !self.local().outputs.contains(&field.register)
                    || u64::try_from(field.offset).ok().and_then(|offset| offset.checked_add(u64::from(field.bits / 8)))
                        .is_none_or(|end| end > bytes))
            {
                return Err(invalid("inconsistent field"));
            }
            if let Some(value) = field.value {
                if value.bits != field.bits || value.register != field.register {
                    return Err(invalid("field bounds do not match its store"));
                }
                value.validate().map_err(invalid)?;
            }
        }
        Ok(())
    }

}

impl PublishedSummary {
    pub(super) fn eligible_receiver(&self, receiver: u16) -> bool {
        self.failure().is_none() && !self.local().unmodeled_here && self.blocks != 0 && self.ops != 0
            && self.local().inputs.contains(&receiver)
            && self.local().input_types.get(&receiver).is_some_and(|ty| ty.shape.is_some())
    }

    // A conditional writer is not evidence that the underlying word was
    // immutable, relocated or part of an admitted dispatch prefix.
    pub(super) fn slot_claims<'a>(&'a self, header: &'a Header) -> impl Iterator<Item = (u64, u16, Pc)> + 'a {
        let words = self.joined().receiver_scopes.iter().flat_map(move |scope| {
            let index = query::register_model(header).and_then(|(_,abi)|
                dispatch::slot_index(scope.slot.offset,dispatch::word_format(abi).0));
            scope.words.iter().filter_map(move |&(address,pc)|
                Some((address.checked_sub(u64::try_from(scope.slot.offset).ok()?)?,index? as u16,pc)))
        });
        let layouts = self.joined().installed_tables.iter().chain(&self.joined().secondary_tables)
            .flat_map(|table| table.targets.iter().enumerate().map(|(i,&pc)| (table.base,i as u16,pc)));
        self.joined().method_slots.iter().map(|&(table, slot)| (table, slot, self.entry)).chain(words).chain(layouts)
            .chain(self.local_crossings(header).map(|(_,_,table,slot,target)| (table,slot,target)))
    }

    pub(super) fn local_crossings<'a>(&'a self, header: &'a Header) -> impl Iterator<Item = (Pc, u32, u64, u16, Pc)> + 'a {
        self.joined().indirect_sites.iter().flatten().filter_map(|s| s.evidence.installed.as_deref())
            .flat_map(move |load| load.live_crossings().iter().filter_map(move |call| {
                let LiveCall::Virtual { block,table,slot,target } = *call else { return None };
                if header.semantic_contract.library_for(table).is_some() { return None; }
                let (_,abi) = query::register_model(header)?;
                Some((load.binding,block,table,dispatch::slot_index(slot,abi.pointer_width.bits())? as u16,target))
            }))
    }

    pub(super) fn validate_linked_row(&self, tables: &[DispatchTable], windows: &LinkedWindows) -> Result<(), String> {
        // `linked_library` is a transitive premise, not the row's image.
        windows.validate_entry(self.entry)?;
        let valid = |initializer: &ir_analysis::effects::LinkedInitializer| {
            initializer.block < self.blocks && windows.at(initializer.table).is_some()
        };
        let field = |initializer: &ir_analysis::effects::LinkedInitializer| (initializer.block, initializer.register, initializer.offset);
        let too_many = self.local().linked_initializers.chunk_by(|a, b| a.block == b.block)
            .any(|block| block.len() > ir_analysis::effects::MAX_OUT_WRITES);
        if !self.local().linked_initializers.is_empty() && (!self.local().linked_library || self.failure().is_some()
            || too_many || !self.local().linked_initializers.is_sorted_by(|a, b| field(a) < field(b))
            || !self.local().linked_initializers.iter().all(valid))
            || self.out_writes().iter().any(|field| field.dispatch_table.is_some_and(|table| windows.at(table).is_none()))
        {
            return Err(format!("invalid linked object initializer in {}", self.entry));
        }
        self.validate_linked_slots(tables, windows)
    }

    fn validate_linked_slots(&self, tables: &[DispatchTable], windows: &LinkedWindows) -> Result<(), String> {
        for site in self.joined().indirect_sites.iter().flatten() {
            if site.evidence.linked_exports.iter().any(|e| {
                dispatch::layout(tables, e.stamp.table)
                    .filter(|t| t.flow_prefix(site.evidence.fresh.as_ref().map_or(t.bits, |o| o.bits), None))
                    .and_then(|t| t.slot(site.evidence.slot?.offset))
                    .is_none_or(|target| !site.targets.contains(&target))
            }) {
                return Err(format!("invalid linked export witness in {}", self.entry));
            }
            if let Some(load) = &site.evidence.installed
                && load.live_crossings().iter().any(|call| matches!(*call,LiveCall::Virtual {table,slot,target,..}
                    if windows.at(table).is_some()
                        && dispatch::layout(tables,table).and_then(|t| t.slot(slot)) != Some(target))) {
                return Err(format!("unvalidated linked live slot in {}",self.entry));
            }
            if let Some(table) = site.evidence.linked_table
                && !dispatch::layout(tables, table).and_then(|t| t.slot(site.evidence.slot?.offset))
                    .is_some_and(|target| site.targets.as_slice() == [target]) {
                return Err(format!("invalid linked dispatch evidence in {}", self.entry));
            }
        }
        Ok(())
    }

}

impl ComponentSummary {
    pub(super) fn has_call(&self, block: u32, target: Pc, source: Option<Pc>) -> bool {
        let sites = &self.call_facts().direct;
        sites.binary_search_by_key(&block, |s| s.0).is_ok_and(|i|
            sites[i].1 == target && (source.is_none() || sites[i].2 == source))
    }

    pub(super) fn leaf_certificate(&self, d: &DelegatedAccess) -> Option<usize> {
        let (reg, offset) = d.leaf_field?;
        let n = self.local().param_fields.binary_search_by_key(&(d.leaf_site,reg,offset), |p| (p.site,p.register,p.offset)).ok()?;
        let p = &self.local().param_fields[n];
        (p.width == d.access.width && p.write == d.access.write
            && d.leaf_source.is_none_or(|pc| p.source == Some(pc))).then_some(n)
    }

    pub(super) fn validate_delegations<'a>(&'a self, lookup: impl Fn(Pc) -> Option<&'a Self>) -> Result<(), String> {
        let invalid = |e| format!("delegated access in {}: {e}", self.entry);
        let mut seen = BTreeSet::new();
        for d in &self.local().delegated_accesses {
            if !seen.insert(d) { return Err(invalid("duplicate delegation")); }
            let mut owner = self;
            let mut visited = [self.entry; 9];
            let first = (d.callee, d.block, d.access.source);
            for (i, (target, block, source)) in std::iter::once(first).chain(d.tail.iter().copied()).enumerate() {
                if owner.failure().is_some() || block >= owner.blocks { return Err(invalid("invalid caller block")); }
                if visited[..=i].contains(&target) { return Err(invalid("cyclic forwarding path")); }
                visited[i + 1] = target;
                if !owner.has_call(block,target,source) {
                    return Err(invalid("disconnected direct call"));
                }
                owner = lookup(target).filter(|row| row.failure().is_none()).ok_or_else(|| invalid("missing or failed callee"))?;
            }
            let (block, op) = d.leaf_site;
            if owner.entry != d.leaf || block >= owner.blocks || op >= owner.ops { return Err(invalid("invalid leaf site")); }
            if d.leaf_field.is_some() && owner.leaf_certificate(d).is_none() {
                // Keys may be missing from a truncated inventory, but every
                // retained key at this instruction describes the same access.
                let conflict = owner.local().param_fields.binary_search_by_key(&d.leaf_site, |p| p.site).is_ok_and(|i| {
                    let p = &owner.local().param_fields[i];
                    p.width != d.access.width || p.write != d.access.write
                        || d.leaf_source.is_some_and(|pc| p.source != Some(pc))
                });
                if conflict || !owner.local().param_fields_truncated { return Err(invalid("missing or conflicting leaf field certificate")); }
            }
        }
        Ok(())
    }

    pub(super) fn validate_fields(&self, joined: &JoinedEvidence, model: Option<(&dyn arch_common::Lifter, &arch_common::Abi<'_>)>) -> Result<(), String> {
        if self.local().delegated_accesses.iter().any(|d| d.tail.len() >= 8
            || d.tail.last().map_or(d.callee, |hop| hop.0) != d.leaf
            || d.leaf_field.is_some_and(|(r, _)| !model.is_some_and(|(_, abi)| abi.is_arg_register(ir_core::ast::RegId(r))))) {
            return Err(format!("invalid delegated field path in {}", self.entry));
        }
        if self.local().param_fields.is_empty() && joined.method_slots.is_empty() && !self.local().param_fields_truncated
            && !joined.method_slots_truncated { return Ok(()); }
        let Some((lifter, abi)) = model else { return Err(format!("field inventory without a recognized ABI in {}", self.entry)); };
        let valid_reg = |r, width| {
            let reg = ir_core::ast::RegId(r);
            self.local().inputs.binary_search(&r).is_ok() && abi.is_arg_register(reg)
                && lifter.register(reg).is_some_and(|d| d.width.bits() >= width)
        };
        let key = |p: &ParamField| (p.site, p.register, p.offset);
        let step = u128::from(abi.pointer_displacement.word_width(abi.pointer_width).bits() / 8);
        if self.failure().is_some() || !self.local().inputs.is_sorted() || self.local().param_fields.len() > MAX_PARAM_FIELDS
            || !self.local().param_fields.is_sorted_by(|a, b| key(a) < key(b))
            || self.local().param_fields.windows(2).any(|pair| {
                let (a, b) = (&pair[0], &pair[1]);
                a.site == b.site && (a.width, a.write, a.source) != (b.width, b.write, b.source)
            })
            || self.local().param_fields.iter().any(|p| p.site.0 >= self.blocks || p.site.1 >= self.ops
                || !valid_reg(p.register, 1) || p.width == 0 || p.guarded && !self.machine().effects.guarded
                || match p.arithmetic {
                    AddressArithmetic::Native => false,
                    AddressArithmetic::SignExtended { outer_offset, .. } => !p.offset.checked_sub(outer_offset)
                        .is_some_and(|raw| valid_arithmetic(abi, p.arithmetic, raw) && p.arithmetic.object_offset(raw) == Some(p.offset)),
                }
                || p.guards.len() > MAX_FIELD_GUARDS || p.guards.iter().enumerate().any(|(i, g)|
                    g.block >= self.blocks || g.block == p.site.0 || g.register == p.register
                    || !(1..=64).contains(&g.width) || u128::from(g.value) >> g.width != 0
                    || !valid_reg(g.register, g.width) || p.guards[..i].iter().any(|h| h.block == g.block)))
            || joined.method_slots.len() > MAX_METHOD_SLOTS || !joined.method_slots.is_sorted_by(|a, b| a < b)
            || joined.method_slots.iter().any(|&(base, slot)| base == 0 || !u128::from(base).is_multiple_of(step)
                || usize::from(slot) >= dispatch::MAX_WORDS
                || u128::from(base) + (u128::from(slot) + 1) * step > 1u128 << abi.pointer_width.bits())
        {
            return Err(format!("invalid parameter field or method slot in {}", self.entry));
        }
        Ok(())
    }

}

impl PublishedSummary {
    pub(super) fn eligible_fresh_writer(&self) -> bool {
        self.failure().is_none() && !self.local().unmodeled && !self.local().unmodeled_here && !self.joined().declared_here
            && !self.local().proved_receipt && !self.joined().proved_receipt_here && self.local().effects_mode.is_none() && self.transfers().returns_mode.is_none()
    }

    pub(super) fn validate_witnesses<'a>(&self, header:&Header, imports:&BTreeSet<Pc>,
        lookup:impl Fn(Pc)->Option<&'a PublishedSummary>) -> Result<(),String> {
        self.validate_proofs(header, &lookup)?;
        self.validate_installations(header, imports, &lookup)?;
        if self.joined().flow_losses.iter().any(|loss| loss.owner != self.entry && lookup(loss.owner).is_none_or(|row| !loss.within(row))) {
            return Err(format!("invalid foreign flow frontier in {}", self.entry));
        }
        for site in self.joined().indirect_sites.iter().flatten() {
            if let Some(origin) = &site.evidence.fresh
                && !validate_escape(origin, site.evidence.linked_exports.first(), header, &lookup) {
                return Err(format!("invalid confined escape in {}", self.entry));
            }
            site.validate_ownership_refs(self, &lookup)?;
            for w in &site.evidence.secondary_rtti {
                let Some(ctor) = lookup(w.constructor) else {
                    return Err(format!("missing secondary RTTI constructor in {}", self.entry));
                };
                let p_store = FreshStore {
                    block: w.primary_store.1,
                    instruction: w.primary_store.2,
                    source: w.primary_store.0,
                    table: w.primary_table,
                    receiver_offset: 0,
                };
                let s_store = FreshStore {
                    block: w.secondary_store.1,
                    instruction: w.secondary_store.2,
                    source: w.secondary_store.0,
                    table: w.secondary_table,
                    receiver_offset: w.displacement,
                };
                let slot_bound = site.evidence.slot.is_some_and(|slot| {
                    slot.vptr == Some(-w.displacement)
                        && dispatch::layout(&ctor.joined().secondary_tables, w.secondary_table)
                            .is_some_and(|t| t.targets.contains(&self.entry))
                        && dispatch::layout(&ctor.joined().secondary_tables, w.primary_table)
                            .and_then(|t| t.slot(slot.offset)) == Some(w.target)
                });
                if ctor.failure().is_some()
                    || ctor.local().unmodeled_here
                    || ctor.machine().declared
                    || ctor.joined().declared_here
                    || ctor.local().proved_receipt
                    || ctor.joined().proved_receipt_here
                    || ctor.authority().is_unbound()
                    || w.primary_store.1 >= ctor.blocks
                    || w.primary_store.2 >= ctor.ops as usize
                    || w.secondary_store.1 >= ctor.blocks
                    || w.secondary_store.2 >= ctor.ops as usize
                    || ctor.joined().receiver_stores.binary_search(&p_store).is_err()
                    || ctor.joined().receiver_stores.binary_search(&s_store).is_err()
                    || !slot_bound
                    || lookup(w.target).is_none()
                {
                    return Err(format!("invalid secondary RTTI reference in {}", self.entry));
                }
            }
        }
        for (entry, store) in self.joined().indirect_sites.iter().flatten().filter_map(IndirectRecord::fresh_writer) {
            if lookup(entry).is_none_or(|writer| !writer.joined().fresh_stores.binary_search_by_key(&store.key(), FreshStore::key)
                .is_ok_and(|i| writer.joined().fresh_stores[i] == store)) {
                return Err(format!("invalid fresh writer reference in {} to {entry}", self.entry));
            }
        }
        Ok(())
    }

}

impl ComponentSummary {
    pub(super) fn validate_refs(&self) -> Result<(), String> {
        if self.local().data_refs.len() > MAX_DATA_REFS || !self.local().data_refs.is_sorted_by(|a, b| a < b)
        {
            return Err(format!("invalid exact data references in {}", self.entry));
        }
        Ok(())
    }

    pub(super) fn validate_input_observations(&self, conservative: bool) -> Result<(), String> {
        if self.failure().is_some() && (self.local().direct_inputs_incomplete || !self.local().direct_inputs.is_empty())
            || !self.local().direct_inputs.is_empty() && (!self.local().direct_inputs.is_sorted_by(|a, b| a < b)
                || !self.local().inputs.is_sorted() || self.local().direct_inputs.iter().any(|reg| self.local().inputs.binary_search(reg).is_err()))
        {
            return Err(format!("invalid direct inputs in {}", self.entry));
        }
        if self.local().effects_mode.is_some() && !self.machine().effects.host_observer {
            return Err(format!("link-mode effects of {} omit opaque observations in other modes", self.entry));
        }
        let effects = &self.machine().effects;
        let concrete = effects.device_read || effects.device_write || effects.barrier || effects.trap_resumes
            || conservative && self.local().unmodeled;
        if concrete && !effects.arch_host_observer {
            return Err(format!("effects of {} omit architectural host observations", self.entry));
        }
        let observable = self.local().unmodeled || effects.unknown_call || effects.arch_host_observer;
        if (observable || effects.unresolved_indirect) && !effects.host_observer {
            return Err(format!("effects of {} omit host observations", self.entry));
        }
        if self.local().effects_mode.is_some_and(|mode| (observable || mode.unresolved_indirect) && !mode.host_observer) {
            return Err(format!("link-mode effects of {} omit host observations", self.entry));
        }
        if self.local().effects_mode.is_some_and(|mode| mode.arch_host_observer != effects.arch_host_observer) {
            return Err(format!("link-mode effects of {} disagree on architectural host observations", self.entry));
        }
        Ok(())
    }

}

impl PublishedSummary {
    /// Lower bound on directional uncertainty, shared by construction and
    /// validation. No positive witness can substitute for an opaque call.
    pub(super) fn required_global_top(&self) -> [bool; 2] {
        let e = &self.machine().effects;
        let both = self.failure().is_some() || self.local().unmodeled || self.local().unmodeled_here || self.machine().local_unresolved
            || e.unknown_call || e.unresolved_indirect || e.trap_resumes || self.local().linked_library
            || self.joined().calls.iter().any(|c| c.kind == EdgeKind::DirectExternal)
            || self.joined().indirect_sites.iter().flatten().any(|s| s.completeness == Completeness::Open || s.kind != SiteKind::IndirectJump);
        [both || e.unknown_read || e.device_read, both || e.unknown_write || e.device_write]
    }

}

impl ComponentSummary {
    /// Validate facts that need only this row and the archive header.
    /// Local and delegated accesses obey the same inventory rules before
    /// replay, after the join and in a targeted row.
    pub(super) fn validate_accesses(&self, model: Option<(&dyn arch_common::Lifter, &arch_common::Abi<'_>)>) -> Result<(),String> {
        for access in &self.local().accesses {
            globals::Form::validate(access).map_err(|e| format!("access in {}: {e}", self.entry))?;
            if access.places > MAX_ACCESS_PLACES {
                return Err(format!("access in {}: invalid placed access", self.entry));
            }
            if access.guarded && !self.machine().effects.guarded {
                return Err(format!("access in {}: a guarded access in an unguarded row", self.entry));
            }
            if access.site.is_some() && access.source.is_some_and(|s| s.0 != self.entry.0) {
                return Err(format!("access in {}: inconsistent source context",self.entry));
            }
            if let Some(reg) = access.index_register && (access.write || access.cell || access.stride <= 0
                || access.index_kind != Some(AccessIndexKind::Value) || access.site.is_none() || !matches!(access.width,32 | 64)
                || model.is_none_or(|(l,_)| l.register(ir_core::ast::RegId(reg)).is_none())) {
                return Err(format!("invalid table entry-register provenance in {}",self.entry));
            }
        }
        // A delegated witness is a callee's site, never a place of this row.
        for delegated in &self.local().delegated_accesses {
            let access = &delegated.access;
            globals::Form::validate(access).map_err(|e| format!("delegated access in {}: {e}", self.entry))?;
            if access.local_guard_upper.is_some() {
                return Err(format!("delegated access of {} carries a local branch guard", self.entry));
            }
            if access.places != 0 {
                return Err(format!("delegated access of {} carries a placed-access count", self.entry));
            }
            if access.index_register.is_some() || access.site.is_some() {
                return Err(format!("delegated access of {} carries local source provenance", self.entry));
            }
        }
        Ok(())
    }

    pub(super) fn validate_types(&self) -> Result<(), String> {
        let contains_ports = |inventory: &[u16], ports: &BTreeMap<u16, PortType>| {
            if ports.is_empty() { return true; }
            if inventory.is_sorted() {
                let mut registers = inventory.iter();
                ports.keys().all(|reg| registers.find(|&r| r >= reg) == Some(reg))
            } else {
                let registers: BTreeSet<_> = inventory.iter().copied().collect();
                ports.keys().all(|reg| registers.contains(reg))
            }
        };
        if !contains_ports(&self.local().inputs, &self.local().input_types) {
            return Err(format!("input type outside the input inventory in {}", self.entry));
        }
        if !contains_ports(&self.local().outputs, &self.local().output_types) {
            return Err(format!("output type outside the output inventory in {}", self.entry));
        }
        let in_bounds = |shape: ShapeRef| (shape.0 as usize) < self.local().shapes.len();
        let validate_port = |port: &PortType| -> Result<(), String> {
            if port.shape.is_some_and(|shape| !in_bounds(shape)) {
                return Err(format!("out-of-bounds port shape reference in {}", self.entry));
            }
            let allows_width = matches!(
                port.scalar,
                PortScalar::Unknown | PortScalar::Integer | PortScalar::Signed | PortScalar::Unsigned
            );
            if port.width == Some(0) || (!allows_width && port.width.is_some()) {
                return Err(format!("invalid port width in {}", self.entry));
            }
            let has_shape = port.shape.is_some();
            if port.offset.is_some_and(|offset| !has_shape || !port.is_pointer() || offset == 0)
                || port.is_code() && (port.is_pointer() || has_shape)
                || !port.is_code() && !port.local_transfers.is_empty()
                || !port.local_transfers.is_sorted_by(|a, b| a < b)
                || !port.transfer_uses.is_sorted_by(|a, b| a < b)
                || !port.local_transfers.iter().all(|&pc| {
                    port.transfer_uses.iter().any(|use_row| {
                        use_row.origin.image.is_none()
                            && Pc::from(use_row.origin.function) == self.entry
                            && use_row.origin.address.map(Pc::from) == Some(pc)
                    })
                })
            {
                return Err(format!("invalid port type in {}", self.entry));
            }
            if let PortScalar::Conflict(tags) = &port.scalar
                && (tags.len() < 2 || !tags.is_sorted_by(|a, b| a < b))
            {
                return Err(format!("invalid conflict port scalar in {}", self.entry));
            }
            Ok(())
        };
        for port in self.local().input_types.values().chain(self.local().output_types.values()) {
            validate_port(port)?;
        }
        let validate_field = |field: &ShapeField| -> Result<(), String> {
            if field.width == 0
                || !field.reads.is_sorted_by(|a, b| a < b)
                || !field.writes.is_sorted_by(|a, b| a < b)
            {
                return Err(format!("invalid shape field in {}", self.entry));
            }
            for port in field.reads.iter().chain(&field.writes) {
                validate_port(port)?;
            }
            Ok(())
        };
        for shape in &self.local().shapes {
            for group in &shape.fields {
                match group {
                    ShapeFieldGroup::Field(field) => validate_field(field)?,
                    ShapeFieldGroup::Overlap { fields } => {
                        if fields.is_empty() {
                            return Err(format!("empty shape overlap group in {}", self.entry));
                        }
                        for field in fields {
                            validate_field(field)?;
                        }
                    }
                }
            }
            if !shape.regions.is_sorted_by(|a, b| a < b) {
                return Err(format!("unsorted or duplicate shape regions in {}", self.entry));
            }
            for region in &shape.regions {
                if region.stride == 0 || region.width == 0 {
                    return Err(format!("invalid shape region geometry in {}", self.entry));
                }
                if let Some((lo, hi)) = region.index_bound && lo > hi {
                    return Err(format!("invalid shape region index bound in {}", self.entry));
                }
                validate_port(&region.ty)?;
            }
        }
        if !self.machine().indirect_analysis_limits.is_sorted_by(|a, b| a < b) {
            return Err(format!("unsorted or duplicate indirect analysis limits in {}", self.entry));
        }
        Ok(())
    }

}

impl PublishedSummary {
    pub(super) fn validate_row(&self, header: &Header) -> Result<(), String> {
        let function = self;
        function.component().validate_types()?;
        function.component().validate_refs()?;
        if !flow_loss::valid_inventory(self) {
            return Err(format!("invalid value-flow frontier in {}", self.entry));
        }
        function.validate_proof_inventory(header)?;
        for footprint in [&self.joined().direct_globals, &self.joined().transitive_globals] {
            if !footprint.valid(&header.semantic_contract.memory_regions) {
                return Err(format!("invalid global footprint in {}", self.entry));
            }
        }
        self.validate_global_closure(&header.semantic_contract.memory_regions, std::iter::empty())?;
        if !self.joined().returning_tails.is_sorted_by(|a,b| a.0 < b.0) || self.joined().returning_tails.iter().any(|&(block,source,_)|
            self.failure().is_some() || block >= self.blocks || source.0 != self.entry.0) { return Err("invalid returning tail".into()); }
        if !self.joined().receiver_stores.is_empty() {
            let (_,abi) = query::register_model(header).ok_or("missing receiver ABI")?;
            let step = u64::from(dispatch::word_format(abi).0 / 8);
            if self.failure().is_some() || !self.joined().receiver_stores.is_sorted_by(|a,b| (a.block,a.instruction) < (b.block,b.instruction))
                || self.joined().receiver_stores.iter().any(|s| s.block >= self.blocks || s.instruction >= self.ops as usize
                    || s.source.0 != self.entry.0 || s.table == 0 || !s.table.is_multiple_of(step)
                    || s.receiver_offset % step as i64 != 0) {
                return Err(format!("invalid receiver store in {}",self.entry));
            }
        }
        if !self.joined().secondary_tables.is_empty() {
            let (_,abi) = query::register_model(header).ok_or("missing secondary table ABI")?;
            let (bits, big) = dispatch::word_format(abi);
            if self.failure().is_some() || big || bits != 64
                || !self.joined().secondary_tables.is_sorted_by(|a,b| {
                    a.geometry().zip(b.geometry()).is_some_and(|((_, end), (start, _))| end <= start)
                })
                || self.joined().secondary_tables.iter().any(|t| t.geometry().is_none() || !t.matches(bits, false))
            {
                return Err(format!("invalid secondary table prefix in {}", self.entry));
            }
        }
        let mut scopes = self.joined().receiver_scopes.iter();
        for site in self.joined().indirect_sites.iter().flatten() {
            let e = &site.evidence;
            let target_cap = site.reason == Some(IndirectReason::TargetBudgetCapped);
            let writer_cap = site.reason == Some(IndirectReason::SiteWritersCap);
            if e.writers.len() > whole::MAX_WRITERS_PER_SITE
                || e.writers.iter().enumerate().any(|(i,w)| e.writers[..i].iter().any(|other| {
                    w.base == other.base && w.target == other.target && (e.slot.is_some()
                        || (w.function, w.block, w.instruction, w.stride, w.count, w.parameter)
                            == (other.function, other.block, other.instruction, other.stride, other.count, other.parameter))
                }))
                || writer_cap && (e.placement_witnesses_omitted == 0 || e.receiver_scan.is_some())
                || e.placement_witnesses_omitted != 0 && (e.writers.len() != whole::MAX_WRITERS_PER_SITE
                    && !e.scan_incomplete && !target_cap && !writer_cap || e.placement_witnesses_omitted as usize > whole::MAX_FIELD_COMPARISONS)
                || e.installation_witnesses_coalesced && e.writers.is_empty() && e.linked_exports.is_empty()
                    && !e.scan_incomplete && !target_cap
                || target_cap && (site.completeness != Completeness::Open || !e.target_set_incomplete
                    || !site.targets.is_empty() || !e.writers.is_empty())
                || !e.full_writer_inventory() && (site.completeness == Completeness::Exhaustive
                    || (site.completeness == Completeness::Open) != site.targets.is_empty())
                || site.reason == Some(IndirectReason::JoinBudgetCapped) && !e.scan_incomplete
                || site.reason == Some(IndirectReason::ReceiverScopedReadonlyDispatchSlotCompleteScan)
                    && (e.scan_incomplete || e.receiver_scan != Some(ReceiverScan::Scoped))
                || !e.full_writer_inventory() && (e.fresh.is_some() || e.installed.is_some()
                    || e.writer_accounting.is_some() || site.origin == SiteOrigin::Constant && !target_cap)
            {
                return Err(format!("invalid indirect evidence completeness in {}", self.entry));
            }
            if !e.secondary_rtti.is_empty() {
                let (_,abi) = query::register_model(header).ok_or("missing secondary RTTI ABI")?;
                let step = u64::from(dispatch::word_format(abi).0 / 8);
                if e.secondary_rtti.len() > 8
                    || !e.secondary_rtti.is_sorted_by(|a, b| a < b)
                    || site.origin != SiteOrigin::TableRun
                    || site.completeness != Completeness::Corroborated
                    || e.receiver_scan.is_some()
                    || e.installed.is_some()
                    || e.fresh.is_some()
                    || e.linked_table.is_some()
                    || !e.linked_exports.is_empty()
                    || e.writer_accounting.is_some()
                    || !e.full_writer_inventory()
                    || e.derivation != Some(TargetDerivation::All)
                    || e.secondary_rtti.iter().any(|w| w.displacement <= 0 || w.displacement % step as i64 != 0
                        || w.primary_table == 0 || w.secondary_table == 0 || w.primary_table == w.secondary_table
                        || !w.primary_table.is_multiple_of(step) || !w.secondary_table.is_multiple_of(step)
                        || w.type_descriptor == 0 || !w.type_descriptor.is_multiple_of(step)
                        || w.type_descriptor == w.primary_table || w.type_descriptor == w.secondary_table
                        || (w.primary_store.1, w.primary_store.2) == (w.secondary_store.1, w.secondary_store.2)
                        || w.primary_store.0.0 != w.constructor.0 || w.secondary_store.0.0 != w.constructor.0
                        || w.conditions.stack_frame && !e.conditions.stack_frame
                        || w.conditions.open_call_preservation && !e.conditions.open_call_preservation
                        || w.conditions.observed_vptr_stability || w.conditions.fresh_unaliased
                        || w.conditions.declared_body || w.conditions.proved_receipt
                        || w.conditions.linked_library || w.conditions.initial_data_section
                        || e.slot.is_none_or(|s| {
                            s.vptr != Some(-w.displacement) || w.primary_table.checked_add_signed(s.offset).is_none()
                        })
                        || !site.targets.contains(&w.target))
                {
                    return Err(format!("invalid secondary RTTI witness in {}", self.entry));
                }
            }
            if site.evidence.receiver_scan.is_some() {
                let (_,abi) = query::register_model(header).ok_or("missing receiver ABI")?;
                if !scopes.next().is_some_and(|scope| scope.matches(self,site,dispatch::word_format(abi).0)) {
                    return Err(format!("invalid receiver scan in {}", self.entry));
                }
            }
            if site.completeness == Completeness::Exhaustive
                && (site.evidence.conditions.open_call_preservation || site.evidence.conditions.initial_data_section
                    || matches!(site.reason,Some(IndirectReason::GuardDispatchRegisterForwarding | IndirectReason::InitialDataImportThunkMutableCallback))) {
                return Err(format!("conditional transfer marked exhaustive in {}",self.entry));
            }
            if let Some(proof) = &site.evidence.derivation
                && (site.completeness == Completeness::Open || site.targets.is_empty()
                    || !site.targets.is_sorted_by(|a,b| a < b) || match proof {
                        TargetDerivation::All => false,
                        TargetDerivation::FoldedCall => site.kind != SiteKind::ComputedCall || site.origin != SiteOrigin::Constant
                            || site.targets.len() != 1 || site.block.is_none_or(|block| !self.has_call(block, site.targets[0], site.source))
                            || site.completeness != Completeness::Exhaustive && site.evidence.boot_memory.is_none()
                                && !(self.authority().is_restricted() && site.reason == Some(IndirectReason::StaticOnlyElfReads)),
                        TargetDerivation::Subset(targets) => !targets.is_sorted_by(|a,b| a < b)
                            || targets.iter().any(|p| site.targets.binary_search(p).is_err()),
                    }) {
                return Err(format!("invalid static transfer derivation in {}", self.entry));
            }
            if let Some(policy) = site.evidence.boot_memory
                && (policy == BootMemory::Mutable || site.completeness != Completeness::Corroborated || site.targets.is_empty()
                    || !matches!(header.semantic_contract.placement, ImagePlacement::MappedBoot { memory, .. } if memory == policy)) {
                return Err(format!("invalid immutable boot premise in {}", self.entry));
            }
        }
        if scopes.next().is_some() { return Err(format!("unbound receiver scope in {}",self.entry)); }
        function.component().call_facts().validate(function.component(), query::register_model(header), &function.joined().calls, None)?;
        function.call_facts().validate(function.component(), query::register_model(header), &function.joined().calls,
            Some(function.joined().indirect_sites.as_deref().unwrap_or_default()))?;
        function.component().validate_fields(function.joined(), query::register_model(header))?;
        function.component().validate_accesses(query::register_model(header))?;
        validate_authority(self.authority(), &header.semantic_contract)?;
        if header.semantic_contract.admission.split_views_sha256.is_some() {
            if self.joined().entry_coverage.is_some() || self.joined().entry_witness.is_some()
                || self.joined().caller_ranges.as_ref().is_some_and(|c| c.callers_closed) {
                return Err(format!("split executable cannot certify caller coverage at {}", self.entry));
            }
            self.component().validate_static_only(self.joined(), self.joined().calls.iter())?;
        }
        function.component().validate_numeric(function.joined(), query::register_model(header))?;
        function.component().validate_dependencies()?;
        function.component().validate_input_observations(header.semantic_contract.assumptions.conservative_host_observations())?;
        function.validate_confined_witnesses(header)?;
        function.validate_registries()?;
        if !self.joined().fresh_stores.is_empty() && (!self.eligible_fresh_writer()
            || !self.joined().fresh_stores.is_sorted_by(|a, b| a.key() < b.key())
            || self.joined().fresh_stores.iter().any(|s| s.block >= self.blocks || s.instruction >= self.ops as usize
                || s.source.0 != self.entry.0 || s.table == 0 || !(0..=65535).contains(&s.receiver_offset)
                || query::register_model(header).is_none_or(|(_, abi)| s.receiver_offset % i64::from(abi.pointer_width.bits()/8) != 0))) {
            return Err(format!("invalid local fresh store in {}", self.entry));
        }
        if function.joined().receiver_stamps.len() > 16 || !function.joined().receiver_stamps.is_sorted_by(|a, b| a < b)
            || function.joined().receiver_stamps.iter().any(|s| s.returned || s.writer != function.entry
                || s.table == 0 || !query::register_model(header).is_some_and(|(_, abi)| {
                    let step = u64::from(abi.pointer_displacement.word_width(abi.pointer_width).bits() / 8);
                    abi.args.first().is_some_and(|reg| reg.0 == s.register) && s.table.is_multiple_of(step)
                        && function.eligible_receiver(s.register)
                })
                || s.store.0 != function.entry.0 || !(0..=65535).contains(&s.offset)) {
            return Err(format!("invalid receiver layout in {}", function.entry));
        }
        // Targeted QIDX reads have the header but not the dispatch tables.
        // Enforce all row-local witness constraints on that path too.
        for site in function.joined().indirect_sites.iter().flatten() {
            let evidence = &site.evidence;
            site.validate_ownership(header)?;
            if let Some(origin) = &evidence.fresh {
                let scoped = match evidence.linked_exports.as_slice() {
                    [] => header.semantic_contract.exclusive_allocator(origin.allocator)
                        && site.fresh_writer().is_some() && evidence.full_writer_inventory()
                        && matches!(evidence.writers.as_slice(), [writer] if writer.conditions == evidence.conditions
                            && writer.stride == 0 && writer.count == Some(1) && writer.parameter.is_none()
                            && site.targets.as_slice() == [writer.target]),
                    [link] => origin.depth > 0 && link.stamp.returned && evidence.slot.and_then(|s| s.vptr) == Some(link.stamp.offset)
                        && link.stamp.register == origin.register && evidence.writers.is_empty()
                        && (!link.stamp.stack_frame || evidence.conditions.stack_frame)
                        && (!link.stamp.open_call_preservation || evidence.conditions.open_call_preservation)
                        && header.semantic_contract.matches_factory(link, origin),
                    _ => false,
                };
                if !scoped || function.failure().is_some() || !function.machine().declared || !evidence.conditions.declared_body
                    || site.completeness != Completeness::Corroborated || site.targets.len() != 1
                    || site.reason != Some(IndirectReason::FreshObjectDeclaredContract)
                    || !evidence.conditions.fresh_unaliased || evidence.linked_table.is_some()
                    || evidence.slot.is_none_or(|s| dispatch::slot_index(s.offset, origin.bits).is_none()
                        || !s.vptr.is_some_and(|off| origin.contains_slot(off)))
                    || query::register_model(header).is_none_or(|(_, abi)| !origin.valid_for(abi)) {
                    return Err(format!("invalid fresh object witness in {}", function.entry));
                }
            } else if site.reason == Some(IndirectReason::FreshObjectDeclaredContract) || evidence.conditions.fresh_unaliased
                || evidence.writers.iter().any(|w| w.conditions.fresh_unaliased) {
                return Err(format!("missing fresh object witness in {}", function.entry));
            }
            let placed = |table: u64, addresses: &[u64]| {
                let Some(slot) = evidence.slot else { return false };
                let Some((_,abi)) = query::register_model(header) else { return false };
                let (bits,_) = dispatch::word_format(abi);
                if dispatch::slot_index(slot.offset, bits).is_none() { return false; }
                let step = u64::from(bits / 8);
                let Some(last) = table.checked_add_signed(slot.offset).and_then(|at| at.checked_add(step - 1)) else {
                    return false;
                };
                table.is_multiple_of(step) && header.semantic_contract.linked_exports.iter().any(|lib| {
                    let p = lib.placement;
                    let inside = |pc: u64| pc.checked_sub(p.window).is_some_and(|off| off < p.end - p.start);
                    inside(table) && inside(last) && addresses.iter().copied().all(inside)
                        && site.targets.iter().any(|target| inside(target.1) && !(table..=last).contains(&target.1))
                })
            };
            if !evidence.linked_exports.is_empty() && (site.completeness != Completeness::Corroborated
                || !evidence.conditions.linked_library || evidence.linked_exports.len() > 16
                || evidence.linked_exports.iter().enumerate().any(|(i, link)|
                    evidence.linked_exports[..i].iter().any(|prior| prior.stamp.table == link.stamp.table))
                || evidence.linked_exports.iter().any(|e| {
                    let stamp = e.stamp;
                    // Exclusivity belongs to the binding, not just the slot
                    // retained by this witness. Never accept a stripped lane.
                    evidence.fresh.is_none() && header.semantic_contract.linked_factories.iter()
                        .any(|(link, _)| link.binding == e.binding || link.entry == e.entry)
                        || !placed(stamp.table, &[e.entry.1, stamp.writer.1, stamp.store.1])
                        || !(0..=65535).contains(&stamp.offset)
                        || stamp.stack_frame && !evidence.conditions.stack_frame
                        || stamp.open_call_preservation && !evidence.conditions.open_call_preservation
                })) {
                return Err(format!("invalid linked export witness in {}", function.entry));
            }
            if let Some(table) = evidence.linked_table
                && (!placed(table, &[]) || !evidence.conditions.linked_library || site.origin != SiteOrigin::TableRun
                    || site.completeness != Completeness::Corroborated || !evidence.writers.is_empty()
                    || site.targets.len() != 1) {
                return Err(format!("invalid linked dispatch evidence in {}", function.entry));
            }
        }
        if function.local().call_args_truncated && !function.joined().calls.iter().any(|edge| edge.kind.is_direct()) {
            return Err(format!("invalid call-site argument truncation in {}", function.entry));
        }
        if function.joined().calls.iter().any(|edge| !edge.validate_args(function.failure().is_some(), query::register_model(header))) {
            return Err(format!("invalid direct call-site arguments in {}", function.entry));
        }
        if function.failure().is_some() && function.joined().calls.iter().any(|e| e.reads.is_some()) {
            return Err(format!("failed caller {} cannot certify continuation reads", function.entry));
        }
        // Publishing a return fixed to one link mode makes every caller's view unknown.
        let unconditional = function.machine().effects.unresolved_indirect && function.machine().effects.unknown_read && function.machine().effects.unknown_write;
        if function.local().effects_mode.is_some() && (function.failure().is_some() || !unconditional) {
            return Err(format!("link-mode effects of {} in a failed row or a row with known effects", function.entry));
        }
        if !function.local().unlisted.is_empty() && function.failure().is_some() {
            return Err(format!("unlisted places of {} in a failed row", function.entry));
        }
        function.component().validate_values(function.joined())?;
        if !function.local().unknown_causes.is_empty() {
            for (causes, unknown) in [(function.local().unknown_causes.read, function.machine().effects.unknown_read),
                (function.local().unknown_causes.write, function.machine().effects.unknown_write)]
            {
                if function.failure().is_some() || !unknown && causes.iter().any(|cause| cause != UnknownCause::ExportTruncation) {
                    return Err(format!("unknown memory causes of {} without a corresponding effect", function.entry));
                }
            }
        }
        let semantic = &header.semantic_contract;
        if function.machine().effects.guarded && !semantic.assumptions.private_stack_values {
            return Err(format!("guarded effects of {} without the private-stack value contract", function.entry));
        }
        if !function.local().unknown_sites.is_empty() {
            function.local().unknown_sites.validate(function)?;
        }
        let declared_evidence = function.joined().indirect_sites.iter().flatten().any(|site| site.evidence.conditions.declared_body
            || site.evidence.writers.iter().any(|writer| writer.conditions.declared_body));
        if (function.machine().declared || function.joined().declared_callers || declared_evidence)
            && !semantic.has_declarations()
        {
            return Err(format!("declared-body mark on {} without the declared-body contract", function.entry));
        }
        if function.joined().declared_here && semantic.declared.binary_search_by_key(&function.entry, |id| id.entry).is_err() {
            return Err(format!("declared body {} without its declaration in the header", function.entry));
        }
        let receipt_evidence = function.joined().indirect_sites.iter().flatten().any(|site| site.evidence.conditions.proved_receipt
            || site.evidence.writers.iter().any(|writer| writer.conditions.proved_receipt));
        let linked_evidence = function.joined().indirect_sites.iter().flatten().any(|site| site.evidence.conditions.linked_library
            || site.evidence.writers.iter().any(|writer| writer.conditions.linked_library));
        if (function.local().linked_library || linked_evidence)
            && semantic.linked_exports.is_empty()
        {
            return Err(format!("linked-library mark on {} without the linked-library contract", function.entry));
        }
        if function.joined().proved_receipt_here && !function.local().proved_receipt {
            return Err(format!("proved-receipt mark on {} is inconsistent", function.entry));
        }
        // A receipt mark is the header's claim: its contract, and for a
        // row analyzed as a receipt body, that entry's receipt evidence.
        if (function.local().proved_receipt || function.joined().proved_receipt_callers || receipt_evidence)
            && semantic.proved.is_empty()
        {
            return Err(format!("proved-receipt mark on {} without the proved-receipt contract", function.entry));
        }
        if function.joined().proved_receipt_here && semantic.proved.binary_search_by_key(&function.entry, |id| id.entry).is_err() {
            return Err(format!("proved-receipt body {} without its receipt in the header", function.entry));
        }
        if !self.covers_local_accesses(&semantic.memory_regions) {
            return Err(format!("incomplete direct global footprint in {}", self.entry));
        }
        let (word, native) = audit::pointer_widths(&semantic.isa);
        if self.joined().indirect_sites.iter().flatten().any(|site| site.evidence.load_source.is_some()
            && audit::load_witness(self, site, word, native).is_none()) {
            return Err(format!("unbound or ambiguous indirect load witness in {}", self.entry));
        }
        Ok(())
    }
}

impl Index {
    /// A single ordering and identity for row, linked and export claims.
    pub(super) fn slot_inventory(&self) -> Vec<(u64, u16, Pc)> {
        let mut slots: Vec<_> = self.functions.iter().flat_map(|row| row.slot_claims(&self.header)).collect();
        for table in self.linked_dispatch.iter().chain(self.exports.iter().flat_map(|e| &e.tables)) {
            slots.extend(table.targets.iter().enumerate().map(|(i, &pc)| (table.base, i as u16, pc)));
        }
        slots.sort_unstable();
        slots.dedup();
        slots
    }

    pub(super) fn slot_word_bytes(header: &Header) -> Option<u64> {
        query::register_model(header).map(|(_, abi)| u64::from(dispatch::word_format(abi).0 / 8))
    }

    pub(super) fn validate_slots(slots: &[(u64, u16, Pc)], word_bytes: Option<u64>) -> Result<(), String> {
        if !slots.is_sorted_by(|a, b| (a.0, a.1) < (b.0, b.1)) {
            return Err("conflicting immutable dispatch slot owners".into());
        }
        if let Some(step) = word_bytes {
            let mut by_addr = Vec::with_capacity(slots.len());
            for &(base, index, target) in slots {
                let addr = base
                    .checked_add(u64::from(index).checked_mul(step).ok_or("dispatch slot address overflow")?)
                    .ok_or("dispatch slot address overflow")?;
                by_addr.push((addr, target));
            }
            by_addr.sort_unstable();
            by_addr.dedup();
            if !by_addr.is_sorted_by(|a, b| a.0 < b.0) {
                return Err("conflicting immutable dispatch word addresses".into());
            }
        }
        Ok(())
    }

    /// Validate the complete table geometry before trusting any slot. Both
    /// cold and targeted readers must exclude code witnesses in table data.
    pub(super) fn validate_linked_layout(&self) -> Result<LinkedWindows, String> {
        let mut windows = BTreeMap::new();
        for library in &self.header.semantic_contract.linked_exports {
            let placement = library.placement;
            let end = placement.window + (placement.end - placement.start);
            if windows.insert(placement.window, end).is_some() {
                return Err("duplicate linked-library window".into());
            }
        }
        if !windows.iter().is_sorted_by(|(_, end), (start, _)| end <= start) {
            return Err("overlapping linked-library windows".into());
        }
        let windows = LinkedWindows(windows);
        let format = query::register_model(&self.header).map(|(_,abi)| dispatch::word_format(abi));
        let witnesses = &self.linked_dispatch_entries;
        if self.linked_dispatch.len() > dispatch::MAX_TABLES
            || !self.linked_dispatch.is_sorted_by(|a, b| {
                a.geometry().zip(b.geometry()).is_some_and(|((_, end), (start, _))| end <= start)
            })
            || witnesses.is_empty() != self.linked_dispatch.is_empty()
            || !witnesses.is_sorted_by(|a, b| a < b)
            // Every slot must name a witness, and no witness or linked helper may be in any table.
            || witnesses.iter().any(|pc| windows.at(pc.1).is_none() || dispatch::contains_address(&self.linked_dispatch, pc.1))
            || self.header.semantic_contract.linked_captured_helpers.iter().any(|h| {
                dispatch::contains_address(&self.linked_dispatch, h.entry.1)
            })
            || self.linked_dispatch.iter().any(|table| {
                format != Some((table.bits,table.big_endian))
                || !table.geometry().and_then(|(base, end)| Some((end, windows.at(base)?)))
                    .is_some_and(|(end, (lo, hi))| end <= hi && table.targets.iter().all(|target| {
                        (lo..hi).contains(&target.1) && witnesses.binary_search(target).is_ok()
                    }))
            })
        {
            return Err("invalid linked dispatch layout".into());
        }
        if self.header.semantic_contract.linked_installations.iter().any(|(_,p)| !p.matches_prefix(&self.linked_dispatch)) {
            return Err("unbound installed return prefix".into());
        }
        if !linked_dispatch_fits(&self.linked_dispatch, witnesses) {
            return Err("linked dispatch record exceeds byte budget".into());
        }
        Ok(windows)
    }

    pub(super) fn validate(&self, jobs: usize) -> Result<(), String> {
        let header = &self.header;
        self.validate_directory()?;
        let mut entries = BTreeMap::new();
        for function in &self.functions {
            if entries.insert(function.entry, function).is_some() {
                return Err(format!("duplicate index function entry {}", function.entry));
            }
            function.validate_row(header)?;
        }
        if let Some((_,abi)) = query::register_model(header) {
            numeric::validate(self,abi)?;
        }
        let linked = &header.semantic_contract.linked_exports;
        let mut witness_images = BTreeSet::new();
        for library in linked {
            witness_images.insert(library.sha1.parse::<ir_analysis::model::SourceImage>()?);
        }
        let window = self.validate_linked_layout()?;
        self.validate_aliases(&window, |entry| entries.contains_key(&entry))?;
        if header.semantic_contract.linked_captured_helpers.iter().any(|h| entries.contains_key(&h.binding)) {
            return Err("linked captured helper binding collides with a local function".into());
        }
        if let Some(exports) = &self.exports {
            exports.validate(&entries, &self.linked_dispatch, header)?;
        }
        if entries.values().any(|row| !row.joined().registry_checks.is_empty()) {
            ownership::validate_catalog(entries.values().copied())?;
        }
        if header.semantic_contract.admission.split_views_sha256.is_some() && entries.values().any(|f| f.authority().is_restricted() || f.authority().is_opaque()) {
            let rows: Vec<_> = entries.values().copied().collect();
            validate_static_components(rows.len(), |i| rows[i].global_callees()
                .filter_map(|pc| rows.binary_search_by_key(&pc, |row| row.entry).ok()), |i| rows[i].authority())?;
        }
        let imports = self.objects.iter().filter_map(ObjectName::import_entry).collect();
        for &function in entries.values() {
            if header.semantic_contract.admission.split_views_sha256.is_some() {
                function.validate_static_closure(|pc| entries.get(&pc).is_some_and(|f| f.authority().is_restricted()))?;
            }
            function.validate_global_closure(&header.semantic_contract.memory_regions,
                function.global_callees().map(|pc| entries.get(&pc).map(|row| &row.joined().transitive_globals)))?;
            function.validate_witnesses(header, &imports, |pc| entries.get(&pc).copied())?;
            function.validate_linked_row(&self.linked_dispatch, &window)?;
            for scope in function.transfers().return_remainders.iter().filter_map(|claim| claim.scoped.as_ref())
                .chain(function.transfers().remainder_uses.iter().map(|site| &site.claim.scoped)) {
                if let ir_analysis::value::RemainderTransport::Linked { image_sha1 } = &scope.basis.transport
                    && (!function.local().linked_library || !witness_images.contains(&image_sha1.parse::<ir_analysis::model::SourceImage>()?)) {
                    return Err(format!("remainder in {} names an unbound image", function.entry));
                }
            }
        }
        for summary in self.exports.iter().flat_map(|t| &t.symbols).filter_map(|e| e.summary.as_ref()) {
            summary.validate_witness_sources(|image| witness_images.contains(&image))?;
        }
        for &caller in entries.values() { caller.validate_delegations(|pc| entries.get(&pc).copied())?; }
        if let Some(reuse) = &self.reuse {
            if reuse.leaf.as_ref().is_some_and(|leaf| leaf.leaf.is_some() || leaf.fingerprint != reuse.fingerprint) {
                return Err("invalid leaf reuse table".into());
            }
            for table in std::iter::once(reuse).chain(reuse.leaf.as_deref()) {
                let mut digests = BTreeSet::new();
                let mut rows = BTreeMap::new();
                let checked = ordered_map(table.components.len(), jobs, |i| {
                    table.components[i].validate_with_model(query::register_model(header),
                        header.semantic_contract.assumptions.conservative_host_observations())
                });
                for (data, result) in table.components.iter().zip(checked) {
                    result?;
                    if !digests.insert(&data.digest) {
                        return Err("two component records share the same digest".into());
                    }
                    for row in data.rows() {
                        if rows.insert(row.entry,row).is_some() {
                            return Err(format!("two component records list member {}", row.entry));
                        }
                    }
                }
                for row in rows.values() {
                    validate_authority(row.authority(), &header.semantic_contract)?;
                    row.validate_delegations(|pc| rows.get(&pc).copied())?;
                    // These observations precede the join. Check them even on
                    // return-only archives and if the published side is empty.
                    let Some(f) = entries.get(&row.entry) else {
                        if row.transfers().return_range.is_some() || !row.call_observations().is_empty()
                            || !row.local().field_deps.is_empty() || row.local().field_deps_truncated || row.local().field_payload_incomplete {
                            return Err(format!("missing published replay evidence at {}",row.entry));
                        }
                        continue;
                    };
                    let omitted = f.local().field_deps_truncated && f.local().field_deps.is_empty();
                    if row.authority() != f.authority()
                        || row.transfers().return_range != f.transfers().return_range || row.transfers().returns != f.transfers().returns || row.transfers().returns_mode != f.transfers().returns_mode
                        || row.call_observations() != f.call_observations() || row.local().accesses != f.local().accesses
                        || row.local().field_payload_incomplete != f.local().field_payload_incomplete
                        || !(f.local().param_fields_truncated && f.local().param_fields.is_empty())
                            && (row.local().param_fields != f.local().param_fields || row.local().param_fields_truncated != f.local().param_fields_truncated)
                        || !omitted && (row.local().field_deps != f.local().field_deps || row.local().field_deps_truncated != f.local().field_deps_truncated) {
                        return Err(format!("replay observations disagree with function {}",row.entry));
                    }
                }
            }
        }
        Self::validate_slots(&self.slot_inventory(), Self::slot_word_bytes(&self.header))?;
        Ok(())
    }

    pub(super) fn validate_aliases(&self, windows: &LinkedWindows, indexed: impl Fn(Pc) -> bool) -> Result<(), String> {
        let contract = &self.header.semantic_contract;
        for &(_, entry @ Pc(context, pc)) in &self.function_aliases {
            windows.validate_entry(entry)?;
            let valid = match contract.isa.as_str() {
                "x86" => context == arch_common::registers::x86::LONG.0,
                "gba" | "arm" => (context == arch_common::registers::gba::ARM.0 && pc.is_multiple_of(4)
                    || context == arch_common::registers::gba::THUMB.0 && pc.is_multiple_of(2)) && u32::try_from(pc).is_ok(),
                "mips" => (context == arch_common::registers::mips::MIPS.0 || context == arch_common::registers::mips::MIPS_FR1.0)
                    && pc.is_multiple_of(4) && pc as i32 as i64 as u64 == pc,
                _ => false,
            };
            // Partial indexes can omit the body, but not the executable range.
            let ranges = &contract.code_ranges;
            let i = ranges.partition_point(|&(_, end)| end <= pc);
            if !valid || !(indexed(entry) || ranges.get(i).is_some_and(|&(start, _)| start <= pc)) {
                return Err(format!("invalid local function alias entry {entry}"));
            }
        }
        Ok(())
    }

    /// The archive and seekable directory expose the same names and extents
    /// before any particular function body has been selected.
    pub(super) fn validate_directory(&self) -> Result<(), String> {
        self.header.semantic_contract.validate(&self.objects)?;
        self.annotations.validate()?;
        if self.function_aliases.iter().any(|(name, _)| name.trim().is_empty())
            || !self.function_aliases.windows(2).all(|pair| pair[0] < pair[1])
        {
            return Err("empty, duplicate or unsorted function aliases".into());
        }
        let mut symbols = BTreeSet::new();
        for object in &self.objects {
            if object.name.trim().is_empty() || object.end() > 1u128 << 64
                || (object.import_entry().is_some() || object.provenance == Some(ObjectProvenance::Rtti)) && object.size != 0
            {
                return Err(format!("invalid object label or extent at {:#x}", object.base));
            }
            if !symbols.insert(object) {
                return Err(format!("duplicate index object {} at {:#x}", object.name, object.base));
            }
        }
        Ok(())
    }

}
pub(super) struct LinkedWindows(pub(super) BTreeMap<u64,u64>);

impl LinkedWindows {
    pub(super) fn validate_entry(&self, entry: Pc) -> Result<(), String> {
        if self.at(entry.1).is_some() { return Err(format!("main-image entry {entry} overlaps a linked-library window")); }
        Ok(())
    }

    fn at(&self, address: u64) -> Option<(u64,u64)> {
        self.0.range(..=address).next_back().filter(|&(_, end)| address < *end).map(|(&start, &end)| (start,end))
    }
}
