use super::*;

#[derive(Clone, Copy)]
enum Value<'a> {
    Constant(u64),
    Parameter(codeptr::ParameterStore, &'a BTreeSet<u64>),
}

// Site identity matters: two stores of the same word are separate witnesses.
#[derive(Clone, Copy)]
pub(super) struct Writer<'a> {
    pub(super) owner: Address,
    pub(super) function: Pc,
    pub(super) site: Site,
    pub(super) source: Option<Pc>,
    value: Value<'a>,
    pub(super) premises: CodePtrConditions,
}

impl Writer<'_> {
    pub(super) fn constant(owner: Address, site: Site, source: Option<Pc>, value: u64, premises: CodePtrConditions) -> Self {
        Self { owner, function: owner.into(), site, source, value: Value::Constant(value), premises }
    }
}

type Cells<'a> = BTreeMap<(u8, bool), BTreeMap<u64, Vec<Writer<'a>>>>;
type Patterns<'a> = BTreeMap<(u8, bool, u64), Vec<(Location, Vec<Writer<'a>>)>>;

#[derive(Default)]
pub(super) struct FieldIndex<'a> {
    cells: Cells<'a>,
    patterns: Patterns<'a>,
    comparisons: usize,
}

#[derive(Default)]
pub(super) struct FieldAnswer {
    pub(super) targets: BTreeSet<Address>,
    pub(super) writers: Vec<FieldWriter>,
    pub(super) omitted: u32,
    pub(super) scan_incomplete: bool,
    pub(super) conditions: CodePtrConditions,
    pub(super) initial: BTreeSet<Address>,
}

impl<'a> FieldIndex<'a> {
    pub(super) fn new(collected: &BTreeMap<Address, Collected>, values: &'a arguments::Values,
        premises: &dyn Fn(Address) -> CodePtrConditions,
    ) -> Self {
        let mut stores: BTreeMap<Location, Vec<Writer<'a>>> = BTreeMap::new();
        for (&function, item) in collected {
            let premises = premises(function);
            let mut push = |site, location, value| stores.entry(location).or_default().push(Writer {
                owner: function, function: function.into(), site, source: item.writer_sources.get(&site).copied(), value, premises,
            });
            for &(site, location, value) in &item.facts.stores {
                push(site, location, Value::Constant(value));
            }
            for &store in &item.facts.parameter_stores {
                if let Some(values) = values.get(&(function, store.register)) {
                    push(store.site, store.location, Value::Parameter(store, values));
                }
            }
        }
        // Preserve location order within each access-format/stride bucket.
        let mut index = Self::default();
        for (location, writers) in stores {
            let key = (location.bytes, location.big_endian);
            if location.stride == 0 {
                index.cells.entry(key).or_default().insert(location.base, writers);
            } else {
                index.patterns.entry((key.0, key.1, location.stride)).or_default().push((location, writers));
            }
        }
        index
    }
}

impl JoinContext<'_, '_, '_> {
    pub(super) fn stored(&mut self, location: &Location, item: &Collected, site: &IndirectSite, cap: usize) -> Option<FieldAnswer> {
        let FieldIndex { cells, patterns, comparisons } = &mut self.fields;
        let align = item.callbacks.initial_alignment(site.block);
        let decode = |raw| self.decoder.decode(site, raw);
        // For images with writable data, a singleton is owned exclusively
        // by the checked registry join. A subset of recognized stores (or
        // an initializer alone) must not preempt the whole-catalog veto.
        if location.considered() == 1 && self.initial_data.is_some() {
            return Some(Default::default());
        }
        let (bytes, order) = (location.bytes, location.big_endian);
        let near = cells.get(&(bytes, order)).into_iter().flat_map(|cells| cells.range(location.base..=location.last()))
            .map(|(&base, writers)| (Location::cell(base, bytes, order), writers));
        let strides = if location.stride == 0 { (0, u64::MAX) } else { (location.stride, location.stride) };
        let indexed = patterns.range((bytes, order, strides.0)..=(bytes, order, strides.1))
            .flat_map(|(_, list)| list.iter().map(|(l, writers)| (*l, writers)));
        let mut targets = BTreeSet::new();
        let mut witnesses: Vec<FieldWriter> = Vec::new();
        let mut omitted = 0u32;
        let mut conditions = CodePtrConditions::default();
        for (candidate, writers) in near.chain(indexed) {
            *comparisons += 1;
            if *comparisons > MAX_FIELD_COMPARISONS { return None; }
            if !location.may_load(&candidate) { continue; }
            for writer in writers {
                let Site::Inst(block, instruction) = writer.site else { continue };
                let (constant, parameters, parameter, extension, writer_conditions) = match &writer.value {
                    Value::Constant(value) => (Some(value), None, None, None, Default::default()),
                    Value::Parameter(store, values) => (None, Some(*values), Some(store.register.0), store.extension, store.conditions),
                };
                *comparisons = comparisons.saturating_add(usize::from(constant.is_some()) + parameters.map_or(0, BTreeSet::len));
                if *comparisons > MAX_FIELD_COMPARISONS { return None; }
                // Different caller arguments can narrow to the same stored word.
                // Keep one witness per (writer, target), not one per raw argument.
                let first_witness = witnesses.len();
                let mut overflow = BTreeSet::new();
                for &passed in constant.into_iter().chain(parameters.into_iter().flatten()) {
                    let Some(value) = extension.map_or(Some(passed), |ext| ext.apply(passed)) else { continue };
                    let bits = u32::from(candidate.bytes) * 8;
                    let raw = value & (u64::MAX >> (64 - bits.clamp(1, 64)));
                    let Some(target) = decode(raw) else { continue };
                    let mut premised = writer.premises;
                    if let Some(from_call) = parameter.and_then(|reg| self.arguments.premises(writer.owner, RegId(reg), passed)) {
                        join_conditions(&mut premised, from_call);
                    }
                    join_conditions(&mut premised, writer_conditions.into());
                    targets.insert(target);
                    join_conditions(&mut conditions, premised);
                    let target = Pc::from(target);
                    if let Some(witness) = witnesses[first_witness..].iter_mut().find(|w| w.target == target) {
                        join_conditions(&mut witness.conditions, premised);
                        continue;
                    }
                    if witnesses.len() < MAX_WRITERS_PER_SITE {
                        witnesses.push(FieldWriter {
                            function: writer.function, source: writer.source, block: block.0, instruction, target,
                            base: candidate.base, stride: candidate.stride, count: candidate.count,
                            parameter, conditions: premised,
                        });
                    } else if constant.is_some() || overflow.insert(target) {
                        omitted += 1;
                    }
                }
            }
        }
        let mut initial_only = BTreeSet::new();
        if let Some(initial) = self.initial_data.zip(align).and_then(|(data, align)| self.callback_index.initial_field(*location, align, data, &decode)) {
            initial_only = initial;
            initial_only.retain(|target| !targets.contains(target));
            targets.extend(initial_only.iter().copied());
            conditions.initial_data_section = true;
        }
        let scan_incomplete = witnesses.len() > cap;
        witnesses.truncate(cap);
        Some(FieldAnswer { targets, writers: witnesses, omitted, scan_incomplete, conditions, initial: initial_only })
    }
}
