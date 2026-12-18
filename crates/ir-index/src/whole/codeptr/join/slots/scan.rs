use super::*;

// Leading words of a table that are null or decode (as a site's transfer
// does) to a known entry, plus optional fat-pointer trait-vtable metadata
// header `[drop_or_null, size, align, method_0, ...]`, by word width and
// byte order.
#[derive(Clone, Copy)]
struct TableLayout {
    prefix: u64,
    fat_extent: u64,
}
type FormatKey = (Option<Transfer>, Option<Extension>, u16, bool);
type Extent = (u64, Option<Transfer>, Option<Extension>, u16, bool);
type SlotQuery = (Option<receiver::Scope>, Option<i64>, i64, u16, Option<Transfer>, Option<Extension>, u16, bool);
#[derive(Clone)]
pub(super) struct SlotAnswer {
    pub(super) targets: Rc<BTreeSet<Address>>,
    pub(super) conditions: CodePtrConditions,
    pub(super) placements: Placements,
    pub(super) used_fat_outside_vptr: bool,
    pub(super) budget_capped: bool,
}
type FatTables = (BTreeMap<u64, Writer<'static>>, receiver::TableIndex);

#[derive(Default)]
pub(super) struct SlotMemo {
    extents: BTreeMap<Extent, TableLayout>,
    fat_tables_by_format: BTreeMap<FormatKey, Option<FatTables>>,
    slot_memo: BTreeMap<SlotQuery, SlotAnswer>,
    slot_reads: usize,
}

struct LayoutScan<'a, 'image> {
    decoder: Decoder<'a>,
    site: &'a IndirectSite,
    access: ir_core::ast::Access,
    image: &'a ir_passes::ReadOnlyImage<'image>,
    stored_tables: &'a BTreeMap<u64, Writer<'static>>,
}

impl LayoutScan<'_, '_> {
    fn table_layout(&self, table: u64, extents: &mut BTreeMap<Extent, TableLayout>, slot_reads: &mut usize) -> Option<TableLayout> {
        let Self { decoder, site, access, image, stored_tables } = *self;
        let bits = access.width.bits();
        let width = u64::from(bits / 8);
        let big = access.endian == ir_core::ast::Endian::Big;
        let key = (table, site.transfer, site.extension, bits, big);
        if let Some(&layout) = extents.get(&key) {
            return Some(layout);
        }
        // Each probe, the terminating one included, spends the slot-read budget
        // first; a scan it cuts short is not a cached layout.
        let word = ir_core::ast::Access { align: width as u16, ..access };
        let mut prefix = 0u64;
        let mut first_words = [0u64; 3];
        let mut first_present = [false; 3];
        while prefix < MAX_DISPATCH_WORDS {
            *slot_reads += 1;
            if *slot_reads > MAX_FIELD_COMPARISONS {
                return None;
            }
            let Some(at) = table.checked_add(prefix.saturating_mul(width)) else { break };
            if prefix > 0 && stored_tables.contains_key(&at) {
                break;
            }
            let Some(raw) = image.read(at, word).map(|w| w.low_u64()) else { break };
            if (prefix as usize) < 3 {
                first_words[prefix as usize] = raw;
                first_present[prefix as usize] = true;
            }
            if raw == 0 || decoder.decode(site, raw).is_some() {
                prefix += 1;
            } else {
                break;
            }
        }
        let mut fat_extent = 0u64;
        // Metadata-headed fat-pointer vtable: `[drop_or_null, size, align, method_0, ...]`.
        // Word 0 was null or a known entry (`prefix >= 1`); for zero-sized types `prefix`
        // stops at word 2 (`align`), otherwise at word 1 (`size`). Require non-code `size`
        // and power-of-two `align` dividing `size` within signed address bounds, followed
        // by non-null known entries from word 3 onward.
        if (prefix == 1 || prefix == 2) && (32..=64).contains(&bits) {
            let max_meta = (1u64 << (u32::from(bits) - 1)) - 1;
            let probe = |k: usize, slot_reads: &mut usize| -> Result<Option<u64>, ()> {
                let Some(at) = table.checked_add((k as u64).saturating_mul(width)) else { return Ok(None) };
                if stored_tables.contains_key(&at) {
                    return Ok(None);
                }
                if first_present[k] {
                    return Ok(Some(first_words[k]));
                }
                *slot_reads += 1;
                if *slot_reads > MAX_FIELD_COMPARISONS {
                    return Err(());
                }
                Ok(image.read(at, word).map(|w| w.low_u64()))
            };
            let valid_header = (|| -> Result<bool, ()> {
                let Some(w1) = probe(1, slot_reads)? else { return Ok(false) };
                if w1 > max_meta || decoder.decode(site, w1).is_some() {
                    return Ok(false);
                }
                let Some(w2) = probe(2, slot_reads)? else { return Ok(false) };
                if !w2.is_power_of_two() || w2 > max_meta + 1 || !w1.is_multiple_of(w2) || decoder.decode(site, w2).is_some() {
                    return Ok(false);
                }
                *slot_reads += 1;
                if *slot_reads > MAX_FIELD_COMPARISONS {
                    return Err(());
                }
                let Some(at3) = table.checked_add(3u64.saturating_mul(width)) else { return Ok(false) };
                if stored_tables.contains_key(&at3) {
                    return Ok(false);
                }
                let Some(w3) = image.read(at3, word).map(|w| w.low_u64()) else { return Ok(false) };
                Ok(w3 != 0 && decoder.decode(site, w3).is_some())
            })();
            match valid_header {
                Err(()) => return None,
                Ok(true) => {
                    fat_extent = 4;
                    while fat_extent < MAX_DISPATCH_WORDS {
                        *slot_reads += 1;
                        if *slot_reads > MAX_FIELD_COMPARISONS {
                            return None;
                        }
                        let Some(at) = table.checked_add(fat_extent.saturating_mul(width)) else { break };
                        if stored_tables.contains_key(&at) {
                            break;
                        }
                        let Some(raw) = image.read(at, word).map(|w| w.low_u64()) else { break };
                        if raw != 0 && decoder.decode(site, raw).is_some() {
                            fat_extent += 1;
                        } else {
                            break;
                        }
                    }
                }
                Ok(false) => {}
            }
        }
        let layout = TableLayout { prefix, fat_extent };
        extents.insert(key, layout);
        Some(layout)
    }
}

impl SlotIndex {
    pub(super) fn query(&mut self, decoder: Decoder<'_>, site: &IndirectSite, dispatch: Dispatch,
        scope: Option<receiver::Scope>, index: u64, image: &ir_passes::ReadOnlyImage<'_>,
    ) -> SlotAnswer {
        let Dispatch { offset, access, vptr, .. } = dispatch;
        let Self { stored_tables, tables_at, arg_table_candidates, multiple, receiver_scopes, stored_by_receiver, memo } = self;
        let SlotMemo { extents, fat_tables_by_format, slot_memo, slot_reads } = memo;
        let layout = LayoutScan { decoder, site, access, image, stored_tables };
        let no_tables = BTreeMap::new();
        let bits = access.width.bits();
        let big = access.endian == ir_core::ast::Endian::Big;
        let query_key = (scope, vptr, offset, access.align, site.transfer, site.extension, bits, big);
        if let Some(cached) = slot_memo.get(&query_key) {
            return cached.clone();
        }
        let format_key = (site.transfer, site.extension, bits, big);
        let mut targets = BTreeSet::new();
        let mut conditions = CodePtrConditions::default();
        let mut placements = Placements::default();
        let mut used_fat_outside_vptr = false;
        let mut budget_capped = false;

        let mut consider = |
            table: u64,
            writer: &Writer<'static>,
            from_fat_only: bool,
            extents: &mut BTreeMap<Extent, TableLayout>,
            slot_reads: &mut usize,
        | -> bool {
            *slot_reads += 1;
            if *slot_reads > MAX_FIELD_COMPARISONS {
                return false;
            }
            let Some(layout) = layout.table_layout(table, extents, slot_reads) else {
                return false;
            };
            let reaches_fat = layout.fat_extent > index && (index == 0 || index >= 3);
            let reaches = if from_fat_only { reaches_fat } else { layout.prefix > index || reaches_fat };
            if !reaches {
                return true;
            }
            let Some(slot) = table.checked_add(offset as u64) else { return true };
            let Some(target) = image.read(slot, access).and_then(|word| decoder.decode(site, word.low_u64())) else { return true };
            targets.insert(target);
            used_fat_outside_vptr |= from_fat_only;
            join_conditions(&mut conditions, writer.premises);
            if let Site::Inst(block, instruction) = writer.site {
                placements.coalesced |= multiple.contains(&(table, if from_fat_only { None } else { vptr }));
                placements.insert(FieldWriter {
                    function: writer.function, source: writer.source, block: block.0, instruction,
                    target: target.into(), base: slot, stride: 0, count: Some(1), parameter: None,
                    conditions: writer.premises,
                });
            } else {
                placements.writerless = true;
            }
            true
        };

        let direct = match vptr {
            None => &*stored_tables,
            Some(k) => tables_at.get(&k).unwrap_or(&no_tables),
        };
        let fat_eligible = index >= 3 || (index == 0 && vptr != Some(0));
        if fat_eligible && !fat_tables_by_format.contains_key(&format_key) {
            let width = u64::from(bits / 8);
            let word = ir_core::ast::Access { align: width as u16, ..access };
            let mut fat = BTreeMap::new();
            let mut complete = true;
            for (&table, writer) in &*stored_tables {
                if !charge_slot_comparison(slot_reads) {
                    complete = false;
                    break;
                }
                let Some(layout) = layout.table_layout(table, extents, slot_reads) else {
                    complete = false;
                    break;
                };
                if layout.fat_extent >= 4 {
                    fat.insert(table, *writer);
                }
            }
            if complete && width > 0 {
                for (&table, writer) in &*arg_table_candidates {
                    if !charge_slot_comparison(slot_reads) {
                        complete = false;
                        break;
                    }
                    if stored_tables.contains_key(&table) || !table.is_multiple_of(width)
                        || decoder.decode(site, table).is_some() || image.read(table, word).is_none()
                    {
                        continue;
                    }
                    let Some(layout) = layout.table_layout(table, extents, slot_reads) else {
                        complete = false;
                        break;
                    };
                    if layout.fat_extent >= 4 {
                        fat.insert(table, *writer);
                    }
                }
            }
            fat_tables_by_format.insert(format_key, complete.then(|| {
                let indexed = receiver_scopes.index(fat.keys().copied());
                (fat, indexed)
            }));
        }
        let fat_map = if fat_eligible {
            match fat_tables_by_format.get(&format_key) {
                Some(Some(tables)) => Some(tables),
                Some(None) => {
                    budget_capped = true;
                    None
                }
                None => None,
            }
        } else {
            None
        };
        if !budget_capped && let Some(scope) = scope {
            let mut candidates = BTreeSet::new();
            match scope {
                receiver::Scope::Store(table) => { candidates.insert(table); }
                receiver::Scope::Family(family) => {
                    let common = receiver_scopes.family(family);
                    budget_capped = stored_by_receiver.candidates(
                        common, slot_reads, MAX_FIELD_COMPARISONS, &mut candidates,
                    ).is_none() || fat_map.is_some_and(|(_, index)| index.candidates(
                        common, slot_reads, MAX_FIELD_COMPARISONS, &mut candidates,
                    ).is_none());
                }
            }
            if !budget_capped {
                for table in candidates {
                    if !charge_slot_comparison(slot_reads) {
                        budget_capped = true;
                        break;
                    }
                    let writer = direct.get(&table).map(|writer| (writer, false)).or_else(||
                        fat_map.and_then(|(map, _)| map.get(&table)).map(|writer| (writer, true))
                    );
                    if let Some((writer, from_fat_only)) = writer
                        && !consider(table, writer, from_fat_only, extents, slot_reads)
                    {
                        budget_capped = true;
                        break;
                    }
                }
            }
        } else if !budget_capped {
            let mut direct_iter = direct.iter().peekable();
            let mut fat_iter = fat_map.into_iter().flat_map(|(m, _)| m.iter()).peekable();
            loop {
                let next_item = match (direct_iter.peek(), fat_iter.peek()) {
                    (Some(&(&dt, dw)), Some(&(&ft, fw))) => {
                        if dt <= ft {
                            direct_iter.next();
                            Some((dt, dw, false))
                        } else {
                            fat_iter.next();
                            Some((ft, fw, true))
                        }
                    }
                    (Some(&(&dt, dw)), None) => {
                        direct_iter.next();
                        Some((dt, dw, false))
                    }
                    (None, Some(&(&ft, fw))) => {
                        fat_iter.next();
                        Some((ft, fw, true))
                    }
                    (None, None) => None,
                };
                let Some((table, writer, from_fat_only)) = next_item else { break };
                if from_fat_only && direct.contains_key(&table) {
                    if !charge_slot_comparison(slot_reads) {
                        budget_capped = true;
                        break;
                    }
                    continue;
                }
                if !consider(table, writer, from_fat_only, extents, slot_reads) {
                    budget_capped = true;
                    break;
                }
            }
        }
        if !placements.omitted.is_empty() {
            placements.shared = Some(Rc::new(std::mem::take(&mut placements.omitted)));
        }
        let answer = SlotAnswer {
            targets: Rc::new(targets),
            conditions,
            placements,
            used_fat_outside_vptr,
            budget_capped,
        };
        slot_memo.insert(query_key, answer.clone());
        answer
    }
}

fn charge_slot_comparison(spent: &mut usize) -> bool {
    if *spent >= MAX_FIELD_COMPARISONS { return false; }
    *spent += 1;
    true
}
