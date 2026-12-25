//! Candidate-root discovery scheduling and bounded secondary partitions.
//!
//! Default mode runs ordinary discovery (plus existing PE leaf-vtable recovery)
//! identically to before. Opt-in `--index-import-callbacks` discovers unnamed
//! callbacks passed to curated authenticated imports in a single bounded,
//! sorted, deduplicated secondary structural partition without touching
//! `Tails::starts`, `CalleeContract`, or `leaf_vtables`.
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

use arch_common::{Abi, Lifted, registers::x86::LONG};
use ir_analysis::{
    discover::{Discovery, IndirectResolver, Limits, LocalTables, Tails, discover_scoped},
    extract::destination,
    frame::FrameContract,
    project::{CodeRange, Project},
};
use ir_core::{
    ast::{BlockId, RegId, Term},
    provenance::{Address, Site},
};
use ir_image::LoadedExecutable;
use ir_index::{
    PublishedSummary, ReuseTable,
    whole::{
        self,
        registrations::{
            self, CallbackWitness, PartitionPlan, RegistrationBinding, RegistrationInput,
        },
        rtti,
    },
};
use ir_passes::ReadOnlyImage;
use ir_sat::{path, resolve::PathSatResolver};

use super::super::{DecodeAdmission, scopes_contain};

const SAT_LIMITS: path::Limits = path::Limits {
    max_blocks: 48,
    max_ops: 384,
    max_gates: 25_000,
    max_calls: 160,
    max_ticks: 2_000_000,
    max_table_cells: 4096,
};

/// Shared discovery context for primary roots and bounded secondary partitions.
pub(super) struct DiscoveryContext<'a, L> {
    pub abi: &'a Abi<'a>,
    pub readonly: &'a [(u64, &'a [u8])],
    pub decode_admission: DecodeAdmission<'a>,
    pub project: Option<&'a Project>,
    pub verified_entry: &'a (dyn Fn(Address) -> bool + Sync),
    pub local_tables: Option<LocalTables<'a>>,
    pub frame: FrameContract,
    pub one: Limits,
    pub sat_indirect: bool,
    pub pe_calls: Option<(&'a ir_image::pe::Executable, ReadOnlyImage<'a>)>,
    pub linking_imports: &'a BTreeMap<Address, (ir_analysis::effects::ExportSummary, Vec<ir_analysis::effects::Placement>)>,
    pub declared: &'a BTreeMap<Address, ir_core::ast::Function>,
    pub decode_time: AtomicU64,
    pub canonical_time: AtomicU64,
    pub lift: L,
}

/// Shared options forwarded to bounded secondary structural partitions.
pub(super) struct PartitionArgs<'a, 'b> {
    pub limits: Limits,
    pub max_functions_explicit: bool,
    pub build: &'a whole::BuildOptions<'b>,
    pub object_bases: &'a BTreeSet<u64>,
    pub initial_data: &'a [(u64, &'b [u8])],
    pub layout_loader: Option<whole::LeafVtables<'b>>,
    pub concurrent: bool,
}

impl<'a, L> DiscoveryContext<'a, L>
where
    L: Fn(Address, Address) -> Result<Option<Lifted>, String> + Sync,
{
    fn nanos(d: Duration) -> u64 {
        u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)
    }

    fn modeled(&self, target: Address) -> bool {
        self.linking_imports.contains_key(&target) || self.declared.contains_key(&target)
    }

    fn hinted(&self, at: Address) -> bool {
        self.project
            .is_some_and(|p| p.targets.binary_search_by_key(&at, |hint| hint.source).is_ok())
    }

    /// One root's canonical discovery. Every call is independent (the SAT
    /// resolver keeps no state between resolutions), so threads may share it.
    pub(super) fn discover_scoped_root(&self, root: Address, leaf_end: Option<u64>) -> Result<Discovery, String> {
        let mut decoder = |scope, at: Address| {
            if leaf_end.is_some_and(|end| at.context != root.context || !(root.pc..end).contains(&at.pc)) {
                return Ok(None);
            }
            let start = Instant::now();
            let mut unit = (self.lift)(scope, at);
            if let Some((pe, dispatch)) = &self.pe_calls
                && let Ok(Some(unit)) = &mut unit
                && matches!(unit.exits.transfer, arch_common::Transfer::ComputedCall(_))
                && !self.hinted(at)
            {
                ir_analysis::discover::bind_external_call(unit, self.abi, dispatch, |slot, pc| {
                    pe.eager_binding(slot) == Some(pc) && !self.modeled(Address { context: LONG, pc })
                });
            }
            self.decode_time.fetch_add(Self::nanos(start.elapsed()), Ordering::Relaxed);
            unit
        };
        let mut resolver = self
            .sat_indirect
            .then(|| PathSatResolver::new(SAT_LIMITS).with_discovery_projection());
        let resolver = resolver.as_mut().map(|r| r as &mut dyn IndirectResolver);
        let scopes = self.decode_admission.scopes;
        let same_function_check = |entry: Address, target: Address| scopes_contain(scopes, entry, target);
        let same_function = (!scopes.is_empty()).then_some(&same_function_check as &(dyn Fn(Address, Address) -> bool + Sync));
        let tails = Tails {
            starts: self.verified_entry,
            contract: self.frame,
            local_tables: self.local_tables,
            numeric_readonly: self.decode_admission.numeric_readonly,
            same_function,
            ..Tails::REFUSED
        };
        let mut d = if let Some(p) = self.project {
            p.discover_scoped(&[root], self.abi, self.readonly, self.one, &mut decoder, resolver, tails)?
        } else {
            discover_scoped(&[root], self.abi, self.readonly, self.one, &mut decoder, resolver, tails)?
        };
        // Inspect canonical calls, not just decoder redirects. A literal,
        // propagated operand or project resolution can also name a synthetic
        // binding and thereby import a modeled transfer.
        if !d.graph.static_only_reads
            && let Some((pe, _)) = &self.pe_calls
            && let Some(body) = d.function(&root)
        {
            d.graph.static_only_reads = body
                .blocks
                .iter()
                .filter_map(|b| destination(&b.term))
                .any(|target| pe.synthetic_import(target.pc) && self.modeled(target));
        }
        self.canonical_time
            .fetch_add(Self::nanos(d.graph.canonical_time), Ordering::Relaxed);
        Ok(d)
    }

    pub(super) fn run_leaf_partition(
        &self,
        functions: &mut Vec<PublishedSummary>,
        profile: &mut whole::RunProfile,
        products: &mut whole::Products,
        args: &PartitionArgs<'_, '_>,
        reuse_old: Option<&ir_index::driver::ReplayInput>,
    ) -> Result<Option<Box<ReuseTable>>, String> {
        let PartitionArgs {
            limits,
            build,
            object_bases,
            initial_data,
            layout_loader,
            concurrent,
            ..
        } = *args;
        let leaves = &products.leaf_vtables;
        let entries = leaves
            .keys()
            .map(|&at| (at, format!("{:#x}", at.pc)))
            .collect::<BTreeMap<_, _>>();
        // Structural roots are a separate SCC partition. A tail into the
        // primary catalog must inherit its numeric restrictions even though
        // this pass treats the target's body as external.
        let static_targets: BTreeSet<_> = functions
            .iter()
            .filter(|row| row.authority().is_restricted())
            .map(|row| Address::from(row.entry))
            .collect();
        let discover = |root| {
            let mut found = self.discover_scoped_root(root, Some(leaves[&root].end))?;
            found.graph.static_only_reads |= !static_targets.is_empty()
                && found.function(&root).is_some_and(|body| {
                    body.blocks
                        .iter()
                        .filter_map(|b| destination(&b.term))
                        .any(|a| static_targets.contains(&a))
                });
            Ok(found)
        };
        // These roots are not fed back into the original catalog, effect
        // summaries, immutable loads or export table. Their window is validated
        // independently and their rows state why the entry was analyzed.
        let options = whole::BuildOptions {
            frame_contract: self.frame,
            all_image_roots: Some(false),
            numeric_readonly: build.numeric_readonly,
            pe_loader: build.pe_loader,
            guard_dispatch: build.guard_dispatch,
            initial_thunk: build.initial_thunk,
            initial_data,
            jobs: build.jobs,
            data_ranges: build.data_ranges,
            memory_regions: build.memory_regions,
            object_bases: Some(object_bases),
            layout_loader,
            discover: concurrent.then_some(whole::Discoverer(&discover)),
            reusable: build.reusable,
            reuse: reuse_old
                .map(|input| input.load(build.jobs))
                .transpose()?
                .and_then(|table| {
                    table.leaf.as_deref().or_else(|| {
                        (Some(table.fingerprint.as_str()) != build.reusable).then_some(table)
                    })
                }),
            ..Default::default()
        };
        let leaf_limits = Limits {
            max_functions: entries.len(),
            ..limits
        };
        let (mut rows, leaf_profile, leaf_products) =
            whole::build_exporting(&entries, self.abi, self.readonly, leaf_limits, options, &discover)?;
        let leaf_reuse = build.reusable.map(|fingerprint| {
            Box::new(ReuseTable {
                fingerprint: fingerprint.to_owned(),
                schedule: leaf_products.schedule,
                evicted: leaf_products.evicted,
                evaluations_refused: leaf_products.evaluations_refused,
                components: leaf_products.components,
                leaf: None,
            })
        });
        let leaves = &mut products.leaf_vtables;
        for row in &mut rows {
            let leaf = leaves.get_mut(&Address::from(row.entry)).expect("structural leaf");
            if row.failure().is_none() {
                row.merge_method_slots(&mut leaf.method_slots, leaf.method_slots_truncated);
            }
            let writer = leaf.writer.source.expect("structural entry has a sourced store");
            let (kind, store) = if leaf.writer.parameter.is_some() {
                ("callback", "copy-store")
            } else {
                ("vtable", "vptr-store")
            };
            row.add_publication_note(format!(
                "pe-leaf-{kind}: table={:#x} slot={:#x} {store}={:#x} body-end={:#x}",
                leaf.table, leaf.writer.base, writer.1, leaf.end
            ));
        }
        if !products.dispatch_tables.is_empty() {
            let successful: BTreeSet<_> = rows
                .iter()
                .filter(|row| row.failure().is_none())
                .map(|row| row.entry)
                .collect();
            super::reconcile_leaves(
                &mut products.dispatch_tables,
                products.exports.values_mut().filter_map(|s| s.flow.as_deref_mut()),
                |pc| !leaves.contains_key(&Address::from(pc)) || successful.contains(&pc),
            );
            for summary in products.exports.values_mut() {
                if summary.flow.as_ref().is_some_and(|f| f.stamps.is_empty() && f.extents.is_empty()) {
                    summary.flow = None;
                }
            }
        }
        whole::append_partition(functions, rows, self.abi);
        profile.absorb_leaf_pass(leaf_profile);
        Ok(leaf_reuse)
    }

    /// Run one bounded secondary structural partition for authenticated import callbacks.
    ///
    /// Witnesses are gathered strictly from `functions[..primary_len]` (never
    /// recursively from secondary rows or leaf vtables).
    pub(super) fn run_import_callback_partition(
        &self,
        prepared: &AuthenticatedImports,
        functions: &mut Vec<PublishedSummary>,
        primary_len: usize,
        profile: &mut whole::RunProfile,
        args: &PartitionArgs<'_, '_>,
    ) -> Result<Option<String>, String> {
        let PartitionArgs {
            limits,
            max_functions_explicit,
            build,
            object_bases,
            initial_data,
            layout_loader,
            concurrent,
        } = *args;
        let Some(executable) = self.decode_admission.executable else {
            return Ok(None);
        };
        let eval_spans = self.decode_admission.numeric_readonly.unwrap_or(self.readonly);
        let eval_image = ReadOnlyImage::new(eval_spans)?;
        let code_ranges = self.decode_admission.code(self.project);
        let plt_stubs = match executable {
            LoadedExecutable::Elf(elf) => collect_elf_plt_stubs(elf, &functions[..primary_len], &prepared.slots),
            LoadedExecutable::Pe(_) => BTreeMap::new(),
        };
        let witnesses = self.collect_import_callback_witnesses(
            executable,
            prepared,
            &plt_stubs,
            &functions[..primary_len],
            &eval_image,
            &code_ranges,
        )?;
        let known: BTreeSet<Address> = functions.iter().map(|row| Address::from(row.entry)).collect();
        let remaining = if max_functions_explicit {
            limits
                .max_functions
                .saturating_sub(functions.len())
                .min(registrations::MAX_CALLBACK_ROOTS)
        } else {
            registrations::MAX_CALLBACK_ROOTS
        };
        let plan = registrations::plan_partition(witnesses, &known, remaining);
        annotate_known_targets(functions, &plan);
        let budget_note = plan.budget_note();
        if plan.selected.is_empty() {
            return Ok(budget_note);
        }
        let entries: BTreeMap<Address, String> = plan
            .selected
            .keys()
            .map(|&at| (at, format!("{:#x}", at.pc)))
            .collect();
        let static_targets: BTreeSet<_> = functions
            .iter()
            .filter(|row| row.authority().is_restricted())
            .map(|row| Address::from(row.entry))
            .collect();
        let discover = |root| {
            let mut found = self.discover_scoped_root(root, None)?;
            found.graph.static_only_reads |= !static_targets.is_empty()
                && found.function(&root).is_some_and(|body| {
                    body.blocks
                        .iter()
                        .filter_map(|b| destination(&b.term))
                        .any(|a| static_targets.contains(&a))
                });
            Ok(found)
        };
        // Secondary partition runs with no replay input or reuse output so
        // opt-in callback rows never collide with primary or leaf reuse archives.
        let options = whole::BuildOptions {
            frame_contract: self.frame,
            all_image_roots: Some(false),
            numeric_readonly: build.numeric_readonly,
            pe_loader: build.pe_loader,
            guard_dispatch: build.guard_dispatch,
            initial_thunk: build.initial_thunk,
            elf_imports: build.elf_imports,
            initial_data,
            jobs: build.jobs,
            data_ranges: build.data_ranges,
            memory_regions: build.memory_regions,
            object_bases: Some(object_bases),
            layout_loader,
            discover: concurrent.then_some(whole::Discoverer(&discover)),
            reusable: None,
            reuse: None,
            replay_input: None,
            import_callbacks: None,
            ..Default::default()
        };
        let callback_limits = Limits {
            max_functions: entries.len(),
            ..limits
        };
        let (mut rows, callback_profile, _products) =
            whole::build_exporting(&entries, self.abi, self.readonly, callback_limits, options, &discover)?;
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
        whole::append_partition(functions, rows, self.abi);
        profile.absorb_leaf_pass(callback_profile);
        Ok(budget_note)
    }

    fn collect_import_callback_witnesses(
        &self,
        executable: LoadedExecutable<'_>,
        prepared: &AuthenticatedImports,
        plt_stubs: &BTreeMap<Address, AuthenticatedImport>,
        primary_rows: &[PublishedSummary],
        eval_image: &ReadOnlyImage<'_>,
        code_ranges: &[CodeRange],
    ) -> Result<Vec<CallbackWitness>, String> {
        if prepared.by_synthetic.is_empty() {
            return Ok(Vec::new());
        }
        let mut witnesses = Vec::new();
        for row in primary_rows {
            if row.failure().is_some() {
                continue;
            }
            let caller = Address::from(row.entry);
            if plt_stubs.contains_key(&caller) {
                continue;
            }
            // Exact pre-filter: skip functions that neither call a verified PLT
            // stub nor reference an authenticated synthetic import address.
            let references_import = row.joined().calls.iter().any(|edge| {
                let target = Address::from(edge.target);
                plt_stubs.contains_key(&target) || prepared.by_synthetic.contains_key(&target)
            }) || row.call_facts().direct.iter().any(|&(_, target, _)| {
                let target = Address::from(target);
                plt_stubs.contains_key(&target) || prepared.by_synthetic.contains_key(&target)
            }) || row.call_facts().redirects.iter().any(|&(_, linked, _)| {
                prepared.by_synthetic.contains_key(&Address::from(linked))
            });
            if !references_import {
                continue;
            }
            let mut found = self.discover_scoped_root(caller, None)?;
            let redirects: BTreeMap<(Address, Address), Address> = found
                .take_redirected_calls(caller)
                .into_iter()
                .map(|call| ((call.source, call.linked_target), call.original_target))
                .collect();
            let Some(body) = found.function(&caller) else {
                continue;
            };
            let prov = found.source(&caller);
            let Ok(ranges) = ir_analysis::value::analyze_call_registers(body, eval_image, &|_, _| false) else {
                continue;
            };
            for (idx, block) in body.blocks.iter().enumerate() {
                let block_id = BlockId(idx as u32);
                if !ranges.reachable(block_id) {
                    continue;
                }
                let Some(callee) = (match &block.term {
                    Term::Call { .. } => destination(&block.term),
                    Term::Jump(_)
                    | Term::BranchIf { .. }
                    | Term::IndirectJump { .. }
                    | Term::Return(_)
                    | Term::TrapExit(_) => continue,
                }) else {
                    continue;
                };
                let Some(source_pc) = prov
                    .and_then(|p| p.get(&Site::Term(block_id)))
                    .and_then(|bundle| bundle.first())
                    .map(|inst| inst.address)
                else {
                    continue;
                };
                let Some(imp) = match_authenticated_call(
                    executable,
                    callee,
                    source_pc,
                    &redirects,
                    plt_stubs,
                    &prepared.by_synthetic,
                ) else {
                    continue;
                };
                let Some(value) = ranges.register(block_id, imp.arg_reg) else {
                    continue;
                };
                // Reject unknown, non-pointer-width, and mixed/interval values.
                let Some((lo, hi)) = value.unsigned() else {
                    continue;
                };
                if value.width() != self.abi.pointer_width || lo != hi {
                    continue;
                }
                let raw_ptr = lo;
                let Some(candidate) = self.abi.code_pointer.decode(raw_ptr) else {
                    continue;
                };
                if !in_code_ranges(code_ranges, candidate) || is_synthetic_import(executable, candidate.pc) {
                    continue;
                }
                if !matches!((self.lift)(candidate, candidate), Ok(Some(_))) {
                    continue;
                }
                witnesses.push(CallbackWitness {
                    resolved_candidate: candidate,
                    caller,
                    source_pc,
                    import_name: imp.import_name.clone(),
                    slot: imp.slot,
                    role: imp.role,
                    arg_ordinal: imp.arg_ordinal,
                    raw_ptr,
                });
            }
        }
        Ok(witnesses)
    }
}

#[derive(Clone, Debug)]
pub(super) struct AuthenticatedImport {
    pub slot: u64,
    pub import_name: String,
    pub role: &'static str,
    pub arg_ordinal: usize,
    pub arg_reg: RegId,
}

pub(super) struct AuthenticatedImports {
    pub slots: BTreeMap<u64, AuthenticatedImport>,
    pub by_synthetic: BTreeMap<Address, Vec<AuthenticatedImport>>,
    pub replay_input: RegistrationInput,
}

/// Collect authenticated registration imports from the loader's verified slot tables.
///
/// ELF accepts only strong, non-weak, non-IFUNC, undefined, non-overlapping
/// `GLOB_DAT`/`JUMP_SLOT` bindings retained in `elf.import_words` and `readonly`.
/// PE accepts only named eager bindings retained in `pe.import_table()` and `readonly`
/// (never ordinal-only or delay imports).
pub(super) fn prepare_import_callbacks(
    executable: Option<LoadedExecutable<'_>>,
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    declared: &BTreeMap<Address, ir_core::ast::Function>,
    max_roots: usize,
) -> Result<AuthenticatedImports, String> {
    let ro = ReadOnlyImage::new(readonly)?;
    let mut slots = BTreeMap::new();
    let mut by_synthetic: BTreeMap<Address, Vec<AuthenticatedImport>> = BTreeMap::new();
    let mut bindings = Vec::new();
    let mut record = |synthetic: Address, imp: AuthenticatedImport| {
        bindings.push(RegistrationBinding {
            slot: imp.slot,
            target: synthetic.into(),
            import_name: imp.import_name.clone(),
            arg_ordinal: imp.arg_ordinal,
            role: imp.role.to_owned(),
        });
        slots.insert(imp.slot, imp.clone());
        by_synthetic.entry(synthetic).or_default().push(imp);
    };
    match executable {
        Some(LoadedExecutable::Elf(elf)) => {
            for (&slot, &synthetic) in &elf.import_words {
                if synthetic.context != LONG
                    || declared.contains_key(&synthetic)
                    || !span_in_readonly(&ro, slot, 8)
                    || !elf_slot_is_bound_relro(elf, slot)
                {
                    continue;
                }
                let Some(name) = elf.imports.get(&synthetic.pc) else {
                    continue;
                };
                let Some((role, arg_reg)) = registrations::lookup(abi, None, name) else {
                    continue;
                };
                record(
                    synthetic,
                    AuthenticatedImport {
                        slot,
                        import_name: name.clone(),
                        role: role.role,
                        arg_ordinal: role.arg_ordinal,
                        arg_reg,
                    },
                );
            }
        }
        Some(LoadedExecutable::Pe(pe)) => {
            for import in pe.import_table() {
                // Reject ordinal-only imports; delay imports are absent from `import_table()`.
                let ir_image::pe::ImportName::Name(symbol) = &import.name else {
                    continue;
                };
                if pe.eager_binding(import.slot) != Some(import.address) {
                    continue;
                }
                let synthetic = Address {
                    context: LONG,
                    pc: import.address,
                };
                if declared.contains_key(&synthetic)
                    || !span_in_readonly(&ro, import.slot, 8)
                    || !pe_slot_is_readonly(pe, import.slot)
                {
                    continue;
                }
                let Some((role, arg_reg)) = registrations::lookup(abi, Some(&import.dll), symbol) else {
                    continue;
                };
                record(
                    synthetic,
                    AuthenticatedImport {
                        slot: import.slot,
                        import_name: format!("{}!{symbol}", import.dll),
                        role: role.role,
                        arg_ordinal: role.arg_ordinal,
                        arg_reg,
                    },
                );
            }
        }
        None => {}
    }
    let replay_input = RegistrationInput::new(max_roots, bindings);
    Ok(AuthenticatedImports {
        slots,
        by_synthetic,
        replay_input,
    })
}

fn elf_slot_is_bound_relro(elf: &ir_image::elf::Executable, slot: u64) -> bool {
    let Some(slot_end) = slot.checked_add(8) else {
        return false;
    };
    let Some((relro_lo, relro_hi)) = elf.eval_relro else {
        return false;
    };
    relro_lo <= slot
        && slot_end <= relro_hi
        && elf.writable_ram_region(slot).is_none()
        && elf.writable_ram_region(slot_end - 1).is_none()
}

fn pe_slot_is_readonly(pe: &ir_image::pe::Executable, slot: u64) -> bool {
    let Some(slot_end) = slot.checked_add(8) else {
        return false;
    };
    pe.writable_ram_region(slot).is_none()
        && pe.writable_ram_region(slot_end - 1).is_none()
        && pe.code_bytes(Address { context: LONG, pc: slot }, 8).is_none()
}

fn span_in_readonly(ro: &ReadOnlyImage<'_>, addr: u64, len: u64) -> bool {
    let Some(end) = addr.checked_add(len) else {
        return false;
    };
    let ranges = ro.ranges();
    let idx = ranges.partition_point(|&(start, _)| start <= addr);
    idx.checked_sub(1).is_some_and(|i| {
        let (start, bytes) = ranges[i];
        start.checked_add(bytes.len() as u64).is_some_and(|hi| end <= hi)
    })
}

fn in_code_ranges(ranges: &[CodeRange], addr: Address) -> bool {
    ranges
        .iter()
        .any(|r| r.context == addr.context.0 && r.start <= addr.pc && addr.pc < r.end)
}

fn is_synthetic_import(executable: LoadedExecutable<'_>, pc: u64) -> bool {
    match executable {
        LoadedExecutable::Elf(elf) => elf.synthetic_import(pc),
        LoadedExecutable::Pe(pe) => pe.synthetic_import(pc),
    }
}

fn code_bytes_at<'a>(executable: LoadedExecutable<'a>, pc: u64) -> Option<(&'a [u8], u64)> {
    match executable {
        LoadedExecutable::Elf(elf) => {
            let end = elf.code_end(pc)?;
            let len = usize::try_from(end.checked_sub(pc)?).ok()?.min(16);
            let bytes = elf.bytes(pc)?.get(..len)?;
            Some((bytes, end))
        }
        LoadedExecutable::Pe(pe) => {
            let end = pe.code_end(pc)?;
            let len = end.checked_sub(pc)?.min(16);
            let bytes = pe.code_bytes(Address { context: LONG, pc }, len)?;
            Some((bytes, end))
        }
    }
}

/// Decode an exact x86-64 RIP-relative indirect jump thunk or call/tail-jump slot.
fn decode_rip_relative_slot(bytes: &[u8], pc: u64, end: u64, allow_call: bool) -> Option<u64> {
    let mut rest = bytes;
    let mut consumed = 0u64;
    if let Some(after) = rest.strip_prefix(&[0xf3, 0x0f, 0x1e, 0xfa]) {
        rest = after;
        consumed += 4;
    }
    if let Some(after) = rest.strip_prefix(&[0xf2]) {
        rest = after;
        consumed += 1;
    }
    if allow_call && let Some(after) = rest.strip_prefix(&[0x48]) {
        rest = after;
        consumed += 1;
    }
    let &[0xff, modrm, d0, d1, d2, d3, ..] = rest else {
        return None;
    };
    let valid_modrm = modrm == 0x25 || (allow_call && modrm == 0x15);
    if !valid_modrm {
        return None;
    }
    consumed += 6;
    let next = pc.checked_add(consumed)?;
    if next > end {
        return None;
    }
    let disp = i32::from_le_bytes([d0, d1, d2, d3]);
    Some(next.wrapping_add_signed(i64::from(disp)))
}

fn collect_elf_plt_stubs(
    elf: &ir_image::elf::Executable,
    primary_rows: &[PublishedSummary],
    slots: &BTreeMap<u64, AuthenticatedImport>,
) -> BTreeMap<Address, AuthenticatedImport> {
    let mut stubs = BTreeMap::new();
    if slots.is_empty() {
        return stubs;
    }
    for row in primary_rows {
        if row.failure().is_some() {
            continue;
        }
        let entry = Address::from(row.entry);
        let Some((bytes, end)) = code_bytes_at(LoadedExecutable::Elf(elf), entry.pc) else {
            continue;
        };
        if let Some(slot) = decode_rip_relative_slot(bytes, entry.pc, end, false)
            && let Some(imp) = slots.get(&slot)
        {
            stubs.insert(entry, imp.clone());
        }
    }
    stubs
}

fn match_authenticated_call<'a>(
    executable: LoadedExecutable<'_>,
    callee: Address,
    source_pc: Address,
    redirects: &BTreeMap<(Address, Address), Address>,
    plt_stubs: &'a BTreeMap<Address, AuthenticatedImport>,
    by_synthetic: &'a BTreeMap<Address, Vec<AuthenticatedImport>>,
) -> Option<&'a AuthenticatedImport> {
    if let Some(imp) = plt_stubs.get(&callee) {
        return Some(imp);
    }
    let candidates = by_synthetic.get(&callee)?;
    // 1. PE redirected import thunk (`call thunk` -> `synthetic_addr`).
    if let Some(&thunk) = redirects.get(&(source_pc, callee))
        && let Some((bytes, end)) = code_bytes_at(executable, thunk.pc)
        && let Some(slot) = decode_rip_relative_slot(bytes, thunk.pc, end, false)
        && let Some(imp) = candidates.iter().find(|imp| imp.slot == slot)
    {
        return Some(imp);
    }
    // 2. Direct RIP-relative call or tail jump through the authenticated slot.
    if let Some((bytes, end)) = code_bytes_at(executable, source_pc.pc)
        && let Some(slot) = decode_rip_relative_slot(bytes, source_pc.pc, end, true)
        && let Some(imp) = candidates.iter().find(|imp| imp.slot == slot)
    {
        return Some(imp);
    }
    None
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

pub(super) fn append_rtti_note(contracts: &mut Vec<String>, rtti_truncated: bool) {
    if rtti_truncated {
        contracts.push(rtti::TRUNCATED_NOTE.into());
    }
}
