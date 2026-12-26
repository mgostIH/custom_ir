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
    discover::{DiagnosticKind, Discovery, IndirectResolver, Limits, LocalTables, Tails, discover_scoped},
    elf as elf_layout,
    extract::destination,
    frame::FrameContract,
    geometry::Permissions,
    pe as pe_layout,
    project::{CodeRange, Project},
};
use ir_core::{
    ast::{BlockId, Op, RegId, Term, TrapReason},
    provenance::{Address, Site},
};
use ir_image::LoadedExecutable;
use ir_index::{
    EdgeKind, Pc, PublishedSummary, ReuseTable,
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

const AUTHORITY_NOTE_PREFIX: &str = "import-callback-authority: ";
const MAX_AUTHORITY_PREVIEW: usize = 8;
const MAX_AUTHORITY_REBUILDS: usize = 4;

const DT_NULL: i64 = 0;
const DT_PLTRELSZ: i64 = 2;
const DT_PLTGOT: i64 = 3;
const DT_SYMTAB: i64 = 6;
const DT_RELA: i64 = 7;
const DT_RELASZ: i64 = 8;
const DT_RELAENT: i64 = 9;
const DT_SYMENT: i64 = 11;
const DT_PLTREL: i64 = 20;
const DT_JMPREL: i64 = 23;
const R_X86_64_GLOB_DAT: u32 = 6;
const R_X86_64_JUMP_SLOT: u32 = 7;
const STB_GLOBAL: u8 = 1;
const STT_FUNC: u8 = 2;
const SHN_UNDEF: u16 = 0;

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

    /// Discover one registrar root using concrete-only bytes (`numeric_readonly`),
    /// without `bind_external_call` or tail-call rewriting, so synthetic import
    /// words cannot fold branches and refused sibling jumps cannot hide incomplete CFGs.
    fn discover_concrete_root(&self, root: Address, eval_spans: &[(u64, &[u8])]) -> Result<Discovery, String> {
        let mut decoder = |scope, at: Address| (self.lift)(scope, at);
        let scopes = self.decode_admission.scopes;
        let same_function_check = |entry: Address, target: Address| scopes_contain(scopes, entry, target);
        let same_function = (!scopes.is_empty()).then_some(&same_function_check as &(dyn Fn(Address, Address) -> bool + Sync));
        let tails = Tails {
            starts: self.verified_entry,
            contract: self.frame,
            local_tables: self.local_tables,
            numeric_readonly: Some(eval_spans),
            same_function,
            enabled: false,
        };
        if let Some(p) = self.project {
            p.discover_scoped(&[root], self.abi, eval_spans, self.one, &mut decoder, None, tails)
        } else {
            discover_scoped(&[root], self.abi, eval_spans, self.one, &mut decoder, None, tails)
        }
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
            import_callbacks: build.import_callbacks,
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
    ) -> Result<Vec<String>, String> {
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
            return Ok(Vec::new());
        };
        // Concrete-only image bytes for argument proofs: never fall back to
        // StaticDispatch bytes containing synthetic import words.
        let eval_spans = self.decode_admission.numeric_readonly.unwrap_or(&[]);
        let eval_image = ReadOnlyImage::new(eval_spans)?;
        let code_ranges = self.decode_admission.code(self.project);
        let plt_stubs = match executable {
            LoadedExecutable::Elf(elf) => collect_elf_plt_stubs(
                elf,
                &functions[..primary_len],
                &prepared.slots,
                &prepared.raw_auth,
                &code_ranges,
            ),
            LoadedExecutable::Pe(_) => BTreeMap::new(),
        };
        let witnesses = self.collect_import_callback_witnesses(
            executable,
            prepared,
            &plt_stubs,
            &functions[..primary_len],
            eval_spans,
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
        let mut notes = Vec::new();
        if let Some(budget_note) = plan.budget_note() {
            notes.push(budget_note);
        }
        if plan.selected.is_empty() {
            return Ok(notes);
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
        // If any row is excluded for authority conflicts, rebuild the surviving
        // entries from scratch so no foreign flow-loss, ownership, writer,
        // delegation, or global-closure summary can reference an excluded row.
        let mut entries = entries;
        let mut excluded_all: BTreeMap<Pc, &'static str> = BTreeMap::new();
        let mut rows: Vec<PublishedSummary> = Vec::new();
        let mut total_profile: Option<whole::RunProfile> = None;
        let mut converged = false;
        for _attempt in 0..=MAX_AUTHORITY_REBUILDS {
            if entries.is_empty() {
                converged = true;
                break;
            }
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
            let (mut built, callback_profile, _products) =
                whole::build_exporting(&entries, self.abi, self.readonly, callback_limits, options, &discover)?;
            match &mut total_profile {
                Some(acc) => acc.absorb_leaf_pass(callback_profile),
                None => total_profile = Some(callback_profile),
            }
            let round_excluded = exclude_authority_conflicts(functions, &mut built);
            if round_excluded.is_empty() {
                rows = built;
                converged = true;
                break;
            }
            for (pc, reason) in round_excluded {
                entries.remove(&Address::from(pc));
                excluded_all.entry(pc).or_insert(reason);
            }
        }
        if !converged {
            for &addr in entries.keys() {
                excluded_all.entry(Pc::from(addr)).or_insert("authority-rebuild-limit");
            }
            rows.clear();
        }
        if let Some(authority_note) = format_authority_note(&excluded_all) {
            notes.push(authority_note);
        }
        if rows.is_empty() {
            if let Some(callback_profile) = total_profile {
                profile.absorb_leaf_pass(callback_profile);
            }
            return Ok(notes);
        }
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
        if let Some(callback_profile) = total_profile {
            profile.absorb_leaf_pass(callback_profile);
        }
        Ok(notes)
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_import_callback_witnesses(
        &self,
        executable: LoadedExecutable<'_>,
        prepared: &AuthenticatedImports,
        plt_stubs: &BTreeMap<Address, AuthenticatedImport>,
        primary_rows: &[PublishedSummary],
        eval_spans: &[(u64, &[u8])],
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
            let mut found = self.discover_concrete_root(caller, eval_spans)?;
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
            if has_incomplete_local_cfg(&found, caller, body, prov, &ranges) {
                continue;
            }
            for (idx, block) in body.blocks.iter().enumerate() {
                let block_id = BlockId(idx as u32);
                if !ranges.reachable(block_id) || !matches!(block.term, Term::Call { .. }) {
                    continue;
                }
                let callee = destination(&block.term);
                let Some(source_pc) = prov
                    .and_then(|p| p.get(&Site::Term(block_id)))
                    .and_then(|bundle| bundle.first())
                    .map(|inst| inst.address)
                else {
                    continue;
                };
                let Some(imp) = self.match_authenticated_call(
                    executable,
                    caller,
                    callee,
                    source_pc,
                    &redirects,
                    plt_stubs,
                    prepared,
                    code_ranges,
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
                if is_synthetic_import(executable, candidate.pc) {
                    continue;
                }
                let Ok(Some(unit)) = (self.lift)(candidate, candidate) else {
                    continue;
                };
                let Ok(insn_len) = u64::try_from(unit.len) else {
                    continue;
                };
                if insn_len == 0
                    || !span_in_code_ranges(code_ranges, candidate.pc, insn_len)
                    || !prepared.raw_auth.is_immutable_exec(candidate.pc, insn_len)
                {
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

    #[allow(clippy::too_many_arguments)]
    fn match_authenticated_call<'p>(
        &self,
        executable: LoadedExecutable<'_>,
        caller: Address,
        callee: Option<Address>,
        source_pc: Address,
        redirects: &BTreeMap<(Address, Address), Address>,
        plt_stubs: &'p BTreeMap<Address, AuthenticatedImport>,
        prepared: &'p AuthenticatedImports,
        code_ranges: &[CodeRange],
    ) -> Option<&'p AuthenticatedImport> {
        let verified_site_len = |len: u64| {
            len > 0
                && span_in_code_ranges(code_ranges, source_pc.pc, len)
                && prepared.raw_auth.is_immutable_exec(source_pc.pc, len)
                && !elf_span_unverified(executable, source_pc.pc, len)
        };
        let lift_site_len = || -> Option<u64> {
            let Ok(Some(unit)) = (self.lift)(caller, source_pc) else {
                return None;
            };
            u64::try_from(unit.len).ok().filter(|&len| verified_site_len(len))
        };
        if let Some(callee) = callee {
            if let Some(imp) = plt_stubs.get(&callee) {
                lift_site_len()?;
                return Some(imp);
            }
            let candidates = prepared.by_synthetic.get(&callee)?;
            // 1. PE redirected import thunk (`call thunk` -> `synthetic_addr`).
            if let Some(&thunk) = redirects.get(&(source_pc, callee))
                && let Some((bytes, end)) = code_bytes_at(executable, thunk.pc)
                && let Some((slot, thunk_len)) = decode_rip_relative_slot(bytes, thunk.pc, end, false)
                && span_in_code_ranges(code_ranges, thunk.pc, thunk_len)
                && prepared.raw_auth.is_immutable_exec(thunk.pc, thunk_len)
                && let Some(imp) = candidates.iter().find(|imp| imp.slot == slot)
            {
                lift_site_len()?;
                return Some(imp);
            }
            // 2. Direct RIP-relative call or tail jump through the authenticated slot.
            if let Some((bytes, end)) = code_bytes_at(executable, source_pc.pc)
                && let Some((slot, insn_len)) = decode_rip_relative_slot(bytes, source_pc.pc, end, true)
                && verified_site_len(insn_len)
                && let Some(imp) = candidates.iter().find(|imp| imp.slot == slot)
            {
                return Some(imp);
            }
            return None;
        }
        // Concrete-only discovery leaves direct `call [rip + slot]` unresolved
        // because synthetic import slots are excluded from `eval_spans`.
        let (bytes, end) = code_bytes_at(executable, source_pc.pc)?;
        let (slot, insn_len) = decode_rip_relative_slot(bytes, source_pc.pc, end, true)?;
        if !verified_site_len(insn_len) {
            return None;
        }
        prepared.slots.get(&slot)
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
    pub raw_auth: RawImageAuth,
    pub replay_input: RegistrationInput,
}

/// Raw ELF/PE metadata certificates read directly from the SHA-1-verified input bytes.
pub(super) enum RawImageAuth {
    Elf {
        exec_segments: Vec<(u64, u64)>,
        pltgot_header: Option<(u64, u64)>,
        pltgot_overflow: bool,
        reloc_syms: BTreeMap<u64, bool>,
    },
    Pe {
        base: u64,
        sections: Vec<PeRawSection>,
    },
    None,
}

pub(super) struct PeRawSection {
    start: u32,
    virtual_end: u32,
    backed_end: u32,
    flags: u32,
}

impl RawImageAuth {
    fn from_elf(raw: &[u8], load_base: u64) -> Result<Self, String> {
        let layout = elf_layout::layout(raw, load_base)?;
        let exec_segments: Vec<(u64, u64)> = layout
            .loads
            .iter()
            .filter(|seg| seg.flags & elf_layout::PF_X != 0 && seg.flags & elf_layout::PF_W == 0 && seg.filesz > 0)
            .filter_map(|seg| Some((seg.vaddr, seg.vaddr.checked_add(seg.filesz)?)))
            .collect();
        let read_seg = |addr: u64, len: u64| -> Option<&[u8]> {
            let end = addr.checked_add(len)?;
            for seg in &layout.loads {
                let seg_end = seg.vaddr.checked_add(seg.filesz)?;
                if seg.vaddr <= addr && end <= seg_end {
                    let start = usize::try_from(addr - seg.vaddr).ok()?;
                    let size = usize::try_from(len).ok()?;
                    return seg.data.get(start..start.checked_add(size)?);
                }
            }
            None
        };
        let mut pltgot_header = None;
        let mut pltgot_overflow = false;
        let mut reloc_syms: BTreeMap<u64, bool> = BTreeMap::new();
        if let Some(dyn_span) = layout.dynamic
            && let Some(dyn_bytes) = read_seg(dyn_span.start().get(), dyn_span.len())
        {
            let mut tags = BTreeMap::new();
            for entry in dyn_bytes.as_chunks::<16>().0 {
                let tag = i64::from_le_bytes(entry[0..8].try_into().expect("8 bytes"));
                if tag == DT_NULL {
                    break;
                }
                let val = u64::from_le_bytes(entry[8..16].try_into().expect("8 bytes"));
                if tags.insert(tag, val).is_some()
                    && matches!(
                        tag,
                        DT_PLTGOT
                            | DT_SYMTAB
                            | DT_RELA
                            | DT_RELASZ
                            | DT_RELAENT
                            | DT_SYMENT
                            | DT_JMPREL
                            | DT_PLTRELSZ
                            | DT_PLTREL
                    )
                {
                    return Ok(Self::None);
                }
            }
            if let Some(&raw_pltgot) = tags.get(&DT_PLTGOT) {
                match load_base
                    .checked_add(raw_pltgot)
                    .and_then(|start| Some((start, start.checked_add(24)?)))
                {
                    Some(span) => pltgot_header = Some(span),
                    None => pltgot_overflow = true,
                }
            }
            let syment_ok = tags.get(&DT_SYMENT).is_none_or(|&n| n == 24);
            let relaent_ok = tags.get(&DT_RELAENT).is_none_or(|&n| n == 24);
            let pltrel_ok = tags.get(&DT_PLTREL).is_none_or(|&k| k == DT_RELA as u64);
            let symtab = tags.get(&DT_SYMTAB).and_then(|&v| load_base.checked_add(v));
            if syment_ok && relaent_ok && pltrel_ok && let Some(symtab) = symtab {
                for (addr_tag, size_tag) in [(DT_RELA, DT_RELASZ), (DT_JMPREL, DT_PLTRELSZ)] {
                    let (Some(&raw_addr), Some(&size)) = (tags.get(&addr_tag), tags.get(&size_tag)) else {
                        continue;
                    };
                    let Some(table_addr) = load_base.checked_add(raw_addr) else {
                        continue;
                    };
                    if !size.is_multiple_of(24) {
                        continue;
                    }
                    let Some(table_bytes) = read_seg(table_addr, size) else {
                        continue;
                    };
                    for entry in table_bytes.as_chunks::<24>().0 {
                        let r_offset = u64::from_le_bytes(entry[0..8].try_into().expect("8 bytes"));
                        let r_info = u64::from_le_bytes(entry[8..16].try_into().expect("8 bytes"));
                        let r_type = (r_info & 0xffff_ffff) as u32;
                        if !matches!(r_type, R_X86_64_GLOB_DAT | R_X86_64_JUMP_SLOT) {
                            continue;
                        }
                        let slot = load_base.wrapping_add(r_offset);
                        let sym_idx = r_info >> 32;
                        let valid_sym = sym_idx != 0
                            && sym_idx
                                .checked_mul(24)
                                .and_then(|off| symtab.checked_add(off))
                                .and_then(|at| read_seg(at, 24))
                                .is_some_and(|sym| {
                                    let st_info = sym[4];
                                    let st_bind = st_info >> 4;
                                    let st_type = st_info & 0x0f;
                                    let st_shndx = u16::from_le_bytes(sym[6..8].try_into().expect("2 bytes"));
                                    st_bind == STB_GLOBAL && st_type == STT_FUNC && st_shndx == SHN_UNDEF
                                });
                        reloc_syms
                            .entry(slot)
                            .and_modify(|prev| *prev = false)
                            .or_insert(valid_sym);
                    }
                }
            }
        }
        Ok(Self::Elf {
            exec_segments,
            pltgot_header,
            pltgot_overflow,
            reloc_syms,
        })
    }

    fn from_pe(raw: &[u8], base: u64) -> Result<Self, String> {
        let layout = pe_layout::layout(raw, Some(base))?;
        let sections = layout
            .sections
            .into_iter()
            .filter(|s| s.start != 0)
            .filter_map(|s| {
                let virtual_end = s.start.checked_add(s.size)?;
                let backed_len = u32::try_from(s.data.len()).ok()?;
                let backed_end = s.start.checked_add(backed_len)?;
                Some(PeRawSection {
                    start: s.start,
                    virtual_end,
                    backed_end,
                    flags: s.flags,
                })
            })
            .collect();
        Ok(Self::Pe { base, sections })
    }

    fn is_immutable_exec(&self, addr: u64, len: u64) -> bool {
        if len == 0 {
            return false;
        }
        let Some(end) = addr.checked_add(len) else {
            return false;
        };
        match self {
            Self::Elf { exec_segments, .. } => exec_segments.iter().any(|&(lo, hi)| lo <= addr && end <= hi),
            Self::Pe { base, sections } => {
                let (Ok(rva), Ok(rva_end)) = (
                    addr.checked_sub(*base).ok_or(()).and_then(|v| u32::try_from(v).map_err(|_| ())),
                    end.checked_sub(*base).ok_or(()).and_then(|v| u32::try_from(v).map_err(|_| ())),
                ) else {
                    return false;
                };
                sections.iter().any(|s| {
                    s.start <= rva
                        && rva_end <= s.virtual_end
                        && rva_end <= s.backed_end
                        && s.flags & pe_layout::EXECUTE != 0
                        && s.flags & pe_layout::WRITE == 0
                })
            }
            Self::None => false,
        }
    }

    fn elf_slot_certified(&self, slot: u64) -> bool {
        let Some(slot_end) = slot.checked_add(8) else {
            return false;
        };
        let Self::Elf {
            pltgot_header,
            pltgot_overflow,
            reloc_syms,
            ..
        } = self
        else {
            return false;
        };
        if *pltgot_overflow {
            return false;
        }
        if let Some((lo, hi)) = *pltgot_header
            && slot < hi
            && lo < slot_end
        {
            return false;
        }
        reloc_syms.get(&slot).copied() == Some(true)
    }

    fn pe_slot_certified(&self, slot: u64) -> bool {
        let Some(slot_end) = slot.checked_add(8) else {
            return false;
        };
        let Self::Pe { base, sections } = self else {
            return false;
        };
        let (Ok(rva), Ok(rva_end)) = (
            slot.checked_sub(*base).ok_or(()).and_then(|v| u32::try_from(v).map_err(|_| ())),
            slot_end.checked_sub(*base).ok_or(()).and_then(|v| u32::try_from(v).map_err(|_| ())),
        ) else {
            return false;
        };
        sections.iter().any(|s| {
            s.start <= rva
                && rva_end <= s.virtual_end
                && rva_end <= s.backed_end
                && s.flags & Permissions::PE_READ != 0
                && s.flags & pe_layout::WRITE == 0
                && s.flags & pe_layout::EXECUTE == 0
        })
    }
}

/// Collect authenticated registration imports from the loader's verified slot tables
/// and SHA-1-verified raw ELF/PE metadata.
pub(super) fn prepare_import_callbacks(
    executable: Option<LoadedExecutable<'_>>,
    raw: &[u8],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    declared: &BTreeMap<Address, ir_core::ast::Function>,
    linked_overrides: &BTreeSet<Address>,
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
    let raw_auth = match executable {
        Some(LoadedExecutable::Elf(elf)) => {
            let auth = RawImageAuth::from_elf(raw, elf.base)?;
            for (&slot, &synthetic) in &elf.import_words {
                if synthetic.context != LONG
                    || declared.contains_key(&synthetic)
                    || linked_overrides.contains(&synthetic)
                    || !span_in_readonly(&ro, slot, 8)
                    || !elf_slot_is_bound_relro(elf, slot)
                    || !auth.elf_slot_certified(slot)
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
            auth
        }
        Some(LoadedExecutable::Pe(pe)) => {
            let auth = RawImageAuth::from_pe(raw, pe.base())?;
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
                    || linked_overrides.contains(&synthetic)
                    || !span_in_readonly(&ro, import.slot, 8)
                    || !pe_slot_is_readonly(pe, import.slot)
                    || !auth.pe_slot_certified(import.slot)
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
            auth
        }
        None => RawImageAuth::None,
    };
    let replay_input = RegistrationInput::new(max_roots, bindings);
    Ok(AuthenticatedImports {
        slots,
        by_synthetic,
        raw_auth,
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

fn span_in_code_ranges(ranges: &[CodeRange], addr: u64, len: u64) -> bool {
    if len == 0 {
        return false;
    }
    let Some(end) = addr.checked_add(len) else {
        return false;
    };
    ranges
        .iter()
        .any(|r| r.context == LONG.0 && r.start <= addr && end <= r.end)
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
/// Returns `(slot_va, instruction_len)`.
fn decode_rip_relative_slot(bytes: &[u8], pc: u64, end: u64, allow_call: bool) -> Option<(u64, u64)> {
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
    Some((next.wrapping_add_signed(i64::from(disp)), consumed))
}

fn elf_span_unverified(executable: LoadedExecutable<'_>, addr: u64, len: u64) -> bool {
    match executable {
        LoadedExecutable::Elf(elf) => match usize::try_from(len) {
            Ok(n) => elf.overlaps_unverified_bytes(addr, n),
            Err(_) => true,
        },
        LoadedExecutable::Pe(_) => false,
    }
}

fn collect_elf_plt_stubs(
    elf: &ir_image::elf::Executable,
    primary_rows: &[PublishedSummary],
    slots: &BTreeMap<u64, AuthenticatedImport>,
    raw_auth: &RawImageAuth,
    code_ranges: &[CodeRange],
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
        if let Some((slot, stub_len)) = decode_rip_relative_slot(bytes, entry.pc, end, false)
            && span_in_code_ranges(code_ranges, entry.pc, stub_len)
            && raw_auth.is_immutable_exec(entry.pc, stub_len)
            && !elf_span_unverified(LoadedExecutable::Elf(elf), entry.pc, stub_len)
            && let Some(imp) = slots.get(&slot)
        {
            stubs.insert(entry, imp.clone());
        }
    }
    stubs
}

/// Reject callers whose local CFG may have dropped or stopped a sibling path
/// before reaching a registration call (while permitting ordinary opaque calls).
fn has_incomplete_local_cfg(
    found: &Discovery,
    caller: Address,
    body: &ir_core::ast::Function,
    prov: Option<&ir_core::provenance::Provenance>,
    ranges: &ir_analysis::value::ValueAnalysis,
) -> bool {
    let mut call_sources = BTreeSet::new();
    for (idx, block) in body.blocks.iter().enumerate() {
        let block_id = BlockId(idx as u32);
        if !ranges.reachable(block_id) {
            continue;
        }
        if matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
            || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
        {
            return true;
        }
        if matches!(block.term, Term::Call { .. })
            && let Some(source) = prov.and_then(|p| p.get(&Site::Term(block_id))).and_then(|b| b.first())
        {
            call_sources.insert(source.address);
        }
    }
    found.graph.diagnostics.iter().filter(|d| d.function == caller).any(|d| match &d.kind {
        DiagnosticKind::MxcsrControlGuard
        | DiagnosticKind::MachineReturn
        | DiagnosticKind::ObservedGuard
        | DiagnosticKind::ObservedExternalEntry => false,
        DiagnosticKind::FunctionLimit => d.target.is_none() || !call_sources.contains(&d.source),
        DiagnosticKind::ReadOnlyBytesUnavailable | DiagnosticKind::ResidualIndirect => {
            !call_sources.contains(&d.source)
        }
        DiagnosticKind::Unavailable
        | DiagnosticKind::DecodeFailed(_)
        | DiagnosticKind::InvalidLift(_)
        | DiagnosticKind::UnsupportedInstruction
        | DiagnosticKind::InvalidTarget
        | DiagnosticKind::BlockLimit
        | DiagnosticKind::IndirectLimit
        | DiagnosticKind::IndirectAnalysisLimit
        | DiagnosticKind::ValueBudgetExceeded
        | DiagnosticKind::ValueAnalysisFailed(_)
        | DiagnosticKind::ResolverFailed(_)
        | DiagnosticKind::ResolverStopped(_) => true,
    })
}

fn direct_callees(row: &PublishedSummary) -> impl Iterator<Item = Pc> + '_ {
    row.call_facts()
        .direct
        .iter()
        .map(|s| s.1)
        .chain(
            row.joined()
                .calls
                .iter()
                .filter(|e| matches!(e.kind, EdgeKind::Direct | EdgeKind::DirectExternal))
                .map(|e| e.target),
        )
}

/// Identify secondary callback rows that would violate `validate_static_closure`,
/// `validate_static_components`, or accessible foreign evidence dependencies against
/// the existing primary/leaf partition, leaving primary and leaf rows untouched.
///
/// The caller rebuilds any surviving entries whenever the returned map is non-empty
/// so private evidence channels (`proof_dependencies`, `fresh_writer`,
/// `ownership_dependencies`, `transitive_globals`) cannot retain stale references.
fn exclude_authority_conflicts(
    primary: &[PublishedSummary],
    rows: &mut Vec<PublishedSummary>,
) -> BTreeMap<Pc, &'static str> {
    if rows.is_empty() {
        return BTreeMap::new();
    }
    let primary_map: BTreeMap<Pc, &PublishedSummary> = primary.iter().map(|r| (r.entry, r)).collect();
    let mut excluded: BTreeMap<Pc, &'static str> = BTreeMap::new();
    loop {
        let mut drop_now: BTreeMap<Pc, &'static str> = BTreeMap::new();
        let restricted: BTreeSet<Pc> = primary
            .iter()
            .chain(rows.iter())
            .filter(|r| r.authority().is_restricted())
            .map(|r| r.entry)
            .collect();
        let callback_restricted: BTreeSet<Pc> = rows
            .iter()
            .filter(|r| r.authority().is_restricted())
            .map(|r| r.entry)
            .collect();
        for p in primary {
            if !p.authority().is_restricted() && !p.authority().is_opaque() {
                for callee in direct_callees(p) {
                    if callback_restricted.contains(&callee) {
                        drop_now.entry(callee).or_insert("restricted-callee-of-nonrestricted-row");
                    }
                }
            }
        }
        for row in rows.iter() {
            if row.authority().is_opaque() && !direct_callees(row).any(|c| restricted.contains(&c)) {
                drop_now.entry(row.entry).or_insert("opaque-without-restricted-callee");
            }
            let flow_owners = row.joined().flow_losses.iter().map(|loss| loss.owner);
            let delegated_deps = row
                .local()
                .delegated_accesses
                .iter()
                .flat_map(|d| std::iter::once(d.callee).chain(d.tail.iter().map(|hop| hop.0)));
            let redirect_deps = row
                .call_facts()
                .redirects
                .iter()
                .flat_map(|&(_, linked, original)| [linked, original]);
            if direct_callees(row)
                .chain(redirect_deps)
                .chain(flow_owners)
                .chain(delegated_deps)
                .any(|c| excluded.contains_key(&c) || drop_now.contains_key(&c))
            {
                drop_now.entry(row.entry).or_insert("depends-on-excluded-callback");
            }
        }
        let all: Vec<&PublishedSummary> = primary.iter().chain(rows.iter()).collect();
        let by_entry: BTreeMap<Pc, usize> = all.iter().enumerate().map(|(i, r)| (r.entry, i)).collect();
        let edges: Vec<Vec<usize>> = all
            .iter()
            .map(|r| direct_callees(r).filter_map(|pc| by_entry.get(&pc).copied()).collect())
            .collect();
        for members in ir_analysis::module::components::callee_first(&edges) {
            if let [first, rest @ ..] = members.as_slice()
                && !rest.is_empty()
                && rest.iter().any(|&i| {
                    let (a, b) = (all[i].authority(), all[*first].authority());
                    (a.is_restricted() || b.is_restricted()) && a != b
                })
            {
                for &idx in &members {
                    let pc = all[idx].entry;
                    if !primary_map.contains_key(&pc) {
                        drop_now.entry(pc).or_insert("mixed-authority-scc");
                    }
                }
            }
        }
        if drop_now.is_empty() {
            break;
        }
        rows.retain(|row| !drop_now.contains_key(&row.entry));
        for (pc, reason) in drop_now {
            excluded.entry(pc).or_insert(reason);
        }
    }
    excluded
}

fn format_authority_note(excluded: &BTreeMap<Pc, &'static str>) -> Option<String> {
    if excluded.is_empty() {
        return None;
    }
    let preview: Vec<String> = excluded
        .iter()
        .take(MAX_AUTHORITY_PREVIEW)
        .map(|(pc, reason)| format!("{:#x}:{reason}", pc.1))
        .collect();
    let more = excluded.len().saturating_sub(preview.len());
    let suffix = if more == 0 {
        String::new()
    } else {
        format!(",+{more}")
    };
    Some(format!(
        "{AUTHORITY_NOTE_PREFIX}excluded={} sample=[{}{suffix}]",
        excluded.len(),
        preview.join(","),
    ))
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
