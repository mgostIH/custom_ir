//! Candidate-root discovery scheduling and bounded secondary partitions.
//!
//! Default mode runs ordinary discovery (plus existing PE leaf-vtable recovery)
//! identically to before. Opt-in `--index-import-callbacks` discovers unnamed
//! callbacks passed to curated authenticated imports in a single bounded,
//! sorted, deduplicated secondary structural partition without touching
//! `Tails::starts`, `CalleeContract`, or `leaf_vtables`.
mod auth;
use ir_image::auth::TransferKind;

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

use arch_common::{Abi, registers::x86::LONG};
use ir_analysis::{
    discover::{Discovery, IndirectResolver, Limits, LocalTables, Tails, discover_scoped},
    extract::destination,
    frame::FrameContract,
    project::{CodeRange, Project},
};
use ir_core::{
    ast::{BlockId, Term},
    provenance::{Address, Site},
};
use ir_image::LoadedExecutable;
use ir_index::{
    PublishedSummary, ReuseTable,
    whole::{
        self,
        registrations::{self, CallbackWitness},
    },
};
use ir_passes::ReadOnlyImage;
use ir_sat::{path, resolve::PathSatResolver};

pub(super) use self::auth::prepare_import_callbacks;
use self::auth::{
    AuthenticatedImport, AuthenticatedImports, collect_elf_plt_stubs, has_incomplete_local_cfg,
    is_synthetic_import, span_in_code_ranges,
};
use super::{DecodeAdmission, scopes_contain};

const SAT_LIMITS: path::Limits = path::Limits {
    max_blocks: 48,
    max_ops: 384,
    max_gates: 25_000,
    max_calls: 160,
    max_ticks: 2_000_000,
    max_table_cells: 4096,
};

/// Shared discovery context for primary roots and bounded secondary partitions.
pub(super) struct DiscoveryContext<'a> {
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
    pub linking_imports: &'a BTreeMap<
        Address,
        (
            ir_analysis::effects::ExportSummary,
            Vec<ir_analysis::effects::Placement>,
        ),
    >,
    pub declared: &'a BTreeMap<Address, ir_core::ast::Function>,
    pub decode_time: AtomicU64,
    pub canonical_time: AtomicU64,
    pub lift: &'a super::Lift<'a>,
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

impl DiscoveryContext<'_> {
    fn nanos(d: Duration) -> u64 {
        u64::try_from(d.as_nanos()).unwrap_or(u64::MAX)
    }

    fn modeled(&self, target: Address) -> bool {
        self.linking_imports.contains_key(&target) || self.declared.contains_key(&target)
    }

    fn hinted(&self, at: Address) -> bool {
        self.project.is_some_and(|p| {
            p.targets
                .binary_search_by_key(&at, |hint| hint.source)
                .is_ok()
        })
    }

    /// One root's canonical discovery. Every call is independent (the SAT
    /// resolver keeps no state between resolutions), so threads may share it.
    pub(super) fn discover_scoped_root(
        &self,
        root: Address,
        leaf_end: Option<u64>,
    ) -> Result<Discovery, String> {
        let mut decoder = |scope, at: Address| {
            if leaf_end
                .is_some_and(|end| at.context != root.context || !(root.pc..end).contains(&at.pc))
            {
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
                    pe.eager_binding(slot) == Some(pc)
                        && !self.modeled(Address { context: LONG, pc })
                });
            }
            self.decode_time
                .fetch_add(Self::nanos(start.elapsed()), Ordering::Relaxed);
            unit
        };
        let mut resolver = self
            .sat_indirect
            .then(|| PathSatResolver::new(SAT_LIMITS).with_discovery_projection());
        let resolver = resolver.as_mut().map(|r| r as &mut dyn IndirectResolver);
        let scopes = self.decode_admission.scopes;
        let same_function_check =
            |entry: Address, target: Address| scopes_contain(scopes, entry, target);
        let same_function = (!scopes.is_empty())
            .then_some(&same_function_check as &(dyn Fn(Address, Address) -> bool + Sync));
        let tails = Tails {
            starts: self.verified_entry,
            contract: self.frame,
            local_tables: self.local_tables,
            numeric_readonly: self.decode_admission.numeric_readonly,
            same_function,
            ..Tails::REFUSED
        };
        let mut d = if let Some(p) = self.project {
            p.discover_scoped(
                &[root],
                self.abi,
                self.readonly,
                self.one,
                &mut decoder,
                resolver,
                tails,
            )?
        } else {
            discover_scoped(
                &[root],
                self.abi,
                self.readonly,
                self.one,
                &mut decoder,
                resolver,
                tails,
            )?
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
    fn discover_concrete_root(
        &self,
        root: Address,
        eval_spans: &[(u64, &[u8])],
    ) -> Result<Discovery, String> {
        let mut decoder = |scope, at: Address| (self.lift)(scope, at);
        let scopes = self.decode_admission.scopes;
        let same_function_check =
            |entry: Address, target: Address| scopes_contain(scopes, entry, target);
        let same_function = (!scopes.is_empty())
            .then_some(&same_function_check as &(dyn Fn(Address, Address) -> bool + Sync));
        let tails = Tails {
            starts: self.verified_entry,
            contract: self.frame,
            local_tables: self.local_tables,
            numeric_readonly: Some(eval_spans),
            same_function,
            enabled: false,
        };
        if let Some(p) = self.project {
            p.discover_scoped(
                &[root],
                self.abi,
                eval_spans,
                self.one,
                &mut decoder,
                None,
                tails,
            )
        } else {
            discover_scoped(
                &[root],
                self.abi,
                eval_spans,
                self.one,
                &mut decoder,
                None,
                tails,
            )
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
        let (mut rows, leaf_profile, leaf_products) = whole::build_exporting(
            &entries,
            self.abi,
            self.readonly,
            leaf_limits,
            options,
            &discover,
        )?;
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
            let leaf = leaves
                .get_mut(&Address::from(row.entry))
                .expect("structural leaf");
            if row.failure().is_none() {
                row.merge_method_slots(&mut leaf.method_slots, leaf.method_slots_truncated);
            }
            let writer = leaf
                .writer
                .source
                .expect("structural entry has a sourced store");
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
                products
                    .exports
                    .values_mut()
                    .filter_map(|s| s.flow.as_deref_mut()),
                |pc| !leaves.contains_key(&Address::from(pc)) || successful.contains(&pc),
            );
            for summary in products.exports.values_mut() {
                if summary
                    .flow
                    .as_ref()
                    .is_some_and(|f| f.stamps.is_empty() && f.extents.is_empty())
                {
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
        prepared: &AuthenticatedImports<'_>,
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
            LoadedExecutable::Elf(_) => collect_elf_plt_stubs(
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
        let remaining = if max_functions_explicit {
            limits
                .max_functions
                .saturating_sub(functions.len())
                .min(registrations::MAX_CALLBACK_ROOTS)
        } else {
            registrations::MAX_CALLBACK_ROOTS
        };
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
        // Replay is for primary and leaf components, never for callback-only rows.
        registrations::publish_partition(
            functions,
            profile,
            self.abi,
            witnesses,
            remaining,
            |entries| {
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
                whole::build_exporting(
                    entries,
                    self.abi,
                    self.readonly,
                    callback_limits,
                    options,
                    &discover,
                )
                .map(|(rows, run, _)| (rows, run))
            },
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_import_callback_witnesses(
        &self,
        executable: LoadedExecutable<'_>,
        prepared: &AuthenticatedImports<'_>,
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
            let references_import =
                row.joined().calls.iter().any(|edge| {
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
            let Ok(ranges) =
                ir_analysis::value::analyze_call_registers(body, eval_image, &|_, _| false)
            else {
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
                    || !prepared.raw_auth.admits_instruction(candidate, insn_len)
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
        caller: Address,
        callee: Option<Address>,
        source_pc: Address,
        redirects: &BTreeMap<(Address, Address), Address>,
        plt_stubs: &'p BTreeMap<Address, AuthenticatedImport>,
        prepared: &'p AuthenticatedImports<'_>,
        code_ranges: &[CodeRange],
    ) -> Option<&'p AuthenticatedImport> {
        let verified_site_len = |len: u64| {
            len > 0
                && span_in_code_ranges(code_ranges, source_pc.pc, len)
                && prepared.raw_auth.admits_instruction(source_pc, len)
        };
        let lift_site_len = || -> Option<u64> {
            let Ok(Some(unit)) = (self.lift)(caller, source_pc) else {
                return None;
            };
            u64::try_from(unit.len)
                .ok()
                .filter(|&len| verified_site_len(len))
        };
        if let Some(callee) = callee {
            if let Some(imp) = plt_stubs.get(&callee) {
                lift_site_len()?;
                return Some(imp);
            }
            let candidates = prepared.by_synthetic.get(&callee)?;
            // 1. PE redirected import thunk (`call thunk` -> `synthetic_addr`).
            if let Some(&thunk) = redirects.get(&(source_pc, callee))
                && let Some((slot, thunk_len)) =
                    prepared.raw_auth.rip_slot(thunk, TransferKind::Thunk)
                && span_in_code_ranges(code_ranges, thunk.pc, thunk_len)
                && let Some(imp) = candidates.iter().find(|imp| imp.slot == slot)
            {
                lift_site_len()?;
                return Some(imp);
            }
            // 2. Direct RIP-relative call or tail jump through the authenticated slot.
            if let Some((slot, insn_len)) = prepared
                .raw_auth
                .rip_slot(source_pc, TransferKind::CallOrTail)
                && span_in_code_ranges(code_ranges, source_pc.pc, insn_len)
                && let Some(imp) = candidates.iter().find(|imp| imp.slot == slot)
            {
                return Some(imp);
            }
            return None;
        }
        // Concrete-only discovery leaves direct `call [rip + slot]` unresolved
        // because synthetic import slots are excluded from `eval_spans`.
        let (slot, insn_len) = prepared
            .raw_auth
            .rip_slot(source_pc, TransferKind::CallOrTail)?;
        if !span_in_code_ranges(code_ranges, source_pc.pc, insn_len) {
            return None;
        }
        prepared.slots.get(&slot)
    }
}
