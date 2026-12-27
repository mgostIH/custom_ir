use ir_analysis::Pc;
use super::{CallEdge, Completeness, EdgeKind, PublishedSummary, Header, Index, IndirectRecord, ObjectName, SiteKind, driver::HardwareNames, globals::{self, Coordinate, Extent, Field, Layout, Observation}};
use crate::display::{Arithmetic, HexRange, ObjectLabels, Offset};
use crate::overlay::{self, Overlay, SiteNote};
use arch_common::{Abi, Lifter};
use ir_analysis::project::{Annotations, FieldAnnotation, ObjectKind, Project};
use ir_core::ast::{RegId, Width};
use std::{cell::OnceCell, cmp::Reverse, collections::{BTreeMap, BTreeSet, BinaryHeap}, fmt, io::{self, Write}, ops::Range};

mod callee_view;
pub use callee_view::CalleeView;
pub(crate) mod service;
pub use service::{FILTERED_QUERY_OPTIONS, MAX_QUERY_HOPS, MAX_TOUCH_LANDMARKS, QueryRequest, ValidatedQuery};
pub use references::{LiteralJoinIndex, ReferencePoint, XrefKind, XrefReport, XrefRow, XrefStrideGeometry};
mod fields;
pub use fields::FieldEvidence;
mod impact;
pub use impact::{ImpactFunction, ImpactProbe, ImpactWidening, PatchImpact};
mod lookup;
pub(crate) mod dependencies;
pub(crate) mod objects;
mod reach;
mod selector_evidence;
mod references;
use crate::symbol;
mod unknown;
mod open_breakdown;
pub(crate) mod tables;
pub use tables::{ExactLabel, ImageWordProbe, SlotCandidate, SlotCandidateTier};
pub(super) mod workspace;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Direction {
    #[default]
    Any,
    Reads,
    Writes,
}

impl Direction {
    fn accepts(self, write: bool) -> bool {
        match self {
            Self::Any => true,
            Self::Reads => !write,
            Self::Writes => write,
        }
    }

    fn description(self) -> &'static str {
        match self {
            Self::Any => "reads and writes",
            Self::Reads => "reads only",
            Self::Writes => "writes only",
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WitnessOptions {
    pub(super) all: bool,
    pub(super) include_possible: bool,
    pub(super) limit: Option<usize>,
    pub(super) direction: Direction,
    pub(super) offset: Option<i128>,
    pub(super) selector_breakdown: bool,
    pub(super) by_loss: bool,
    pub(super) open_only: bool,
    pub(super) exact_only: bool,
    pub(super) preview: bool,
    pub(super) slot: Option<i64>,
    pub(super) vptr: Option<i64>,
    pub(super) result_limit: Option<usize>,
    pub(super) result_offset: Option<usize>,
    pub(super) field_width: Option<u16>,
    pub(super) field_evidence: fields::FieldEvidence,
}

impl WitnessOptions {
    fn limit(self) -> usize {
        self.cap(3)
    }

    /// The requested row limit, or this query's default.
    pub(crate) fn cap(self, default: usize) -> usize {
        if self.all { usize::MAX } else { self.limit.unwrap_or(default) }
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct QueryOptions<'a> {
    pub(super) witnesses: WitnessOptions,
    pub(super) include_local: bool,
    /// Call-depth bound of the call-graph queries.
    pub(super) max_depth: Option<usize>,
    pub(super) hops: Option<usize>,
    pub(super) dep_direction: Option<&'static str>,
    pub(super) dep_effect: Option<&'static str>,
    pub(super) landmarks: &'a [String],
    pub(super) atlas: Option<&'a objects::Atlas>,
    /// Print structured query output instead of its text view.
    pub(super) json: bool,
    /// Expand full per-site details on `--function` / `--address` / `--symbol`.
    pub(super) verbose: bool,
    pub(super) stats_top_globals: Option<usize>,
    pub(super) call_paths: Option<(&'a str, &'a str)>,
    pub(super) image: Option<&'a crate::display::ImageReader<'a>>,
    pub(super) slot_probe: Option<&'a tables::ImageWordProbe<'a>>,
    pub(super) overlay: Option<&'a Overlay>,
    pub(super) trace: Option<&'a crate::trace::Trace>,
}

// Keep conditional modes with their prerequisites in both validation and diagnostics.
fn json_queries(selector_breakdown: bool) -> impl Iterator<Item = (&'static str, bool)> {
    ["--function", "--list-functions", "--address", "--symbol", "--find", "--explain-unknown",
        "--field-accesses", "--field-writers", "--field-deps", "--field-search", "--layout", "--touches", "--xrefs",
        "--refs-from", "--call-sites", "--global-struct", "--open-breakdown", "--indirect-sites", "--indirect-tables",
        "--table-entries", "--stats", "--top-globals", "--failures"].into_iter().map(|flag| (flag, true))
        .chain([("--who-touches", selector_breakdown)])
}

pub(super) fn supports_json(option: &str, witnesses: WitnessOptions) -> bool {
    json_queries(witnesses.selector_breakdown).any(|(flag, allowed)| flag == option && allowed)
}

pub(super) fn json_requirement() -> String {
    let mut message = String::from("--format json requires ");
    for (flag, unconditional) in json_queries(false) {
        if unconditional {
            message.push_str(flag);
            message.push_str(", ");
        } else {
            message.push_str("or ");
            message.push_str(flag);
            message.push_str(" with --selector-breakdown");
        }
    }
    message
}

pub(super) const WITNESS_QUERIES: &[&str] = &["--who-touches", "--global-struct", "--indirect-sites",
    "--indirect-tables", "--table-entries", "--transitive-effects", "--call-paths", "--open-breakdown", "--xrefs", "--failures"];

pub(super) fn supports_witness_limit(option: &str) -> bool {
    WITNESS_QUERIES.contains(&option)
}

pub(super) fn top_count(arg: Option<&str>) -> Result<usize, &'static str> {
    arg.map_or(Ok(20), str::parse).map_err(|_| "--top-globals expects a nonnegative decimal limit")
}

impl Index {
    pub fn query(&self, option: &str, arg: Option<&str>, out: impl Write) -> Result<(), String> {
        self.query_with_project(option, arg, out, None)
    }

    pub fn query_with_project(&self, option: &str, arg: Option<&str>, out: impl Write, project: Option<&Project>) -> Result<(), String> {
        self.query_with_options(option, arg, out, project, None, QueryOptions::default())
    }

    pub(super) fn query_with_options(
        &self,
        option: &str,
        arg: Option<&str>,
        mut out: impl Write,
        project: Option<&Project>,
        hardware: Option<HardwareNames<'_>>,
        options: QueryOptions<'_>,
    ) -> Result<(), String> {
        if let Some(project) = project {
            project.check_image(&self.header.semantic_contract.sha1, &self.header.semantic_contract.isa, &self.header.semantic_contract.abi)?;
            project.check_placement(self.header.semantic_contract.placement.load_base())?;
        }
        let mut names = self.query_names(project, hardware);
        names.sidecar = options.overlay;
        let required = || arg.filter(|s| !s.is_empty()).ok_or_else(|| format!("{option} requires a query argument"));
        if option == "--address" && let Some(overlay) = names.sidecar {
            let value = required()?;
            let literal = value.starts_with(|c: char| c.is_ascii_digit()).then(|| hex_address(value)).flatten();
            let selector = match literal {
                Some(raw) => Some(Selector::Address(self.reference_address(&names, raw)?)),
                None if value.contains("/ctx") && overlay::parse_pc(value).is_some()
                    || !self.matching_functions(&names, value, NameTier::Exact).is_empty() => None,
                None => self.resolve_global_point(&names, value)?,
            };
            if let Some(selector) = selector
                && let Some(note) = overlay.global(selector.start())
                && !self.presentation_symbols().any(|(_, pc)| pc.1 == selector.start())
                && !names.function_entries().any(|pc| pc.1 == selector.start())
                && !overlay.functions.keys().any(|key| overlay::parse_pc(key).is_some_and(|pc| pc.1 == selector.start()))
            {
                if options.json {
                    serde_json::to_writer(&mut out, &serde_json::json!({"address": selector.start(), "overlay_global": note}))
                        .map_err(|e| e.to_string())?;
                    return writeln!(out).map_err(|e| e.to_string());
                }
                writeln!(out, "Address {}", names.object_labels().address(selector.start())).map_err(|e| e.to_string())?;
                return names.write_overlay_global(selector.start(), &mut out).map_err(|e| e.to_string());
            }
        }
        let result = match option {
            "--field-deps" => {
                let (selectors,ordinals) = workspace::Selectors::build(self);
                let graph = dependencies::Graph::build(self, &ordinals);
                let row = |i: usize| &self.functions[ordinals[i]];
                let selector = required()?;
                let roots = graph.roots(self, &selectors, selector, options)?;
                return graph.expand(self, roots, options, row)?.render(row, selector, options, &mut out);
            }
            "--field-search" => {
                let offset = match options.witnesses.offset {
                    Some(offset) => offset,
                    None => service::query_offset(required()?)?,
                };
                let search = fields::SearchOptions {
                    offset,
                    width: options.witnesses.field_width,
                    direction: options.witnesses.direction,
                    evidence: options.witnesses.field_evidence,
                    limit: options.witnesses.result_limit,
                    result_offset: options.witnesses.result_offset.unwrap_or(0),
                };
                fields::render(self, &names, search, options.json, &mut out)
            }
            "--field-accesses" | "--layout" | "--touches" =>
                return objects::render(self, &names, option, required()?, options, &mut out),
            "--callers" | "--callees" => self.query_calls(&names, option, required()?, options.include_local, &mut out),
            "--who-touches" | "--global-struct" => {
                let value = required()?;
                if option == "--global-struct" && !value.starts_with("0x") && !value.starts_with("0X")
                    && let Some(def) = names.sidecar.and_then(|o| o.structs.get(value))
                {
                    if options.json {
                        crate::display::write_address_json(&mut out, &serde_json::json!({"query": "global-struct", "selector": value,
                            "overlay_structure": def})).map_err(|e| e.to_string())?;
                        return writeln!(out).map_err(|e| e.to_string());
                    }
                    return write_overlay_struct(out, value, def).map_err(|e| e.to_string());
                }
                let selector = self.select_global(&names, value)?;
                let layouts = globals::synthesize(self)?;
                let layout_query = option == "--global-struct";
                let query = WitnessQuery::new(selector, options.witnesses, layout_query, &layouts, &self.header.semantic_contract.memory_regions);
                let preview = if !query.range.is_empty() {
                    options.image.and_then(|image| image(selector.start(), query.preview_length()))
                } else { None };
                if options.json { query.render_selector_json(&names, &layouts, value, preview.as_ref(), &mut out) }
                else {
                    query.render(&names, &self.symbol_names(), &layouts, value, &mut out).and_then(|()| {
                        if let Some(preview) = preview { writeln!(out, "  {preview}")?; }
                        else if layout_query && options.image.is_some() {
                            writeln!(out, "  initial-image-bytes unavailable: selector starts outside the loaded image")?;
                        }
                        if layout_query { names.write_overlay_global(selector.start(), &mut out)?; }
                        if !layout_query && options.witnesses.direction == Direction::Any && options.witnesses.offset.is_none() {
                            // External import labels can have no storage in the image.
                            // Match their exact reference identity, never an unmapped
                            // size envelope and never as a physical access witness.
                            let references = if let Selector::Symbol(label @ Extent(_, 0)) = selector {
                                label.bytes()
                            } else { query.range };
                            self.render_address_witnesses(&names, references, options.witnesses.limit(), &mut out)?;
                        }
                        Ok(())
                    })
                }
            }
            "--xrefs" => self.xrefs(&names, required()?, options.json, options.witnesses, options.image, &mut out),
            "--refs-from" => self.refs_from(&names, required()?, options.json, options.witnesses.preview, options.image, &mut out),
            "--call-sites" => self.call_sites(&names, required()?, options.json, &mut out),
            "--stats" | "--top-globals" => {
                let mut report = serde_json::Value::Null;
                if options.json { report = serde_json::json!({}); }
                let count = if option == "--stats" {
                    if arg.is_some() { return Err("--stats takes no argument".into()); }
                    self.stats(&globals::census_layouts(self)?, options.json.then_some(&mut report), &mut out)
                        .map_err(|e| e.to_string())?;
                    options.stats_top_globals
                } else { Some(top_count(arg)?) };
                if let Some(count) = count {
                    let layouts = globals::synthesize(self)?;
                    top_globals(&names, &self.symbol_names(), &layouts, count, options.json.then_some(&mut report), &mut out)
                        .map_err(|e| e.to_string())?;
                }
                if options.json {
                    crate::display::write_address_json(&mut out, &report).map_err(|e| e.to_string())?;
                    writeln!(out)
                } else { Ok(()) }
            }
            "--unknown-causes" => {
                if arg.is_some() {
                    return Err("--unknown-causes takes no argument".into());
                }
                unknown::render(self, &names, &mut out)
            }
            "--open-breakdown" => {
                if arg.is_some() {
                    return Err("--open-breakdown takes no argument".into());
                }
                if options.witnesses.by_loss {
                    open_breakdown::by_loss::write(self, options.witnesses.cap(5), options.json, &mut out)
                } else { open_breakdown::write(self, options.witnesses.cap(5), options.json, &mut out) }
            }
            "--explain-unknown" => {
                let functions = names.callee_view();
                let target = self.select_function(&names, required()?, functions)?;
                let focus = functions.get(target).ok_or_else(|| format!("no indexed body for {target}"))?;
                unknown::explain(&names, focus, options.json, &mut out)
            }
            "--indirect-sites" => {
                let focus = arg.map(|s| self.select_function(&names, s, names.callee_view())).transpose()?;
                self.indirect_sites(&names, focus, options.witnesses, options.json, options.trace, &mut out)
            }
            "--indirect-tables" => {
                let selector = arg.map(|value| self.select_global(&names, value)).transpose()?;
                tables::write(self, &names, selector, options.witnesses.limit(), options.slot_probe, options.json, &mut out)
            }
            "--table-entries" => {
                let selector_text = required()?;
                let selector = self.select_global(&names, selector_text)?;
                tables::write_entries(self, &names, selector_text, selector, options.witnesses, options.json, &mut out)
            }
            "--transitive-effects" => {
                self.transitive_effects(&names, required()?, options.max_depth, options.witnesses.cap(12), &mut out)
            }
            "--call-paths" => {
                let ends = options.call_paths
                    .or_else(|| arg.filter(|s| !s.is_empty()).and_then(|s| s.split_once('\n')))
                    .ok_or("--call-paths requires FROM and TO")?;
                let depth = options.max_depth.unwrap_or(reach::CALL_PATH_DEPTH);
                self.call_paths(&names, ends, depth, options.witnesses.cap(5), &mut out)
            }
            "--find" => self.find(&names, required()?, options.json, &mut out),
            "--function" | "--address" | "--symbol" if options.json => self.function_json(&names, required()?, &mut out),
            "--function" | "--address" | "--symbol" => self.describe_function(&names, required()?, options.verbose, &mut out),
            "--list-functions" => {
                if arg.is_some() { return Err("--list-functions takes no argument".into()); }
                lookup::list_functions(&names, self.functions.iter().map(|f| (f.name.as_str(), f.entry)), options.json, &mut out)
            }
            "--failures" => {
                if arg.is_some() {
                    return Err("--failures takes no argument".into());
                }
                self.failures(&names, options.json, options.witnesses.cap(5), &mut out)
            }
            _ => return Err(format!("unknown index query {option}")),
        };
        result.map_err(|e| e.to_string())
    }

    pub(crate) fn query_names<'a>(&'a self, project: Option<&'a Project>, hardware: Option<HardwareNames<'a>>) -> Names<'a> {
        let model = register_model(&self.header);
        Names {
            contract: &self.header.semantic_contract,
            linked_tables: &self.linked_dispatch,
            stored: &self.annotations,
            overlay: project.map(|p| &p.annotations),
            sidecar: None,
            project,
            hardware,
            functions: &self.functions,
            lifter: model.map(|(lifter, _)| lifter),
            abi: model.map(|(_, abi)| abi),
            objects: &self.objects,
            labels: OnceCell::new(),
            exact_labels: OnceCell::new(),
            indexed: OnceCell::new(),
        }
    }

    pub(crate) fn select_entry_for_presentation(&self, value: &str, overlay: Option<&Overlay>) -> Result<Pc, String> {
        let mut names = self.query_names(None, None);
        names.sidecar = overlay;
        self.select_function(&names, value, names.callee_view())
    }

    fn aliases(&self) -> impl Iterator<Item = (&str, Pc)> {
        self.exports.iter().flat_map(|table| &table.symbols).filter_map(|s| s.name.as_deref().zip(s.entry))
            .chain(self.function_aliases.iter().map(|(name, pc)| (name.as_str(), *pc)))
    }

    /// Names available from the active snapshot, without applying a match tier.
    pub fn presentation_symbols(&self) -> impl Iterator<Item = (&str, Pc)> + '_ {
        self.functions.iter().map(|f| (f.name.as_str(), f.entry))
            .chain(self.annotations.functions.iter().map(|f| (f.name.as_str(), f.address)))
            .chain(self.aliases())
            .chain(self.objects.iter().filter_map(|o| o.import_entry().map(|pc| (o.name.as_str(), pc))))
    }

    fn matching_functions(&self, names: &Names<'_>, name: &str, tier: NameTier) -> BTreeSet<Pc> {
        self.matching_functions_inner(names, name, tier, true)
    }

    fn matching_functions_inner(&self, names: &Names<'_>, name: &str, tier: NameTier, include_overlay: bool) -> BTreeSet<Pc> {
        let scoped = matches!(tier, NameTier::Scoped).then(|| symbol::query_path(name)).flatten();
        let hit = |s: &str| match tier {
            NameTier::Exact => s == name,
            NameTier::Scoped => scoped.as_ref().is_some_and(|path| symbol::matches(s, path)),
            NameTier::Substring => s.contains(name),
        };
        names.callee_view().values().filter(|f| hit(&f.name)).map(|f| f.entry)
            .chain(names.function_entries().filter(|&pc| names.function(pc).is_some_and(hit)))
            .chain(include_overlay.then_some(names.sidecar).flatten().into_iter().flat_map(|o| &o.functions).filter_map(|(key, note)| {
                note.name.as_ref().map(|s| s.value.as_str()).is_some_and(hit).then(|| overlay::parse_pc(key)).flatten()
            }))
            .chain(self.aliases().filter_map(|(name, pc)| hit(name).then_some(pc)))
            .chain(self.objects.iter().filter_map(|o| hit(&o.name).then(|| o.import_entry()).flatten()))
            .collect()
    }

    fn select_function(&self, names: &Names<'_>, value: &str, functions: CalleeView<'_, '_>) -> Result<Pc, String> {
        let imports = || self.objects.iter().filter_map(|o| Some((o.import_entry()?, o.name.as_str())));
        let addresses = |addr| {
            functions.keys()
                .chain(self.functions.iter().flat_map(|f| f.joined().calls.iter().filter(|edge| is_call(edge) || is_indirect(edge)).map(|edge| edge.target)))
                .chain(self.functions.iter().flat_map(unsourced_calls).flat_map(|site| site.targets.iter().copied()))
                .chain(names.function_entries())
                .chain(names.sidecar.into_iter().flat_map(|o| o.functions.keys()).filter_map(|key| overlay::parse_pc(key)))
                .chain(self.aliases().map(|(_, pc)| pc))
                .chain(imports().map(|(pc, _)| pc))
                .filter(|pc| pc.1 == addr).collect()
        };
        let material = |pc| functions.contains_key(pc) || self.presentation_symbols().any(|(_, entry)| entry == pc)
            || names.function_entries().any(|entry| entry == pc) || names.sidecar.is_some_and(|o| o.function(pc).is_some());
        select_entry(self, value, |name, tier| self.matching_functions(names, name, tier), addresses, material, |pc| {
            FnName(names, functions.get(pc), pc).to_string()
        })
    }

    fn indirect_sites(&self, names: &Names<'_>, focus: Option<Pc>, opts: WitnessOptions,
        json: bool, trace: Option<&crate::trace::Trace>, out: &mut impl Write) -> io::Result<()> {
        let mut missing = 0usize;
        let mut matched = Vec::new();
        for f in self.functions.iter().filter(|f| focus.is_none_or(|pc| f.entry == pc)) {
            let Some(sites) = &f.joined().indirect_sites else { missing += 1; continue; };
            for site in sites.iter().filter(|s| {
                (!opts.open_only || s.completeness == crate::Completeness::Open)
                    && opts.slot.is_none_or(|want| s.evidence.slot.is_some_and(|slot| slot.offset == want))
                    && opts.vptr.is_none_or(|want| s.evidence.slot.is_some_and(|slot| slot.vptr == Some(want)))
            }) {
                matched.push((f, site));
            }
        }
        matched.sort_unstable_by_key(|&(f, s)| {
            (
                f.entry,
                s.block,
                s.source,
                s.kind,
                s.origin,
                s.location,
                s.completeness,
                s.evidence.slot.map(|x| (x.offset, x.vptr)),
                s.reason,
                s.targets.len(),
            )
        });
        let total_sites = matched.len();
        let limit = if json { Some(opts.result_limit.unwrap_or(50)) } else { opts.result_limit };
        let result_offset = opts.result_offset.unwrap_or(0);
        let page = if result_offset >= total_sites {
            &[][..]
        } else {
            let tail = &matched[result_offset..];
            let end = limit.map_or(tail.len(), |cap| tail.len().min(cap));
            &tail[..end]
        };
        let next_offset = {
            let end = result_offset.saturating_add(page.len());
            (limit != Some(0) && end < total_sites).then_some(end)
        };
        let omitted_sites = total_sites.saturating_sub(page.len());
        let more_rows = result_offset.saturating_add(page.len()) < total_sites;
        if json {
            let witness_cap = opts.limit();
            #[derive(serde::Serialize)]
            struct TargetSupport {
                target: Pc,
                statically_supported: bool,
            }
            #[derive(serde::Serialize)]
            struct ObservedEdge {
                provenance: &'static str,
                dst: u64,
                #[serde(skip_serializing_if = "Option::is_none")]
                dst_context: Option<u32>,
                hits: u64,
                #[serde(skip_serializing_if = "Option::is_none")]
                vptr: Option<u64>,
            }
            #[derive(serde::Serialize)]
            struct SiteRow<'a> {
                owner: Pc,
                owner_name: &'a str,
                #[serde(skip_serializing_if = "Option::is_none")]
                block: Option<u32>,
                #[serde(skip_serializing_if = "Option::is_none")]
                source: Option<Pc>,
                kind: SiteKind,
                origin: crate::SiteOrigin,
                completeness: Completeness,
                target_count: usize,
                targets: Vec<Pc>,
                #[serde(skip_serializing_if = "Vec::is_empty")]
                target_support: Vec<TargetSupport>,
                #[serde(skip_serializing_if = "Option::is_none")]
                derivation_kind: Option<&'static str>,
                #[serde(skip_serializing_if = "Option::is_none")]
                boot_memory: Option<crate::BootMemory>,
                #[serde(skip_serializing_if = "crate::is_zero")]
                omitted_targets: usize,
                #[serde(skip_serializing_if = "Option::is_none")]
                location: Option<u64>,
                #[serde(skip_serializing_if = "Option::is_none")]
                reason: Option<crate::IndirectReason>,
                #[serde(skip_serializing_if = "Option::is_none")]
                slot: Option<crate::DispatchSlot>,
                #[serde(skip_serializing_if = "Option::is_none")]
                parameter_table: Option<&'a crate::ParameterTable>,
                #[serde(skip_serializing_if = "crate::CodePtrConditions::is_empty")]
                conditions: crate::CodePtrConditions,
                #[serde(skip_serializing_if = "Option::is_none")]
                linked_table: Option<u64>,
                #[serde(skip_serializing_if = "slice_is_empty")]
                linked_exports: &'a [crate::LinkedStamp],
                #[serde(skip_serializing_if = "Option::is_none")]
                installed: Option<&'a crate::InstalledLoad>,
                #[serde(skip_serializing_if = "slice_is_empty")]
                secondary_rtti: &'a [crate::SecondaryRttiWitness],
                #[serde(skip_serializing_if = "Vec::is_empty")]
                observed: Vec<ObservedEdge>,
                #[serde(skip_serializing_if = "crate::is_zero")]
                omitted_observed: usize,
                writers_retained: usize,
                writers: Vec<&'a crate::FieldWriter>,
                #[serde(skip_serializing_if = "crate::is_zero")]
                omitted_writers: usize,
                full_writer_inventory: bool,
                evidence_truncated: bool,
            }
            #[derive(serde::Serialize)]
            struct Report<'a> {
                query: &'static str,
                total_sites: usize,
                result_offset: usize,
                #[serde(skip_serializing_if = "Option::is_none")]
                limit: Option<usize>,
                #[serde(skip_serializing_if = "Option::is_none")]
                next_offset: Option<usize>,
                omitted_sites: usize,
                truncated_presentation: bool,
                missing_functions: usize,
                #[serde(skip_serializing_if = "Option::is_none")]
                slot_filter: Option<i64>,
                #[serde(skip_serializing_if = "Option::is_none")]
                vptr_filter: Option<i64>,
                open_only: bool,
                sites: Vec<SiteRow<'a>>,
            }
            fn slice_is_empty<T>(s: &&[T]) -> bool {
                s.is_empty()
            }
            let sites: Vec<_> = page.iter().map(|&(f, site)| {
                let siblings = f.joined().indirect_sites.as_deref().unwrap_or(&[]);
                let targets: Vec<_> = site.targets.iter().copied().take(witness_cap).collect();
                let target_support = targets.iter().copied().map(|target| TargetSupport {
                    target,
                    statically_supported: site.statically_supports(target, f.joined().calls.iter(), siblings.iter()),
                }).collect();
                let omitted_targets = site.targets.len().saturating_sub(targets.len());
                let (observed, omitted_observed) = if let (Some(trace), Some(at)) = (trace, site.source) {
                    let mut iter = trace.edges_at(at, f.entry).filter(|(edge, _)| edge.kind.matches(site.kind));
                    let items: Vec<_> = iter.by_ref().take(witness_cap).map(|(edge, count)| {
                        let dst = trace.code(edge.dst, edge.dst_context);
                        ObservedEdge {
                            provenance: crate::trace::PROVENANCE,
                            dst: dst.0,
                            dst_context: dst.1,
                            hits: *count,
                            vptr: edge.vptr,
                        }
                    }).collect();
                    (items, iter.count())
                } else {
                    (Vec::new(), 0)
                };
                let writers: Vec<_> = site.evidence.writers.iter().take(witness_cap).collect();
                let omitted_writers = site.evidence.writers.len().saturating_sub(writers.len());
                let full_writer_inventory = site.evidence.full_writer_inventory();
                let evidence_truncated = !full_writer_inventory;
                SiteRow {
                    owner: f.entry,
                    owner_name: &f.name,
                    block: site.block,
                    source: site.source,
                    kind: site.kind,
                    origin: site.origin,
                    completeness: site.completeness,
                    target_count: site.targets.len(),
                    targets,
                    target_support,
                    derivation_kind: site.evidence.derivation.as_ref().map(|d| match d {
                        crate::TargetDerivation::All => "all",
                        crate::TargetDerivation::FoldedCall => "folded_call",
                        crate::TargetDerivation::Subset(_) => "subset",
                    }),
                    boot_memory: site.evidence.boot_memory,
                    omitted_targets,
                    location: site.location,
                    reason: site.reason,
                    slot: site.evidence.slot,
                    parameter_table: site.evidence.parameter_table.as_ref(),
                    conditions: site.evidence.conditions,
                    linked_table: site.evidence.linked_table,
                    linked_exports: &site.evidence.linked_exports,
                    installed: site.evidence.installed.as_deref(),
                    secondary_rtti: &site.evidence.secondary_rtti,
                    observed,
                    omitted_observed,
                    writers_retained: site.evidence.writers.len(),
                    writers,
                    omitted_writers,
                    full_writer_inventory,
                    evidence_truncated,
                }
            }).collect();
            let nested_omitted = sites.iter().any(|s| s.omitted_targets != 0 || s.omitted_writers != 0 || s.omitted_observed != 0);
            let report = Report {
                query: "indirect-sites",
                total_sites,
                result_offset,
                limit,
                next_offset,
                omitted_sites,
                truncated_presentation: more_rows || nested_omitted,
                missing_functions: missing,
                slot_filter: opts.slot,
                vptr_filter: opts.vptr,
                open_only: opts.open_only,
                sites,
            };
            crate::display::write_address_json(out, &report)?;
            return writeln!(out);
        }
        for &(f, site) in page {
            {
                write!(out, "{} ", FnName(names, Some(f), f.entry))?;
                if let Some(block) = site.block { write!(out, "bb{block} ")?; }
                write!(out, "{} {:?} {:?} {:?} targets={}",
                    site.source.map_or_else(|| "no_pc".to_owned(), |pc|pc.to_string()), site.kind, site.origin, site.completeness, site.targets.len())?;
                let linked: BTreeSet<_> = crate::display::linked_targets(site, &f.joined().calls, names.linked_tables).collect();
                if let Some(base) = site.location { write!(out, " from {}", names.address(base, linked_location(site, base)))?; }
                if !site.evidence.conditions.is_empty() { write!(out, " {}", site.evidence.conditions)?; }
                if let Some(table) = &site.evidence.parameter_table {
                    write!(out, " parameter-table {} offset={:+} stride={:+}B", names.register(table.register), table.offset, table.stride)?;
                    if let Some((word, outer_offset)) = table.sign_extended_sum {
                        write!(out, " signed-bv{word} sum, outer-offset={outer_offset:+}")?;
                    }
                }
                if let Some(slot) = &site.evidence.slot { write!(out, " {slot}")?; }
                if let Some(load) = &site.evidence.installed {
                    match &load.evidence {
                        crate::InstalledMode::LiveEpoch { crossings } => {
                            write!(out, " installed-return {} bb{} vptr-load=bb{}:{} crossings=[",
                                load.binding, load.call, load.load.0, load.load.1)?;
                            for (i, step) in crossings.iter().enumerate() {
                                if i != 0 { write!(out, ", ")?; }
                                match *step {
                                    crate::LiveCall::Import { block, target } =>
                                        write!(out, "import bb{block} -> {target}")?,
                                    crate::LiveCall::Virtual { block, table, slot, target } => {
                                        let placed = !site.evidence.linked_exports.is_empty();
                                        write!(out, "virtual bb{block} table={} slot={} -> {}",
                                            names.address(table, placed), Offset(slot.into()), names.pc(target, placed))?;
                                    }
                                }
                            }
                            write!(out, "]")?;
                        }
                        crate::InstalledMode::CapturedTarget { slot_load, transfer, crossings, .. } => {
                            write!(out, " captured-target {} bb{} vptr-load=bb{}:{} slot-load=bb{}:{} transfer=bb{transfer} crossings=[",
                                load.binding, load.call, load.load.0, load.load.1, slot_load.0, slot_load.1)?;
                            for (i, step) in crossings.iter().enumerate() {
                                if i != 0 { write!(out, ", ")?; }
                                match *step {
                                    crate::CapturedCrossing::Direct { block, target } =>
                                        write!(out, "direct bb{block} -> {target}")?,
                                    crate::CapturedCrossing::LinkedImport { block, target, entry } =>
                                        write!(out, "linked-import bb{block} -> {target} ({entry})")?,
                                }
                            }
                            write!(out, "]")?;
                        }
                    }
                }
                if let (Some(table), [target]) = (site.evidence.linked_table, site.targets.as_slice()) {
                    write!(out, " linked table {} target {}", names.address(table, true), names.pc(*target, true))?;
                }
                if let Some(reason) = &site.reason { write!(out, " reason={reason}")?; }
                for &target in site.targets.iter().take(opts.limit()) {
                    write!(out, " {}", names.pc(target, linked.contains(&target)))?;
                }
                writeln!(out)?;
                if let (Some(trace), Some(at)) = (trace, site.source) {
                    let mut observed = trace.edges_at(at, f.entry).filter(|(edge, _)| edge.kind.matches(site.kind));
                    for (edge, count) in observed.by_ref().take(opts.limit()) {
                        let dst = trace.code(edge.dst, edge.dst_context);
                        write!(out, "  Observed ({}) -> {:#x}", crate::trace::PROVENANCE, dst.0)?;
                        if let Some(ctx) = dst.1 { write!(out,"/ctx{ctx}")?; }
                        write!(out," hit {count}×")?;
                        if let Some(vptr) = edge.vptr { write!(out, " vptr={vptr:#x}")?; }
                        writeln!(out)?;
                    }
                    let omitted = observed.count();
                    if omitted > 0 { writeln!(out, "  {omitted} more observed witnesses")?; }
                }
                for writer in site.evidence.writers.iter().take(opts.limit()) {
                    let writer_name = FnName(names, names.callee_view().get(writer.function), writer.function);
                    let at = writer.source.map_or_else(|| "no_pc".to_owned(), |pc| pc.to_string());
                    // A slot witness's store put the table's address in an object; the
                    // candidate was read from the slot, not written there.
                    if let Some(slot) = &site.evidence.slot {
                        let placed = linked_location(site, writer.base);
                        let Some(table) = slot.table(writer.base) else {
                            writeln!(out, "  invalid table placement for slot {:#x}", writer.base)?;
                            continue;
                        };
                        write!(out, "  slot candidate {} from table {} stored by {writer_name} bb{}.{} at {at}; read at slot {}",
                            names.pc(writer.target, linked.contains(&writer.target)), names.address(table, placed),
                            writer.block, writer.instruction, names.address(writer.base, placed))?;
                    } else if site.writer_uses_shape_offset() {
                        write!(out, "  store candidate {} by {writer_name} bb{}.{} at {at} writing shape field {:+#x}",
                            writer.target, writer.block, writer.instruction, writer.base as i64)?;
                    } else {
                        write!(out, "  store candidate {} by {writer_name} bb{}.{} at {at} writing {}",
                            writer.target, writer.block, writer.instruction, names.address(writer.base, false))?;
                        if writer.stride != 0 { write!(out, " stride={}B", writer.stride)?; }
                        if let Some(reg) = writer.parameter { write!(out, " from caller-supplied {}", names.register(reg))?; }
                    }
                    if !writer.conditions.is_empty() { write!(out, " {}", writer.conditions)?; }
                    writeln!(out)?;
                }
                if site.evidence.writers.len() > opts.limit() || !site.evidence.full_writer_inventory() {
                    write!(out, "  writer witnesses shown: {} of {} retained",
                        site.evidence.writers.len().min(opts.limit()), site.evidence.writers.len())?;
                    site.evidence.write_limits(out)?;
                    writeln!(out)?;
                }
                for w in &site.evidence.secondary_rtti {
                    writeln!(out, "  secondary-rtti primary={} secondary={} disp={:+} ctor={} -> {} [additive, non-excluding]",
                        names.address(w.primary_table, false), names.address(w.secondary_table, false),
                        w.displacement, w.constructor, w.target)?;
                }
            }
        }
        if omitted_sites != 0 {
            writeln!(out, "... {omitted_sites} indirect site(s) omitted (total={total_sites}; adjust --limit / --result-offset)")?;
        }
        if missing != 0 { writeln!(out, "site inventory unavailable for {missing} functions (failed analysis or older snapshot)")?; }
        Ok(())
    }

    fn query_calls(&self, names: &Names<'_>, option: &str, value: &str, include_local: bool, out: &mut impl Write) -> io::Result<()> {
        let functions = names.callee_view();
        let target = self.select_function(names, value, functions).map_err(io::Error::other)?;
        let label = |pc| {
            let name = functions.get(pc).map(|f| f.name.as_str());
            names.target(name, pc, name.is_none() && names.linked_entry(pc))
        };
        let focus = functions.get(target);
        if option == "--callers" {
            writeln!(out, "Callers of {}", label(target))?;
            let mut found = false;
            for function in functions.values() {
                let mut edges: Vec<_> = function.joined().calls.iter().filter(|e| e.target == target && is_call(e)).collect();
                edges.sort_unstable();
                for edge in edges {
                    found = true;
                    write!(out, "  {} via {} at {} continuation-reads={}{}{}", label(function.entry), edge_label(edge), edge.source, Reads(names, &edge.reads),
                        if edge_declared(function, edge) { DECLARED_MARK } else { "" },
                        if edge_proved_receipt(function, edge) { PROVED_RECEIPT_MARK } else { "" })?;
                    writeln!(out, "{}", names.site_label(function.entry, Some(edge.source)))?;
                }
            }
            let mut indirect: Vec<_> = functions.values()
                .flat_map(|function| function.joined().calls.iter().filter(|e| e.target == target && is_indirect(e)).map(move |e| (function, e)))
                .collect();
            indirect.sort_unstable_by_key(|&(caller, edge)| (proved_indirect(edge), caller.entry, edge.source));
            found |= !indirect.is_empty();
            for (caller, edge) in indirect {
                write!(out, "  {} via {}", label(caller.entry), edge_label(edge))?;
                write_conditional_edge_abi(caller, edge, out)?;
                if let Some(base) = edge.location {
                    write!(out, " from {}", names.address(base, edge.kind == EdgeKind::IndirectLinked))?;
                }
                writeln!(out, " at {}{}{}{}", edge.source, if edge_declared(caller, edge) { DECLARED_MARK } else { "" },
                    if edge_proved_receipt(caller, edge) { PROVED_RECEIPT_MARK } else { "" },
                    names.site_label(caller.entry, Some(edge.source)))?;
            }
            for function in functions.values() {
                for site in unsourced_calls(function).filter(|site| site.targets.contains(&target)) {
                    found = true;
                    write!(out, "  {} via {}", label(function.entry), UnsourcedCall(site))?;
                    write_unsourced_call_location(out, names, site)?;
                }
            }
            if !found {
                writeln!(out, "  no recorded callers")?;
            }
            if let Some(focus) = focus {
                if focus.joined().unknown_callers {
                    writeln!(out, "  unknown callers possible (open world)")?;
                }
                if !focus.joined().caller_dead.is_empty() {
                    let scope = if focus.joined().unknown_callers { "among known callers only" } else { "among recorded callers" };
                    let declared = if focus.joined().declared_callers { "; observed in rows resting on a declared body" } else { "" };
                    let receipt = if focus.joined().proved_receipt_callers { "; observed in proved-receipt rows" } else { "" };
                    writeln!(out, "  caller-dead outputs ({scope}{declared}{receipt}): {}", RegisterList(names, &focus.joined().caller_dead))?;
                }
            } else {
                writeln!(out, "  no indexed body; caller information incomplete")?;
            }
            let unresolved = self.functions.iter().filter(|f| f.machine().local_unresolved || f.machine().effects.unknown_call || f.machine().effects.unresolved_indirect || f.failure().is_some()).count();
            if unresolved != 0 {
                writeln!(out, "  {unresolved} functions have unresolved transfers, unknown calls or unavailable bodies; incoming list is not exhaustive")?;
            }
        } else {
            writeln!(out, "Callees of {}", label(target))?;
            let Some(focus) = focus else {
                return writeln!(out, "  no indexed body; outgoing transfers unknown");
            };
            let mut edges: Vec<_> = focus.joined().calls.iter().filter(|edge| include_local || is_call(edge) || is_indirect(edge)).collect();
            let unsourced = unsourced_calls(focus);
            if edges.is_empty() && unsourced.clone().next().is_none() {
                let kind = if include_local { "transfers" } else { "calls" };
                writeln!(out, "  no recorded {kind}")?;
            }
            let hidden = focus.joined().calls.len() - edges.len();
            if hidden != 0 {
                let plural = if hidden == 1 { "" } else { "s" };
                writeln!(out, "  {hidden} non-call transfer{plural} omitted (use --include-local)")?;
            }
            edges.sort_unstable();
            for edge in edges {
                let call = is_call(edge) || is_indirect(edge);
                let category = if call { "" } else { " (not a call)" };
                write!(out, "{}", edge_label(edge))?;
                write_conditional_edge_abi(focus, edge, out)?;
                let name = functions.get(edge.target).map(|f| f.name.as_str());
                write!(out, "{category} -> {} at {}", names.target(name, edge.target, edge.kind == EdgeKind::IndirectLinked), edge.source)?;
                if call {
                    write!(out, " continuation-reads={}", Reads(names, &edge.reads))?;
                    if edge_declared(focus, edge) { write!(out, "{DECLARED_MARK}")?; }
                    if edge_proved_receipt(focus, edge) { write!(out, "{PROVED_RECEIPT_MARK}")?; }
                }
                writeln!(out, "{}", names.site_label(focus.entry, Some(edge.source)))?;
            }
            for site in unsourced {
                let linked: BTreeSet<_> = crate::display::linked_targets(site, &[], names.linked_tables).collect();
                for &target in &site.targets {
                    let name = functions.get(target).map(|f| f.name.as_str());
                    write!(out, "  {} -> {}", UnsourcedCall(site), names.target(name, target, linked.contains(&target)))?;
                    write_unsourced_call_location(out, names, site)?;
                }
            }
            if focus.machine().local_unresolved {
                writeln!(out, "  unresolved local transfers; outgoing list is not exhaustive")?;
            } else if focus.machine().effects.unknown_call {
                writeln!(out, "  transitive callees have unknown calls or unavailable bodies")?;
            } else if focus.machine().effects.unresolved_indirect {
                writeln!(out, "  transitive callees have unresolved transfers")?;
            }
            if focus.local().machine_returns != 0 {
                write!(out, "  machine returns: {}", focus.local().machine_returns)?;
                for site in &focus.local().machine_return_sites {
                    write!(out, " {site}")?;
                }
                writeln!(out)?;
            }
            for diagnostic in focus.diagnostics() {
                write!(out, "  ")?;
                lookup::write_diagnostic(out, names, focus, diagnostic)?;
            }
            if let Some(failure) = focus.failure() {
                writeln!(out, "  unavailable body: {failure}")?;
            }
        }
        Ok(())
    }

    fn symbol_names(&self) -> Symbols<'_> {
        self.objects.iter().fold(BTreeMap::new(), |mut names, object| {
            names.entry(Extent(object.base, object.size)).or_default()
                .insert((object.name.as_str(), object.provenance.map_or("image", crate::ObjectProvenance::label)));
            names
        })
    }

    fn select_global(&self, names: &Names<'_>, value: &str) -> Result<Selector, String> {
        if let Some((lo, hi)) = value.split_once("..") {
            let (inclusive, hi) = hi.strip_prefix('=').map_or((false, hi), |hi| (true, hi));
            let start = self.select_global_point(names, lo)?.start();
            let last = self.select_global_point(names, hi)?;
            let end = if inclusive { last.bytes(&self.header.semantic_contract.memory_regions).end } else { u128::from(last.start()) };
            if u128::from(start) >= end {
                return Err("empty or inverted query range".into());
            }
            return Ok(Selector::Range(start, end));
        }
        self.select_global_point(names, value)
    }

    fn select_global_point(&self, names: &Names<'_>, value: &str) -> Result<Selector, String> {
        self.resolve_global_point(names, value)?.ok_or_else(|| format!("unknown global name or address {value:?}"))
    }

    fn resolve_global_point(&self, names: &Names<'_>, value: &str) -> Result<Option<Selector>, String> {
        if let Some(named) = self.resolve_named_global(names, value)? { return Ok(Some(named)); }
        hex_address(value).map(|raw| self.reference_address(names, raw).map(Selector::Address)).transpose()
    }

    fn ambiguous_data_literal(&self, raw: u64) -> Option<arch_common::MachineTarget> {
        let target = self.header.target()?;
        target.profile().pointer_layout().is_ambiguous_sign_extended_literal(raw).then_some(target)
    }

    pub(crate) fn needs_data_evidence(&self, selector: &str) -> bool {
        let value = selector.strip_prefix("global:").unwrap_or(selector);
        hex_address(value).and_then(|raw| self.ambiguous_data_literal(raw)).is_some()
    }

    fn reference_address(&self, names: &Names<'_>, raw: u64) -> Result<u64, String> {
        // An archived address can be a native arithmetic result, including
        // bytes outside the ABI pointer domain. Only interpret a guest
        // literal when no material evidence gives the raw spelling meaning.
        let Some(target) = self.ambiguous_data_literal(raw) else { return Ok(raw) };
        if self.known_reference_address(names, raw) { return Ok(raw); }
        crate::GuestDataAddr::resolve_target(target, raw).map(crate::GuestDataAddr::get)
    }

    fn resolve_named_global(&self, names: &Names<'_>, value: &str) -> Result<Option<Selector>, String> {
        let mut objects: Vec<_> = self.objects.iter().filter(|o| o.name == value).collect();
        if objects.is_empty() && let Some(path) = symbol::query_path(value) {
            objects.extend(self.objects.iter().filter(|o| symbol::matches(&o.name, &path)));
        }
        let mut matches: BTreeSet<_> = objects.iter().map(|o| Selector::Symbol(Extent(o.base, o.size))).collect();
        for (base, kind) in names.object_coordinates(value) {
            if names.object(base, kind) == Some(value) || names.structure(base, kind) == Some(value) {
                let mut extents = self.objects.iter().filter(|o| o.base == base && kind == ObjectKind::Global).map(|o| Extent(o.base, o.size));
                let first = extents.next();
                matches.insert(if let Some(first) = first && extents.all(|next| next == first) {
                    Selector::Symbol(first)
                } else {
                    Selector::Human(base, kind)
                });
            }
        }
        for (key, note) in names.sidecar.into_iter().flat_map(|overlay| &overlay.globals) {
            if note.name_str() != Some(value) { continue; }
            if let Some(base) = overlay::parse_address(key)
                && !matches.iter().any(|selector| selector.start() == base)
            {
                if let Some(object) = self.objects.iter().find(|object| object.base == base) {
                    matches.insert(Selector::Symbol(Extent(base, object.size)));
                } else {
                    matches.insert(Selector::Address(base));
                }
            }
        }
        if let Some((base, size)) = names.hardware.and_then(|map| (map.resolve_register)(value)) {
            let extent = Extent(base, size);
            if !matches.contains(&Selector::Symbol(extent)) {
                matches.insert(Selector::Hardware(extent));
            }
        }
        if matches.len() == 1 {
            return Ok(matches.pop_first());
        }
        if !matches.is_empty() {
            let mut candidates: BTreeSet<_> = objects.iter().map(|o| format!("{} at {:#x}", o.name, o.base)).collect();
            if candidates.is_empty() { candidates.extend(matches.iter().map(ToString::to_string)); }
            return Err(format!("ambiguous global {value:?}: {} (use a numeric address)", candidates.into_iter().collect::<Vec<_>>().join(", ")));
        }
        Ok(None)
    }

    pub(crate) fn stats_summary(&self) -> Result<StatsSummary, String> {
        Ok(StatsSummary::compute(self, &globals::census_layouts(self)?))
    }

    fn stats(&self, layouts: &[Layout<'_>], json: Option<&mut serde_json::Value>, out: &mut impl Write) -> io::Result<()> {
        let summary = StatsSummary::compute(self, layouts);
        if let Some(report) = json {
            *report = summary.render_json(&self.header);
            return Ok(());
        }
        summary.render_text(&self.header, out)
    }

}

fn hex_address(value: &str) -> Option<u64> {
    let digits = value.strip_prefix("0x").or_else(|| value.strip_prefix("0X")).unwrap_or(value);
    u64::from_str_radix(digits, 16).ok()
}

#[derive(Clone, Copy)]
enum NameTier { Exact, Scoped, Substring }

fn select_entry(
    index: &Index,
    value: &str,
    by_name: impl Fn(&str, NameTier) -> BTreeSet<Pc>,
    by_address: impl Fn(u64) -> BTreeSet<Pc>,
    material: impl Fn(Pc) -> bool,
    label: impl Fn(Pc) -> String,
) -> Result<Pc, String> {
    let header = &index.header;
    let named = |name| {
        let exact = by_name(name, NameTier::Exact);
        if exact.is_empty() { by_name(name, NameTier::Scoped) } else { exact }
    };
    let (qualifier, coordinate) = value.rsplit_once('@').map_or((None, value), |(name, coord)| (Some(name), coord));
    // A bare @N suffix can be part of a decorated name. Explicit @0x...
    // and /ctx coordinates always retain their qualification semantics.
    let decorated = qualifier.is_some() && !crate::overlay::PcSelector::explicit_coordinate(coordinate);
    let exact_name = if decorated { by_name(value, NameTier::Exact) } else { BTreeSet::new() };
    let shaped = if exact_name.is_empty() { crate::overlay::PcSelector::function(value)? } else { None };
    let literal = shaped.is_some() || value.starts_with(|c: char| c.is_ascii_digit());
    let exact = if !exact_name.is_empty() || literal { exact_name } else { named(value) };
    let matches = if !exact.is_empty() {
        exact
    } else if let Some(selector) = shaped.or_else(|| crate::overlay::PcSelector::parse(coordinate)) {
        let target = header.target();
        let normalized = match target {
            Some(target) if header.semantic_contract.placement != crate::ImagePlacement::Unmapped =>
                crate::GuestSite::resolve_target(target, selector)?.selector(),
            // Abstract snapshots may deliberately index non-machine contexts,
            // and unsupported target identities never invent machine normalization.
            Some(target) => selector.instruction(target.profile().isa().as_str())?,
            None => selector,
        };
        let context = normalized.context;
        let qualified = qualifier.map(named);
        let matches_at = |addr| {
            let mut available = by_address(addr);
            available.retain(|pc| context.is_none_or(|context| pc.0 == context)
                && qualified.as_ref().is_none_or(|names| names.contains(pc)));
            available
        };
        // A short sign-extended address can also be a literal indexed identity.
        if target.is_some_and(|t| t.profile().pointer_layout().is_sign_extended_word())
            && normalized.pc != selector.pc
        {
            let raw = matches_at(selector.pc);
            if raw.is_empty() { matches_at(normalized.pc) } else if raw.iter().copied().any(&material) { raw } else {
                // A candidate-only target must not hide a material identity.
                // Exact calls can have no corresponding name or body.
                let canonical = matches_at(normalized.pc);
                let called = |set: &BTreeSet<Pc>| index.functions.iter().any(|f| references::exact_call(f, |pc| set.contains(&pc)));
                if canonical.is_empty() || called(&raw) { raw }
                else if canonical.iter().copied().any(material) || called(&canonical) { canonical }
                else { raw }
            }
        } else { matches_at(normalized.pc) }
    } else {
        by_name(value, NameTier::Substring)
    };
    match matches.len() {
        0 => Err(format!("no indexed function or target matching {value:?}")),
        1 => Ok(*matches.first().expect("single function match")),
        _ => Err(format!("ambiguous function {value:?}: {} (use a name@PC/context or PC/context)",
            matches.into_iter().map(label).collect::<Vec<_>>().join(", "))),
    }
}

// Both archive admission and in-memory replay must select lifters through
// the single target-owned authority in `arch-common`.
fn target_lifter(target: arch_common::MachineTarget) -> &'static dyn Lifter {
    match target.profile().isa() {
        arch_common::Isa::Gba => &arch_gba::Gba,
        arch_common::Isa::MipsO32 => &arch_mips::Vr4300,
        arch_common::Isa::X86_64 => &arch_x86::X86,
    }
}

pub(super) fn abi_lifter(abi: &Abi<'_>) -> Option<&'static dyn Lifter> {
    arch_common::MachineTarget::for_abi(abi).map(target_lifter)
}

/// The register names and ABI of the image an index was built for.
pub(super) fn register_model(header: &Header) -> Option<(&'static dyn Lifter, &'static Abi<'static>)> {
    contract_model(&header.semantic_contract)
}

pub(super) fn contract_model(contract: &crate::SemanticContract) -> Option<(&'static dyn Lifter, &'static Abi<'static>)> {
    let target = arch_common::MachineTarget::from_identity(&contract.isa, &contract.abi)?;
    Some((target_lifter(target), target.abi()))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum RegisterSelector {
    Id(u16),
    Name(String),
}

/// Split a trailing `:REG` selector without breaking C++ `::` separators or `/ctxN`.
pub(super) fn split_register_suffix(value: &str) -> (&str, Option<&str>) {
    let Some(pos) = value.rfind(':') else { return (value, None) };
    if pos == 0 || value.as_bytes().get(pos - 1) == Some(&b':') {
        return (value, None);
    }
    let suffix = &value[pos + 1..];
    if suffix.is_empty() {
        return (value, None);
    }
    ( &value[..pos], Some(suffix) )
}

fn find_register_by_name(index: &Index, name: &str) -> Option<u16> {
    let (lifter, _) = register_model(&index.header)?;
    (0..256u16).find(|&id| {
        lifter.register(RegId(id)).is_some_and(|desc| desc.name.eq_ignore_ascii_case(name))
    })
}

fn is_numeric_reg_token(token: &str) -> bool {
    token.strip_prefix('r').is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
}

pub(super) fn parse_register_subject<'a>(index: &Index, value: &'a str) -> Result<(&'a str, Option<RegisterSelector>), String> {
    if value.starts_with("global:") {
        return Ok((value, None));
    }
    let (head, Some(suffix)) = split_register_suffix(value) else {
        return Ok((value, None));
    };
    if matches!(head, "fn" | "global") {
        return Ok((value, None));
    }
    if is_numeric_reg_token(suffix) {
        let id = suffix[1..].parse::<u16>().map_err(|_| "invalid parameter register")?;
        return Ok((head, Some(RegisterSelector::Id(id))));
    }
    if find_register_by_name(index, suffix).is_some() {
        return Ok((head, Some(RegisterSelector::Name(suffix.to_owned()))));
    }
    if head.starts_with("fn:") || head.contains("/ctx") || head.starts_with("0x") || head.starts_with("0X") {
        return Err(format!(
            "unknown register selector {suffix:?} on {head:?}; expected :rN or an architectural register name (e.g. :rcx, :rdi, :a0, :r0)"
        ));
    }
    Ok((value, None))
}

fn has_explicit_at_qualifier(value: &str) -> bool {
    value.rsplit_once('@').is_some_and(|(_, coord)| crate::overlay::PcSelector::explicit_coordinate(coord))
}

impl Index {
    fn select_function_exact_first(&self, names: &Names<'_>, value: &str) -> Result<Pc, String> {
        if !has_explicit_at_qualifier(value) {
            let include_overlay = !crate::overlay::PcSelector::explicit_coordinate(value);
            let exact = self.matching_functions_inner(names, value, NameTier::Exact, include_overlay);
            if exact.len() == 1 { return Ok(*exact.first().expect("unique match")); }
            if !exact.is_empty() { return Err(format!("ambiguous function {value:?}: qualify with @PC/context")); }
        }
        self.select_function(names, value, names.callee_view())
    }
}

fn resolve_register_selector(
    index: &Index,
    names: &Names<'_>,
    entry: Pc,
    selector: RegisterSelector,
    available: Option<&[u16]>,
) -> Result<u16, String> {
    let format_inputs = |inputs: &[u16]| {
        if inputs.is_empty() {
            return "none".to_owned();
        }
        inputs
            .iter()
            .map(|&id| {
                let arch = names.register(id).to_string();
                let r = format!("r{id}");
                if arch == r { r } else { format!("{r} ({arch})") }
            })
            .collect::<Vec<_>>()
            .join(", ")
    };
    let (id, label) = match selector {
        RegisterSelector::Id(id) => (id, format!("r{id}")),
        RegisterSelector::Name(name) => match find_register_by_name(index, &name) {
            Some(id) => (id, format!("{name:?} (r{id})")),
            None => {
                let hint = available.map_or_else(String::new, |inputs| format!("; available inputs: {}", format_inputs(inputs)));
                return Err(format!("Unknown input register {name:?} at {entry}{hint}"));
            }
        },
    };
    if let Some(inputs) = available && !inputs.contains(&id) {
        return Err(format!(
            "Unknown input register {label} at {entry}; available inputs: {}",
            format_inputs(inputs)
        ));
    }
    Ok(id)
}

struct RegisterList<'a, 'b>(&'a Names<'b>, &'a [u16]);

impl fmt::Display for RegisterList<'_, '_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str("[")?;
        for (i, &id) in self.1.iter().enumerate() {
            if i != 0 { out.write_str(", ")?; }
            write!(out, "{}", self.0.register(id))?;
        }
        out.write_str("]")
    }
}

struct Reads<'a, 'b>(&'a Names<'b>, &'a Option<Vec<u16>>);

impl fmt::Display for Reads<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.1 {
            Some(reads) => write!(f, "{}", RegisterList(self.0, reads)),
            None => f.write_str("unknown"),
        }
    }
}

fn is_call(edge: &CallEdge) -> bool {
    edge.kind.is_call()
}

/// Code-pointer evidence for an indirect call (`whole::codeptr`), never a proved direct call.
fn is_indirect(edge: &CallEdge) -> bool {
    edge.kind.indirect_confidence().is_some()
}

/// V5 retains call evidence without a machine PC in the site inventory only.
/// Sourced calls continue to use their existing edges, including legacy snapshots.
fn unsourced_calls(function: &PublishedSummary) -> impl Iterator<Item = &IndirectRecord> + Clone {
    function.joined().indirect_sites.iter().flatten().filter(|site| {
        site.source.is_none() && !site.targets.is_empty()
            && matches!(site.kind, SiteKind::ComputedCall | SiteKind::TrampolineCall)
    })
}

struct UnsourcedCall<'a>(&'a IndirectRecord);

impl fmt::Display for UnsourcedCall<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let site = self.0;
        write!(out, "{:?} {:?} {:?}", site.kind, site.origin, site.completeness)?;
        if site.evidence.conditions.abi() {
            out.write_str(" ABI-conditional")?;
        }
        if site.evidence.conditions.declared_body {
            out.write_str(" declared-contract")?;
        }
        if site.evidence.conditions.proved_receipt {
            out.write_str(" proved-receipt")?;
        }
        if site.evidence.conditions.linked_library {
            out.write_str(" linked-library")?;
        }
        if site.evidence.conditions.initial_data_section {
            out.write_str(" initial_data_section_not_exhaustive (candidate from writable initial data section)")?;
        }
        if site.evidence.conditions.observed_vptr_stability { write!(out," {}",crate::InstalledLoad::PREMISE)?; }
        if site.evidence.installed.as_deref().is_some_and(crate::InstalledLoad::is_captured) {
            write!(out, " {}", crate::InstalledLoad::CAPTURED_PREMISE)?;
        }
        Ok(())
    }
}

/// A site may combine a linked dispatch with ordinary host candidates.
fn linked_location(site: &IndirectRecord, location: u64) -> bool {
    let evidence = &site.evidence;
    evidence.linked_table.into_iter().chain(evidence.linked_exports.iter().map(|e| e.stamp.table))
        .any(|table| location == table || evidence.slot.is_some_and(|s| s.table(location) == Some(table)))
}

fn write_unsourced_call_location(out: &mut impl Write, names: &Names<'_>, site: &IndirectRecord) -> io::Result<()> {
    if let Some(base) = site.location {
        write!(out, " from {}", names.address(base, linked_location(site, base)))?;
    }
    write!(out, " at no_pc")?;
    if let Some(block) = site.block {
        write!(out, " bb{block}")?;
    }
    writeln!(out, " continuation-reads=unknown")
}

/// Whether an indirect edge belongs to a complete target set (sorted first).
fn proved_indirect(edge: &CallEdge) -> std::cmp::Reverse<bool> {
    std::cmp::Reverse(edge.kind.exhaustive())
}

fn edge_kind_label(kind: EdgeKind) -> &'static str {
    match kind {
        EdgeKind::Direct => "direct (proved)",
        EdgeKind::DirectExternal => "direct external (proved target, unavailable body)",
        EdgeKind::StaticLocal => "static local transfer",
        EdgeKind::StaticCall => "static computed call candidate (value analysis or read-only table; may overapproximate)",
        EdgeKind::SatLocal => "SAT local transfer",
        EdgeKind::ResolverLocal => "resolver local transfer",
        EdgeKind::HumanCall => "human:call (hint, not proved)",
        EdgeKind::HumanBranch => "human:branch (hint, not proved)",
        EdgeKind::HumanEntry => "human:entry (hint, not proved)",
        EdgeKind::TraceCall => "trace:call (observed, not exhaustive)",
        EdgeKind::TraceBranch => "trace:branch (observed, not exhaustive)",
        EdgeKind::TraceEntry => "trace:entry (observed, not exhaustive)",
        EdgeKind::TraceReturn => "trace:return (observed return witness)",
        EdgeKind::TraceProjectCall => "trace:project_call (project-reported observation, not proved)",
        EdgeKind::TraceProjectEntry => "trace:project_entry (project-reported observation, not proved)",
        EdgeKind::TraceProjectBranch => "trace:project_branch (project-reported observation, not proved)",
        EdgeKind::IndirectAbi => "indirect:abi_candidate (corroborated under ABI assumptions, not proved)",
        EdgeKind::IndirectConstant => "indirect:constant (proved: constant code pointer)",
        EdgeKind::IndirectTable => "indirect:table (proved: every entry the bounded index selects in a read-only table)",
        EdgeKind::IndirectTableRun => "indirect:table_run (corroborated: read-only table entries, target set incomplete)",
        EdgeKind::IndirectField => "indirect:field (corroborated: code pointers stored to the loaded location)",
        EdgeKind::IndirectInitialData => "indirect:initial_data (corroborated: initial bytes of writable data section, not exhaustive)",
        EdgeKind::IndirectLinked => "indirect:linked_library (linked-library corroboration, target set incomplete)",
        EdgeKind::IndirectParam => "indirect:param (corroborated: code pointers known callers pass)",
    }
}

fn edge_label(edge: &CallEdge) -> &'static str {
    edge_kind_label(edge.kind)
}

fn write_conditional_edge_abi(owner: &PublishedSummary, edge: &CallEdge, out: &mut impl Write) -> io::Result<()> {
    let abi = edge_abi(owner, edge);
    if abi.abi() { write!(out, " [{abi}]")?; }
    Ok(())
}

fn edge_abi(owner: &PublishedSummary, edge: &CallEdge) -> crate::CodePtrConditions {
    let mut abi = crate::CodePtrConditions::default();
    if !matches!(edge.kind, EdgeKind::IndirectAbi | EdgeKind::IndirectLinked | EdgeKind::IndirectInitialData) { return abi; }
    for site in edge_sites(owner, edge) {
        abi.stack_frame |= site.evidence.conditions.stack_frame;
        abi.open_call_preservation |= site.evidence.conditions.open_call_preservation;
        abi.observed_vptr_stability |= site.evidence.conditions.observed_vptr_stability;
    }
    abi
}

pub(super) fn edge_sites<'a>(owner: &'a PublishedSummary, edge: &'a CallEdge) -> impl Iterator<Item = &'a IndirectRecord> {
    owner.joined().indirect_sites.iter().flatten().filter(|site| {
        let c = site.evidence.conditions;
        (edge.kind != EdgeKind::IndirectLinked || c.linked_library)
            && (edge.kind != EdgeKind::IndirectInitialData || c.initial_data_section)
            && site.source == Some(edge.source) && site.targets.binary_search(&edge.target).is_ok()
    })
}

pub(crate) struct Names<'a> {
    contract: &'a crate::SemanticContract,
    linked_tables: &'a [crate::DispatchTable],
    // Project annotations are distinct from the versioned presentation sidecar.
    stored: &'a Annotations,
    overlay: Option<&'a Annotations>,
    sidecar: Option<&'a Overlay>,
    project: Option<&'a Project>,
    hardware: Option<HardwareNames<'a>>,
    functions: &'a [PublishedSummary],
    lifter: Option<&'static dyn Lifter>,
    /// The ABI of the image, when the header names one this build knows.
    abi: Option<&'static Abi<'static>>,
    objects: &'a [ObjectName],
    labels: OnceCell<ObjectLabels<&'a [ObjectName]>>,
    exact_labels: OnceCell<BTreeMap<u64, &'a str>>,
    indexed: OnceCell<BTreeMap<Pc, &'a PublishedSummary>>,
}

impl<'a> Names<'a> {
    // Accept validated dispatch slots and surviving linked edges alike.
    fn linked_entry(&self, pc: Pc) -> bool {
        self.contract.library_for(pc.1).is_some()
            && (self.linked_tables.iter().any(|table| table.targets.contains(&pc))
                || self.functions.iter().any(|f| f.joined().calls.iter().any(|e| e.kind == EdgeKind::IndirectLinked && e.target == pc)))
    }

    fn pc(&self, pc: Pc, linked: bool) -> impl fmt::Display + '_ {
        crate::display::pc(linked.then_some(self.contract), pc)
    }

    /// Keep synthetic selectors in JSON identifiers, but not in transfer prose.
    fn target<'b>(&'b self, indexed: Option<&'b str>, pc: Pc, linked: bool) -> impl fmt::Display + 'b {
        fmt::from_fn(move |out| {
            if linked && let Some(link) = crate::display::linked_address(self.contract, pc.1) {
                write!(out, "{}", link.pc(pc.0))
            } else { write!(out, "{}", FunctionLabel(self, indexed, pc)) }
        })
    }

    fn address(&self, address: u64, linked: bool) -> impl fmt::Display + '_ {
        fmt::from_fn(move |out| {
            if linked && let Some(link) = crate::display::linked_address(self.contract, address) {
                write!(out, "{link}")
            } else { write!(out, "{}", self.object_labels().address(address)) }
        })
    }

    fn object_labels(&self) -> &ObjectLabels<&'a [ObjectName]> {
        self.labels.get_or_init(|| ObjectLabels::new(self.objects))
    }

    fn object_at(&self, address: u64) -> impl fmt::Display + '_ {
        fmt::from_fn(move |out| {
            write!(out, "{}", self.object_labels().address(address))?;
            if let Some(note) = self.sidecar.and_then(|o| o.global(address)) && let Some(name) = &note.name {
                write!(out, " {} [overlay:{}]", name.value, name.provenance)?;
            }
            Ok(())
        })
    }

    fn site_note(&self, entry: Pc, source: Option<Pc>) -> Option<&'a SiteNote> {
        self.sidecar?.site(entry, source?)
    }

    fn site_label(&self, entry: Pc, source: Option<Pc>) -> impl fmt::Display + '_ {
        fmt::from_fn(move |out| {
            if let Some(note) = self.site_note(entry, source) {
                if let Some(comment) = &note.comment {
                    write!(out, " [overlay:{}] {:?}", comment.provenance, comment.value)?;
                }
                if let Some(provenance) = note.evaluated_provenance
                    && note.comment.as_ref().is_none_or(|c| c.provenance != provenance)
                {
                    write!(out, " [overlay:{provenance}]")?;
                }
                if let Some(text) = &note.decoded_string { write!(out, " decoded={text:?}")?; }
                if let Some(text) = &note.decoded_utf16le { write!(out, " utf16le={text:?}")?; }
                if let Some(bytes) = &note.evaluated_bytes_hex { write!(out, " bytes={bytes}")?; }
            }
            Ok(())
        })
    }

    fn overlay_global(&self, addr: u64) -> Option<OverlayGlobal<'_>> {
        let overlay = self.sidecar?;
        let note = overlay.global(addr)?;
        let structure = note.type_hint_str().and_then(|hint| {
            let name = hint.strip_prefix("struct ").unwrap_or(hint);
            Some((name, overlay.structs.get(name)?))
        });
        Some(OverlayGlobal { note, structure })
    }

    fn write_overlay_global(&self, addr: u64, out: &mut impl Write) -> io::Result<()> {
        let Some(OverlayGlobal { note, structure }) = self.overlay_global(addr) else { return Ok(()); };
        write!(out, "  global {addr:#x}")?;
        if let Some(name) = &note.name { write!(out, " {} [overlay:{}]", name.value, name.provenance)?; }
        if let Some(hint) = &note.type_hint { write!(out, " : {} [overlay:{}]", hint.value, hint.provenance)?; }
        if let Some(comment) = &note.comment { write!(out, " {:?} [overlay:{}]", comment.value, comment.provenance)?; }
        writeln!(out)?;
        if let Some((name, def)) = structure { write_overlay_struct(out, name, def)?; }
        Ok(())
    }

    fn register(&self, id: u16) -> impl fmt::Display + use<> {
        let name = self.lifter.and_then(|lifter| lifter.register(RegId(id))).map(|reg| reg.name);
        fmt::from_fn(move |out| match name {
            Some(name) => out.write_str(name),
            None => write!(out, "r{id}"),
        })
    }

    fn indexed_functions(&self) -> &BTreeMap<Pc, &'a PublishedSummary> {
        self.indexed.get_or_init(|| self.functions.iter().map(|f| (f.entry, f)).collect())
    }

    pub(crate) fn callee_view(&self) -> CalleeView<'_, 'a> {
        CalleeView::new(self.indexed_functions())
    }

    fn function(&self, entry: Pc) -> Option<&'a str> {
        self.project.and_then(|p| p.function_name(entry.into()))
            .or_else(|| self.stored.function_entry_name(entry))
    }

    /// The name of a zero-size image label at exactly `address` (an import).
    /// Only a target without a row or human name is looked up.
    fn label_at(&self, address: u64) -> Option<&'a str> {
        self.exact_labels.get_or_init(|| {
            let mut labels = BTreeMap::new();
            for object in self.objects.iter().filter(|o| o.size == 0) {
                labels.entry(object.base).or_insert(object.name.as_str());
            }
            labels
        }).get(&address).copied()
    }

    fn function_entries(&self) -> impl Iterator<Item = Pc> + '_ {
        self.overlay.into_iter().chain([self.stored]).flat_map(|a| a.functions.iter().map(|entry| entry.address))
            .chain(self.project.into_iter().flat_map(|p| p.entries.keys().copied().map(Pc::from)))
    }

    fn object(&self, base: u64, kind: ObjectKind) -> Option<&'a str> {
        self.overlay.and_then(|a| a.object_name(base, kind)).or_else(|| self.stored.object_name(base, kind))
    }

    fn structure(&self, base: u64, kind: ObjectKind) -> Option<&'a str> {
        self.overlay.and_then(|a| a.struct_name(base, kind)).or_else(|| self.stored.struct_name(base, kind))
    }

    fn object_coordinates<'b>(&'b self, name: &'b str) -> impl Iterator<Item = (u64, ObjectKind)> + 'b {
        self.overlay.into_iter().chain([self.stored]).flat_map(move |a| {
            a.objects.iter().filter(move |obj| obj.name == name).map(|obj| (obj.base, obj.kind))
                .chain(a.structs.iter().filter(move |item| item.name == name).map(|item| (item.base, item.kind)))
        })
    }

    fn fields(&self, base: u64, kind: ObjectKind) -> impl Iterator<Item = &'a FieldAnnotation> + '_ {
        self.overlay.into_iter().flat_map(move |a| a.fields_at(base, kind)).chain(self.stored.fields_at(base, kind).filter(move |field| {
            self.overlay.is_none_or(|a| !a.fields_at(base, kind).any(|new| new.offset == field.offset))
        }))
    }
}

struct FnName<'a, 'b>(&'a Names<'b>, Option<&'a PublishedSummary>, Pc);

impl fmt::Display for FnName<'_, '_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        FunctionLabel(self.0, self.1.map(|f| f.name.as_str()), self.2).fmt(out)
    }
}

struct FunctionLabel<'a, 'b>(&'a Names<'b>, Option<&'a str>, Pc);

struct OverlayGlobal<'a> {
    note: &'a crate::overlay::GlobalNote,
    structure: Option<(&'a str, &'a crate::overlay::StructDef)>,
}

fn write_overlay_struct(mut out: impl Write, name: &str, def: &crate::overlay::StructDef) -> io::Result<()> {
    write!(out, "  struct {name}")?;
    if let Some(size) = &def.size { write!(out, " ({} bytes) [overlay:{}]", size.value, size.provenance)?; }
    writeln!(out)?;
    for field in &def.fields {
        write!(out, "    {} bv{} {} [overlay:{}]", Offset(i128::from(field.offset)), field.width, field.name, field.provenance)?;
        if let Some(hint) = &field.type_hint { write!(out, " : {hint}")?; }
        if let Some(comment) = &field.comment { write!(out, " {comment:?}")?; }
        writeln!(out)?;
    }
    Ok(())
}

impl fmt::Display for FunctionLabel<'_, '_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(note) = self.0.sidecar.and_then(|o| o.function(self.2))
            && let Some(name) = &note.name
        {
            write!(out, "{}@{} [overlay:{}] (", name.value, self.2, name.provenance)?;
            self.write_indexed(out)?;
            return out.write_str(")");
        }
        self.write_indexed(out)
    }
}

impl FunctionLabel<'_, '_> {
    fn write_indexed(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(human) = self.0.function(self.2) {
            write!(out, "{human}@{} [human]", self.2)?;
            if let Some(name) = self.1 && name != human && !name.is_empty() {
                write!(out, " (indexed name {name})")?;
            }
            Ok(())
        } else if let Some(name) = self.1.filter(|name| !name.is_empty()) {
            write!(out, "{name}@{}", self.2)
        } else if let Some(label) = self.0.label_at(self.2.1) {
            write!(out, "{label}@{}", self.2)
        } else {
            write!(out, "{}", self.2)
        }
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Selector {
    Address(u64),
    Range(u64,u128),
    Symbol(Extent),
    Hardware(Extent),
    Human(u64, ObjectKind),
}

impl fmt::Display for Selector {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Address(base) => write!(out, "{base:#x}"),
            Self::Range(lo, hi) => write!(out, "{}", HexRange(u128::from(*lo), *hi)),
            Self::Symbol(Extent(base, 0)) => write!(out, "{base:#x} (label only)"),
            Self::Symbol(extent) => write!(out, "{:#}", bytes(extent.bytes())),
            Self::Hardware(extent) => write!(out, "{:#} [hardware]", bytes(extent.bytes())),
            Self::Human(base, ObjectKind::Global) => write!(out, "{base:#x} [human global]"),
            Self::Human(base, ObjectKind::Cell) => write!(out, "{base:#x} [human pointer-cell]"),
        }
    }
}

impl Selector {
    fn start(self) -> u64 {
        match self {
            Self::Range(base, _) | Self::Address(base) | Self::Human(base, _)
            | Self::Hardware(Extent(base, _)) | Self::Symbol(Extent(base, _)) => base,
        }
    }

    fn bytes(self, regions: &[crate::GlobalRegion]) -> Range<u128> {
        match self {
            Self::Symbol(extent) => extent.clipped(regions).map_or_else(|| {
                let start = u128::from(extent.0);
                start..start
            }, Extent::bytes),
            Self::Hardware(extent) => extent.bytes(),
            Self::Range(start, end) => u128::from(start)..end,
            Self::Address(base) | Self::Human(base, _) => Extent(base, 0).bytes(),
        }
    }

    fn selects_layout(self, layout: &Layout<'_>, range: &Range<u128>) -> bool {
        match self {
            Self::Address(_) => layout.coordinate_matches(range),
            Self::Symbol(extent) => layout.identity == Some(extent)
                || (layout.extent.is_none() || extent.1 == 0) && layout.coordinate_matches(range),
            Self::Human(base, kind) => (layout.base == base || layout.anchors.contains(&base)) && kind == layout_kind(layout),
            Self::Range(..) | Self::Hardware(_) => false,
        }
    }
}

fn bytes(range: Range<u128>) -> HexRange {
    HexRange(range.start, range.end)
}

fn layout_kind(layout: &Layout<'_>) -> ObjectKind {
    if layout.cell.is_some() { ObjectKind::Cell } else { ObjectKind::Global }
}

type Symbols<'a> = BTreeMap<Extent, BTreeSet<(&'a str, &'static str)>>;

fn layout_title(
    names: &Names<'_>,
    symbols: &Symbols<'_>,
    layout: &Layout<'_>,
    label_direct_spans: bool,
    out: &mut impl Write,
) -> io::Result<()> {
    if let Some(cell) = layout.cell {
        match layout.cell_coverage {
            globals::Coverage::Mapped => (),
            globals::Coverage::Partial => write!(out, "partially mapped ")?,
            globals::Coverage::Unmapped => write!(out, "unmapped ")?,
        }
        write!(out, "pointer-cell {:#x} bv{}; storage {:#} (pointee address unknown", cell.0, cell.1, bytes(cell.storage()))?;
        if cell.1 != cell.2 { write!(out, "; address arithmetic bv{}", cell.2)?; }
        write!(out, ")")?;
        write_hardware(names, cell.0, cell.1, out)?;
    } else {
        write!(out, "global {:#x}", layout.base)?;
    }
    if let Some(extent) = layout.extent {
        if let Some(aliases) = layout.identity.and_then(|key| symbols.get(&key)) {
            for (alias, origin) in aliases {
                write!(out, " {alias} [{origin}]")?;
            }
        }
        if extent.1 != 0 {
            write!(out, " object-bytes={:#}", bytes(extent.bytes()))?;
        }
    }
    if label_direct_spans && names.hardware.is_some() && layout.cell.is_none() {
        if layout.direct_bytes.is_empty()
            && let Some(label) = hardware_label(names, layout.base, 8)
        {
            write!(out, " {label} [hardware; zero-index coordinate]")?;
        }
        // The label API uses a u16 bit width. Split only if an observed merged
        // span is too wide to express in one lookup.
        for span in &layout.direct_bytes {
            let mut start = span.start;
            while start < span.end {
                let len = (span.end - start).min(u128::from(u16::MAX / 8));
                write_hardware(names, start as u64, len as u16 * 8, out)?;
                start += len;
            }
        }
    }
    let kind = layout_kind(layout);
    for &base in &layout.anchors {
        if let Some(label) = names.object(base, kind) {
            write!(out, " {label}@{base:#x} [human object]")?;
        }
        if let Some(label) = names.structure(base, kind) {
            write!(out, " {label}@{base:#x} [human struct]")?;
        }
    }
    writeln!(out)
}

fn hardware_label(names: &Names<'_>, address: u64, bits: u16) -> Option<String> {
    let map = names.hardware?;
    (map.label)(address, Width::new(bits)?)
}

fn write_hardware(names: &Names<'_>, address: u64, bits: u16, out: &mut impl Write) -> io::Result<()> {
    if let Some(label) = hardware_label(names, address, bits) {
        write!(out, " {label} [hardware]")?;
    }
    Ok(())
}

/// Suffix of a witness in a row that rests on a declared body.
const DECLARED_MARK: &str = " [declared-contract: rests on a function body the project declares]";
const PROVED_RECEIPT_MARK: &str = " [proved-receipt: uses a receipt proved against the lifted code]";

/// Whether what a call edge of `owner` says rests on a declared body: the
/// row does, or the indirect site that produced the candidate says so.
fn edge_declared(owner: &PublishedSummary, edge: &CallEdge) -> bool {
    owner.machine().declared || (is_indirect(edge) && owner.joined().indirect_sites.iter().flatten().any(|site| site.source == Some(edge.source)
        && site.evidence.conditions.declared_body && site.targets.contains(&edge.target)))
}

fn edge_proved_receipt(owner: &PublishedSummary, edge: &CallEdge) -> bool {
    owner.local().proved_receipt || (is_indirect(edge) && owner.joined().indirect_sites.iter().flatten().any(|site| site.source == Some(edge.source)
        && site.evidence.conditions.proved_receipt && site.targets.contains(&edge.target)))
}

fn site_line(names: &Names<'_>, site: &Observation<'_>, certainty: &str, out: &mut impl Write) -> io::Result<()> {
    let a = site.access;
    let function = site.function;
    write!(out, "    {} bv{} {}", if a.write { 'W' } else { 'R' }, a.width, certainty)?;
    match site.coordinate {
        Coordinate::Cell(cell) => write!(out, " at pointee(loaded from {:#x}){}", cell.0, Offset(i128::from(a.offset)))?,
        Coordinate::Direct { start } => write!(out, " at {start:#x} bytes={:#}", bytes(site.bytes().expect("direct bytes")))?,
        Coordinate::Table { zero, .. } => write!(out, " at {:#x}{} (zero-index {zero:#x})", a.base, Offset(i128::from(a.offset)))?,
    }
    if a.stride != 0 {
        write!(out, "{:+}*i [{}; bv{}; {} index", a.stride, Arithmetic(a.arithmetic), a.address_bits,
            a.index_kind.map_or("unknown kind", crate::AccessIndexKind::as_str))?;
        if let Some((lo, hi)) = a.bounds {
            write!(out, " [{lo}..{hi}]")?;
        } else {
            write!(out, " bounds unknown")?;
        }
        if let Some(p) = site.progression() {
            write!(out, "; possible byte envelope {:#} (not every byte necessarily accessed)", bytes(p.envelope()))?;
        } else if !a.cell && a.bounds.is_some() {
            write!(out, "; no single linear byte envelope")?;
        }
        write!(out, "]")?;
    }
    let caller = FnName(names, Some(function), function.entry);
    if let Some(delegated) = site.via_call {
        let functions = names.callee_view();
        let label = |pc| FnName(names, functions.get(pc), pc);
        write!(out, " via_call caller={caller} callee={}", label(delegated.callee))?;
        write!(out, " (caller block {}; call witness={})", delegated.block, Source(a.source))?;
        let (block, op) = delegated.leaf_site;
        write!(out, " leaf={} (block {block}, op {op}; leaf witness={})", label(delegated.leaf), Source(delegated.leaf_source))?;
        // The caller's row may have taken the callee's operations from a summary under that contract.
        writeln!(out, "{}{}{}", if function.machine().effects.guarded { " [guarded-effects: under the private-stack value contract]" } else { "" },
            if function.machine().declared { DECLARED_MARK } else { "" }, if function.local().proved_receipt { PROVED_RECEIPT_MARK } else { "" })
    } else {
        let placed = match a.places {
            0 => String::new(),
            1 => " [placed by the effect analysis]".into(),
            n => format!(" [placed by the effect analysis: one of {n} places, may touch]"),
        };
        // Only the marked local access rests on a callee out-write reload.
        writeln!(out, " in {caller} witness={}{placed}{}{}{}", Source(a.source),
            if a.guarded { " [guarded-effects: under the private-stack value contract]" } else { "" },
            if function.machine().declared { DECLARED_MARK } else { "" }, if function.local().proved_receipt { PROVED_RECEIPT_MARK } else { "" })
    }
}

struct Source(Option<Pc>);

impl fmt::Display for Source {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Some(source) => write!(out, "{source}"),
            None => out.write_str("unavailable"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Group {
    Direct,
    Pointee,
    Strided,
}

impl Group {
    fn title(self) -> &'static str {
        match self {
            Self::Direct => "Direct byte observations",
            Self::Pointee => "Pointer cells and pointee observations (offsets from the loaded pointer, not from cell storage)",
            Self::Strided => "Strided observations (possible overlap does not prove a touch)",
        }
    }

    fn of(layout: &Layout<'_>, field: Field) -> Self {
        if layout.cell.is_some() { Self::Pointee }
        else if field.stride == 0 { Self::Direct }
        else { Self::Strided }
    }

    fn accepts_layout(self, layout: &Layout<'_>) -> bool {
        match self {
            Self::Direct => layout.cell.is_none() && (layout.fields.is_empty() || !layout.direct_bytes.is_empty()),
            Self::Pointee => layout.cell.is_some(),
            Self::Strided => layout.cell.is_none() && (layout.fields.first_key_value().is_some_and(|(f, _)| f.stride < 0)
                || layout.fields.last_key_value().is_some_and(|(f, _)| f.stride > 0)),
        }
    }

    fn primary(layout: &Layout<'_>) -> Self {
        if layout.cell.is_some() { Self::Pointee }
        else if layout.fields.is_empty() || !layout.direct_bytes.is_empty() { Self::Direct }
        else { Self::Strided }
    }
}

#[derive(Clone, Copy)]
enum Evidence {
    Direct,
    AssociatedDirect,
    Pointee,
    StridedField,
    PossibleOverlap,
    UnknownRelation,
}

impl Evidence {
    fn label(self) -> &'static str {
        match self {
            Self::Direct => "observed direct access",
            Self::AssociatedDirect => "observed direct access (layout association)",
            Self::Pointee => "observed pointee access (not a touch of the cell's bytes)",
            Self::StridedField => "observed strided field (layout coordinate, not a byte claim)",
            Self::PossibleOverlap => "possible strided access",
            Self::UnknownRelation => "anchored strided observation (address relation unknown)",
        }
    }

    fn shown(self, options: WitnessOptions) -> bool {
        options.include_possible || !matches!(self, Self::PossibleOverlap | Self::UnknownRelation)
    }
}

#[derive(Default)]
struct Counts {
    reads: usize,
    writes: usize,
}

impl Counts {
    fn add(&mut self, write: bool) {
        if write { self.writes += 1; } else { self.reads += 1; }
    }

    fn total(&self) -> usize {
        self.reads + self.writes
    }
}

struct WitnessQuery {
    selector: Selector,
    range: Range<u128>,
    options: WitnessOptions,
    layout_query: bool,
}

impl WitnessQuery {
    fn new(selector: Selector, options: WitnessOptions, layout_query: bool, layouts: &[Layout<'_>], regions: &[crate::GlobalRegion]) -> Self {
        let mut range = selector.bytes(regions);
        if let Selector::Human(base, ObjectKind::Cell) = selector {
            // A pointer-cell name describes storage, not a one-byte absolute
            // pointee. Recover the storage span only from actual cell layouts.
            for cell in layouts.iter().filter_map(|layout| layout.cell).filter(|cell| cell.0 == base) {
                range.end = range.end.max(cell.storage().end);
            }
        }
        Self { selector, range, options, layout_query }
    }

    fn structural(&self, layout: &Layout<'_>) -> bool {
        (self.layout_query || self.options.offset.is_some() || matches!(self.selector, Selector::Human(..) | Selector::Symbol(_)))
            && self.selector.selects_layout(layout, &self.range)
    }

    fn includes_field(&self, layout: &Layout<'_>, field: Field) -> bool {
        self.options.offset.is_none_or(|offset| field_offset(layout, field, self.selector.start()) == offset)
    }

    fn preview_length(&self) -> usize {
        match self.selector {
            Selector::Symbol(Extent(_, size)) if size != 0 => (self.range.end - self.range.start).min(64) as usize,
            Selector::Range(lo, hi) => (hi - u128::from(lo)).min(64) as usize,
            Selector::Address(_) | Selector::Symbol(_) | Selector::Hardware(_) | Selector::Human(..) => 64,
        }
    }

    fn render_selector_json(&self, names: &Names<'_>, layouts: &[Layout<'_>], value: &str,
        preview: Option<&crate::display::ImagePreview>, out: &mut impl Write) -> io::Result<()> {
        let fields = layouts.iter().flat_map(|layout| {
            let structural = self.structural(layout);
            layout.fields.iter().filter_map(move |(&field, sites)| {
                if !self.includes_field(layout, field) { return None; }
                let sites = sites.iter().filter(|site| self.classify(site, structural).is_some_and(|evidence| evidence.shown(self.options)));
                let hints = if self.layout_query { sites.clone().filter_map(|site| site.access.type_hint).collect() } else { BTreeSet::new() };
                let evidence = self.options.selector_breakdown.then(|| selector_evidence::Breakdown::new(names, sites.clone()));
                let show = if self.layout_query { sites.clone().next().is_some() }
                    else { evidence.as_ref().is_some_and(|evidence| !evidence.is_empty()) };
                show.then_some(selector_evidence::FieldBreakdown {
                    layout_base: layout.base, pointer_cell: layout.cell.is_some(),
                    unmapped_cell: layout.cell_coverage == globals::Coverage::Unmapped,
                    partially_mapped_cell: layout.cell_coverage == globals::Coverage::Partial,
                    offset: self.options.offset.unwrap_or(field.offset), width: field.width,
                    stride: field.stride, table: field.table, hints, evidence,
                })
            })
        }).collect();
        if self.layout_query && let Some(OverlayGlobal { note, structure }) = names.overlay_global(self.selector.start()) {
            #[derive(serde::Serialize)]
            struct Report<'a, 'b> {
                query: &'static str,
                selector: &'a str,
                scope: &'static str,
                fields: Vec<selector_evidence::FieldBreakdown<'b>>,
                #[serde(rename = "initial-image-bytes", skip_serializing_if = "Option::is_none")]
                preview: Option<&'a crate::display::ImagePreview>,
                overlay_global: &'a crate::overlay::GlobalNote,
                #[serde(skip_serializing_if = "Option::is_none")]
                overlay_structure: Option<(&'a str, &'a crate::overlay::StructDef)>,
            }
            crate::display::write_address_json(out, &Report { query: "global-struct", selector: value,
                scope: "Observed constant-selector evidence (known direct callers; unpaired by site; not exhaustive)",
                fields, preview, overlay_global: note, overlay_structure: structure })?;
            return writeln!(out);
        }
        selector_evidence::render_json(self.layout_query, value, fields, preview, out)
    }

    fn classify(&self, site: &Observation<'_>, structural: bool) -> Option<Evidence> {
        if self.range.is_empty() || !self.options.direction.accepts(site.access.write) {
            return None;
        }
        match site.coordinate {
            Coordinate::Direct { .. } => {
                let layout_fields = structural && (self.layout_query
                    || self.options.offset.is_some() && matches!(self.selector, Selector::Address(_) | Selector::Human(_, ObjectKind::Global)));
                if layout_fields || globals::intersects(&site.bytes().expect("direct bytes"), &self.range) {
                    Some(Evidence::Direct)
                } else if structural && matches!(self.selector, Selector::Human(_, ObjectKind::Global)) {
                    Some(Evidence::AssociatedDirect)
                } else {
                    None
                }
            }
            Coordinate::Cell(cell) => {
                let same_cell = match self.selector {
                    Selector::Human(base, ObjectKind::Cell) => cell.0 == base,
                    Selector::Human(_, ObjectKind::Global) => false,
                    Selector::Address(_) | Selector::Range(..) | Selector::Symbol(_) | Selector::Hardware(_) =>
                        globals::intersects(&cell.storage(), &self.range),
                };
                same_cell.then_some(Evidence::Pointee)
            }
            Coordinate::Table { zero, table, .. } => {
                let anchored = self.range.contains(&u128::from(zero)) || self.range.contains(&u128::from(table));
                if self.layout_query && (structural || anchored && matches!(self.selector, Selector::Address(_))) {
                    return Some(Evidence::StridedField);
                }
                match site.progression() {
                    Some(p) if p.intersects(&self.range) => Some(Evidence::PossibleOverlap),
                    None if anchored || structural && matches!(self.selector, Selector::Human(..) | Selector::Symbol(_)) => Some(Evidence::UnknownRelation),
                    _ => None,
                }
            }
        }
    }

    fn render(
        &self, names: &Names<'_>, symbols: &Symbols<'_>, layouts: &[Layout<'_>], value: &str, out: &mut impl Write,
    ) -> io::Result<()> {
        let title = if self.layout_query { "Global layouts" } else { "Access witnesses" };
        write!(out, "{title} for {}", self.selector)?;
        if matches!(self.selector, Selector::Hardware(_) | Selector::Range(..)) {
            write!(out, " ({value})")?;
        }
        if matches!(self.selector, Selector::Address(_) | Selector::Range(..))
            && let Ok(bits) = u16::try_from((self.range.end - self.range.start) * 8)
        {
            write_hardware(names, self.selector.start(), bits, out)?;
        }
        write!(out, ": {}; static observations, unknown effects are not excluded", self.options.direction.description())?;
        if let Some(offset) = self.options.offset {
            write!(out, "; field offset {}", Offset(offset))?;
        }
        writeln!(out)?;
        let unfiltered_layout = self.layout_query && self.options.direction == Direction::Any && self.options.offset.is_none();
        let mut found = false;
        let mut hidden = Counts::default();
        for group in [Group::Direct, Group::Pointee, Group::Strided] {
            let mut group_titled = false;
            for layout in layouts {
                if !group.accepts_layout(layout) {
                    continue;
                }
                let structural = self.structural(layout);
                let primary_layout = unfiltered_layout && structural && Group::primary(layout) == group;
                let mut titled = false;
                if primary_layout && layout.fields.is_empty() {
                    group_title(group, &mut group_titled, out)?;
                    layout_title(names, symbols, layout, false, out)?;
                    render_layout_notes(names, layout, out)?;
                    writeln!(out, "  no observed fields")?;
                    found = true;
                }
                for (&field, sites) in layout.fields.iter().filter(|(field, _)| Group::of(layout, **field) == group) {
                    if !self.includes_field(layout, field) {
                        continue;
                    }
                    // Borrow the recorded sites. Keep no parallel witness list;
                    // the second pass stops after the requested sample.
                    let classified = || sites.iter().filter_map(|site| self.classify(site, structural).map(|evidence| (site, evidence)));
                    let mut counts = Counts::default();
                    let mut delegated = Counts::default();
                    let mut hints = BTreeSet::new();
                    for (site, evidence) in classified() {
                        if !evidence.shown(self.options) { hidden.add(site.access.write); }
                        else {
                            if site.via_call.is_some() { delegated.add(site.access.write); }
                            else { counts.add(site.access.write); }
                            if self.layout_query && let Some(hint) = site.access.type_hint { hints.insert(hint); }
                        }
                    }
                    let total = counts.total() + delegated.total();
                    if total == 0 {
                        continue;
                    }
                    if !titled {
                        group_title(group, &mut group_titled, out)?;
                        layout_title(names, symbols, layout, false, out)?;
                        if primary_layout {
                            render_layout_notes(names, layout, out)?;
                        }
                        titled = true;
                        found = true;
                    }
                    self.render_field(names, layout, field, (counts, delegated, hints), out)?;
                    if self.options.selector_breakdown {
                        let sites = classified().filter(|(_, evidence)| evidence.shown(self.options)).map(|(site, _)| site);
                        selector_evidence::Breakdown::new(names, sites).render(out)?;
                    }
                    let limit = self.options.limit();
                    for (site, evidence) in classified().filter(|(_, evidence)| evidence.shown(self.options)).take(limit) {
                        site_line(names, site, evidence.label(), out)?;
                    }
                    if total > limit {
                        writeln!(out, "    {} more witnesses omitted", total - limit)?;
                    }
                }
            }
        }
        // A path rooted here is not a field of this object: after the first
        // load it can touch nodes anywhere. Keep these out of layout geometry.
        if self.layout_query && self.options.offset.is_none() {
            let mut count = 0;
            let limit = self.options.limit();
            for function in names.functions {
                for access in &function.local().regular_accesses {
                    if !self.options.direction.accepts(access.write) { continue; }
                    let Some(cell) = access.place.cells().next() else { continue; };
                    let anchored = match (cell.root, self.selector) {
                        (crate::PlaceRoot::LoadedWord, Selector::Human(base, ObjectKind::Cell)) => base == cell.base,
                        (crate::PlaceRoot::Constant, Selector::Human(_, ObjectKind::Cell))
                        | (crate::PlaceRoot::LoadedWord, Selector::Human(_, ObjectKind::Global)) => false,
                        (crate::PlaceRoot::Constant | crate::PlaceRoot::LoadedWord, _) => self.range.contains(&u128::from(cell.base)),
                        (crate::PlaceRoot::EntryRegister | crate::PlaceRoot::LoadedThrough, _) => false,
                    };
                    if !anchored { continue; }
                    if count == 0 {
                        writeln!(out, "  Regular paths rooted here (modeled may-access summaries, not fixed fields):")?;
                        found = true;
                    }
                    if count < limit {
                        write!(out, "    {}: ", FnName(names, Some(function), function.entry))?;
                        lookup::write_regular_access(out, names, access)?;
                        for flag in ["guarded-effects", "declared-contract", "proved-receipt", "unmodeled-instruction"] {
                            if function.flags().contains(&(flag, true)) { write!(out, " [{flag}]")?; }
                        }
                        writeln!(out)?;
                    }
                    count += 1;
                }
            }
            if count > limit { writeln!(out, "    {} more regular-path regions omitted", count - limit)?; }
        }
        if !found {
            if let Selector::Human(base, kind) = self.selector && unfiltered_layout {
                for label in [names.object(base, kind), names.structure(base, kind)].into_iter().flatten() {
                    writeln!(out, "  {label} [human; no matching evidence]")?;
                }
            }
            let result = if self.layout_query { "layout" } else { "access" };
            let scope = if hidden.total() == 0 { "" } else { " in shown groups" };
            writeln!(out, "  no matching observed {result}{scope}")?;
        }
        if hidden.total() > 0 {
            writeln!(out, "  Strided observations withheld: R{} W{} (possible overlap or unknown address; use --include-possible)", hidden.reads, hidden.writes)?;
        }
        Ok(())
    }

    fn render_field(
        &self, names: &Names<'_>, layout: &Layout<'_>, field: Field,
        (counts, delegated, hints): (Counts, Counts, BTreeSet<crate::FieldType>), out: &mut impl Write,
    ) -> io::Result<()> {
        let offset = self.options.offset.unwrap_or(field.offset);
        write!(out, "  field {} bv{} R{} W{}", Offset(offset), field.width, counts.reads, counts.writes)?;
        if field.stride != 0 {
            write!(out, " stride={}", field.stride)?;
            if let Some(table) = field.table {
                write!(out, " table={table:#x} (zero-index coordinate)")?;
            }
        }
        if Group::of(layout, field) == Group::Direct {
            let address = (i128::from(layout.base) + field.offset) as u64;
            write_hardware(names, address, field.width, out)?;
        }
        if delegated.total() > 0 {
            write!(out, "; via_call R{} W{}", delegated.reads, delegated.writes)?;
        }
        if !hints.is_empty() {
            write!(out, " [Retypd: {}]", hints.into_iter().map(crate::FieldType::label).collect::<Vec<_>>().join("|"))?;
        }
        let kind = layout_kind(layout);
        for (base, hint) in field_hints(names, layout, kind) {
            if field_offset(layout, field, base) == i128::from(hint.offset) {
                write!(out, " {} [human field", hint.name)?;
                if (counts.reads > 0 || delegated.reads > 0) && hint.conflicts(field.width, false)
                    || (counts.writes > 0 || delegated.writes > 0) && hint.conflicts(field.width, true)
                {
                    write!(out, "; conflict with observed width or direction")?;
                }
                write!(out, "]")?;
            }
        }
        writeln!(out)
    }
}

fn group_title(group: Group, titled: &mut bool, out: &mut impl Write) -> io::Result<()> {
    if !*titled {
        writeln!(out, "{}:", group.title())?;
        *titled = true;
    }
    Ok(())
}

fn field_offset(layout: &Layout<'_>, field: Field, base: u64) -> i128 {
    if layout.cell.is_some() {
        field.offset
    } else {
        i128::from(field.table.unwrap_or(layout.base)) + field.offset - i128::from(base)
    }
}

fn field_hints<'a, 'b>(names: &'b Names<'a>, layout: &'b Layout<'_>, kind: ObjectKind) -> impl Iterator<Item = (u64, &'a FieldAnnotation)> + 'b {
    layout.anchors.iter().flat_map(move |&base| names.fields(base, kind).map(move |field| (base, field)))
}

fn render_layout_notes(names: &Names<'_>, layout: &Layout<'_>, out: &mut impl Write) -> io::Result<()> {
    for span in &layout.direct_bytes {
        writeln!(out, "  observed direct bytes {:#}", HexRange(span.start, span.end))?;
    }
    for (base, hint) in field_hints(names, layout, layout_kind(layout)) {
        if !layout.fields.keys().any(|&field| field_offset(layout, field, base) == i128::from(hint.offset)) {
            writeln!(out, "  {} at {base:#x}{} [human field; unobserved]", hint.name, Offset(i128::from(hint.offset)))?;
        }
    }
    Ok(())
}

/// Counts use actual access bytes, not a layout's envelope or ELF extent.
#[derive(Default)]
struct SiteCounts {
    local: Counts,
    functions: BTreeSet<Pc>,
    delegated: Counts,
    callers: BTreeSet<Pc>,
    hardware_spans: BTreeSet<(u64, u16)>,
}

impl SiteCounts {
    fn add(&mut self, site: &Observation<'_>) {
        if site.via_call.is_some() {
            self.callers.insert(site.function.entry);
            self.delegated.add(site.access.write);
        } else {
            self.functions.insert(site.function.entry);
            self.local.add(site.access.write);
        }
    }
}

struct Tally<'l, 'a> {
    title: &'l Layout<'a>,
    totals: SiteCounts,
    pointee: SiteCounts,
    // Per source layout, so a cell inside a named global retains its ELF label.
    storage: BTreeMap<usize, (&'l Layout<'a>, SiteCounts)>,
    has_direct: bool,
}

impl<'l, 'a> Tally<'l, 'a> {
    fn new(title: &'l Layout<'a>) -> Self {
        Self { title, totals: SiteCounts::default(), pointee: SiteCounts::default(), storage: BTreeMap::new(), has_direct: false }
    }
}

fn top_globals(names: &Names<'_>, symbols: &Symbols<'_>, layouts: &[Layout<'_>], count: usize,
    json: Option<&mut serde_json::Value>, out: &mut impl Write,
) -> io::Result<()> {
    let unmapped = layouts.iter().filter(|l| l.cell_coverage != globals::Coverage::Mapped).count();
    let mut rows = if let Some(report) = json {
        report["excluded_pointer_cells"] = unmapped.into();
        report["top_globals"] = serde_json::json!([]);
        report["top_globals"].as_array_mut()
    } else {
        writeln!(out, "Top globals by observation count (local first, then via_call; a pointer cell's storage and pointee share one row)")?;
        if count != 0 && unmapped != 0 { writeln!(out, "  Excluded {unmapped} partially mapped or unmapped pointer-cell layouts")?; }
        None
    };
    if count == 0 { return Ok(()); }
    let cells: BTreeMap<_, _> = layouts.iter().filter(|l| l.cell_coverage == globals::Coverage::Mapped)
        .filter_map(|l| l.cell.map(|c| ((c.2, c.0, c.1), l))).collect();
    let max_bytes = cells.keys().map(|(_,_,bits)| u64::from(bits.div_ceil(8))).max().unwrap_or(0);
    // One object per pointer-cell address; any other layout stands alone, except
    // that a cell's direct storage observations join the cell's object.
    let mut objects = BTreeMap::<(u64, usize), Tally<'_, '_>>::new();
    for (n, layout) in layouts.iter().enumerate() {
        if layout.cell_coverage != globals::Coverage::Mapped { continue; }
        for site in layout.observations() {
            let span = site.bytes();
            let storage = span.as_ref().and_then(|bytes| {
                let start = u64::try_from(bytes.start).ok()?;
                let bits = site.access.address_bits;
                let mut fits = cells.range((bits, start.saturating_sub(max_bytes), 0)..=(bits, start, u16::MAX))
                    .filter(|(_, l)| l.cell.is_some_and(|c| bytes.end <= c.storage().end));
                let (&(_, base, _), &candidate) = fits.next()?;
                // Multiple candidate cells are not evidence for a particular one.
                fits.next().is_none().then_some((base, candidate))
            });
            let (key, title) = if let Some(cell) = layout.cell { ((cell.0, usize::MAX), layout) }
                else if let Some((base, title)) = storage { ((base, usize::MAX), title) }
                else { ((layout.base, n), layout) };
            let tally = objects.entry(key).or_insert_with(|| Tally::new(title));
            tally.totals.add(site);
            if layout.cell.is_some() {
                tally.pointee.add(site);
            } else if storage.is_some() {
                let row = &mut tally.storage.entry(n).or_insert_with(|| (layout, SiteCounts::default())).1;
                row.add(site);
                if names.hardware.is_some() && let Some(bytes) = span { row.hardware_spans.insert((bytes.start as u64, site.access.width)); }
            } else if let Some(bytes) = span {
                tally.has_direct = true;
                if names.hardware.is_some() { tally.totals.hardware_spans.insert((bytes.start as u64, site.access.width)); }
            }
        }
    }
    let tallies: Vec<_> = objects.into_values().collect();
    let mut ranked = BinaryHeap::new();
    for (n, tally) in tallies.iter().enumerate() {
        let tally = &tally.totals;
        if tally.local.total() == 0 && tally.delegated.total() == 0 {
            continue;
        }
        // Objects are ordered by coordinate. Keep only the best N.
        let candidate = (
            Reverse(tally.local.total()), Reverse(tally.functions.len()),
            Reverse(tally.delegated.total()), Reverse(tally.callers.len()), n,
        );
        if ranked.len() < count {
            ranked.push(candidate);
        } else if let Some(mut worst) = ranked.peek_mut() && candidate < *worst {
            *worst = candidate;
        }
    }
    for (.., n) in ranked.into_sorted_vec() {
        let tally = &tallies[n];
        let (local, delegated) = (&tally.totals.local, &tally.totals.delegated);
        if let Some(rows) = &mut rows {
            let counts = |s: &SiteCounts| serde_json::json!({
                "reads":s.local.reads,"writes":s.local.writes,"functions":s.functions.len(),
                "via_call":{"reads":s.delegated.reads,"writes":s.delegated.writes,"callers":s.callers.len()}
            });
            let describe = |layout: &Layout<'_>, sites: &SiteCounts| {
                let mut row = counts(sites);
                row["address"] = layout.base.into();
                row["kind"] = if layout.cell.is_some() { "pointer-cell" } else { "global" }.into();
                row["symbols"] = serde_json::json!(layout.identity.and_then(|key| symbols.get(&key)));
                row["name"] = serde_json::json!(names.object(layout.base, layout_kind(layout)));
                row["hardware"] = sites.hardware_spans.iter()
                    .filter_map(|&(base,width)| hardware_label(names, base, width)).collect();
                row
            };
            let mut row = describe(tally.title, &tally.totals);
            if !tally.storage.is_empty() {
                row["pointee"] = counts(&tally.pointee);
                row["storage"] = tally.storage.values().map(|(layout, s)| describe(layout, s)).collect();
            }
            rows.push(row);
            continue;
        }
        write!(out, "  R{} W{} ({} functions)", local.reads, local.writes, tally.totals.functions.len())?;
        if !tally.totals.callers.is_empty() {
            write!(out, "; via_call R{} W{} ({} callers)", delegated.reads, delegated.writes, tally.totals.callers.len())?;
        }
        write!(out, " ")?;
        for &(base, width) in &tally.totals.hardware_spans {
            if let Some(label) = hardware_label(names, base, width) { write!(out, "{label} [hardware] ")?; }
        }
        layout_title(names, symbols, tally.title, !tally.has_direct && tally.title.direct_bytes.is_empty(), out)?;
        if !tally.storage.is_empty() {
            let pointee = &tally.pointee;
            writeln!(out, "    pointee R{} W{}; via_call R{} W{}",
                pointee.local.reads, pointee.local.writes, pointee.delegated.reads, pointee.delegated.writes)?;
            // The storage keeps its own labels, which the pointee title does not show.
            for (layout, storage) in tally.storage.values() {
                write!(out, "    cell storage R{} W{} ({} functions) ", storage.local.reads, storage.local.writes,
                    storage.functions.len())?;
                for &(base, width) in &storage.hardware_spans {
                    if let Some(label) = hardware_label(names, base, width) { write!(out, "{label} [hardware] ")?; }
                }
                layout_title(names, symbols, layout, false, out)?;
            }
        }
    }
    Ok(())
}

/// Typed whole-index census stored directly in QIDX v15 so no pre-rendered
/// presentation string is frozen inside certified cache metadata.
#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct StatsSummary {
    pub functions: usize,
    pub blocks: u64,
    pub ops: u64,
    pub machine_returns: u64,
    pub failed: usize,
    pub skipped_by_budget: usize,
    pub unsupported: usize,
    pub unresolved: usize,
    pub unknown_callers: usize,
    pub unknown_calls: usize,
    pub direct_calls: usize,
    pub external_calls: usize,
    pub direct_sites: usize,
    pub pointer_sites: usize,
    pub strided_sites: usize,
    pub placed_sites: usize,
    pub may_sites: usize,
    pub delegated_reads: usize,
    pub delegated_writes: usize,
    pub delegated_kinds: [usize; 3],
    pub caller_dead: usize,
    pub caller_dead_known_only: usize,
    pub unknown_reads: usize,
    pub unknown_writes: usize,
    pub delegation_truncated: usize,
    pub indirect_edges: BTreeMap<EdgeKind, usize>,
    pub legacy_sites: usize,
    pub legacy_sites_by_kind: BTreeMap<EdgeKind, usize>,
    pub inventoried: usize,
    pub closed_sites: usize,
    pub partial_sites: usize,
    pub open_sites: usize,
    pub computed_calls: usize,
    pub trampoline_calls: usize,
    pub jumps: usize,
    pub without_pc: usize,
    pub initial_data_sites: usize,
    pub initial_abi_sites: usize,
    pub initial_abi_edges: usize,
    pub returning: usize,
    pub return_facts: usize,
    pub return_fixed_mode: usize,
    pub evidenced: usize,
    pub evidenced_registers: usize,
    pub evidenced_constant: usize,
    pub evidenced_incomplete: usize,
    pub partial_types: usize,
    pub unmodeled: usize,
    pub unmodeled_here: usize,
    pub guarded: usize,
    pub mode_specific_effects: usize,
    pub closed_mode_effects: usize,
    pub origins: usize,
    pub origin_registers: usize,
    pub origin_places: usize,
    pub remainders_scoped: usize,
    pub remainders_legacy: usize,
    pub remainder_uses: usize,
    pub declared: usize,
    pub declared_here: usize,
    pub declared_callers: usize,
    pub receipts: usize,
    pub receipt_here: usize,
    pub receipt_callers: usize,
    pub mxcsr_functions: usize,
    pub mxcsr_sites: u64,
    pub observed_globals: usize,
    pub pointer_cells: usize,
    pub strided_tables: usize,
    pub object_labels: usize,
    pub delegated_pointer_cells: usize,
}

impl StatsSummary {
    pub(crate) fn compute(index: &Index, layouts: &[Layout<'_>]) -> Self {
        let mut s = Self { functions: index.functions.len(), object_labels: index.objects.len(), ..Default::default() };
        let mut delegated = Counts::default();
        let mut legacy_sites = BTreeSet::new();
        let mut legacy_site_pcs = BTreeSet::new();
        for function in &index.functions {
            s.mxcsr_functions += usize::from(function.local().mxcsr_guard_sites != 0);
            s.partial_types += usize::from(function.local().partial_types);
            s.unmodeled += usize::from(function.local().unmodeled);
            s.guarded += usize::from(function.machine().effects.guarded);
            if let Some(mode) = function.local().effects_mode {
                s.mode_specific_effects += 1;
                s.closed_mode_effects += usize::from(!mode.unknown_read && !mode.unknown_write && !mode.unresolved_indirect);
            }
            s.returning += usize::from(!function.transfers().returns.is_empty());
            s.return_facts += function.transfers().returns.len();
            s.return_fixed_mode += usize::from(function.transfers().returns_mode.is_some());
            s.evidenced += usize::from(!function.joined().caller_arguments.is_empty());
            s.evidenced_registers += function.joined().caller_arguments.len();
            s.evidenced_constant += function.joined().caller_arguments.iter()
                .filter(|a| a.nonconstant_sites == 0 && !a.constants_truncated && a.constants.len() == 1).count();
            s.evidenced_incomplete += usize::from(function.joined().caller_arguments_incomplete);
            s.origins += usize::from(!function.transfers().return_origins.is_empty());
            s.origin_registers += function.transfers().return_origins.len();
            s.origin_places += function.transfers().return_origins.iter().map(|origin| origin.places.len()).sum::<usize>();
            for claim in &function.transfers().return_remainders {
                if claim.scoped.is_some() { s.remainders_scoped += 1; } else { s.remainders_legacy += 1; }
            }
            s.remainder_uses += function.transfers().remainder_uses.len();
            s.declared += usize::from(function.machine().declared);
            s.declared_here += usize::from(function.joined().declared_here);
            s.declared_callers += usize::from(function.joined().declared_callers);
            s.receipts += usize::from(function.local().proved_receipt);
            s.receipt_here += usize::from(function.joined().proved_receipt_here);
            s.receipt_callers += usize::from(function.joined().proved_receipt_callers);
            s.mxcsr_sites += u64::from(function.local().mxcsr_guard_sites);
            s.unmodeled_here += usize::from(function.local().unmodeled_here);
            s.delegation_truncated += usize::from(function.delegation_truncated());
            s.blocks += u64::from(function.blocks);
            s.ops += u64::from(function.ops);
            s.machine_returns += u64::from(function.local().machine_returns);
use crate::summary::FunctionOutcome;
            match function.outcome() {
                FunctionOutcome::Analyzed => {}
                FunctionOutcome::SkippedByBudget => s.skipped_by_budget += 1,
                FunctionOutcome::Unsupported => s.unsupported += 1,
                FunctionOutcome::Failed => s.failed += 1,
            }
            s.unresolved += usize::from(function.machine().local_unresolved || function.machine().effects.unknown_call || function.machine().effects.unresolved_indirect || function.failure().is_some());
            s.unknown_callers += usize::from(function.joined().unknown_callers);
            s.unknown_calls += usize::from(function.machine().effects.unknown_call);
            s.unknown_reads += usize::from(function.machine().effects.unknown_read);
            s.unknown_writes += usize::from(function.machine().effects.unknown_write);
            if function.joined().unknown_callers {
                s.caller_dead_known_only += function.joined().caller_dead.len();
            } else {
                s.caller_dead += function.joined().caller_dead.len();
            }
            if let Some(sites) = &function.joined().indirect_sites {
                s.inventoried += 1;
                for site in sites {
                    s.without_pc += usize::from(site.source.is_none());
                    s.initial_data_sites += usize::from(site.evidence.conditions.initial_data_section);
                    s.initial_abi_sites += usize::from(site.evidence.conditions.initial_data_section && site.evidence.conditions.abi());
                    match site.completeness {
                        Completeness::Exhaustive => s.closed_sites += 1,
                        Completeness::Corroborated => s.partial_sites += 1,
                        Completeness::Open => s.open_sites += 1,
                    }
                    match site.kind {
                        SiteKind::ComputedCall => s.computed_calls += 1,
                        SiteKind::TrampolineCall => s.trampoline_calls += 1,
                        SiteKind::IndirectJump => s.jumps += 1,
                    }
                }
            }
            for edge in &function.joined().calls {
                s.direct_calls += usize::from(edge.kind == EdgeKind::Direct || edge.kind == EdgeKind::DirectExternal);
                s.external_calls += usize::from(edge.kind == EdgeKind::DirectExternal);
                if is_indirect(edge) {
                    *s.indirect_edges.entry(edge.kind).or_default() += 1;
                    s.initial_abi_edges += usize::from(edge.kind == EdgeKind::IndirectInitialData && edge_abi(function, edge).abi());
                    if function.joined().indirect_sites.is_none() {
                        legacy_sites.insert((function.entry, edge.source, edge.kind));
                        legacy_site_pcs.insert((function.entry, edge.source));
                    }
                }
            }
            for access in &function.local().accesses {
                s.pointer_sites += usize::from(access.cell);
                s.direct_sites += usize::from(!access.cell && access.stride == 0);
                s.strided_sites += usize::from(access.stride != 0);
                s.placed_sites += usize::from(access.places != 0);
                s.may_sites += usize::from(access.places > 1);
            }
            for access in &function.local().delegated_accesses {
                delegated.add(access.access.write);
                let kind = if access.access.cell { 0 } else if access.access.stride == 0 { 1 } else { 2 };
                s.delegated_kinds[kind] += 1;
            }
        }
        s.initial_data_sites += legacy_sites.iter().filter(|(.., kind)| *kind == EdgeKind::IndirectInitialData).count();
        s.legacy_sites = legacy_site_pcs.len();
        for (_, _, kind) in &legacy_sites { *s.legacy_sites_by_kind.entry(*kind).or_default() += 1; }
        let census = globals::counts(layouts);
        s.delegated_reads = delegated.reads;
        s.delegated_writes = delegated.writes;
        s.observed_globals = census.observed_globals;
        s.pointer_cells = census.pointer_cells;
        s.strided_tables = census.strided_tables;
        s.delegated_pointer_cells = census.delegated_pointer_cells;
        s
    }

    pub(crate) fn render_json(&self, header: &Header) -> serde_json::Value {
        let mut report = serde_json::json!({
            "query":"stats", "image":crate::display::HeaderMetadata::from(header),
            "functions":self.functions, "failed":self.failed, "skipped_by_budget":self.skipped_by_budget, "unsupported":self.unsupported, "unresolved":self.unresolved,
            "blocks":self.blocks, "ops":self.ops, "partial_types":self.partial_types,
            "unmodeled_here":self.unmodeled_here, "unmodeled":self.unmodeled,
            "mxcsr_guard_sites":self.mxcsr_sites, "mxcsr_functions":self.mxcsr_functions,
            "direct_calls":self.direct_calls, "external_calls":self.external_calls, "machine_returns":self.machine_returns,
            "indirect_edges":self.indirect_edges, "legacy_sites_by_kind":self.legacy_sites_by_kind,
            "indirect_sites":{"total":self.closed_sites+self.partial_sites+self.open_sites,"closed":self.closed_sites,"partial":self.partial_sites,"open":self.open_sites,
                "computed_calls":self.computed_calls,"trampoline_calls":self.trampoline_calls,"jumps":self.jumps,"without_pc":self.without_pc,
                "functions_without_inventory":self.functions-self.inventoried,
                "initial_data_sites":self.initial_data_sites,"initial_abi_sites":self.initial_abi_sites,"initial_abi_edges":self.initial_abi_edges},
            "unknown_callers":self.unknown_callers, "unknown_calls":self.unknown_calls,
            "caller_dead":self.caller_dead, "caller_dead_known_only":self.caller_dead_known_only,
            "delegation_truncated":self.delegation_truncated,
            "unknown_reads":self.unknown_reads,"unknown_writes":self.unknown_writes
        });
        report["globals"] = serde_json::json!({
            "observed_globals":self.observed_globals,"pointer_cells":self.pointer_cells,
            "strided_tables":self.strided_tables,"object_labels":self.object_labels,
            "observations":{"direct":self.direct_sites,"pointer":self.pointer_sites,"strided":self.strided_sites,
                "placed":self.placed_sites,"multiple_places":self.may_sites},
            "delegated":{"reads":self.delegated_reads,"writes":self.delegated_writes,"pointer_cells":self.delegated_pointer_cells,
                "pointee":self.delegated_kinds[0],"direct":self.delegated_kinds[1],"strided":self.delegated_kinds[2]}
        });
        report["evidence"] = serde_json::json!({
            "return_values":{"functions":self.returning,"facts":self.return_facts,"mode_specific":self.return_fixed_mode},
            "caller_arguments":{"functions":self.evidenced,"registers":self.evidenced_registers,"constant":self.evidenced_constant,"incomplete":self.evidenced_incomplete},
            "mode_specific_effects":self.mode_specific_effects,"closed_mode_effects":self.closed_mode_effects,"guarded_effects":self.guarded,
            "return_origins":{"functions":self.origins,"registers":self.origin_registers,"places":self.origin_places},
            "remainders":{"scoped":self.remainders_scoped,"legacy":self.remainders_legacy,"uses":self.remainder_uses},
            "declared":{"functions":self.declared,"here":self.declared_here,"callers":self.declared_callers},
            "proved_receipts":{"functions":self.receipts,"here":self.receipt_here,"callers":self.receipt_callers}
        });
        report
    }

    pub(crate) fn render_text(&self, header: &Header, out: &mut impl Write) -> io::Result<()> {
        let initial_data_edges = self.indirect_edges.get(&EdgeKind::IndirectInitialData).copied().unwrap_or(0);
        writeln!(out, "functions: {} (failed {}, skipped_by_budget {}, unsupported {}, unresolved {}); blocks: {}; ops: {}", self.functions, self.failed, self.skipped_by_budget, self.unsupported, self.unresolved, self.blocks, self.ops)?;
        writeln!(out, "unmodeled instructions: {} functions; MXCSR-control guards: {} sites in {} functions", self.unmodeled_here, self.mxcsr_sites, self.mxcsr_functions)?;
        writeln!(out, "partial types: {} functions", self.partial_types)?;
        if self.mxcsr_sites != 0 {
            writeln!(out, "  --assume-default-mxcsr omits these guards under the default-control precondition")?;
        }
        let mxcsr_policy = if header.semantic_contract.isa == "x86" {
            match header.semantic_contract.assumptions.assume_default_mxcsr {
                crate::MxcsrAssumption::Checked => " MXCSR policy: checked",
                crate::MxcsrAssumption::DefaultControlsAtOpSites => " MXCSR policy: default-controls-at-op-sites",
            }
        } else { "" };
        writeln!(out, "image: {} {} {} view={}{mxcsr_policy}", header.semantic_contract.sha1, header.semantic_contract.isa, header.semantic_contract.abi, header.semantic_contract.view.as_str())?;
        let (bodies, contracts): (Vec<_>, Vec<_>) = header.contracts.iter()
            .partition(|contract| contract.starts_with(crate::whole::DECLARED_BODY_PREFIX));
        if !contracts.is_empty() {
            writeln!(out, "contracts: {}", contracts.iter().map(|c| c.as_str()).collect::<Vec<_>>().join(", "))?;
        }
        if !bodies.is_empty() {
            let entries: Vec<_> = bodies.iter().filter_map(|body| body.strip_prefix(crate::whole::DECLARED_BODY_PREFIX)?.split(": ").next()).collect();
            writeln!(out, "declared bodies ({}): {}", entries.len(), entries.join(" "))?;
        }
        writeln!(out, "proved direct calls: {} (external {}); machine returns: {}", self.direct_calls, self.external_calls, self.machine_returns)?;
        let edges = |kind| self.indirect_edges.get(&kind).copied().unwrap_or(0);
        if self.inventoried == 0 {
            let sites = |kind| self.legacy_sites_by_kind.get(&kind).copied().unwrap_or(0);
            writeln!(out, "indirect call edges (sites): proved constant {} ({}), proved table {} ({}); corroborated table run {} ({}), field {} ({}), parameter {} ({}), ABI-conditional {} ({})",
                edges(EdgeKind::IndirectConstant), sites(EdgeKind::IndirectConstant), edges(EdgeKind::IndirectTable), sites(EdgeKind::IndirectTable),
                edges(EdgeKind::IndirectTableRun), sites(EdgeKind::IndirectTableRun), edges(EdgeKind::IndirectField), sites(EdgeKind::IndirectField),
                edges(EdgeKind::IndirectParam), sites(EdgeKind::IndirectParam), edges(EdgeKind::IndirectAbi), sites(EdgeKind::IndirectAbi))?;
        } else {
            writeln!(out, "indirect sites: {} (closed {}, partially evidenced {}, open {}); computed calls {}, trampoline calls {}, jumps {}; source PC unavailable {}",
                self.closed_sites + self.partial_sites + self.open_sites, self.closed_sites, self.partial_sites, self.open_sites,
                self.computed_calls, self.trampoline_calls, self.jumps, self.without_pc)?;
            let missing = self.functions - self.inventoried;
            if missing != 0 {
                writeln!(out, "site inventory unavailable for {missing} functions; {} additional sites have legacy edge evidence", self.legacy_sites)?;
            }
            writeln!(out, "indirect call edges (code-pointer evidence): proved constant {}, proved table {}; corroborated table run {}, field {}, parameter {}, ABI-conditional {}",
                edges(EdgeKind::IndirectConstant), edges(EdgeKind::IndirectTable), edges(EdgeKind::IndirectTableRun),
                edges(EdgeKind::IndirectField), edges(EdgeKind::IndirectParam), edges(EdgeKind::IndirectAbi))?;
        }
        if initial_data_edges != 0 || self.initial_data_sites != 0 {
            writeln!(out, "indirect:initial_data: {initial_data_edges} initializer-only edges, {} sites with writable initial bytes (corroborated, not exhaustive); ABI-conditional: {} edges, {} sites",
                self.initial_data_sites, self.initial_abi_edges, self.initial_abi_sites)?;
        }
        writeln!(out, "functions with unknown callers: {}; unknown calls: {}", self.unknown_callers, self.unknown_calls)?;
        writeln!(out, "caller-dead outputs: {} (plus {} among known callers only)", self.caller_dead, self.caller_dead_known_only)?;
        writeln!(out, "observed global layouts: {}; pointer-cell layouts: {}; strided tables: {}; image object/import labels: {}",
            self.observed_globals, self.pointer_cells, self.strided_tables, self.object_labels)?;
        writeln!(out, "observations: direct {}, through pointer cells {}, strided {} (including strided pointees); of them placed by the effect analysis {} ({} at one of several places)",
            self.direct_sites, self.pointer_sites, self.strided_sites, self.placed_sites, self.may_sites)?;
        writeln!(out, "delegated observations: via_call R{} W{} (pointer-cell layouts: {}); delegation-truncated functions: {}",
            self.delegated_reads, self.delegated_writes, self.delegated_pointer_cells, self.delegation_truncated)?;
        if self.delegated_kinds[1] + self.delegated_kinds[2] != 0 {
            writeln!(out, "delegated coordinates: pointer-cell pointees {}, direct global bytes {}, strided global elements {}",
                self.delegated_kinds[0], self.delegated_kinds[1], self.delegated_kinds[2])?;
        }
        if self.unmodeled != 0 {
            writeln!(out, "functions holding an instruction the lifter does not model: {} in their own body, {} counting the bodies they call (presence in analyzed code; their rows describe modeled instructions only)", self.unmodeled_here, self.unmodeled)?;
        }
        if self.returning + self.evidenced != 0 {
            writeln!(out, "proved return values: {} functions, {} register facts at modeled returns ({} functions for any caller, {} only at calls that establish their link mode)", self.returning, self.return_facts, self.returning - self.return_fixed_mode, self.return_fixed_mode)?;
            writeln!(out, "known-caller argument evidence: {} functions, {} registers ({} one constant at every included direct site); {} functions also have known call sites the evidence leaves out (a caller that failed analysis, or a computed call); not a proof about unknown callers",
                self.evidenced, self.evidenced_registers, self.evidenced_constant, self.evidenced_incomplete)?;
        }
        writeln!(out, "functions with unknown reads: {}; unknown writes: {}", self.unknown_reads, self.unknown_writes)?;
        if self.mode_specific_effects != 0 {
            writeln!(out, "  of them returning in one link mode only: {} ({} with no unresolved transfer or unknown memory at a call that establishes that mode; the flags count them for any caller)", self.mode_specific_effects, self.closed_mode_effects)?;
        }
        if self.guarded != 0 {
            writeln!(out, "functions whose memory effects use a callee summary under the private-stack value contract (guarded-effects; their registers and return values do not): {}", self.guarded)?;
        }
        if self.origins != 0 {
            writeln!(out, "proved return origins: {} functions, {} registers holding an address at one of {} described places at every modeled return", self.origins, self.origin_registers, self.origin_places)?;
        }
        if self.remainders_scoped + self.remainders_legacy + self.remainder_uses != 0 {
            writeln!(out, "scoped remainder claims: {} returns, {} call-site discharges; {} legacy returns without scope or basis",
                self.remainders_scoped, self.remainder_uses, self.remainders_legacy)?;
        }
        if self.declared != 0 {
            writeln!(out, "functions resting on a declared body (declared-contract; an assumption of the project, checked against nothing): {}, of them {} analyzed as their own declared body; {} functions have known-caller evidence observed in such rows", self.declared, self.declared_here, self.declared_callers)?;
        }
        if self.receipts != 0 || self.receipt_callers != 0 {
            writeln!(out, "functions using a receipt proved against the lifted code (proved-receipt): {}, of them {} using their own receipt; {} functions have known-caller evidence observed in such rows",
                self.receipts, self.receipt_here, self.receipt_callers)?;
        }
        Ok(())
    }
}
