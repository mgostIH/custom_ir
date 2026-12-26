//! MCP publication, dispatch and startup requirements, in publication order.
use serde_json::Value;

use crate::{check::CheckKind, runtime::LiveImage, target::TargetBindError};

use super::{Active, InvalidParams, ToolContext, ToolResult, audit, check, concolic, evaluate, explain, inspect, invalid, learn, overlay, patch, proof, query, runtime, schema, standalone};

#[derive(Clone, Copy, PartialEq, Eq)]
#[allow(clippy::enum_variant_names)]
pub(super) enum Capability {
    RequiresIndex,
    RequiresTarget,
    RequiresWritableOverlay,
    RequiresLiveRuntime,
    RequiresLiveLinux,
}
use Capability::*;

pub(super) struct StartupCapabilities {
    pub indexed: bool,
    pub targeted: bool,
    pub writable: bool,
    pub live: bool,
    pub live_linux: bool,
}

impl StartupCapabilities {
    fn has(&self, requirement: Capability) -> bool {
        match requirement {
            RequiresIndex => self.indexed,
            RequiresTarget => self.targeted,
            RequiresWritableOverlay => self.writable,
            RequiresLiveRuntime => self.live,
            RequiresLiveLinux => self.live_linux,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Options { Flat, Grouped, Comparison }

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Metadata { None, Compact, Full }

type ToolHandler = fn(Value, &mut ToolContext<'_, '_, '_>) -> ToolResult;

pub(super) struct ToolSpec {
    pub name: &'static str,
    capabilities: &'static [Capability],
    pub schema: fn() -> Value,
    handler: ToolHandler,
    pub options: Options,
    pub metadata: Metadata,
    startup_only: bool,
}

impl ToolSpec {
    const fn new(name: &'static str, schema: fn() -> Value, handler: ToolHandler) -> Self {
        Self { name, capabilities: &[], schema, handler, options: Options::Flat, metadata: Metadata::Compact,
            startup_only: false }
    }

    const fn requires(mut self, capabilities: &'static [Capability]) -> Self {
        self.capabilities = capabilities;
        self
    }

    const fn startup_only(mut self) -> Self { self.startup_only = true; self }
    const fn options(mut self, options: Options) -> Self { self.options = options; self }
    const fn metadata(mut self, metadata: Metadata) -> Self { self.metadata = metadata; self }

    // Legacy analysis tools remain listed even without their required resource.
    pub fn visible(&self, startup: &StartupCapabilities) -> bool {
        !self.startup_only || self.capabilities.iter().all(|&capability| startup.has(capability))
    }

    pub fn invoke(&self, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
        if self.capabilities.contains(&RequiresWritableOverlay) && !context.overlay.writable() {
            return Err(invalid("unknown tool"));
        }
        (self.handler)(arguments, context)
    }

    // Handlers acquire resources at their original validation point: a missing
    // binding must not mask a malformed request or change its error envelope.
    fn require<T>(&self, capability: Capability, value: Option<T>) -> Option<T> {
        assert!(self.capabilities.contains(&capability), "{} uses an undeclared startup requirement", self.name);
        value
    }

    pub fn index<'a, 'i>(&self, active: &'a mut Option<Active<'i>>) -> Result<&'a mut Active<'i>, &'static str> {
        self.require(RequiresIndex, active.as_mut()).ok_or("no active index; use --index at startup")
    }

    pub fn with_index(&self, active: &mut Option<Active<'_>>, f: impl FnOnce(&mut Active<'_>) -> Result<(), String>)
        -> Result<(), String> {
        f(self.index(active)?)
    }

    pub fn target<T>(&self, target: Option<T>) -> Result<T, &'static str> {
        self.require(RequiresTarget, target).ok_or("no guest image was bound at MCP startup")
    }

    pub fn live<'a>(&self, live: Option<LiveImage<'a>>) -> Result<LiveImage<'a>, InvalidParams> {
        self.require(RequiresLiveLinux, live).ok_or_else(|| invalid(TargetBindError::LiveRuntimeRequired.to_string()))
    }

    pub fn live_session(
        &self,
        live: Option<LiveImage<'_>>,
        gba_rom: Option<crate::runtime::GbaLiveImage<'_>>,
        gdb_extra: Option<crate::runtime::GdbExtraImage<'_>>,
    ) -> Result<(), InvalidParams> {
        assert!(self.capabilities.contains(&RequiresLiveRuntime), "{} uses an undeclared startup requirement", self.name);
        if live.is_some() || gba_rom.is_some() || gdb_extra.is_some() {
            Ok(())
        } else {
            Err(invalid("live runtime session requires --elf, --pe, --n64, --rom, or --real with --allow-live-runtime at startup"))
        }
    }
}

macro_rules! tool {
    ($name:ident, $handler:expr) => { ToolSpec::new(stringify!($name), || schema::$name(stringify!($name)), $handler) };
}

macro_rules! check_tool {
    ($name:ident, $kind:ident, $description:literal) => {
        ToolSpec::new(stringify!($name), || schema::check_tool(stringify!($name), CheckKind::$kind, $description),
            |arguments, context| check::run(CheckKind::$kind, arguments, context)).options(Options::Grouped)
    };
}

pub(super) fn specs() -> &'static [ToolSpec] {
    static SPECS: &[ToolSpec] = &[
        tool!(compare_functions, standalone::compare_functions).options(Options::Comparison).metadata(Metadata::None),
        tool!(proof_lemma, proof::proof_lemma).metadata(Metadata::None),
        tool!(proof_propose, proof::proof_propose).metadata(Metadata::None),
        tool!(proof_compare, proof::proof_compare).requires(&[RequiresTarget]).metadata(Metadata::None),
        tool!(export_lean, proof::export_lean).requires(&[RequiresTarget]).metadata(Metadata::None),
        tool!(index_stats, query::index_stats).requires(&[RequiresIndex]).metadata(Metadata::Full),
        tool!(trace_audit, audit::trace_audit).requires(&[RequiresIndex]),
        tool!(trace_diff, audit::trace_diff),
        tool!(audit, audit::audit).requires(&[RequiresIndex]),
        tool!(find_symbols, query::find_symbols).requires(&[RequiresIndex]),
        tool!(query_function, query::query_function).requires(&[RequiresIndex]),
        tool!(query_index, query::query_index).requires(&[RequiresIndex]),
        tool!(query_field_deps, query::query_field_deps).requires(&[RequiresIndex]),
        tool!(query_field_accesses, query::query_field_accesses).requires(&[RequiresIndex]),
        tool!(query_layout, query::query_layout).requires(&[RequiresIndex]),
        tool!(query_touches, query::query_touches).requires(&[RequiresIndex]),
        tool!(open_breakdown, query::open_breakdown).requires(&[RequiresIndex]),
        tool!(index_scorecard, query::index_scorecard).requires(&[RequiresIndex]),
        tool!(query_call_sites, query::query_call_sites).requires(&[RequiresIndex]),
        tool!(read_image_bytes, evaluate::read_image_bytes).requires(&[RequiresTarget]).metadata(Metadata::None),
        tool!(disasm_around_pc, evaluate::disasm_around_pc).requires(&[RequiresTarget]).metadata(Metadata::None),
        tool!(search_image, evaluate::search_image).requires(&[RequiresTarget]).metadata(Metadata::None),
        tool!(eval_function, evaluate::eval_function).requires(&[RequiresTarget]),
        tool!(eval_snapshot, evaluate::eval_snapshot).requires(&[RequiresTarget]),
        tool!(eval_call_sites, evaluate::eval_call_sites).requires(&[RequiresTarget, RequiresIndex]),
        tool!(decompile_pseudo, |args, ctx| inspect::run(inspect::Kind::Decompile, args, ctx))
            .requires(&[RequiresTarget]).options(Options::Grouped),
        tool!(export_ir, |args, ctx| inspect::run(inspect::Kind::Export, args, ctx))
            .requires(&[RequiresTarget]).options(Options::Grouped),
        tool!(slice_function, |args, ctx| inspect::run(inspect::Kind::Slice, args, ctx))
            .requires(&[RequiresTarget]).options(Options::Grouped),
        tool!(specialize_function, |args, ctx| inspect::run(inspect::Kind::Specialize, args, ctx))
            .requires(&[RequiresTarget]).options(Options::Grouped),
        tool!(opt_ir, standalone::opt_ir).options(Options::Grouped).metadata(Metadata::None),
        tool!(eval_ir, standalone::eval_ir).options(Options::Grouped).metadata(Metadata::None),
        tool!(scaffold_machine, learn::scaffold_machine).requires(&[RequiresIndex]),
        tool!(learn_machine, learn::learn_machine).requires(&[RequiresTarget]).metadata(Metadata::None),
        tool!(challenge_observation, explain::challenge_observation).requires(&[RequiresTarget]).options(Options::Grouped),
        tool!(explain_why, explain::explain_why).options(Options::Grouped),
        check_tool!(check_reach, Reach, "Check reachability: bbN, return or 0xPC. emit_seed needs image + JSON."),
        check_tool!(check_bounds, Bounds, "Bound BLOCK:OPERAND and report known bits. return:REG joins returns."),
        check_tool!(check_assert, Assert, "Test BLOCK:FORMULA, e.g. return:rax<=31."),
        check_tool!(check_depends_on, DependsOn, "Test dependence: BLOCK:OPERAND:INPUT."),
        check_tool!(check_sink, Sink, "Check sink reachability: trap, device, indirect or block:bbN."),
        tool!(concolic_explore, concolic::concolic_explore),
        tool!(annotate_symbol, |args, ctx| overlay::write(overlay::Edit::Annotate, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(define_struct, |args, ctx| overlay::write(overlay::Edit::Define, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(add_site_note, |args, ctx| overlay::write(overlay::Edit::Note, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(overlay_apply_batch, |args, ctx| overlay::write(overlay::Edit::Batch, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(workspace_status, |args, ctx| overlay::write(overlay::Edit::Status, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(workspace_undo, |args, ctx| overlay::write(overlay::Edit::Undo, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(workspace_reload, |args, ctx| overlay::write(overlay::Edit::Reload, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(workspace_refresh, |args, ctx| overlay::write(overlay::Edit::Refresh, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(workspace_premise_accept, |args, ctx| overlay::write(overlay::Edit::PremiseAccept, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(workspace_premise_revoke, |args, ctx| overlay::write(overlay::Edit::PremiseRevoke, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(assumption_add, |args, ctx| overlay::write(overlay::Edit::AssumptionAdd, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(assumption_list, |args, ctx| overlay::write(overlay::Edit::AssumptionList, args, ctx))
            .requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(runtime_plan_probes, runtime::runtime_plan_probes).requires(&[RequiresIndex]).startup_only(),
        tool!(runtime_probe, runtime::runtime_probe).requires(&[RequiresLiveLinux]).startup_only(),
        tool!(runtime_diff_exec, runtime::runtime_diff_exec).requires(&[RequiresLiveLinux]).startup_only(),
        tool!(runtime_diverge, runtime::runtime_diverge).requires(&[RequiresLiveLinux]).startup_only(),
        tool!(runtime_session_start, runtime::runtime_session_start).requires(&[RequiresLiveRuntime]).startup_only(),
        tool!(runtime_session_inspect, runtime::runtime_session_inspect).requires(&[RequiresLiveRuntime]).startup_only(),
        tool!(runtime_session_control, runtime::runtime_session_control).requires(&[RequiresLiveRuntime]).startup_only(),
        tool!(runtime_session_close, runtime::runtime_session_close).requires(&[RequiresLiveRuntime]).startup_only(),
        tool!(runtime_session_extract_observations, runtime::runtime_session_extract_observations).requires(&[RequiresLiveRuntime]).startup_only(),
        tool!(patch_create, patch::patch_create).requires(&[RequiresTarget]).metadata(Metadata::None).startup_only(),
        tool!(patch_apply_inline, patch::patch_apply_inline).requires(&[RequiresTarget]).metadata(Metadata::None).startup_only(),
        tool!(patch_load, patch::patch_load).requires(&[RequiresTarget]).metadata(Metadata::None).startup_only(),
        tool!(patch_export, patch::patch_export).requires(&[RequiresTarget]).metadata(Metadata::None).startup_only(),
        tool!(patch_list, patch::patch_list).requires(&[RequiresTarget]).metadata(Metadata::None).startup_only(),
        tool!(patch_inspect, patch::patch_inspect).requires(&[RequiresTarget]).metadata(Metadata::None).startup_only(),
        tool!(patch_impact, patch::patch_impact).requires(&[RequiresTarget, RequiresIndex]).metadata(Metadata::None).startup_only(),
        tool!(patch_drop, patch::patch_drop).requires(&[RequiresTarget]).metadata(Metadata::None).startup_only(),
    ];
    SPECS
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use serde_json::json;

    use super::*;
    use crate::mcp::respond;

    #[test]
    fn registry_is_complete() {
        let mut names = BTreeSet::new();
        let all = StartupCapabilities { indexed: true, targeted: true, writable: true, live: true, live_linux: true };
        let listed = schema::tools(&all);
        let listed = listed["tools"].as_array().expect("tool definitions");
        assert_eq!(listed.len(), specs().len());
        for (spec, definition) in specs().iter().zip(listed) {
            assert!(names.insert(spec.name), "duplicate tool {}", spec.name);
            assert_eq!(definition["name"], spec.name);
            assert!(definition["description"].as_str().is_some_and(|text| !text.is_empty()));
            assert_eq!(definition["inputSchema"]["type"], "object");
            assert!(definition["inputSchema"]["properties"].is_object());
            // A non-optional function pointer is required by ToolSpec::new.
            let _: ToolHandler = spec.handler;
        }
    }

    #[test]
    fn missing_startup_capabilities_preserve_wire_errors() -> Result<(), String> {
        let mut overlay = overlay::State::default();
        let mut sessions = crate::runtime::session::SessionManager::new();
        let mut revisions = patch::RevisionStore::default();
        let mut call = |name, arguments| {
            let request = json!({"jsonrpc":"2.0", "id":7, "method":"tools/call", "params":{"name":name,"arguments":arguments}});
            respond(request.to_string().as_bytes(), 1, &mut None, None, None, &mut overlay, None, None, None, None, &mut sessions, &mut revisions, 4096)
                .expect("JSON-RPC response")
        };
        let no_index = "no active index; use --index at startup";
        let no_target = "no guest image was bound at MCP startup";
        for (name, args, message) in [
            ("index_stats", json!({}), no_index),
            ("audit", json!({"mode":"outlier_callers"}), no_index),
            ("read_image_bytes", json!({"address":0,"length":1}), no_target),
            ("eval_call_sites", json!({"target":"function"}), no_target),
        ] {
            let response = call(name, args);
            let content = &response["result"]["content"][0];
            assert_eq!(response["result"]["isError"], true);
            assert_eq!(content["type"], "text");
            let actual: Value = serde_json::from_str(content["text"].as_str().expect("MCP tool payload")).expect("decode tool payload");
            assert_eq!(actual, json!({"metadata":null,"output":message,"truncated":false,"original_bytes":message.len()}));
        }
        for (names, message) in [
            (&["runtime_plan_probes"][..], "runtime_plan_probes requires --index at startup"),
            (&["proof_frame", "annotate_symbol", "define_struct", "add_site_note", "overlay_apply_batch", "workspace_status", "workspace_undo", "workspace_reload", "workspace_refresh", "workspace_premise_accept", "workspace_premise_revoke", "assumption_add", "assumption_list"][..], "unknown tool"),
            (&["runtime_probe", "runtime_diff_exec", "runtime_diverge"][..], "live runtime requires --elf and --allow-live-runtime at startup"),
        ] {
            for name in names {
                assert_eq!(call(name, json!({})), json!({"jsonrpc":"2.0","id":7,"error":{"code":-32602,"message":message}}));
            }
        }
        for (name, args, message) in [
            ("runtime_plan_probes", json!([]), "expected an object"),
            ("runtime_probe", json!({"args":null}), "runtime arguments cannot be null"),
            ("annotate_symbol", json!({"include_contracts":null}), "include_contracts must be a boolean"),
        ] {
            assert_eq!(call(name, args), json!({"jsonrpc":"2.0","id":7,"error":{"code":-32602,"message":message}}));
        }
        Ok(())
    }
}
