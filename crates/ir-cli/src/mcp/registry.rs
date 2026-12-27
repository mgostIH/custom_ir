//! Slim 12-tool MCP publication, dispatch, and startup requirements.
use serde_json::Value;

use super::{Active, ToolContext, ToolResult, check, compare, evaluate, explain, inspect, invalid, overlay, patch, query, schema};

#[derive(Clone, Copy, PartialEq, Eq)]
#[allow(clippy::enum_variant_names)]
pub(super) enum Capability {
    RequiresIndex,
    RequiresTarget,
    RequiresWritableOverlay,
}
use Capability::*;

pub(super) struct StartupCapabilities {
    pub indexed: bool,
    pub targeted: bool,
    pub writable: bool,
}

impl StartupCapabilities {
    fn has(&self, requirement: Capability) -> bool {
        match requirement {
            RequiresIndex => self.indexed,
            RequiresTarget => self.targeted,
            RequiresWritableOverlay => self.writable,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Options { Flat, Grouped, Comparison }

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Metadata { None, Compact }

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

    pub fn visible(&self, startup: &StartupCapabilities) -> bool {
        !self.startup_only || self.capabilities.iter().all(|&capability| startup.has(capability))
    }

    pub fn invoke(&self, arguments: Value, context: &mut ToolContext<'_, '_, '_>) -> ToolResult {
        if self.startup_only
            && ((self.capabilities.contains(&RequiresWritableOverlay) && !context.overlay.writable())
                || (self.capabilities.contains(&RequiresTarget) && context.bound.is_none()))
        {
            return Err(invalid("unknown tool"));
        }
        (self.handler)(arguments, context)
    }

    pub fn startup_allowed(&self, context_writable: bool, context_targeted: bool) -> bool {
        !self.startup_only
            || ((!self.capabilities.contains(&RequiresWritableOverlay) || context_writable)
                && (!self.capabilities.contains(&RequiresTarget) || context_targeted))
    }

    // Handlers acquire resources at their validation point so a missing
    // binding never masks a malformed request.
    fn require<T>(&self, capability: Capability, value: Option<T>) -> Option<T> {
        assert!(self.capabilities.contains(&capability), "{} uses an undeclared startup requirement", self.name);
        value
    }

    pub fn requires_index(&self) -> bool {
        self.capabilities.contains(&RequiresIndex)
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
}

macro_rules! tool {
    ($name:ident, $handler:expr) => { ToolSpec::new(stringify!($name), || schema::$name(stringify!($name)), $handler) };
}

pub(super) fn specs() -> &'static [ToolSpec] {
    static SPECS: &[ToolSpec] = &[
        tool!(find_symbols, query::find_symbols).requires(&[RequiresIndex]),
        tool!(query_index, query::query_index).requires(&[RequiresIndex]),
        tool!(disasm, evaluate::disasm_around_pc).requires(&[RequiresTarget]).metadata(Metadata::None),
        tool!(read_image, evaluate::read_image).requires(&[RequiresTarget]).metadata(Metadata::None),
        tool!(inspect, inspect::inspect_target).requires(&[RequiresTarget]).options(Options::Grouped),
        tool!(explain_why, explain::explain_why).options(Options::Grouped),
        tool!(slice, |args, ctx| inspect::run(inspect::Kind::Slice, args, ctx)).requires(&[RequiresTarget]).options(Options::Grouped),
        tool!(annotate, overlay::annotate).requires(&[RequiresWritableOverlay]).startup_only(),
        tool!(eval, evaluate::eval_function).requires(&[RequiresTarget]),
        tool!(compare, compare::compare).options(Options::Comparison).metadata(Metadata::None),
        tool!(check, check::check).options(Options::Grouped),
        tool!(patch, patch::patch).requires(&[RequiresTarget]).metadata(Metadata::None).startup_only(),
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
    fn registry_is_complete_and_compact() {
        let expected = [
            "find_symbols", "query_index", "disasm", "read_image", "inspect", "explain_why",
            "slice", "annotate", "eval", "compare", "check", "patch",
        ];
        let mut names = BTreeSet::new();
        let all = StartupCapabilities { indexed: true, targeted: true, writable: true };
        let listed = schema::tools(&all);
        let bytes = serde_json::to_vec(&listed).expect("encode tools/list").len();
        assert!(bytes <= 16_000, "full 12-tool tools/list exceeded 16000B: {bytes}");
        let listed = listed["tools"].as_array().expect("tool definitions");
        assert_eq!(listed.len(), 12);
        assert_eq!(listed.len(), specs().len());
        for ((spec, definition), want) in specs().iter().zip(listed).zip(expected) {
            assert_eq!(spec.name, want);
            assert!(names.insert(spec.name), "duplicate tool {}", spec.name);
            assert_eq!(definition["name"], spec.name);
            assert!(definition["description"].as_str().is_some_and(|text| !text.is_empty()));
            assert_eq!(definition["inputSchema"]["type"], "object");
            assert!(definition["inputSchema"]["properties"].is_object());
            let _: ToolHandler = spec.handler;
        }
        let bare = schema::tools(&StartupCapabilities { indexed: false, targeted: false, writable: false });
        assert_eq!(bare["tools"].as_array().expect("bare tools").len(), 10);
    }

    #[test]
    fn missing_startup_capabilities_preserve_wire_errors() -> Result<(), String> {
        let mut overlay = overlay::State::default();
        let mut revisions = patch::RevisionStore::default();
        let mut call = |name, arguments| {
            let request = json!({"jsonrpc":"2.0", "id":7, "method":"tools/call", "params":{"name":name,"arguments":arguments}});
            respond(request.to_string().as_bytes(), 1, &mut None, None, None, &mut overlay, None, &mut revisions, 4096)
                .expect("JSON-RPC response")
        };
        let no_index = "no active index; use --index at startup";
        let no_target = "no guest image was bound at MCP startup";
        for (name, args, message) in [
            ("query_index", json!({"option":"stats"}), no_index),
            ("find_symbols", json!({"pattern":"foo"}), no_index),
            ("read_image", json!({"address":0,"length":1}), no_target),
            ("disasm", json!({"address":0}), no_target),
            ("eval", json!({"entry":"main"}), no_target),
            ("inspect", json!({"target":"main"}), no_target),
            ("slice", json!({"target":"main","direction":"backward","seed":"return"}), no_target),
            ("compare", json!({"left":{"symbol":"a"},"right":{"symbol":"b"}}), no_target),
            ("check", json!({"kind":"isa_safety","target":"a"}), no_target),
        ] {
            let response = call(name, args);
            let content = &response["result"]["content"][0];
            assert_eq!(response["result"]["isError"], true, "{name}: {response}");
            assert_eq!(content["type"], "text");
            let actual: Value = serde_json::from_str(content["text"].as_str().expect("MCP tool payload")).expect("decode tool payload");
            assert_eq!(actual, json!({"metadata":null,"output":message,"truncated":false,"original_bytes":message.len()}));
        }
        for name in ["annotate", "patch", "audit", "learn_machine", "runtime_probe", "proof_frame", "read_image_bytes", "decompile_pseudo", "eval_function", "patch_list"] {
            assert_eq!(call(name, json!({})), json!({"jsonrpc":"2.0","id":7,"error":{"code":-32602,"message":"unknown tool"}}), "{name}");
        }
        assert_eq!(
            call("annotate", json!({"include_contracts":null})),
            json!({"jsonrpc":"2.0","id":7,"error":{"code":-32602,"message":"unknown tool"}}),
        );
        Ok(())
    }
}
