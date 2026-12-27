//! Text view of the explanation tree. Interpret coordinates by their field, never by
//! magnitude or just the length of an array: block paths and intervals are not PCs.
use std::fmt;

use ir_analysis::Pc;
use ir_index::{SemanticContract, display};
use serde_json::Value;

#[derive(Clone, Copy, Default)]
pub(super) struct Context<'a> {
    pub contract: Option<&'a SemanticContract>,
    pub linked_targets: Option<&'a std::collections::BTreeSet<Pc>>,
    pub shape_offsets: bool,
}

pub(super) struct Detail<'a>(pub Context<'a>, pub &'a str, pub &'a Value);

impl fmt::Display for Detail<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self(context, key, value) = *self;
        let contract = context.contract;
        match value {
            Value::Object(fields) => {
                out.write_str("{")?;
                let mut separator = "";
                for (field, child) in fields.iter().filter(|(_, v)| !v.is_null()) {
                    write!(out, "{separator}{}=", display::text_token(field))?;
                    separator = ", ";
                    if matches!(key, "native_return_encoding" | "machine_return") && field == "kind"
                    {
                        out.write_str(key)?;
                    } else {
                        let role = match (key, field.as_str()) {
                            ("registers" | "fields", "table") => "component",
                            (_, "vptr") if fields.contains_key("edge_kind") => "vptr_value",
                            ("relative_reads" | "relative_writes", "start" | "end") => "offset",
                            ("regs", _) => "register_value",
                            ("field_writer", "base") if context.shape_offsets => "shape_offset",
                            ("field_writer", "target") => "dispatch_target",
                            ("publication", "cell") => "publication_cell",
                            _ => field,
                        };
                        write!(out, "{}", Detail(context, role, child))?;
                    }
                }
                out.write_str("}")
            }
            Value::Array(items) => {
                if key == "load"
                    && let [block, instruction] = items.as_slice()
                {
                    return write!(out, "bb{block}:{instruction}");
                }
                if matches!(
                    key,
                    "pc" | "source"
                        | "owner"
                        | "entry"
                        | "function"
                        | "target"
                        | "dispatch_target"
                        | "store"
                        | "writer"
                        | "binding"
                        | "allocator"
                        | "caller"
                        | "callee"
                        | "load_source"
                        | "requires_entry"
                        | "object"
                        | "initializer"
                        | "open_cfg_at"
                        | "open_cfg_target"
                        | "open_cfg_linked_target"
                ) && let [ctx, addr] = items.as_slice()
                    && let (Some(ctx), Some(addr)) = (ctx.as_u64(), addr.as_u64())
                {
                    let pc = Pc(ctx as u32, addr);
                    let contract = contract.filter(|_| {
                        key != "dispatch_target"
                            || context
                                .linked_targets
                                .is_some_and(|targets| targets.contains(&pc))
                    });
                    return write!(out, "{}", display::pc(contract, pc));
                }
                out.write_str("[")?;
                for (i, child) in items.iter().enumerate() {
                    if i != 0 {
                        out.write_str(", ")?;
                    }
                    let role = match (key, i) {
                        ("targets" | "subset", _) => "dispatch_target",
                        ("constructor", 1 | 2) | ("publication", 2) | ("installation", 0) => "pc",
                        ("publication", 0) => "publication_cell",
                        ("publications", _) => "publication",
                        ("writers", _) => "field_writer",
                        ("observed_targets", _) => "target_pc",
                        ("relative_reads" | "relative_writes", _) => key,
                        _ => "",
                    };
                    write!(out, "{}", Detail(context, role, child))?;
                }
                out.write_str("]")
            }
            Value::Number(n) if n.is_u64() => {
                let address = n.as_u64().expect("unsigned number");
                match key {
                    "shape_offset" => write!(out, "{}", display::Offset((address as i64).into())),
                    "table" | "linked_table" | "publication_cell" => {
                        if let Some(link) =
                            contract.and_then(|c| display::linked_address(c, address))
                        {
                            write!(out, "{link}")
                        } else {
                            write!(out, "{address:#x}")
                        }
                    }
                    "vtable" | "global_base" | "base" | "cell" | "coordinate" | "start" | "end" => {
                        write!(out, "{address:#x}")
                    }
                    // Runtime samples are not placed static addresses, even if numerically equal.
                    "load_base" | "entry" | "owner" | "callee" | "site_pc" | "target_pc"
                    | "target" | "witnessed_owner" | "receiver_addr" | "module" | "external"
                    | "vptr_value" | "register_value" | "return_reg" => write!(out, "{address:#x}"),
                    _ => write!(out, "{n}"),
                }
            }
            Value::String(s) => write!(out, "{}", display::text_token(s)),
            Value::Null | Value::Bool(_) | Value::Number(_) => write!(out, "{value}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn signed_writer_displacements_are_not_absolute_bases() {
        let data = json!({"writers":[{"base":(-8_i64) as u64}], "base":0xff});
        let context = Context {
            shape_offsets: true,
            ..Default::default()
        };
        let text = Detail(context, "", &data).to_string();
        assert!(
            text.contains("writers=[{base=-0x8}]") && text.contains("base=0xff"),
            "{text}"
        );
        assert!(
            Detail(Context::default(), "", &data)
                .to_string()
                .contains("base=0xfffffffffffffff8")
        );
    }

    #[test]
    fn dynamic_fields_and_values_cannot_inject_assignments() {
        let data = json!({"regs":{"r=0x1,s":2}, "description":"first, second=value\n"});
        let text = Detail(Context::default(), "", &data).to_string();
        assert!(text.contains(r#"regs={"r=0x1,s"=0x2}"#), "{text}");
        assert!(
            text.contains(r#"description="first, second=value\n""#),
            "{text}"
        );
    }

    #[test]
    fn installed_coordinates_keep_their_image_but_block_pairs_are_not_addresses() {
        let mut contract = SemanticContract::default();
        contract
            .linked_exports
            .push(ir_index::whole::LinkedLibrary {
                name: "shared.dll".into(),
                sha1: "a".repeat(40),
                exports_sha256: "b".repeat(64),
                declared: false,
                bound: 1,
                placement: ir_analysis::effects::Placement {
                    start: 0x2000,
                    end: 0x2100,
                    window: 0x8000,
                },
            });
        let evidence = json!({
            "chain":[{"owner":[0,0x8000], "source":[0,0x8010], "route":[0,2]}],
            "constructor":[3,[0,0x8020],[0,0x8030]],
            "generation":{"publication":[0x8040,4,[0,0x8050],5]},
            "stamps":[{"writer":[0,0x8060],"store":[0,0x8070],"table":0x8080}],
            "targets":[[0,0x80ff],[0,0x8100],[1,0xffff_ffff_8024_6000_u64]],
            "load":[0,2]
        });
        let targets = std::collections::BTreeSet::from([Pc(0, 0x80ff)]);
        let context = Context {
            contract: Some(&contract),
            linked_targets: Some(&targets),
            shape_offsets: false,
        };
        let shown = Detail(context, "", &evidence).to_string();
        let host = json!({"cell":0x8040, "coordinate":0x8040, "base":0x8040});
        let numeric = Detail(context, "", &host).to_string();
        assert!(
            numeric.contains("cell=0x8040")
                && numeric.contains("coordinate=0x8040")
                && numeric.contains("base=0x8040")
                && !numeric.contains("shared.dll"),
            "{numeric}"
        );
        for rva in [0, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x80, 0xff] {
            assert!(
                shown.contains(&format!("shared.dll+{rva:#x} ({:#x})", 0x2000 + rva)),
                "{shown}"
            );
        }
        for label in [
            "route=[0, 2]",
            "load=bb0:2",
            "0x8100/ctx0",
            "0xffffffff80246000/ctx1",
        ] {
            assert!(shown.contains(label), "{shown}");
        }
    }
}
