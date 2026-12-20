use super::*;
pub fn tactic_steps(trace: &check::Synthesis, open: bool) -> Vec<Value> {
    trace
        .take()
        .into_iter()
        .map(|s| {
            json!({
                "goal":{"kind":s.goal,"block":s.at.0,"operands":s.operands}, "tactic":s.tactic,
                "budget":{"calls":s.budget.0,"ticks":s.budget.1}, "cost":{"calls":s.cost.0,"ticks":s.cost.1},
                "outcome":s.outcome, "contributed":s.contributed && (!open || s.outcome == "witnessed"),
                "invariants":s.invariants,
            })
        })
        .collect()
}

pub fn explain_steps(steps: &[Value]) -> String {
    let mut text = String::new();
    for step in steps {
        text += &format!(
            "\n  {}: {} ({} calls, {} ticks)",
            step["tactic"].as_str().expect("tactic"),
            step["outcome"].as_str().expect("outcome"),
            step["cost"]["calls"],
            step["cost"]["ticks"]
        );
        for clause in step["invariants"].as_array().expect("invariants") {
            text += "\n    ";
            text += clause.as_str().expect("checked invariant");
        }
    }
    text
}

pub fn witness_json(w: &Witness) -> Value {
    json!({"provenance":"original_body_replay","parameters":w.params.iter().map(hex).collect::<Vec<_>>(),
        "registers":w.registers.iter().map(|(r,b)| (r.0,hex(b))).collect::<Vec<_>>(),
        "memory":w.memory,"values":w.values.iter().map(hex).collect::<Vec<_>>(),
        "input_replies":w.inputs.iter().enumerate().map(|(ordinal,r)|json!({
            "ordinal":ordinal,"block":r.site.0.0,"inst":r.site.1,"source":r.source,
            "width":r.value.width().bits(),"value":hex(&r.value),
            "invocation":r.invocation.0.iter().map(|call|json!({
                "caller":digest_hex(call.site.caller.bytes()),
                "site":format!("{:?}",call.site.site),"pc":ir_analysis::Pc::from(call.site.source),
                "machine_target":ir_analysis::Pc::from(call.site.machine_target),
                "linked_target":ir_analysis::Pc::from(call.site.linked_target),
                "resume":ir_analysis::Pc::from(call.site.resume),"occurrence":call.occurrence,
            })).collect::<Vec<_>>()
        })).collect::<Vec<_>>()})
}

pub fn witness_entry(witness: &Witness, arch: Option<&dyn Lifter>) -> String {
    let params: Vec<String> = witness.params.iter().map(hex).collect();
    let registers: Vec<String> = witness
        .registers
        .iter()
        .map(|(r, v)| match arch.and_then(|isa| isa.register(*r)) {
            Some(desc) => format!("{}={}", desc.name, hex(v)),
            None => format!("reg{}={}", r.0, hex(v)),
        })
        .collect();
    let mut parts = Vec::new();
    if !params.is_empty() {
        parts.push(format!("params [{}]", params.join(", ")));
    }
    if !registers.is_empty() {
        parts.push(format!("entry registers {}", registers.join(" ")));
    }
    if !witness.memory.is_empty() {
        let bytes = witness
            .memory
            .iter()
            .map(|(address, byte)| format!("{address:#x}={byte:#04x}"))
            .collect::<Vec<_>>();
        parts.push(format!("entry memory {}", bytes.join(" ")));
    }
    // Replay completes the projection's free entry values with zeros.
    let state = if parts.is_empty() {
        "(entry state the projection leaves free, replayed as zero)".to_owned()
    } else {
        parts.join(", ")
    };
    if witness.inputs.is_empty() {
        return state;
    }
    let replies: Vec<String> = witness
        .inputs
        .iter()
        .map(|reply| {
            format!(
                "bb{}[{}] source {} = {}",
                reply.site.0.0,
                reply.site.1,
                reply.source,
                hex(&reply.value)
            )
        })
        .collect();
    format!("{state}; input replies {}", replies.join(", "))
}

/// `0x`-prefixed hexadecimal of a value of any width.
pub fn hex(value: &Bits) -> String {
    let digits: String = value.to_le_bytes().iter().rev().map(|b| format!("{b:02x}")).collect();
    let digits = digits.trim_start_matches('0');
    format!("0x{}", if digits.is_empty() { "0" } else { digits })
}

pub fn bounds(value: AbsVal) -> String {
    let (Some((ulo, uhi)), Some((slo, shi)), Some((zero, one))) =
        (value.unsigned(), value.signed(), value.known_bits())
    else {
        return format!("{} bits: no bounds", value.width().bits());
    };
    format!("unsigned [{ulo:#x}, {uhi:#x}], signed [{slo}, {shi}], known zero {zero:#x} one {one:#x}")
}

/// An assertion constant as written back: decimal for signed comparisons and for
/// negative values, otherwise hexadecimal.
pub fn literal(cmp: Cmp, value: &BigInt) -> String {
    let signed = matches!(cmp, Cmp::Slt | Cmp::Sle | Cmp::Sgt | Cmp::Sge);
    if signed || *value < BigInt::from(0u8) {
        value.to_string()
    } else {
        format!("{value:#x}")
    }
}

/// `bbN`, followed by the label the query used if it differs.
pub fn shown_block(at: BlockId, text: &str) -> String {
    let number = format!("bb{}", at.0);
    if text == number {
        number
    } else {
        format!("{number} ({text})")
    }
}

/// `%N`, followed by the name the query used if it differs.
pub fn shown_value(value: ValueId, text: &str) -> String {
    let (number, text) = (format!("%{}", value.0), text.trim());
    if text == number {
        number
    } else {
        format!("{number} ({text})")
    }
}

pub(super) fn digest_hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    let mut text = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        write!(text, "{b:02x}").expect("string");
    }
    text
}
