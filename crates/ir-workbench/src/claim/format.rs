use super::*;

#[derive(Clone, Debug, serde::Serialize)]
pub struct TacticCost {
    pub calls: usize,
    pub ticks: u64,
}

fn ser_goal<S: serde::Serializer>(v: &check::GoalKind, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(v.as_str())
}
fn ser_tactic<S: serde::Serializer>(v: &check::TacticKind, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(v.as_str())
}
fn ser_outcome<S: serde::Serializer>(v: &check::TacticOutcome, s: S) -> Result<S::Ok, S::Error> {
    s.serialize_str(v.as_str())
}

#[derive(Clone, Debug, serde::Serialize)]
pub struct TacticGoal {
    #[serde(serialize_with = "ser_goal")]
    pub kind: check::GoalKind,
    pub block: u32,
    pub operands: usize,
}

#[derive(Clone, Debug, serde::Serialize)]
pub struct TacticStep {
    pub goal: TacticGoal,
    #[serde(serialize_with = "ser_tactic")]
    pub tactic: check::TacticKind,
    pub budget: TacticCost,
    pub cost: TacticCost,
    #[serde(serialize_with = "ser_outcome")]
    pub outcome: check::TacticOutcome,
    pub contributed: bool,
    pub invariants: Vec<String>,
}

pub fn tactic_steps(trace: &check::Synthesis, open: bool) -> Vec<TacticStep> {
    trace
        .take()
        .into_iter()
        .map(|s| TacticStep {
            goal: TacticGoal { kind: s.goal, block: s.at.0, operands: s.operands },
            tactic: s.tactic,
            budget: TacticCost { calls: s.budget.0, ticks: s.budget.1 },
            cost: TacticCost { calls: s.cost.0, ticks: s.cost.1 },
            outcome: s.outcome,
            contributed: s.contributed && (!open || s.outcome == check::TacticOutcome::Witnessed),
            invariants: s.invariants,
        })
        .collect()
}

pub fn explain_steps(steps: &[TacticStep]) -> String {
    let mut text = String::new();
    for step in steps {
        text += &format!(
            "\n  {}: {} ({} calls, {} ticks)",
            step.tactic, step.outcome, step.cost.calls, step.cost.ticks
        );
        for clause in &step.invariants {
            text += "\n    ";
            text += clause;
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
