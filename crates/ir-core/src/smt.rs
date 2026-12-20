//! SMT-LIB translation validation of acyclic bitvector IR.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::{Display, Write};

use crate::ast::{
    Access, BarrierReason, Binary, Edge, Function, Inst, Op, Operand, RegId, Term, TrapReason,
    Unary, ValueId, Width,
};
use crate::memory::{MemoryContract, RegisterEffect};
use crate::verify::verify;

/// Exports a satisfiability query for a counterexample to behavioral equivalence.
/// `unsat` proves equivalence; `sat` means some shared input or host behavior
/// distinguishes the functions. The functions must have identical parameter
/// widths, agree on the widths of shared registers, and be verified and acyclic.
/// A call suspends at its target and resumes with registers supplied by the host.
///
/// Default: ordinary memory and input reads are ordered but do not inspect or change registers.
/// Use `PreciseFaults` to compare register snapshots at their faults.
pub fn equivalence(left: &Function, right: &Function) -> Result<String, String> {
    equivalence_with_contract(left, right, MemoryContract::Normal)
}

/// Read results and arbitrary external register changes are shared by dynamic event ordinal.
/// Comparing the snapshot at *every* precise access checks all possible fault prefixes without
/// guessing a fault address. Return/jump/trap exits always compare the entire register bank.
pub fn equivalence_with_contract(
    left: &Function,
    right: &Function,
    contract: MemoryContract,
) -> Result<String, String> {
    verify(left).map_err(|error| format!("left: {error}"))?;
    verify(right).map_err(|error| format!("right: {error}"))?;
    if left
        .params
        .iter()
        .map(|p| p.width)
        .ne(right.params.iter().map(|p| p.width))
    {
        return Err("function parameter widths differ".into());
    }
    let orders = [topological_order(left)?, topological_order(right)?];

    let mut regs = BTreeMap::new();
    let mut read_widths = BTreeSet::new();
    let mut max_events = 0;
    let mut can_clobber = false;
    for function in [left, right] {
        let mut events = function
            .blocks
            .iter()
            .filter(|b| matches!(b.term, Term::Call { .. }))
            .count();
        can_clobber |= events != 0;
        for inst in function.blocks.iter().flat_map(|b| &b.insts) {
            can_clobber |= contract.register_effect(&inst.op) == RegisterEffect::Clobber;
            match inst.op {
                Op::Observe(_) => return Err("SMT exporter does not support replay observers".into()),
                Op::Fp(_) => {
                    return Err(
                        "SMT exporter supports bitvector operations, not floating point".into(),
                    );
                }
                Op::Havoc(_) => {
                    return Err("SMT exporter compares executions; havoc leaves a value no execution determines".into());
                }
                Op::ReadReg(id, width) | Op::WriteReg(id, width) => {
                    if regs.insert(id, width).is_some_and(|prior| prior != width) {
                        return Err(format!(
                            "functions disagree on the width of register {}",
                            id.0
                        ));
                    }
                }
                Op::ReadMem(access) => {
                    events += 1;
                    read_widths.insert(access.width);
                }
                Op::ReadInput(_, width) | Op::DeviceRead(_, width) => {
                    events += 1;
                    read_widths.insert(width);
                }
                Op::WriteMem(_) | Op::DeviceWrite(..) | Op::Trap(_) | Op::Barrier(_) => events += 1,
                Op::Const(_)
                | Op::Unary(_)
                | Op::Binary(_)
                | Op::Adc
                | Op::Sbb
                | Op::Select
                | Op::Extract { .. }
                | Op::Concat
                | Op::ZExt(_)
                | Op::SExt(_)
                | Op::Trunc(_)
                | Op::LaneMap { .. }
                | Op::ByteSelect => {}
            }
        }
        max_events = max_events.max(events);
    }
    let registers: Vec<_> = regs.into_iter().collect();
    // Even the terminal observation at ordinal max_events must fit without wrap.
    let ordinal_bits = bit_length(max_events);
    let mut smt = Smt::new(
        if (can_clobber && !registers.is_empty()) || !read_widths.is_empty() {
            "QF_UFBV"
        } else {
            "QF_BV"
        },
    );
    for (i, param) in left.params.iter().enumerate() {
        smt.declare(&format!("input_{i}"), None, param.width.bits());
    }
    smt.declare("probe", None, ordinal_bits);
    for width in read_widths {
        smt.declare(
            &format!("host_read_{}", width.bits()),
            Some(ordinal_bits),
            width.bits(),
        );
    }
    for &(id, width) in &registers {
        smt.declare(&format!("initial_reg_{}", id.0), None, width.bits());
        if can_clobber {
            smt.declare(
                &format!("host_reg_{}", id.0),
                Some(ordinal_bits),
                width.bits(),
            );
        }
    }

    let mut tags = HashMap::new();
    let model = Model {
        registers: &registers,
        ordinal_bits,
        contract,
    };
    let left_observations = lower(&mut smt, "l", left, &orders[0], &model, &mut tags);
    let right_observations = lower(&mut smt, "r", right, &orders[1], &model, &mut tags);
    compare(
        &mut smt,
        [&left_observations, &right_observations],
        &registers,
        bit_length(tags.len()),
    );
    Ok(smt.text)
}

fn bit_length(value: usize) -> u16 {
    (usize::BITS - value.leading_zeros()).max(1) as u16
}

fn topological_order(function: &Function) -> Result<Vec<usize>, String> {
    let mut incoming = vec![0_usize; function.blocks.len()];
    for edge in function.blocks.iter().flat_map(|b| b.term.edges()) {
        incoming[edge.block.0 as usize] += 1;
    }
    // The verified CFG is reachable from block 0, so no other block can be a root.
    let mut order = Vec::with_capacity(incoming.len());
    if incoming[0] == 0 {
        order.push(0);
    }
    let mut cursor = 0;
    while let Some(&block) = order.get(cursor) {
        for edge in function.blocks[block].term.edges() {
            let dest = edge.block.0 as usize;
            incoming[dest] -= 1;
            if incoming[dest] == 0 {
                order.push(dest);
            }
        }
        cursor += 1;
    }
    if order.len() != incoming.len() {
        return Err("SMT equivalence requires an acyclic CFG".into());
    }
    Ok(order)
}

struct Smt {
    text: String,
    next: usize,
}

#[derive(Clone, Copy)]
enum Sort {
    Bool,
    Bv(u32),
}

impl From<u16> for Sort {
    fn from(bits: u16) -> Self {
        Self::Bv(u32::from(bits))
    }
}

impl Display for Sort {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Bool => f.write_str("Bool"),
            Self::Bv(bits) => write!(f, "(_ BitVec {bits})"),
        }
    }
}

impl Smt {
    fn new(logic: &str) -> Self {
        Self {
            text: format!("(set-logic {logic})\n"),
            next: 0,
        }
    }

    fn declare(&mut self, name: &str, arg: Option<u16>, bits: u16) {
        write!(self.text, "(declare-fun {name} (").expect("writing to String");
        if let Some(bits) = arg {
            write!(self.text, "{}", Sort::from(bits)).expect("writing to String");
        }
        writeln!(self.text, ") {})", Sort::from(bits)).expect("writing to String");
    }

    fn define(&mut self, name: &str, sort: impl Into<Sort>, expr: impl Display) {
        writeln!(self.text, "(define-fun {name} () {} {expr})", sort.into())
            .expect("writing to String");
    }

    fn temp(&mut self, sort: impl Into<Sort>, expr: impl Display) -> String {
        let name = format!("t_{}", self.next);
        self.next += 1;
        self.define(&name, sort, expr);
        name
    }
}

fn bv(value: impl Display, bits: u16) -> String {
    format!("(_ bv{value} {bits})")
}

fn extract(expr: &str, lo: u16, bits: u16) -> String {
    format!("((_ extract {} {lo}) {expr})", lo + (bits - 1))
}

fn widen(expr: &str, from: u16, to: u16, signed: bool) -> String {
    if from == to {
        return expr.to_owned();
    }
    let op = if signed { "sign_extend" } else { "zero_extend" };
    format!("((_ {op} {}) {expr})", to - from)
}

struct Value {
    expr: String,
    bits: u16,
}

impl Value {
    fn widened(&self, bits: u16) -> String {
        widen(&self.expr, self.bits, bits, false)
    }
}

struct Values<'a> {
    side: &'a str,
    widths: HashMap<ValueId, Width>,
}

impl Values<'_> {
    fn name(&self, id: ValueId) -> String {
        format!("{}_v{}", self.side, id.0)
    }

    fn arg(&self, operand: &Operand) -> Value {
        match operand {
            Operand::Imm(bits) => Value {
                expr: bv(bits, bits.width().bits()),
                bits: bits.width().bits(),
            },
            Operand::Value(id) => Value {
                expr: self.name(*id),
                bits: self.widths[id].bits(),
            },
        }
    }
}

#[derive(Eq, Hash, PartialEq)]
enum Tag<'a> {
    ReadMem(Access),
    WriteMem(Access),
    ReadInput(u32, Width),
    DeviceRead(u32, Width),
    DeviceWrite(u32, Width),
    Trap(TrapReason),
    Barrier(BarrierReason),
    Return(&'a [Width]),
    IndirectJump,
    Call,
    TrapExit(TrapReason),
}

struct Observation {
    selected: String,
    tag: usize,
    args: Vec<Value>,
    regs: Vec<String>,
}

struct State {
    ordinal: String,
    regs: Vec<String>,
}

struct Incoming<'a> {
    guard: String,
    from: usize,
    edge: &'a Edge,
}

struct Model<'a> {
    registers: &'a [(RegId, Width)],
    ordinal_bits: u16,
    contract: MemoryContract,
}
impl Model<'_> {
    fn advance(&self, smt: &mut Smt, state: &mut State, clobber: bool) {
        if clobber {
            for ((id, width), reg) in self.registers.iter().zip(&mut state.regs) {
                *reg = smt.temp(
                    width.bits(),
                    format_args!("(host_reg_{} {})", id.0, state.ordinal),
                );
            }
        }
        state.ordinal = smt.temp(
            self.ordinal_bits,
            format_args!("(bvadd {} {})", state.ordinal, bv(1, self.ordinal_bits)),
        );
    }
}

fn lower<'f>(
    smt: &mut Smt,
    side: &str,
    function: &'f Function,
    order: &[usize],
    model: &Model<'_>,
    tags: &mut HashMap<Tag<'f>, usize>,
) -> Vec<Observation> {
    let Model {
        registers,
        ordinal_bits,
        contract,
    } = *model;
    let mut values = Values {
        side,
        widths: HashMap::new(),
    };
    for (i, param) in function.params.iter().enumerate() {
        values.widths.insert(param.id, param.width);
        smt.define(
            &values.name(param.id),
            param.width.bits(),
            format_args!("input_{i}"),
        );
    }

    let mut incoming: Vec<Vec<Incoming<'f>>> = (0..order.len()).map(|_| Vec::new()).collect();
    let mut ends: Vec<Option<State>> = (0..order.len()).map(|_| None).collect();
    let mut observations = Vec::new();
    for &index in order {
        let block = &function.blocks[index];
        let pred = std::mem::take(&mut incoming[index]);
        let (active, mut state) = if index == 0 {
            (
                "true".to_owned(),
                State {
                    ordinal: bv(0, ordinal_bits),
                    regs: registers
                        .iter()
                        .map(|(id, _)| format!("initial_reg_{}", id.0))
                        .collect(),
                },
            )
        } else {
            let active = if let [edge] = pred.as_slice() {
                edge.guard.clone()
            } else {
                let arms: Vec<_> = pred.iter().map(|p| p.guard.as_str()).collect();
                smt.temp(Sort::Bool, format_args!("(or {})", arms.join(" ")))
            };
            let ordinal = phi(smt, ordinal_bits, &pred, |p| {
                ends[p.from]
                    .as_ref()
                    .expect("lowered predecessor")
                    .ordinal
                    .clone()
            });
            let regs = registers
                .iter()
                .enumerate()
                .map(|(i, (_, width))| {
                    phi(smt, width.bits(), &pred, |p| {
                        ends[p.from].as_ref().expect("lowered predecessor").regs[i].clone()
                    })
                })
                .collect();
            for (i, param) in block.params.iter().enumerate() {
                let expr = phi(smt, param.width.bits(), &pred, |p| {
                    values.arg(&p.edge.args[i]).expr
                });
                smt.define(&values.name(param.id), param.width.bits(), expr);
                values.widths.insert(param.id, param.width);
            }
            (active, State { ordinal, regs })
        };
        let mut observe = |smt: &mut Smt, state: &State, tag, args, snapshot: bool| {
            let next_tag = tags.len() + 1; // Zero represents no observation at the probe.
            let tag = *tags.entry(tag).or_insert(next_tag);
            let selected = smt.temp(
                Sort::Bool,
                format_args!("(and {active} (= {} probe))", state.ordinal),
            );
            observations.push(Observation {
                selected,
                tag,
                args,
                regs: if snapshot {
                    state.regs.clone()
                } else {
                    Vec::new()
                },
            });
        };
        for inst in &block.insts {
            if inst.op.is_pure() {
                let arg = |operand| values.arg(operand);
                let args: &mut [Value] = match inst.args.as_slice() {
                    [] => &mut [],
                    [a] => &mut [arg(a)],
                    [a, b] => &mut [arg(a), arg(b)],
                    [a, b, c] => &mut [arg(a), arg(b), arg(c)],
                    _ => unreachable!("verified instruction arity"),
                };
                pure(smt, &values, inst, args);
            } else {
                let tag = match inst.op {
                    Op::ReadReg(id, _) => {
                        let i = register_index(registers, id);
                        let result = inst.results[0];
                        smt.define(&values.name(result.id), result.width.bits(), &state.regs[i]);
                        values.widths.insert(result.id, result.width);
                        continue;
                    }
                    Op::WriteReg(id, _) => {
                        let i = register_index(registers, id);
                        state.regs[i] = values.arg(&inst.args[0]).expr;
                        continue;
                    }
                    Op::ReadMem(access) => Tag::ReadMem(access),
                    Op::WriteMem(access) => Tag::WriteMem(access),
                    Op::ReadInput(id, width) => Tag::ReadInput(id, width),
                    Op::DeviceRead(id, width) => Tag::DeviceRead(id, width),
                    Op::DeviceWrite(id, width) => Tag::DeviceWrite(id, width),
                    Op::Trap(reason) => Tag::Trap(reason),
                    Op::Barrier(kind) => Tag::Barrier(kind),
                    Op::Havoc(_) | Op::Observe(_) => unreachable!("non-executable operation rejected before encoding"),
                    Op::Const(_)
                    | Op::Unary(_)
                    | Op::Binary(_)
                    | Op::Adc
                    | Op::Sbb
                    | Op::Select
                    | Op::Extract { .. }
                    | Op::Concat
                    | Op::ZExt(_)
                    | Op::SExt(_)
                    | Op::Trunc(_)
                    | Op::LaneMap { .. }
                    | Op::Fp(_)
                    | Op::ByteSelect => unreachable!("classified as pure"),
                };
                let mut args: Vec<_> = inst
                    .args
                    .iter()
                    .map(|operand| values.arg(operand))
                    .collect();
                if matches!(tag, Tag::ReadMem(_) | Tag::WriteMem(_)) {
                    args[0] = address(&args[0]);
                }
                let effect = contract.register_effect(&inst.op);
                observe(smt, &state, tag, args, effect != RegisterEffect::Preserve);
                if let [result] = inst.results.as_slice() {
                    let bits = result.width.bits();
                    smt.define(
                        &values.name(result.id),
                        bits,
                        format_args!("(host_read_{bits} {})", state.ordinal),
                    );
                }
                model.advance(smt, &mut state, effect == RegisterEffect::Clobber);
            }
            for result in &inst.results {
                values.widths.insert(result.id, result.width);
            }
        }
        let mut send = |edge: &'f Edge, guard| {
            incoming[edge.block.0 as usize].push(Incoming {
                guard,
                from: index,
                edge,
            });
        };
        match &block.term {
            Term::Jump(edge) => send(edge, active.clone()),
            Term::BranchIf { cond, yes, no } => {
                let cond = values.arg(cond);
                let yes_guard = smt.temp(
                    Sort::Bool,
                    format_args!("(and {active} (= {} #b1))", cond.expr),
                );
                let no_guard = smt.temp(
                    Sort::Bool,
                    format_args!("(and {active} (= {} #b0))", cond.expr),
                );
                send(yes, yes_guard);
                send(no, no_guard);
            }
            Term::Return(args) => observe(
                smt,
                &state,
                Tag::Return(&function.returns),
                args.iter().map(|v| values.arg(v)).collect(),
                true,
            ),
            Term::IndirectJump { context, target } => observe(
                smt,
                &state,
                Tag::IndirectJump,
                vec![values.arg(context), address(&values.arg(target))],
                true,
            ),
            Term::TrapExit(reason) => observe(smt, &state, Tag::TrapExit(*reason), vec![], true),
            Term::Call {
                context,
                target,
                continuation,
            } => {
                observe(
                    smt,
                    &state,
                    Tag::Call,
                    vec![values.arg(context), address(&values.arg(target))],
                    true,
                );
                model.advance(smt, &mut state, true);
                send(continuation, active.clone());
            }
        }
        ends[index] = Some(state);
    }
    observations
}

fn register_index(regs: &[(RegId, Width)], id: RegId) -> usize {
    regs.binary_search_by_key(&id, |(reg, _)| *reg)
        .expect("collected register")
}

fn address(value: &Value) -> Value {
    Value {
        expr: value.widened(64),
        bits: 64,
    }
}

fn phi(
    smt: &mut Smt,
    bits: u16,
    pred: &[Incoming<'_>],
    mut value: impl FnMut(&Incoming<'_>) -> String,
) -> String {
    let (last, arms) = pred.split_last().expect("reachable non-entry block");
    let default = value(last);
    let arms: Vec<_> = arms
        .iter()
        .filter_map(|p| {
            let expr = value(p);
            (expr != default).then_some((p.guard.as_str(), expr))
        })
        .collect();
    if arms.is_empty() {
        default
    } else {
        // Predecessor conditions are mutually exclusive. When none holds, the
        // merged value is irrelevant, so use the last input as the default.
        smt.temp(bits, mux(arms, default))
    }
}

fn mux<'a>(arms: impl IntoIterator<Item = (&'a str, String)>, default: String) -> String {
    let mut expr = String::new();
    let mut closers = 0;
    for (guard, value) in arms {
        if value != default {
            write!(expr, "(ite {guard} {value} ").expect("writing to String");
            closers += 1;
        }
    }
    expr.push_str(&default);
    expr.extend(std::iter::repeat_n(')', closers));
    expr
}

fn compare(smt: &mut Smt, sides: [&[Observation]; 2], registers: &[(RegId, Width)], tag_bits: u16) {
    // The symbolic probe may select any observation, including the terminal one.
    // At most one guard holds per side: the DAG executes one path and its ordinal
    // increases once per host operation. A missing observation has tag zero.
    let fields = sides
        .iter()
        .flat_map(|side| side.iter())
        .map(|o| o.args.len())
        .max()
        .unwrap_or(0);
    let mut differences = Vec::with_capacity(1 + fields + registers.len());
    let mut column = |bits, field: &dyn Fn(&Observation) -> String| {
        let zero = bv(0, bits);
        let [left, right] = sides.map(|side| {
            mux(
                side.iter().map(|o| (o.selected.as_str(), field(o))),
                zero.clone(),
            )
        });
        differences.push(smt.temp(Sort::Bool, format_args!("(distinct {left} {right})")));
    };
    column(tag_bits, &|obs| bv(obs.tag, tag_bits));
    for i in 0..fields {
        let bits = sides
            .iter()
            .flat_map(|side| side.iter())
            .filter_map(|o| o.args.get(i))
            .map(|arg| arg.bits)
            .max()
            .expect("observed field");
        column(bits, &|obs| {
            obs.args
                .get(i)
                .map_or_else(|| bv(0, bits), |arg| arg.widened(bits))
        });
    }
    for (i, (_, width)) in registers.iter().enumerate() {
        column(width.bits(), &|obs| {
            obs.regs
                .get(i)
                .cloned()
                .unwrap_or_else(|| bv(0, width.bits()))
        });
    }
    if let [only] = differences.as_slice() {
        writeln!(smt.text, "(assert {only})").expect("writing to String");
    } else {
        writeln!(smt.text, "(assert (or {}))", differences.join(" ")).expect("writing to String");
    }
    smt.text.push_str("(check-sat)\n");
}

fn pure(smt: &mut Smt, values: &Values<'_>, inst: &Inst, args: &mut [Value]) {
    let expr = match &inst.op {
        Op::Const(bits) => bv(bits, bits.width().bits()),
        Op::Unary(op) => unary(smt, *op, &mut args[0]),
        Op::Binary(op) => binary(*op, &args[0].expr, &args[1].expr, args[0].bits),
        Op::Adc | Op::Sbb => {
            carry(smt, values, inst, args);
            return;
        }
        Op::Select => format!(
            "(ite (= {} #b1) {} {})",
            args[0].expr, args[1].expr, args[2].expr
        ),
        Op::Extract { lo, width } => extract(&args[0].expr, *lo, width.bits()),
        Op::Concat => format!("(concat {} {})", args[0].expr, args[1].expr),
        Op::ZExt(width) | Op::SExt(width) => widen(
            &args[0].expr,
            args[0].bits,
            width.bits(),
            matches!(inst.op, Op::SExt(_)),
        ),
        Op::Trunc(width) => extract(&args[0].expr, 0, width.bits()),
        Op::LaneMap { lane, op } => {
            materialize(smt, args);
            let width = args[0].bits;
            let lane = lane.bits();
            let parts: Vec<_> = (0..width / lane)
                .rev()
                .map(|i| {
                    let lo = i * lane;
                    binary(
                        *op,
                        &extract(&args[0].expr, lo, lane),
                        &extract(&args[1].expr, lo, lane),
                        lane,
                    )
                })
                .collect();
            concatenate(&parts)
        }
        Op::ByteSelect => {
            materialize(smt, args);
            byte_select(smt, &args[0], &args[1])
        }
        Op::Fp(_) => unreachable!("floating point rejected before bitvector encoding"),
        Op::Havoc(_) | Op::Observe(_) => unreachable!("non-executable operation rejected before encoding"),
        Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => unreachable!("classified as architectural"),
    };
    let result = inst.results[0];
    smt.define(&values.name(result.id), result.width.bits(), expr);
}

// Nested lane/count expressions should use a name rather than repeat a literal.
fn materialize(smt: &mut Smt, args: &mut [Value]) {
    for arg in args {
        if arg.expr.starts_with('(') {
            arg.expr = smt.temp(arg.bits, &arg.expr);
        }
    }
}

fn binary(op: Binary, a: &str, b: &str, bits: u16) -> String {
    let mnemonic = match op {
        Binary::Add => "bvadd",
        Binary::Sub => "bvsub",
        Binary::Mul => "bvmul",
        Binary::UDiv => "bvudiv",
        // SMT-LIB already specifies the IR's sign-dependent quotient at zero.
        Binary::SDiv => "bvsdiv",
        Binary::URem => "bvurem",
        Binary::SRem => "bvsrem",
        Binary::And => "bvand",
        Binary::Or => "bvor",
        Binary::Xor => "bvxor",
        Binary::Shl => "bvshl",
        Binary::LShr => "bvlshr",
        Binary::AShr => "bvashr",
        Binary::Eq => "=",
        Binary::Ne => "distinct",
        Binary::ULt => "bvult",
        Binary::ULe => "bvule",
        Binary::SLt => "bvslt",
        Binary::SLe => "bvsle",
        Binary::Rol | Binary::Ror => {
            let n = bv(bits, bits);
            let (first, second) = if op == Binary::Rol {
                ("bvshl", "bvlshr")
            } else {
                ("bvlshr", "bvshl")
            };
            return format!(
                "(let ((rot (bvurem {b} {n}))) (bvor ({first} {a} rot) ({second} {a} (bvsub {n} rot))))"
            );
        }
    };
    if op.is_comparison() {
        format!("(ite ({mnemonic} {a} {b}) #b1 #b0)")
    } else {
        format!("({mnemonic} {a} {b})")
    }
}

fn carry(smt: &mut Smt, values: &Values<'_>, inst: &Inst, args: &[Value]) {
    let [a, b, input] = args else {
        unreachable!("verified carry operands")
    };
    let [result, carry, overflow] = inst.results.as_slice() else {
        unreachable!("verified carry results")
    };
    let bits = a.bits;
    let subtract = matches!(inst.op, Op::Sbb);
    let arithmetic = if subtract { "bvsub" } else { "bvadd" };
    let wide = smt.temp(Sort::Bv(u32::from(bits) + 1), format_args!(
        "({arithmetic} ({arithmetic} ((_ zero_extend 1) {}) ((_ zero_extend 1) {})) ((_ zero_extend {bits}) {}))",
        a.expr, b.expr, input.expr,
    ));
    let result_name = values.name(result.id);
    smt.define(&result_name, bits, extract(&wide, 0, bits));
    smt.define(&values.name(carry.id), 1_u16, extract(&wide, bits, 1));
    let a_sign = extract(&a.expr, bits - 1, 1);
    let b_sign = extract(&b.expr, bits - 1, 1);
    let result_sign = extract(&result_name, bits - 1, 1);
    let relation = if subtract { "distinct" } else { "=" };
    smt.define(
        &values.name(overflow.id),
        1_u16,
        format_args!(
            "(ite (and ({relation} {a_sign} {b_sign}) (distinct {result_sign} {a_sign})) #b1 #b0)"
        ),
    );
}

fn unary(smt: &mut Smt, op: Unary, arg: &mut Value) -> String {
    match op {
        Unary::Not => format!("(bvnot {})", arg.expr),
        Unary::Neg => format!("(bvneg {})", arg.expr),
        Unary::Popcnt => {
            materialize(smt, std::slice::from_mut(arg));
            let mut count = String::new();
            popcount(&mut count, &arg.expr, 0, arg.bits, arg.bits);
            count
        }
        Unary::Clz | Unary::Ctz => zero_count(smt, arg, op == Unary::Clz),
    }
}

fn popcount(out: &mut String, expr: &str, lo: u16, bits: u16, result_bits: u16) {
    let count_bits = bit_length(usize::from(bits));
    if count_bits != result_bits {
        write!(out, "((_ zero_extend {}) ", result_bits - count_bits).expect("writing to String");
    }
    if bits == 1 {
        write!(out, "((_ extract {lo} {lo}) {expr})").expect("writing to String");
    } else {
        let low = bits / 2;
        out.push_str("(bvadd ");
        popcount(out, expr, lo, low, count_bits);
        out.push(' ');
        popcount(out, expr, lo + low, bits - low, count_bits);
        out.push(')');
    }
    if count_bits != result_bits {
        out.push(')');
    }
}

fn zero_count(smt: &mut Smt, arg: &Value, leading: bool) -> String {
    let bits = arg.bits;
    if bits == 1 {
        return format!("(bvnot {})", arg.expr);
    }
    // Greedily test power-of-two chunks. A zero chunk can be shifted out
    // without losing the first set bit; the shift decisions form the count.
    let count_bits = bit_length(usize::from(bits - 1));
    let mut decisions = Vec::with_capacity(usize::from(count_bits));
    let mut current = arg.expr.clone();
    for i in (0..count_bits).rev() {
        let size = 1_u16 << i;
        let lo = if leading { bits - size } else { 0 };
        let chunk = extract(&current, lo, size);
        let empty = smt.temp(Sort::Bool, format_args!("(= {chunk} {})", bv(0, size)));
        decisions.push(format!("(ite {empty} #b1 #b0)"));
        if i != 0 {
            let direction = if leading { "bvshl" } else { "bvlshr" };
            current = smt.temp(
                bits,
                format_args!(
                    "(ite {empty} ({direction} {current} {}) {current})",
                    bv(size, bits)
                ),
            );
        }
    }
    let nonzero = widen(&concatenate(&decisions), count_bits, bits, false);
    format!(
        "(ite (= {} {}) {} {nonzero})",
        arg.expr,
        bv(0, bits),
        bv(bits, bits)
    )
}

fn byte_select(smt: &mut Smt, source: &Value, indices: &Value) -> String {
    // Indices can address at most 256 bytes. The shift amount needs at least
    // eleven bits so multiplication by eight cannot wrap (even for bv8 input).
    let bits = source.bits.clamp(16, 2048);
    let selected = if source.bits > bits {
        smt.temp(bits, extract(&source.expr, 0, bits))
    } else if source.bits < bits {
        smt.temp(bits, source.widened(bits))
    } else {
        source.expr.clone()
    };
    let parts: Vec<_> = (0..indices.bits / 8)
        .rev()
        .map(|i| {
            let index = widen(&extract(&indices.expr, i * 8, 8), 8, bits, false);
            format!(
                "((_ extract 7 0) (bvlshr {selected} (bvshl {index} {})))",
                bv(3, bits)
            )
        })
        .collect();
    concatenate(&parts)
}

fn concatenate(parts: &[String]) -> String {
    fn emit(out: &mut String, parts: &[String]) {
        if let [part] = parts {
            out.push_str(part);
        } else {
            let (high, low) = parts.split_at(parts.len() / 2);
            out.push_str("(concat ");
            emit(out, high);
            out.push(' ');
            emit(out, low);
            out.push(')');
        }
    }
    debug_assert!(!parts.is_empty());
    let mut out = String::new();
    emit(&mut out, parts);
    out
}
