use std::collections::{BTreeMap, BTreeSet, HashMap, btree_map, hash_map::Entry};
use std::ops::Range;

use crate::ast::{Access, Binding, BlockId, Edge, FpKind, Function, ObservationOp, Op, Operand, Term, ValueId, Width};
use crate::observation::{ReplayLayout, StatusBinding};
use crate::verified::{DefSite, ValueDef, VerifiedFacts};

/// Check an operation's operand widths and infer its ordered result widths.
///
/// This checks only the operation signature, not SSA uses or register consistency.
pub fn result_widths(op: &Op, args: &[Width]) -> Result<Vec<Width>, String> {
    Ok(infer_widths(op, args, |&width| Ok(width))?
        .as_slice()
        .to_vec())
}

// Avoid allocating a result vector for each instruction during verification.
enum Results {
    None,
    Single(Width),
    Pair([Width; 2]),
    Flagged([Width; 3]),
}

impl Results {
    fn as_slice(&self) -> &[Width] {
        match self {
            Self::None => &[],
            Self::Single(width) => std::slice::from_ref(width),
            Self::Pair(widths) => widths,
            Self::Flagged(widths) => widths,
        }
    }
}

fn infer_widths<T>(
    op: &Op,
    args: &[T],
    width_of: impl Fn(&T) -> Result<Width, String>,
) -> Result<Results, String> {
    let at = |i: usize| width_of(&args[i]);
    let arity = |expected| check_arity("operand", args.len(), expected);

    Ok(match op {
        Op::Const(bits) => {
            arity(0)?;
            Results::Single(bits.width())
        }
        Op::Unary(_) => {
            arity(1)?;
            Results::Single(at(0)?)
        }
        Op::Binary(binary) => {
            arity(2)?;
            let width = at(0)?;
            check_width(at(1)?, width)?;
            Results::Single(if binary.is_comparison() {
                Width::B1
            } else {
                width
            })
        }
        Op::Adc | Op::Sbb => {
            arity(3)?;
            let width = at(0)?;
            check_width(at(1)?, width)?;
            check_width(at(2)?, Width::B1)?;
            Results::Flagged([width, Width::B1, Width::B1])
        }
        Op::Select => {
            arity(3)?;
            check_width(at(0)?, Width::B1)?;
            let width = at(1)?;
            check_width(at(2)?, width)?;
            Results::Single(width)
        }
        Op::Extract { lo, width } => {
            arity(1)?;
            let input = at(0)?.bits();
            if lo.checked_add(width.bits()).is_none_or(|end| end > input) {
                return Err(format!(
                    "extract offset {lo} with width {} exceeds bv{input}",
                    width.bits()
                ));
            }
            Results::Single(*width)
        }
        Op::Concat => {
            arity(2)?;
            let high = at(0)?.bits();
            let low = at(1)?.bits();
            let width = high.checked_add(low).and_then(Width::new).ok_or_else(|| {
                format!(
                    "unsupported concatenation width {}",
                    u32::from(high) + u32::from(low)
                )
            })?;
            Results::Single(width)
        }
        Op::ZExt(width) | Op::SExt(width) => {
            arity(1)?;
            let input = at(0)?.bits();
            if width.bits() < input {
                return Err(format!("cannot extend bv{input} to bv{}", width.bits()));
            }
            Results::Single(*width)
        }
        Op::Trunc(width) => {
            arity(1)?;
            let input = at(0)?.bits();
            if width.bits() > input {
                return Err(format!("cannot truncate bv{input} to bv{}", width.bits()));
            }
            Results::Single(*width)
        }
        Op::LaneMap { lane, op } => {
            arity(2)?;
            let width = at(0)?;
            check_width(at(1)?, width)?;
            if op.is_comparison() {
                return Err(format!("lane_map cannot use comparison {}", op.name()));
            }
            if !width.bits().is_multiple_of(lane.bits()) {
                return Err(format!(
                    "bv{} lanes do not divide bv{}",
                    lane.bits(),
                    width.bits()
                ));
            }
            Results::Single(width)
        }
        Op::ByteSelect => {
            arity(2)?;
            let width = at(0)?;
            check_width(at(1)?, width)?;
            if !width.bits().is_multiple_of(8) {
                return Err(format!(
                    "byte_select requires whole bytes, found bv{}",
                    width.bits()
                ));
            }
            Results::Single(width)
        }
        Op::Fp(fp) => {
            let float = fp.format.width();
            let (input, count) = match fp.kind {
                FpKind::Add
                | FpKind::Sub
                | FpKind::Mul
                | FpKind::Div
                | FpKind::Eq
                | FpKind::Lt
                | FpKind::Le
                | FpKind::Unordered => (float, 2),
                FpKind::Fma => (float, 3),
                FpKind::Sqrt | FpKind::Convert(_) => (float, 1),
                FpKind::ToInt { width, .. } => {
                    check_fp_int_width(width)?;
                    (float, 1)
                }
                FpKind::FromInt { width, .. } => {
                    check_fp_int_width(width)?;
                    (width, 1)
                }
            };
            arity(count + 1)?;
            for i in 0..count {
                check_width(at(i)?, input)?;
            }
            check_width(at(count)?, Width::B3)?;
            Results::Pair([fp.result_width(), Width::B5])
        }
        Op::ReadReg(_, width) | Op::ReadInput(_, width) | Op::DeviceRead(_, width) | Op::Havoc(width) => {
            arity(0)?;
            Results::Single(*width)
        }
        Op::Observe(ObservationOp::RequireValid(_) | ObservationOp::Invalidate(_)) => {
            arity(0)?;
            Results::None
        }
        Op::Observe(ObservationOp::WriteStatus(_)) => {
            arity(2)?;
            check_width(at(0)?, Width::B1)?;
            check_width(at(1)?, Width::B1)?;
            Results::None
        }
        Op::Observe(ObservationOp::RequireConcrete(width))
        | Op::WriteReg(_, width) | Op::DeviceWrite(_, width) => {
            arity(1)?;
            check_width(at(0)?, *width)?;
            Results::None
        }
        Op::ReadMem(access) => {
            arity(1)?;
            check_access(access)?;
            check_address(at(0)?, "memory address")?;
            Results::Single(access.width)
        }
        Op::WriteMem(access) => {
            arity(2)?;
            check_access(access)?;
            check_address(at(0)?, "memory address")?;
            check_width(at(1)?, access.width)?;
            Results::None
        }
        Op::Trap(_) | Op::Barrier(_) => {
            arity(0)?;
            Results::None
        }
    })
}

fn check_arity(kind: &str, actual: usize, expected: usize) -> Result<(), String> {
    if actual != expected {
        return Err(format!("expected {expected} {kind}(s), found {actual}"));
    }
    Ok(())
}

fn check_width(actual: Width, expected: Width) -> Result<(), String> {
    if actual != expected {
        return Err(format!(
            "expected bv{}, found bv{}",
            expected.bits(),
            actual.bits()
        ));
    }
    Ok(())
}

fn check_fp_int_width(width: Width) -> Result<(), String> {
    if width.bits() > 64 {
        return Err(format!(
            "floating-point integer conversion requires 1..=64 bits, found {width}"
        ));
    }
    Ok(())
}

fn check_address(width: Width, kind: &str) -> Result<(), String> {
    if width.bits() > 64 {
        return Err(format!(
            "{kind} requires at most 64 bits, found bv{}",
            width.bits()
        ));
    }
    Ok(())
}

fn check_access(access: &Access) -> Result<(), String> {
    if !access.width.bits().is_multiple_of(8) {
        return Err(format!(
            "memory access width bv{} is not a whole number of bytes",
            access.width.bits()
        ));
    }
    if !access.align.is_power_of_two() {
        return Err(format!(
            "memory alignment {} is not a power of two",
            access.align
        ));
    }
    Ok(())
}

fn check_widths(
    kind: &str,
    actual: impl ExactSizeIterator<Item = Result<Width, String>>,
    expected: impl ExactSizeIterator<Item = Width>,
) -> Result<(), String> {
    check_arity(kind, actual.len(), expected.len())?;
    for (index, (got, want)) in actual.zip(expected).enumerate() {
        check_width(got?, want).map_err(|error| format!("{kind} {index}: {error}"))?;
    }
    Ok(())
}

/// Incoming edges in compressed sparse rows, including parallel edges.
#[derive(Debug)]
pub(crate) struct Cfg {
    pred_offsets: Vec<usize>,
    incoming: Vec<BlockId>,
    pub(crate) reverse_postorder: Vec<BlockId>,
}

impl Cfg {
    pub(crate) fn predecessors(&self, block: BlockId) -> impl Iterator<Item = BlockId> + '_ {
        let block = block.0 as usize;
        self.incoming[self.pred_offsets[block]..self.pred_offsets[block + 1]]
            .iter()
            .copied()
    }
}

fn cfg(function: &Function) -> Result<Cfg, String> {
    let n = function.blocks.len();
    let mut pred_offsets = vec![0; n + 1];
    let mut seen = vec![false; n];
    let mut order = Vec::with_capacity(n);
    let mut stack = vec![(BlockId(0), function.blocks[0].term.edges())];
    seen[0] = true;
    while let Some((from, successors)) = stack.last_mut() {
        if let Some(edge) = successors.next() {
            let to = edge.block.0 as usize;
            let count = pred_offsets[..n]
                .get_mut(to)
                .ok_or_else(|| format!("bb{} targets nonexistent block bb{to}", from.0))?;
            *count += 1;
            if !seen[to] {
                seen[to] = true;
                stack.push((edge.block, function.blocks[to].term.edges()));
            }
        } else {
            order.push(*from);
            stack.pop();
        }
    }
    if let Some(block) = seen.iter().position(|&reachable| !reachable) {
        return Err(format!("unreachable block bb{block}"));
    }
    order.reverse();

    // Turn the counts into write cursors, then restore row starts after filling.
    let mut edge_count = 0;
    for offset in &mut pred_offsets {
        let count = *offset;
        *offset = edge_count;
        edge_count += count;
    }
    let mut incoming = vec![BlockId(0); edge_count];
    for (from, body) in function.blocks.iter().enumerate() {
        for edge in body.term.edges() {
            let cursor = &mut pred_offsets[edge.block.0 as usize];
            incoming[*cursor] = BlockId(from as u32);
            *cursor += 1;
        }
    }
    pred_offsets.copy_within(..n, 1);
    pred_offsets[0] = 0;
    Ok(Cfg {
        pred_offsets,
        incoming,
        reverse_postorder: order,
    })
}

fn intersect(mut a: usize, mut b: usize, idom: &[usize], rank: &[usize],
    charge: &mut impl FnMut(usize) -> Result<(), String>,
) -> Result<usize, String> {
    while a != b {
        charge(1)?;
        if rank[a] > rank[b] {
            a = idom[a];
        } else {
            b = idom[b];
        }
    }
    Ok(a)
}

struct Dominators {
    intervals: Vec<Range<usize>>,
    depth: Vec<usize>,
    work: usize,
}

fn dominator_intervals(cfg: &Cfg, mut spend: impl FnMut(usize) -> Result<(), String>) -> Result<Dominators, String> {
    let mut work = 0;
    let mut charge = |units| {
        spend(units)?;
        work += units;
        Ok(())
    };
    let order = &cfg.reverse_postorder;
    let n = order.len();
    charge(n)?;
    let mut rank = vec![0; n];
    for (index, &block) in order.iter().enumerate() {
        rank[block.0 as usize] = index;
    }

    // Solve immediate dominators in reverse postorder. The entry stays its own
    // parent even if a backedge targets it.
    let mut idom = vec![n; n];
    idom[0] = 0;
    loop {
        let mut changed = false;
        charge(n - 1)?;
        for &id in &order[1..] {
            let block = id.0 as usize;
            charge(cfg.pred_offsets[block + 1] - cfg.pred_offsets[block])?;
            let mut known = cfg
                .predecessors(id)
                .map(|p| p.0 as usize)
                .filter(|&p| idom[p] != n);
            if let Some(first) = known.next() {
                let parent = known.try_fold(first, |a, b| intersect(a, b, &idom, &rank, &mut charge))?;
                changed |= idom[block] != parent;
                idom[block] = parent;
            }
        }
        if !changed {
            break;
        }
    }

    // Number the dominator tree in preorder so dominance is an interval test.
    let mut first_child = vec![None; n];
    let mut next_sibling = vec![None; n];
    for block in 1..n {
        next_sibling[block] = first_child[idom[block]];
        first_child[idom[block]] = Some(block);
    }
    let mut intervals = vec![0..0; n];
    let mut depth = rank;
    depth[0] = 0;
    let (mut block, mut next_index) = (0, 0);
    loop {
        if block != 0 {
            depth[block] = depth[idom[block]] + 1;
        }
        intervals[block].start = next_index;
        next_index += 1;
        if let Some(child) = first_child[block] {
            block = child;
            continue;
        }
        loop {
            intervals[block].end = next_index;
            if let Some(sibling) = next_sibling[block] {
                block = sibling;
                break;
            }
            if block == 0 {
                return Ok(Dominators { intervals, depth, work });
            }
            block = idom[block];
        }
    }
}

fn definitions(function: &Function) -> Result<HashMap<ValueId, ValueDef>, String> {
    let mut defs = HashMap::new();
    let mut define = |binding: &Binding, site| match defs.entry(binding.id) {
        Entry::Vacant(slot) => {
            slot.insert(ValueDef {
                width: binding.width,
                site,
            });
            Ok(())
        }
        Entry::Occupied(_) => Err(format!("duplicate definition of value %{}", binding.id.0)),
    };
    for param in &function.params {
        define(param, DefSite::FunctionParam)?;
    }
    for (block, body) in function.blocks.iter().enumerate() {
        let block = BlockId(block as u32);
        for param in &body.params {
            define(param, DefSite::BlockParam(block))?;
        }
        for (inst, statement) in body.insts.iter().enumerate() {
            for result in &statement.results {
                define(result, DefSite::InstResult { block, inst })?;
            }
        }
    }
    Ok(defs)
}

fn operand_width(
    arg: &Operand,
    defs: &HashMap<ValueId, ValueDef>,
    dominance: &[Range<usize>],
    block: usize,
    inst: usize,
) -> Result<Width, String> {
    let id = match arg {
        Operand::Imm(bits) => return Ok(bits.width()),
        Operand::Value(id) => id,
    };
    let def = defs
        .get(id)
        .ok_or_else(|| format!("undefined value %{}", id.0))?;
    let def_block = match def.site {
        DefSite::FunctionParam => return Ok(def.width),
        DefSite::BlockParam(block) => block,
        DefSite::InstResult {
            block: def_block,
            inst: def_inst,
        } => {
            if def_block.0 as usize == block && def_inst >= inst {
                return Err(format!("value %{} used before its definition", id.0));
            }
            def_block
        }
    }
    .0 as usize;
    if def_block != block && !dominance[def_block].contains(&dominance[block].start) {
        return Err(format!(
            "definition of value %{} in bb{def_block} does not dominate bb{block}",
            id.0
        ));
    }
    Ok(def.width)
}

fn verify_term(
    term: &Term,
    function: &Function,
    width_of: impl Fn(&Operand) -> Result<Width, String>,
) -> Result<(), String> {
    let check_edge = |edge: &Edge| {
        let dest = &function.blocks[edge.block.0 as usize];
        check_widths(
            "edge argument",
            edge.args.iter().map(&width_of),
            dest.params.iter().map(|p| p.width),
        )
        .map_err(|error| format!("edge to bb{}: {error}", edge.block.0))
    };
    let check_target = |context, target| {
        check_width(width_of(context)?, Width::B32)?;
        check_address(width_of(target)?, "branch target")
    };

    match term {
        Term::Jump(edge) => check_edge(edge),
        Term::BranchIf { cond, yes, no } => {
            check_width(width_of(cond)?, Width::B1)?;
            check_edge(yes)?;
            check_edge(no)
        }
        Term::IndirectJump { context, target } => check_target(context, target),
        Term::Call {
            context,
            target,
            continuation,
        } => {
            check_target(context, target)?;
            check_edge(continuation)
        }
        Term::Return(args) => check_widths(
            "return value",
            args.iter().map(width_of),
            function.returns.iter().copied(),
        ),
        Term::TrapExit(_) => Ok(()),
    }
}

/// The width of `operand` where the terminator of `block` may use it: an immediate, a
/// function parameter, or a value defined in `block` or a block dominating it. `None`
/// when it is undefined or out of scope there. `function` must verify.
pub fn width_at_terminator(function: &Function, operand: &Operand, block: BlockId) -> Result<Option<Width>, String> {
    let index = block.0 as usize;
    let body = function.blocks.get(index).ok_or_else(|| format!("block {} does not exist", block.0))?;
    let dominance = dominator_intervals(&cfg(function)?, |_| Ok(()))?.intervals;
    let defs = definitions(function)?;
    Ok(operand_width(operand, &defs, &dominance, index, body.insts.len()).ok())
}

/// The width of `operand` immediately before instruction `inst` of `block`, where it
/// must be in scope. `None` when it is undefined or out of scope there.
pub fn width_at_inst(function: &Function, operand: &Operand, block: BlockId, inst: usize) -> Result<Option<Width>, String> {
    let index = block.0 as usize;
    let body = function.blocks.get(index).ok_or_else(|| format!("block {} does not exist", block.0))?;
    if inst >= body.insts.len() {
        return Err(format!("instruction {inst} does not exist in bb{}", block.0));
    }
    let dominance = dominator_intervals(&cfg(function)?, |_| Ok(()))?.intervals;
    let defs = definitions(function)?;
    Ok(operand_width(operand, &defs, &dominance, index, inst).ok())
}

/// Verify CFG reachability, SSA definitions and uses, and all operation signatures.
pub fn verify(function: &Function) -> Result<(), String> {
    verify_facts(function).map(|_| ())
}

pub fn verify_with_layout(function: &Function, layout: &ReplayLayout) -> Result<(), String> {
    bound_facts(function, Some(layout)).map(drop)
}

pub fn verify_observed(function: &Function, contract: &crate::observation::ObservationContract) -> Result<(), String> {
    bound_facts(function, contract.layout()).map(drop)
}

pub(crate) fn verify_facts(function: &Function) -> Result<VerifiedFacts, String> {
    bound_facts(function, None)
}

pub(crate) fn bound_facts(function: &Function, layout: Option<&ReplayLayout>) -> Result<VerifiedFacts, String> {
    check_function(function, Validation::Executable(layout), |_| Ok(()))
}

/// Intermediate CFG/SSA validation only. Does not confer an executable or
/// verified handle; the assembled program still needs its caller's layout.
pub fn check_structure(function: &Function) -> Result<(), String> {
    check_function(function, Validation::Structure, |_| Ok(())).map(drop)
}

/// Borrow verifier CFG facts for an intermediate SSA body, without admitting it
/// as executable (in particular, without inventing a replay layout).
/// Charge the same meter before every dominator sweep and ancestor walk,
/// then lend the remaining budget to the consumer.
pub fn with_structural_cfg<M, T>(function: &Function, meter: &mut M,
    spend: impl Fn(&mut M, usize) -> Result<(), String>,
    use_cfg: impl FnOnce(crate::verified::VerifiedCfg<'_>, &mut M) -> T,
) -> Result<T, String> {
    let facts = check_function(function, Validation::Structure, |units| spend(meter, units))?;
    Ok(use_cfg(crate::verified::VerifiedCfg { facts: &facts }, meter))
}

#[derive(Clone, Copy)]
enum Validation<'a> {
    Structure,
    Executable(Option<&'a ReplayLayout>),
}

fn check_function(function: &Function, validation: Validation<'_>, spend: impl FnMut(usize) -> Result<(), String>)
    -> Result<VerifiedFacts, String> {
    let entry = function
        .blocks
        .first()
        .ok_or_else(|| "missing entry block".to_owned())?;
    if !entry.params.is_empty() {
        return Err("entry block cannot have block parameters; use function parameters".to_owned());
    }
    let cfg = cfg(function)?;
    let Dominators { intervals: dominance, depth: dom_depth, work } = dominator_intervals(&cfg, spend)?;
    let defs = definitions(function)?;
    let mut reg_widths = BTreeMap::new();
    let mut guarded = BTreeSet::new();
    for (block, body) in function.blocks.iter().enumerate() {
        guarded.clear();
        for (index, inst) in body.insts.iter().enumerate() {
            let at_inst = |error| format!("bb{block} instruction {index}: {error}");
            let widths = infer_widths(&inst.op, &inst.args, |arg| {
                operand_width(arg, &defs, &dominance, block, index)
            })
            .map_err(at_inst)?;
            check_widths(
                "result",
                inst.results.iter().map(|r| Ok(r.width)),
                widths.as_slice().iter().copied(),
            )
            .map_err(at_inst)?;
            if !guarded.is_empty()
                && crate::MemoryContract::Normal.register_effect(&inst.op) == crate::memory::RegisterEffect::Clobber
            {
                guarded.clear();
            }
            if let Op::Observe(observer) = inst.op && let Validation::Executable(bound) = validation {
                let layout = bound.ok_or_else(|| at_inst("observer requires a bound replay layout".into()))?;
                match observer {
                    ObservationOp::RequireConcrete(width) => {
                        if !layout.opaque_widths().contains(&width) {
                            return Err(at_inst(format!("unbound opaque width {width}")));
                        }
                    }
                    ObservationOp::RequireValid(slot) | ObservationOp::Invalidate(slot) | ObservationOp::WriteStatus(slot) => {
                        let carrier = layout.carrier(slot).ok_or_else(|| at_inst(format!("unknown status slot {}", slot.index())))?;
                        reg_widths.insert(carrier, StatusBinding::WIDTH);
                        if matches!(observer, ObservationOp::RequireValid(_)) { guarded.insert(slot); }
                        else { guarded.remove(&slot); }
                    }
                }
            }
            if let Op::ReadReg(id, width) | Op::WriteReg(id, width) = inst.op {
                if let Validation::Executable(Some(layout)) = validation && let Some(slot) = layout.slot(id) {
                    check_width(width, StatusBinding::WIDTH).map_err(at_inst)?;
                    if matches!(inst.op, Op::WriteReg(..)) {
                        return Err(at_inst(format!("status carrier {} requires atomic write_status", id.0)));
                    }
                    if !guarded.contains(&slot) {
                        return Err(at_inst(format!("unguarded status carrier {}", id.0)));
                    }
                }
                match reg_widths.entry(id) {
                    btree_map::Entry::Vacant(slot) => {
                        slot.insert(width);
                    }
                    btree_map::Entry::Occupied(slot) => {
                        check_width(width, *slot.get()).map_err(|error| {
                            at_inst(format!("inconsistent width for register {}: {error}", id.0))
                        })?;
                    }
                }
            }
        }
        verify_term(&body.term, function, |arg| {
            operand_width(arg, &defs, &dominance, block, body.insts.len())
        })
        .map_err(|error| format!("bb{block} terminator: {error}"))?;
    }
    Ok(VerifiedFacts::new(cfg, dominance, work, dom_depth, defs, reg_widths))
}
