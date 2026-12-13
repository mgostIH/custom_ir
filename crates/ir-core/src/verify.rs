use std::collections::{HashMap, hash_map::Entry};
use std::ops::Range;

use crate::ast::{Access, Binding, BlockId, Edge, FpKind, Function, Op, Operand, Term, ValueId, Width};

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
        Op::WriteReg(_, width) | Op::DeviceWrite(_, width) => {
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

// Store incoming edges in one allocation rather than a separate vector per block.
struct Incoming {
    block: usize,
    previous: Option<usize>,
}

struct Cfg {
    first_pred: Vec<Option<usize>>,
    incoming: Vec<Incoming>,
    reverse_postorder: Vec<usize>,
}

impl Cfg {
    fn predecessors(&self, block: usize) -> impl Iterator<Item = usize> + '_ {
        std::iter::successors(self.first_pred[block], move |&edge| {
            self.incoming[edge].previous
        })
        .map(move |edge| self.incoming[edge].block)
    }
}

fn cfg(function: &Function) -> Result<Cfg, String> {
    let n = function.blocks.len();
    let mut first_pred = vec![None; n];
    let mut incoming = Vec::with_capacity(n - 1);
    let mut seen = vec![false; n];
    let mut order = Vec::with_capacity(n);
    let mut stack = vec![(0, function.blocks[0].term.edges())];
    seen[0] = true;
    while let Some((from, successors)) = stack.last_mut() {
        if let Some(edge) = successors.next() {
            let to = edge.block.0 as usize;
            let head = first_pred
                .get_mut(to)
                .ok_or_else(|| format!("bb{from} targets nonexistent block bb{to}"))?;
            incoming.push(Incoming {
                block: *from,
                previous: *head,
            });
            *head = Some(incoming.len() - 1);
            if !seen[to] {
                seen[to] = true;
                stack.push((to, function.blocks[to].term.edges()));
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
    Ok(Cfg {
        first_pred,
        incoming,
        reverse_postorder: order,
    })
}

fn intersect(mut a: usize, mut b: usize, idom: &[usize], rank: &[usize]) -> usize {
    while a != b {
        if rank[a] > rank[b] {
            a = idom[a];
        } else {
            b = idom[b];
        }
    }
    a
}

fn dominator_intervals(cfg: &Cfg) -> Vec<Range<usize>> {
    let order = &cfg.reverse_postorder;
    let n = order.len();
    let mut rank = vec![0; n];
    for (index, &block) in order.iter().enumerate() {
        rank[block] = index;
    }

    // Solve immediate dominators in reverse postorder. The entry stays its own
    // parent even if a backedge targets it.
    let mut idom = vec![n; n];
    idom[0] = 0;
    loop {
        let mut changed = false;
        for &block in &order[1..] {
            let mut known = cfg.predecessors(block).filter(|&p| idom[p] != n);
            if let Some(first) = known.next() {
                let parent = known.fold(first, |a, b| intersect(a, b, &idom, &rank));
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
    let (mut block, mut next_index) = (0, 0);
    loop {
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
                return intervals;
            }
            block = idom[block];
        }
    }
}

#[derive(Clone, Copy)]
struct Definition {
    width: Width,
    site: Site,
}

#[derive(Clone, Copy)]
enum Site {
    FunctionParam,
    BlockParam(usize),
    InstResult { block: usize, inst: usize },
}

fn definitions(function: &Function) -> Result<HashMap<ValueId, Definition>, String> {
    let mut defs = HashMap::new();
    let mut define = |binding: &Binding, site| match defs.entry(binding.id) {
        Entry::Vacant(slot) => {
            slot.insert(Definition {
                width: binding.width,
                site,
            });
            Ok(())
        }
        Entry::Occupied(_) => Err(format!("duplicate definition of value %{}", binding.id.0)),
    };
    for param in &function.params {
        define(param, Site::FunctionParam)?;
    }
    for (block, body) in function.blocks.iter().enumerate() {
        for param in &body.params {
            define(param, Site::BlockParam(block))?;
        }
        for (inst, statement) in body.insts.iter().enumerate() {
            for result in &statement.results {
                define(result, Site::InstResult { block, inst })?;
            }
        }
    }
    Ok(defs)
}

fn operand_width(
    arg: &Operand,
    defs: &HashMap<ValueId, Definition>,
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
        Site::FunctionParam => return Ok(def.width),
        Site::BlockParam(block) => block,
        Site::InstResult {
            block: def_block,
            inst: def_inst,
        } => {
            if def_block == block && def_inst >= inst {
                return Err(format!("value %{} used before its definition", id.0));
            }
            def_block
        }
    };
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
    let dominance = dominator_intervals(&cfg(function)?);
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
    let dominance = dominator_intervals(&cfg(function)?);
    let defs = definitions(function)?;
    Ok(operand_width(operand, &defs, &dominance, index, inst).ok())
}

/// Verify CFG reachability, SSA definitions and uses, and all operation signatures.
pub fn verify(function: &Function) -> Result<(), String> {
    let entry = function
        .blocks
        .first()
        .ok_or_else(|| "missing entry block".to_owned())?;
    if !entry.params.is_empty() {
        return Err("entry block cannot have block parameters; use function parameters".to_owned());
    }
    let dominance = dominator_intervals(&cfg(function)?);
    let defs = definitions(function)?;
    let mut reg_widths = HashMap::new();
    for (block, body) in function.blocks.iter().enumerate() {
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
            if let Op::ReadReg(id, width) | Op::WriteReg(id, width) = inst.op {
                match reg_widths.entry(id) {
                    Entry::Vacant(slot) => {
                        slot.insert(width);
                    }
                    Entry::Occupied(slot) => {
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
    Ok(())
}
