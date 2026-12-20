//! Algebraic and placement cleanup over verified SSA. Architectural operations remain in order.
use std::collections::{HashMap, HashSet};

use ir_core::ast::*;
use ir_eval::pure::eval_pure;
use super::readonly::BlockOrigin;

/// Simplify a verified function in place without moving or discarding live architectural events.
pub fn simplify(f: &mut Function) -> Result<(), String> {
    simplify_with_reads(f, |_, _| None, |_| {})
}

/// Share dominated total expressions, and remove their now-dead producers.
pub fn cse(f: &mut Function) -> Result<(), String> {
    let cfg = Cfg::new(f);
    if super::cse::dominated(f, &cfg.order, &cfg.idom(), |_| {}) {
        let defs = definitions(f);
        eliminate_dead(f, &cfg, &defs, &mut FreshIds::default())?;
    }
    Ok(())
}

pub(super) fn simplify_with_reads(
    f: &mut Function,
    read: impl Fn(u64, Access) -> Option<Bits>,
    substituted: impl FnMut(ValueId),
) -> Result<(), String> {
    simplify_tracked(f, read, substituted, None, None)
}

pub(super) fn simplify_tracked(
    f: &mut Function,
    read: impl Fn(u64, Access) -> Option<Bits>,
    mut substituted: impl FnMut(ValueId),
    mut origins: Option<&mut Vec<BlockOrigin>>,
    reserved_ids: Option<&HashSet<ValueId>>,
) -> Result<(), String> {
    // Branch idioms read the data result and flags of `sbb x, 0, 0` and
    // `sub x, 0` (`cmp x, #0`). Fold these late identities only once those
    // tests have been rewritten.
    let mut late_identities = false;
    let mut fresh = FreshIds { next: 0, reserved: reserved_ids };
    loop {
        let cfg = Cfg::new(f);
        let shared = super::cse::dominated(f, &cfg.order, &cfg.idom(), &mut substituted);
        let mut defs = definitions(f);
        if reserved_ids.is_none() { fresh.next = 0; }
        // A late identity this scan exposed waits one round for the branch rewriter.
        let deferred = propagate(f, &cfg, &defs, &read, &mut substituted, late_identities)?;
        let (changed_edges, changed_tests) = rewrite_branches(f, &cfg, &mut defs, &mut fresh)?;
        if changed_edges {
            let reachable = Cfg::new(f);
            let mut keep = vec![false; f.blocks.len()];
            for i in reachable.order {
                keep[i] = true;
            }
            compact_blocks(f, &keep, origins.as_deref_mut());
            continue;
        }
        let zero_copies = !changed_tests && normalize_addresses(f, &cfg);
        if !eliminate_dead(f, &cfg, &defs, &mut fresh)? && !changed_tests && !zero_copies && !deferred && !shared {
            let merged = merge_jumps(f, &cfg, origins.as_deref_mut());
            let rebuilt = merged.then(|| Cfg::new(f));
            let cfg = rebuilt.as_ref().unwrap_or(&cfg);
            sink_trap_only(f, cfg, &defs, merged);
            if !forward_jumps(f, cfg, origins.as_deref_mut()) {
                if late_identities
                    || !f.blocks.iter().flat_map(|b| &b.insts).any(|i| late_identity(i).is_some())
                {
                    return Ok(());
                }
                late_identities = true;
            }
        }
    }
}

struct Incoming {
    source: usize,
    edge: usize,
    next: Option<usize>,
}

pub(super) struct Cfg {
    pub(super) order: Vec<usize>,
    rank: Vec<usize>,
    heads: Vec<Option<usize>>,
    edges: Vec<Incoming>,
}

impl Cfg {
    pub(super) fn new(f: &Function) -> Self {
        let n = f.blocks.len();
        let mut order = Vec::with_capacity(n);
        let mut rank = vec![usize::MAX; n];
        let mut heads = vec![None; n];
        let mut edges = Vec::with_capacity(n - 1);
        let mut stack = vec![(0, f.blocks[0].term.edges().enumerate())];
        rank[0] = 0;
        while let Some((source, successors)) = stack.last_mut() {
            if let Some((edge, dest)) = successors.next() {
                let to = dest.block.0 as usize;
                edges.push(Incoming {
                    source: *source,
                    edge,
                    next: heads[to].replace(edges.len()),
                });
                if rank[to] == usize::MAX {
                    rank[to] = 0;
                    stack.push((to, f.blocks[to].term.edges().enumerate()));
                }
            } else {
                order.push(*source);
                stack.pop();
            }
        }
        order.reverse();
        for (i, &block) in order.iter().enumerate() {
            rank[block] = i;
        }
        Self {
            order,
            rank,
            heads,
            edges,
        }
    }

    fn incoming(&self, block: usize) -> impl Iterator<Item = &Incoming> + Clone {
        std::iter::successors(self.heads[block], |&i| self.edges[i].next).map(|i| &self.edges[i])
    }

    /// Immediate dominators by block (the entry is its own; `usize::MAX` for an
    /// unreachable block), by the iterative intersection over reverse postorder.
    pub(super) fn idom(&self) -> Vec<usize> {
        let mut idom = vec![usize::MAX; self.rank.len()];
        idom[self.order[0]] = self.order[0];
        let mut changed = true;
        while changed {
            changed = false;
            for &block in &self.order[1..] {
                let mut next = usize::MAX;
                for p in self.incoming(block) {
                    if idom[p.source] == usize::MAX {
                        continue;
                    }
                    next = if next == usize::MAX { p.source } else { self.common(&idom, p.source, next) };
                }
                if next != idom[block] {
                    idom[block] = next;
                    changed = true;
                }
            }
        }
        idom
    }

    fn common(&self, idom: &[usize], mut a: usize, mut b: usize) -> usize {
        while a != b {
            while self.rank[a] > self.rank[b] {
                a = idom[a];
            }
            while self.rank[b] > self.rank[a] {
                b = idom[b];
            }
        }
        a
    }
}

impl Incoming {
    fn get<'a>(&self, f: &'a Function) -> &'a Edge {
        f.blocks[self.source]
            .term
            .edges()
            .nth(self.edge)
            .expect("CFG matches terminators")
    }
}

#[derive(Clone, Copy)]
enum Def {
    Input,
    Param(usize, usize),
    Inst(usize, usize, usize),
}

type Defs = HashMap<ValueId, (Width, Def)>;

fn definitions(f: &Function) -> Defs {
    let mut defs = Defs::new();
    for &p in &f.params {
        defs.insert(p.id, (p.width, Def::Input));
    }
    for (block, b) in f.blocks.iter().enumerate() {
        for (index, &p) in b.params.iter().enumerate() {
            defs.insert(p.id, (p.width, Def::Param(block, index)));
        }
        for (index, i) in b.insts.iter().enumerate() {
            for (result, &p) in i.results.iter().enumerate() {
                defs.insert(p.id, (p.width, Def::Inst(block, index, result)));
            }
        }
    }
    defs
}

fn width(o: &Operand, defs: &Defs) -> Width {
    match o {
        Operand::Value(id) => defs[id].0,
        Operand::Imm(bits) => bits.width(),
    }
}

#[derive(Default)]
struct FreshIds<'a> {
    next: u64,
    // Correspondence requires IDs of removed bindings never to be reissued.
    reserved: Option<&'a HashSet<ValueId>>,
}

impl FreshIds<'_> {
    fn allocate(&mut self, defs: &Defs) -> Result<ValueId, String> {
        loop {
            let id = ValueId(u32::try_from(self.next).map_err(|_| "SSA identifier space exhausted")?);
            self.next += 1;
            if !defs.contains_key(&id) && self.reserved.is_none_or(|ids| !ids.contains(&id)) {
                return Ok(id);
            }
        }
    }
}

fn immediate(o: &Operand) -> Option<&Bits> {
    if let Operand::Imm(bits) = o {
        Some(bits)
    } else {
        None
    }
}

fn is_zero(o: &Operand) -> bool {
    immediate(o).is_some_and(|b| b.low_u64() == 0 && b.as_biguint().is_none_or(|n| n.bits() == 0))
}

fn bit(o: &Operand) -> Option<bool> {
    immediate(o)
        .filter(|b| b.width() == Width::B1)
        .map(|b| b.low_u64() != 0)
}

fn copy_source<'a>(i: &'a Inst, defs: &Defs) -> Option<&'a Operand> {
    use Binary::*;
    match (&i.op, i.args.as_slice()) {
        (Op::Select, [c, a, b]) => bit(c)
            .map(|yes| if yes { a } else { b })
            .or_else(|| (a == b).then_some(a)),
        (Op::ZExt(w) | Op::SExt(w) | Op::Trunc(w) | Op::Extract { lo: 0, width: w }, [a])
            if *w == width(a, defs) =>
        {
            Some(a)
        }
        (Op::Binary(Or | Xor | Add), [a, b]) if is_zero(a) => Some(b),
        (Op::Binary(Or | Xor | Add | Shl | LShr | AShr | Rol | Ror), [a, b]) if is_zero(b) => {
            Some(a)
        }
        (Op::Binary(Or | And), [a, b]) if a == b => Some(a),
        _ => None,
    }
}

/// `sub x, 0`, `adc x, 0, 0`, `adc 0, x, 0` and `sbb x, 0, 0` produce `x`
/// exactly, with a zero carry/borrow and no signed overflow. Live flag uses see
/// those constants.
fn late_identity(i: &Inst) -> Option<&Operand> {
    match (&i.op, i.args.as_slice()) {
        (Op::Binary(Binary::Sub), [a, b]) if is_zero(b) => Some(a),
        (Op::Adc, [a, b, carry]) if is_zero(carry) && is_zero(b) => Some(a),
        (Op::Adc, [a, b, carry]) if is_zero(carry) && is_zero(a) => Some(b),
        (Op::Sbb, [a, b, borrow]) if is_zero(borrow) && is_zero(b) => Some(a),
        _ => None,
    }
}

/// `xor x, x`, `sub x, x`, `sbb x, x, 0` and a comparison of a value with
/// itself: the first result's constant (any further result is zero).
fn self_constant(i: &Inst) -> Option<u64> {
    use Binary::*;
    match (&i.op, i.args.as_slice()) {
        (Op::Binary(Xor | Sub | Ne | ULt | SLt) | Op::LaneMap { op: Xor | Sub, .. }, [a, b]) if a == b => Some(0),
        (Op::Binary(Eq | ULe | SLe), [a, b]) if a == b => Some(1),
        (Op::Sbb, [a, b, borrow]) if a == b && is_zero(borrow) => Some(0),
        _ => None,
    }
}

// Subregister writes and later low reads can straddle an event, cutting the
// egglog region. Bypass extension bits the read doesn't actually consume.
fn narrow_source(f: &Function, defs: &Defs, inst: &Inst) -> Option<(Op, Operand)> {
    let (Op::Trunc(w) | Op::Extract { lo: 0, width: w }) = inst.op else {
        return None;
    };
    let mut arg = &inst.args[0];
    let mut op = None;
    while let Some((producer, _)) = defining_inst(f, defs, arg) {
        let signed = match producer.op {
            Op::ZExt(_) => false,
            Op::SExt(_) => true,
            Op::Const(_)
            | Op::Unary(_)
            | Op::Binary(_)
            | Op::Adc
            | Op::Sbb
            | Op::Select
            | Op::Extract { .. }
            | Op::Concat
            | Op::Trunc(_)
            | Op::LaneMap { .. }
            | Op::ByteSelect
            | Op::Fp(_)
            | Op::ReadReg(..)
            | Op::WriteReg(..)
            | Op::ReadMem(_)
            | Op::WriteMem(_)
            | Op::ReadInput(..)
            | Op::Havoc(_) | Op::Observe(_)
            | Op::Trap(_)
            | Op::Barrier(_)
            | Op::DeviceRead(..)
            | Op::DeviceWrite(..) => break,
        };
        arg = &producer.args[0];
        if width(arg, defs) < w {
            op = Some(if signed { Op::SExt(w) } else { Op::ZExt(w) });
            break;
        }
        op = Some(Op::Trunc(w));
    }
    op.map(|op| (op, arg.clone()))
}

fn propagate(
    f: &mut Function,
    cfg: &Cfg,
    defs: &Defs,
    read: &impl Fn(u64, Access) -> Option<Bits>,
    substituted: &mut impl FnMut(ValueId),
    late_identities: bool,
) -> Result<bool, String> {
    let mut deferred = false;
    let mut aliases = HashMap::new();
    let mut folded = Vec::new();
    for &block in &cfg.order {
        if !f.blocks[block].params.is_empty()
            && cfg
                .incoming(block)
                .all(|p| cfg.rank[p.source] < cfg.rank[block])
        {
            // Every incoming argument is already substituted. Without a backedge, a value
            // passed identically on every edge also dominates this block (including call
            // continuations, whose arguments are sampled before entering the callee).
            let mut incoming = cfg.incoming(block).map(|p| &p.get(f).args);
            if let Some(first) = incoming.next() {
                for (n, p) in f.blocks[block].params.iter().enumerate() {
                    let a = &first[n];
                    if incoming.clone().all(|args| &args[n] == a) {
                        aliases.insert(p.id, a.clone());
                    }
                }
            }
        }
        let mut substitute = |o: &mut Operand, aliases: &HashMap<ValueId, Operand>| {
            if let Operand::Value(id) = o
                && let Some(a) = aliases.get(id)
            {
                substituted(*id);
                *o = a.clone();
            }
        };
        for index in 0..f.blocks[block].insts.len() {
            // Judge eligibility before this scan substitutes a zero carry: an
            // identity it exposes must reach the branch rewriter before folding.
            let late = late_identities && late_identity(&f.blocks[block].insts[index]).is_some();
            for a in &mut f.blocks[block].insts[index].args {
                substitute(a, &aliases);
            }
            let narrow = narrow_source(f, defs, &f.blocks[block].insts[index]);
            let i = &mut f.blocks[block].insts[index];
            if let Some((op, arg)) = narrow {
                i.op = op;
                i.args[0] = arg;
            }
            // Specialize the successful result, not the event. Replay must
            // still see exactly this access (including faults and ordering).
            if let (Op::ReadMem(access), [Operand::Imm(addr)]) = (&i.op, i.args.as_slice())
                && let Some(value) = read(addr.low_u64(), *access)
            {
                aliases.insert(i.results[0].id, Operand::Imm(value));
            }
            if !i.op.is_total_pure() {
                continue;
            }
            let constants: &[&Bits] = match i.args.as_slice() {
                [] => &[],
                [Operand::Imm(a)] => &[a],
                [Operand::Imm(a), Operand::Imm(b)] => &[a, b],
                [Operand::Imm(a), Operand::Imm(b), Operand::Imm(c)] => &[a, b, c],
                _ => {
                    if let Some(a) = copy_source(i, defs) {
                        aliases.insert(i.results[0].id, a.clone());
                    } else if let Some(first) = self_constant(i) {
                        for (n, r) in i.results.iter().enumerate() {
                            let value = if n == 0 { first } else { 0 };
                            aliases.insert(r.id, Operand::Imm(Bits::from_u64(r.width, value)));
                        }
                    } else if let Some(a) = late_identity(i).filter(|_| late) {
                        aliases.insert(i.results[0].id, a.clone());
                        for flag in &i.results[1..] {
                            aliases.insert(flag.id, Operand::Imm(Bits::from_u64(flag.width, 0)));
                        }
                    } else {
                        deferred |= late_identities && late_identity(i).is_some();
                    }
                    continue;
                }
            };
            eval_pure(&i.op, constants, &mut folded)?;
            for (p, value) in i.results.iter().zip(folded.drain(..)) {
                aliases.insert(p.id, Operand::Imm(value));
            }
        }
        f.blocks[block]
            .term
            .visit_operands_mut(|o| substitute(o, &aliases));
    }
    Ok(deferred)
}

fn defining_inst<'a>(f: &'a Function, defs: &Defs, o: &Operand) -> Option<(&'a Inst, usize)> {
    let Operand::Value(id) = o else { return None };
    let (_, Def::Inst(b, i, r)) = defs[id] else {
        return None;
    };
    Some((&f.blocks[b].insts[i], r))
}

const LESS: u8 = 1;
const EQUAL: u8 = 2;
const GREATER: u8 = 4;
const ALL: u8 = LESS | EQUAL | GREATER;

#[derive(Clone, Copy, PartialEq)]
enum Rhs<'a> {
    Plain(&'a Operand),
    Not(&'a Operand),
}

#[derive(Clone, Copy, PartialEq)]
enum Order {
    Either,
    Signed,
    Unsigned,
}

#[derive(Clone, Copy)]
struct Comparison<'a> {
    lhs: &'a Operand,
    rhs: Rhs<'a>,
    order: Order,
    accepts: u8,
}

impl Comparison<'_> {
    fn negate(self) -> Self {
        Self {
            accepts: self.accepts ^ ALL,
            ..self
        }
    }

    fn combine(self, rhs: Self, op: Binary) -> Option<Self> {
        if self.lhs != rhs.lhs || self.rhs != rhs.rhs {
            return None;
        }
        let order = if self.order == Order::Either {
            rhs.order
        } else if rhs.order == Order::Either || self.order == rhs.order {
            self.order
        } else {
            return None;
        };
        Some(Self {
            order,
            accepts: boolean_mask(op, self.accepts, rhs.accepts)?,
            ..self
        })
    }
}

fn boolean_mask(op: Binary, a: u8, b: u8) -> Option<u8> {
    match op {
        Binary::And => Some(a & b),
        Binary::Or => Some(a | b),
        Binary::Xor | Binary::Ne => Some(a ^ b),
        Binary::Eq => Some((a ^ b) ^ ALL),
        Binary::Add
        | Binary::Sub
        | Binary::Mul
        | Binary::UDiv
        | Binary::SDiv
        | Binary::URem
        | Binary::SRem
        | Binary::Shl
        | Binary::LShr
        | Binary::AShr
        | Binary::Rol
        | Binary::Ror
        | Binary::ULt
        | Binary::ULe
        | Binary::SLt
        | Binary::SLe => None,
    }
}

/// ADC(a, b, c) is SBB(a, !b, !c), with the same result and signed overflow
/// but complemented carry/borrow. Use the same relation for both idioms.
fn subtraction<'a>(
    f: &'a Function,
    defs: &Defs,
    i: &'a Inst,
) -> Option<(Comparison<'a>, bool, CarryOp)> {
    let op = CarryOp::from_op(&i.op)?;
    let [a, b, carry] = i.args.as_slice() else {
        return None;
    };
    let carry = bit(carry)?;
    let (lhs, rhs, borrow) = match op {
        CarryOp::Adc => {
            let unnot = |o| {
                let (def, _) = defining_inst(f, defs, o)?;
                if def.op == Op::Unary(Unary::Not) {
                    def.args.first()
                } else {
                    None
                }
            };
            if let Some(b) = unnot(b) {
                (a, Rhs::Plain(b), !carry)
            } else if let Some(a) = unnot(a) {
                (b, Rhs::Plain(a), !carry)
            } else {
                (a, Rhs::Not(b), !carry)
            }
        }
        CarryOp::Sbb => (a, Rhs::Plain(b), carry),
    };
    Some((
        Comparison {
            lhs,
            rhs,
            order: Order::Either,
            accepts: 0,
        },
        borrow,
        op,
    ))
}

fn equal_from_zero<'a>(
    f: &'a Function,
    defs: &Defs,
    a: &Operand,
    b: &Operand,
) -> Option<Comparison<'a>> {
    let a = if is_zero(b) {
        a
    } else if is_zero(a) {
        b
    } else {
        return None;
    };
    let (def, result) = defining_inst(f, defs, a)?;
    if result != 0 {
        return None;
    }
    if def.op == Op::Binary(Binary::Sub) {
        return Some(Comparison {
            lhs: &def.args[0],
            rhs: Rhs::Plain(&def.args[1]),
            order: Order::Either,
            accepts: EQUAL,
        });
    }
    let (cmp, borrow, _) = subtraction(f, defs, def)?;
    (!borrow).then_some(Comparison {
        accepts: EQUAL,
        ..cmp
    })
}

fn signed_from_flags<'a>(
    f: &'a Function,
    defs: &Defs,
    n: &Operand,
    v: &Operand,
) -> Option<Comparison<'a>> {
    let (n_def, n_result) = defining_inst(f, defs, n)?;
    let (sum, offset) = if let Op::Extract {
        lo,
        width: Width::B1,
    } = n_def.op
    {
        (n_def.args.first()?, lo)
    } else if n_def.results[n_result].width == Width::B1 {
        (n, 0)
    } else {
        return None;
    };
    let (arith, index) = defining_inst(f, defs, sum)?;
    let (overflow, v_result) = defining_inst(f, defs, v)?;
    if index != 0
        || v_result != 2
        || !std::ptr::eq(arith, overflow)
        || offset != arith.results[0].width.bits() - 1
    {
        return None;
    }
    let (cmp, borrow, _) = subtraction(f, defs, arith)?;
    // N xor V is a signed less-than (less-or-equal when subtracting a borrow-in).
    Some(Comparison {
        order: Order::Signed,
        accepts: LESS | if borrow { EQUAL } else { 0 },
        ..cmp
    })
}

fn branch_tests<'a>(f: &'a Function, cfg: &Cfg, defs: &Defs) -> HashMap<ValueId, Comparison<'a>> {
    let mut tests = HashMap::<_, Comparison<'a>>::new();
    let lookup = |tests: &HashMap<_, _>, arg: &Operand| match arg {
        Operand::Value(id) => tests.get(id).copied(),
        Operand::Imm(_) => None,
    };
    for &block in &cfg.order {
        for i in &f.blocks[block].insts {
            if let Some((cmp, borrow, op)) = subtraction(f, defs, i) {
                let cmp = Comparison {
                    order: Order::Unsigned,
                    accepts: LESS | if borrow { EQUAL } else { 0 },
                    ..cmp
                };
                tests.insert(
                    i.results[1].id,
                    match op {
                        CarryOp::Adc => cmp.negate(),
                        CarryOp::Sbb => cmp,
                    },
                );
                continue;
            }
            let test = match (&i.op, i.args.as_slice()) {
                (Op::Unary(Unary::Not), [a]) => lookup(&tests, a).map(Comparison::negate),
                (Op::Binary(op), [a, b]) => {
                    let signed = || {
                        signed_from_flags(f, defs, a, b)
                            .or_else(|| signed_from_flags(f, defs, b, a))
                    };
                    let flags = match op {
                        Binary::Eq => signed()
                            .map(Comparison::negate)
                            .or_else(|| equal_from_zero(f, defs, a, b)),
                        Binary::Ne => signed()
                            .or_else(|| equal_from_zero(f, defs, a, b).map(Comparison::negate)),
                        Binary::Xor => signed(),
                        Binary::Add
                        | Binary::Sub
                        | Binary::Mul
                        | Binary::UDiv
                        | Binary::SDiv
                        | Binary::URem
                        | Binary::SRem
                        | Binary::And
                        | Binary::Or
                        | Binary::Shl
                        | Binary::LShr
                        | Binary::AShr
                        | Binary::Rol
                        | Binary::Ror
                        | Binary::ULt
                        | Binary::ULe
                        | Binary::SLt
                        | Binary::SLe => None,
                    };
                    flags.or_else(|| match (lookup(&tests, a), lookup(&tests, b)) {
                        (Some(a), Some(b)) => a.combine(b, *op),
                        (Some(test), None) => Some(Comparison {
                            accepts: boolean_mask(
                                *op,
                                test.accepts,
                                if bit(b)? { ALL } else { 0 },
                            )?,
                            ..test
                        }),
                        (None, Some(test)) => Some(Comparison {
                            accepts: boolean_mask(
                                *op,
                                if bit(a)? { ALL } else { 0 },
                                test.accepts,
                            )?,
                            ..test
                        }),
                        (None, None) => None,
                    })
                }
                _ => None,
            };
            if let Some(test) = test {
                tests.insert(i.results[0].id, test);
            }
        }
    }
    tests
}

enum BranchUpdate {
    Jump(bool),
    Compare(Option<Inst>, Inst),
}

fn direct_branch(
    cmp: Comparison<'_>,
    defs: &Defs,
    fresh: &mut FreshIds<'_>,
    scratch: &mut Vec<Bits>,
) -> Result<BranchUpdate, String> {
    let signed = cmp.order == Order::Signed;
    let (op, swap) = match cmp.accepts {
        0 => return Ok(BranchUpdate::Jump(false)),
        ALL => return Ok(BranchUpdate::Jump(true)),
        EQUAL => (Binary::Eq, false),
        mask if mask == LESS | GREATER => (Binary::Ne, false),
        mask if mask & EQUAL != 0 => (
            if signed { Binary::SLe } else { Binary::ULe },
            mask & GREATER != 0,
        ),
        mask => (
            if signed { Binary::SLt } else { Binary::ULt },
            mask & GREATER != 0,
        ),
    };
    let mut setup = None;
    let rhs = match cmp.rhs {
        Rhs::Plain(o) => o.clone(),
        Rhs::Not(Operand::Imm(bits)) => {
            eval_pure(&Op::Unary(Unary::Not), &[bits], scratch)?;
            Operand::Imm(scratch.pop().expect("not has one result"))
        }
        Rhs::Not(o) => {
            let id = fresh.allocate(defs)?;
            setup = Some(Inst {
                op: Op::Unary(Unary::Not),
                args: vec![o.clone()],
                results: vec![Binding {
                    id,
                    width: width(o, defs),
                }],
            });
            Operand::Value(id)
        }
    };
    let lhs = cmp.lhs.clone();
    let args = if swap { vec![rhs, lhs] } else { vec![lhs, rhs] };
    Ok(BranchUpdate::Compare(
        setup,
        Inst {
            op: Op::Binary(op),
            args,
            results: vec![Binding {
                id: fresh.allocate(defs)?,
                width: Width::B1,
            }],
        },
    ))
}

fn rewrite_branches(
    f: &mut Function,
    cfg: &Cfg,
    defs: &mut Defs,
    fresh: &mut FreshIds<'_>,
) -> Result<(bool, bool), String> {
    let mut updates = Vec::new();
    let mut scratch = Vec::new();
    let mut tests = None;
    for (block, b) in f.blocks.iter().enumerate() {
        if let Term::BranchIf { cond, yes, no } = &b.term {
            let update = if yes == no {
                BranchUpdate::Jump(true)
            } else if let Some(taken) = bit(cond) {
                BranchUpdate::Jump(taken)
            } else {
                let Operand::Value(id) = cond else {
                    unreachable!("verified branch condition")
                };
                let Some(&cmp) = tests
                    .get_or_insert_with(|| branch_tests(f, cfg, defs))
                    .get(id)
                else {
                    continue;
                };
                direct_branch(cmp, defs, fresh, &mut scratch)?
            };
            updates.push((block, update));
        }
    }
    let mut changed_edges = false;
    let mut changed_tests = false;
    for (block, update) in updates {
        let b = &mut f.blocks[block];
        match update {
            BranchUpdate::Jump(taken) => {
                let term = std::mem::replace(&mut b.term, Term::TrapExit(TrapReason::Arch(0)));
                let Term::BranchIf { yes, no, .. } = term else {
                    unreachable!()
                };
                b.term = Term::Jump(if taken { yes } else { no });
                changed_edges = true;
            }
            BranchUpdate::Compare(setup, test) => {
                changed_tests = true;
                let Term::BranchIf { cond, .. } = &mut b.term else {
                    unreachable!()
                };
                *cond = Operand::Value(test.results[0].id);
                for i in setup.into_iter().chain([test]) {
                    let p = i.results[0];
                    defs.insert(p.id, (p.width, Def::Inst(block, b.insts.len(), 0)));
                    b.insts.push(i);
                }
            }
        }
    }
    Ok((changed_edges, changed_tests))
}

/// Returns whether a normalized address became `root + 0`, a copy the next
/// propagation folds.
fn normalize_addresses(f: &mut Function, cfg: &Cfg) -> bool {
    let addresses: HashSet<_> = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| {
            if matches!(i.op, Op::ReadMem(_) | Op::WriteMem(_))
                && let Operand::Value(id) = i.args[0]
            {
                Some(id)
            } else {
                None
            }
        })
        .collect();
    if addresses.is_empty() {
        return false;
    }
    let mut zero_copies = false;
    // All verified addresses fit in u64; truncating the aggregate once to the
    // expression's width is the same as truncating each modular addition.
    let mut offsets = HashMap::<ValueId, (ValueId, u64)>::new();
    for &block in &cfg.order {
        for i in &mut f.blocks[block].insts {
            let (base, offset, width) = match (&i.op, i.args.as_slice()) {
                (
                    Op::Binary(Binary::Add),
                    [Operand::Value(base), Operand::Imm(offset)]
                    | [Operand::Imm(offset), Operand::Value(base)],
                ) => (*base, offset.low_u64(), offset.width()),
                (Op::Binary(Binary::Sub), [Operand::Value(base), Operand::Imm(offset)]) => {
                    (*base, offset.low_u64().wrapping_neg(), offset.width())
                }
                _ => continue,
            };
            if width.bits() > 64 {
                continue;
            }
            let (root, previous) = offsets.get(&base).copied().unwrap_or((base, 0));
            let total = previous.wrapping_add(offset);
            let id = i.results[0].id;
            offsets.insert(id, (root, total));
            if addresses.contains(&id) {
                let total = Bits::from_u64(width, total);
                zero_copies |= total.low_u64() == 0;
                i.op = Op::Binary(Binary::Add);
                i.args[0] = Operand::Value(root);
                i.args[1] = Operand::Imm(total);
            }
        }
    }
    zero_copies
}

fn mark_live(f: &Function, cfg: &Cfg, defs: &Defs) -> HashSet<ValueId> {
    let mut work = Vec::new();
    let mut push = |o: &Operand| {
        if let Operand::Value(id) = o {
            work.push(*id);
        }
    };
    for b in &f.blocks {
        for i in &b.insts {
            if !i.op.is_total_pure() {
                i.args.iter().for_each(&mut push);
            }
        }
        // Edge arguments become live only when the corresponding destination parameter is live.
        match &b.term {
            Term::BranchIf { cond, .. } => push(cond),
            Term::IndirectJump { context, target }
            | Term::Call {
                context, target, ..
            } => {
                push(context);
                push(target);
            }
            Term::Return(values) => values.iter().for_each(&mut push),
            Term::Jump(_) | Term::TrapExit(_) => {}
        }
    }
    let mut live = HashSet::new();
    while let Some(id) = work.pop() {
        if !live.insert(id) {
            continue;
        }
        match defs[&id].1 {
            Def::Input => {}
            Def::Inst(b, i, _) => {
                let i = &f.blocks[b].insts[i];
                if i.op.is_total_pure()
                    && !i.results.iter().any(|r| r.id != id && live.contains(&r.id))
                {
                    work.extend(i.args.iter().filter_map(value_id));
                }
            }
            Def::Param(block, n) => {
                work.extend(
                    cfg.incoming(block)
                        .filter_map(|edge| value_id(&edge.get(f).args[n])),
                );
            }
        }
    }
    live
}

fn value_id(o: &Operand) -> Option<ValueId> {
    if let Operand::Value(id) = o {
        Some(*id)
    } else {
        None
    }
}

fn eliminate_dead(
    f: &mut Function,
    cfg: &Cfg,
    defs: &Defs,
    fresh: &mut FreshIds<'_>,
) -> Result<bool, String> {
    let live = mark_live(f, cfg, defs);
    let mut first_param = Vec::with_capacity(f.blocks.len() + 1);
    let mut keep_param = Vec::new();
    let mut changed = false;
    for b in &mut f.blocks {
        first_param.push(keep_param.len());
        b.params.retain(|p| {
            let keep = live.contains(&p.id);
            keep_param.push(keep);
            changed |= !keep;
            keep
        });
        b.insts
            .retain(|i| !i.op.is_total_pure() || i.results.iter().any(|p| live.contains(&p.id)));
    }
    first_param.push(keep_param.len());
    for b in &mut f.blocks {
        for e in b.term.edges_mut() {
            let to = e.block.0 as usize;
            let mut keep = keep_param[first_param[to]..first_param[to + 1]].iter();
            e.args
                .retain(|_| *keep.next().expect("verified edge arity"));
        }
        // The arithmetic operation has fixed result arity. If just the data result is
        // live, replace the whole instruction rather than leaving dummy flag bindings.
        let data_only = |i: &Inst| {
            CarryOp::from_op(&i.op)
                .filter(|_| i.results[1..].iter().all(|p| !live.contains(&p.id)))
        };
        let mut expand = false;
        for i in &mut b.insts {
            if let Some(op) = data_only(i) {
                changed = true;
                if bit(&i.args[2]) == Some(false) {
                    i.op = Op::Binary(op.binary());
                    i.results.truncate(1);
                    i.args.truncate(2);
                } else {
                    expand = true;
                }
            }
        }
        if expand {
            let old = std::mem::take(&mut b.insts);
            b.insts.reserve(old.len());
            for mut i in old {
                if let Some(op) = data_only(&i) {
                    let carry = i.args.pop().expect("verified carry input");
                    let width = i.results[0].width;
                    let op = Op::Binary(op.binary());
                    let partial = fresh.allocate(defs)?;
                    b.insts.push(Inst {
                        op: op.clone(),
                        args: std::mem::take(&mut i.args),
                        results: vec![Binding { id: partial, width }],
                    });
                    let carry = if bit(&carry) == Some(true) {
                        Operand::Imm(Bits::from_u64(width, 1))
                    } else if width == Width::B1 {
                        carry
                    } else {
                        let id = fresh.allocate(defs)?;
                        b.insts.push(Inst {
                            op: Op::ZExt(width),
                            args: vec![carry],
                            results: vec![Binding { id, width }],
                        });
                        Operand::Value(id)
                    };
                    i.op = op;
                    i.args = vec![Operand::Value(partial), carry];
                    i.results.truncate(1);
                }
                b.insts.push(i);
            }
        }
    }
    Ok(changed)
}

#[derive(Clone, Copy)]
enum CarryOp {
    Adc,
    Sbb,
}

impl CarryOp {
    fn from_op(op: &Op) -> Option<Self> {
        match op {
            Op::Adc => Some(Self::Adc),
            Op::Sbb => Some(Self::Sbb),
            Op::Const(_)
            | Op::Unary(_)
            | Op::Binary(_)
            | Op::Select
            | Op::Extract { .. }
            | Op::Concat
            | Op::ZExt(_)
            | Op::SExt(_)
            | Op::Trunc(_)
            | Op::LaneMap { .. }
            | Op::ByteSelect
            | Op::Fp(_)
            | Op::ReadReg(..)
            | Op::WriteReg(..)
            | Op::ReadMem(_)
            | Op::WriteMem(_)
            | Op::ReadInput(..)
            | Op::Havoc(_) | Op::Observe(_)
            | Op::Trap(_)
            | Op::Barrier(_)
            | Op::DeviceRead(..)
            | Op::DeviceWrite(..) => None,
        }
    }

    fn binary(self) -> Binary {
        match self {
            Self::Adc => Binary::Add,
            Self::Sbb => Binary::Sub,
        }
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum SinkUse {
    #[default]
    Unused,
    Trap(usize),
    Pinned,
}

impl SinkUse {
    fn merge(self, other: Self) -> Self {
        if self == Self::Unused || self == other {
            other
        } else if other == Self::Unused {
            self
        } else {
            Self::Pinned
        }
    }
}

fn sink_trap_only(f: &mut Function, cfg: &Cfg, defs: &Defs, merged: bool) {
    if f.blocks.len() < 2 {
        return;
    }
    // DCE has removed dead instructions and edge arguments. The old definitions still
    // tell us whether an operand has an instruction producer, but its position may have
    // changed, and merging jumps may also have changed its block.
    let mut uses = HashMap::<ValueId, SinkUse>::new();
    for (block, b) in f.blocks.iter().enumerate() {
        if matches!(b.term, Term::TrapExit(_)) {
            for id in b
                .insts
                .iter()
                .flat_map(|i| i.args.iter().filter_map(value_id))
            {
                if matches!(defs[&id].1, Def::Inst(from, ..) if merged || from != block) {
                    uses.entry(id).or_default();
                }
            }
        }
    }
    if uses.is_empty() {
        return;
    }

    // Find the potential cold dependency slice first, so hot uses need not be stored
    // for unrelated values. Reverse RPO followed by reverse instruction order visits
    // every ordinary use before its definition by SSA dominance.
    let mut candidates = false;
    for &block in cfg.order.iter().rev() {
        let b = &f.blocks[block];
        if matches!(b.term, Term::TrapExit(_)) {
            continue;
        }
        for i in b.insts.iter().rev() {
            if i.op.is_total_pure() && i.results.iter().any(|r| uses.contains_key(&r.id)) {
                candidates = true;
                for r in &i.results {
                    uses.entry(r.id).or_default();
                }
                for id in i.args.iter().filter_map(value_id) {
                    if matches!(defs[&id].1, Def::Inst(..)) {
                        uses.entry(id).or_default();
                    }
                }
            }
        }
    }
    if !candidates {
        return;
    }

    let record = |uses: &mut HashMap<ValueId, SinkUse>, o: &Operand, site| {
        if let Operand::Value(id) = o
            && let Some(uses) = uses.get_mut(id)
        {
            *uses = uses.merge(site);
        }
    };
    let mut moves = Vec::new();
    for &block in cfg.order.iter().rev() {
        let b = &f.blocks[block];
        let here = match b.term {
            Term::TrapExit(_) => SinkUse::Trap(block),
            Term::Jump(_)
            | Term::BranchIf { .. }
            | Term::IndirectJump { .. }
            | Term::Call { .. }
            | Term::Return(_) => SinkUse::Pinned,
        };
        // Edge arguments are evaluated in the source, not at the destination.
        b.term
            .visit_operands(|o| record(&mut uses, o, SinkUse::Pinned));
        for (index, i) in b.insts.iter().enumerate().rev() {
            let mut site = here;
            if here == SinkUse::Pinned && i.op.is_total_pure() {
                let result_uses = i
                    .results
                    .iter()
                    .filter_map(|r| uses.get(&r.id).copied())
                    .fold(SinkUse::Unused, SinkUse::merge);
                if let SinkUse::Trap(to) = result_uses {
                    moves.push((block, index, to));
                    site = result_uses;
                }
            }
            for o in &i.args {
                record(&mut uses, o, site);
            }
        }
    }

    // A moved instruction's original operands dominate its destination by transitivity.
    // Consumers moved to the same trap follow their producers in forward RPO and
    // instruction order. Prepend the moved computations without reordering trap events.
    let mut starts = HashMap::new();
    let mut moves = moves.as_slice();
    while let Some(&(from, ..)) = moves.last() {
        let count = moves.iter().rev().take_while(|&&(b, ..)| b == from).count();
        let (rest, batch) = moves.split_at(moves.len() - count);
        let mut insts = std::mem::take(&mut f.blocks[from].insts);
        let mut index = 0;
        let mut next = batch.iter().rev().peekable();
        let extracted = insts.extract_if(.., |_| {
            let take = next.peek().is_some_and(|&&(_, at, _)| at == index);
            if take {
                let _ = next.next();
            }
            index += 1;
            take
        });
        for (i, &(_, _, to)) in extracted.zip(batch.iter().rev()) {
            let dest = &mut f.blocks[to].insts;
            starts.entry(to).or_insert(dest.len());
            dest.push(i);
        }
        f.blocks[from].insts = insts;
        moves = rest;
    }
    for (to, start) in starts {
        f.blocks[to].insts.rotate_left(start);
    }
}

fn merge_jumps(f: &mut Function, cfg: &Cfg, mut origins: Option<&mut Vec<BlockOrigin>>) -> bool {
    let mut keep = vec![true; f.blocks.len()];
    let mut changed = false;
    for &from in &cfg.order {
        if !keep[from] {
            continue;
        }
        while let Term::Jump(edge) = &f.blocks[from].term {
            let to = edge.block.0 as usize;
            if to == 0
                || to == from
                || !keep[to]
                || !f.blocks[to].params.is_empty()
                || cfg.incoming(to).nth(1).is_some()
            {
                break;
            }
            // Only the removed jump enters the target. Its body continues immediately
            // after the source; moving the pair together preserves the position of each event.
            let mut tail = std::mem::take(&mut f.blocks[to].insts);
            f.blocks[from].insts.append(&mut tail);
            let term =
                std::mem::replace(&mut f.blocks[to].term, Term::TrapExit(TrapReason::Arch(0)));
            f.blocks[from].term = term;
            if let Some(origins) = origins.as_deref_mut() {
                let tail = std::mem::take(&mut origins[to].events);
                origins[from].events.extend(tail);
                let writes = std::mem::take(&mut origins[to].writes);
                origins[from].writes.extend(writes);
                origins[from].term = origins[to].term;
            }
            keep[to] = false;
            changed = true;
        }
    }
    if changed {
        compact_blocks(f, &keep, origins);
    }
    changed
}

fn forward_jumps(f: &mut Function, cfg: &Cfg, origins: Option<&mut Vec<BlockOrigin>>) -> bool {
    let len = f.blocks.len();
    if len < 2 {
        return false;
    }
    let mut candidates = None;
    let mut params = HashMap::new();
    for &block in cfg.order.iter().skip(1) {
        let b = &f.blocks[block];
        if !b.insts.is_empty()
            || !matches!(&b.term, Term::Jump(edge) if edge.block.0 as usize != block)
            || cfg.incoming(block).any(|p| cfg.rank[p.source] >= cfg.rank[block])
        {
            continue;
        }
        candidates.get_or_insert_with(|| vec![false; len])[block] = true;
        for (index, p) in b.params.iter().enumerate() {
            params.insert(p.id, (block, index));
        }
    }
    let Some(mut candidates) = candidates else {
        return false;
    };

    // Removing a parameter definition is only sound if every use can be
    // substituted on incoming edges: even a downstream edge operand can escape.
    if !params.is_empty() {
        for (block, b) in f.blocks.iter().enumerate() {
            let mut record = |o: &Operand, own_jump: bool| {
                if let Operand::Value(id) = o
                    && let Some(&(owner, _)) = params.get(id)
                    && !(own_jump && owner == block)
                {
                    candidates[owner] = false;
                }
            };
            for o in b.insts.iter().flat_map(|i| &i.args) {
                record(o, false);
            }
            b.term.visit_operands(|o| record(o, matches!(b.term, Term::Jump(_))));
        }
    }

    let mut keep = None;
    // Targets of backward edges in RPO are not candidates. Processing in
    // reverse RPO therefore composes the successor's jump first if it will
    // also be removed, and each original incoming edge is rewritten once.
    for &block in cfg.order.iter().rev() {
        if !candidates[block] {
            continue;
        }
        let b = &mut f.blocks[block];
        let Term::Jump(out) = &mut b.term else {
            unreachable!("only empty jumps can be forwarded");
        };
        let to = out.block;
        let incoming = cfg.incoming(block);
        if incoming.clone().any(|p| p.source == to.0 as usize) {
            continue;
        }
        let count = incoming.clone().count();
        // Do not grow the total number of edge arguments. In particular a
        // wide outgoing tuple joined from many narrow edges cannot multiply.
        if out.args.len().saturating_mul(count - 1) > b.params.len() * count {
            continue;
        }
        let mut args = std::mem::take(&mut out.args);
        let has_params = !b.params.is_empty();
        let mut incoming = incoming.peekable();
        while let Some(p) = incoming.next() {
            let edge = f.blocks[p.source]
                .term
                .edges_mut()
                .nth(p.edge)
                .expect("CFG matches terminators");
            let substitute = |o: &Operand| {
                let id = value_id(o)?;
                let &(owner, index) = params.get(&id)?;
                (owner == block).then(|| &edge.args[index])
            };
            let forwarded = if incoming.peek().is_none() {
                // Propagation has already removed all parameters if there was
                // only one incoming edge, so even a wide tuple just moves.
                if has_params {
                    for o in &mut args {
                        if let Some(value) = substitute(o) {
                            *o = value.clone();
                        }
                    }
                }
                std::mem::take(&mut args)
            } else {
                args.iter()
                    .map(|o| substitute(o).unwrap_or(o).clone())
                    .collect()
            };
            edge.block = to;
            edge.args = forwarded;
        }
        // No instructions or events belong to the deleted block. The incoming
        // terminators still execute at their original sites, including calls.
        keep.get_or_insert_with(|| vec![true; len])[block] = false;
    }
    if let Some(keep) = keep {
        compact_blocks(f, &keep, origins);
        return true;
    }
    false
}

fn compact_blocks(f: &mut Function, keep: &[bool], origins: Option<&mut Vec<BlockOrigin>>) {
    let mut next = 0;
    let remap: Vec<_> = keep
        .iter()
        .map(|&keep| {
            let id = BlockId(next);
            next += u32::from(keep);
            id
        })
        .collect();
    if let Some(origins) = origins {
        let mut masks = keep.iter().copied();
        origins.retain(|_| masks.next().expect("one liveness bit per origin"));
    }
    let mut keep = keep.iter();
    f.blocks.retain_mut(|b| {
        let live = *keep.next().expect("one liveness bit per block");
        if live {
            for e in b.term.edges_mut() {
                e.block = remap[e.block.0 as usize];
            }
        }
        live
    });
}
