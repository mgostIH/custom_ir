//! Local, unconditional word identities. Samples are a candidate filter only.
//! Every block starts a fresh family, with one unconstrained word per incoming
//! SSA value or event result (including separate havoc and flag observations).
//! Only total operations enter a cone. No memory, register, ABI or path axioms.
use std::collections::{HashMap, HashSet};
use ir_core::{ast::*, provenance::{Provenance, Site}, verify::verify_observed};
use ir_eval::pure::eval_pure;
use sat_smt::{Config, Solver, Term as Word};
use crate::{path::{SolverBudget, query::{Answer, QueryBudget}}, word};

const POINTS: usize = 64;
const MAX_NODES: usize = 4096;
const MAX_DEPTH: usize = 48;
const MAX_INPUTS: usize = 8;
const CALLS: usize = 128;
const TICKS: u64 = 20_000_000;
type Samples = [u64; POINTS];

#[derive(Default, Debug, Clone, Copy)]
pub struct Stats {
    pub proved: usize,
    pub rejected: usize,
    pub unknown: usize,
    pub ticks: u64,
    pub budget_hit: bool,
}

struct Node {
    word: Word,
    samples: Samples,
    depth: usize,
    args: [Option<ValueId>; 3],
}

fn mask(width: Width) -> u64 { u64::MAX >> (64 - width.bits()) }

fn input(solver: &mut Solver, binding: Binding) -> Node {
    let Binding { id, width } = binding;
    let word = solver.declare_bv(&format!("v{}", id.0), u32::from(width.bits()));
    let mut seed = u64::from(id.0) + 1;
    let samples = std::array::from_fn(|i| {
        // SplitMix64. Boundary points are shared, random points independent.
        seed = seed.wrapping_add(0x9e3779b97f4a7c15);
        let z = (seed ^ (seed >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        let value = match i { 0 => 0, 1 => 1, 2 => u64::MAX, 3 => 1 << (width.bits() - 1), _ => z ^ (z >> 31) };
        value & mask(width)
    });
    Node { word, samples, depth: 0, args: [None; 3] }
}

// A recipe is built only after all samples match. It is lowered with the
// very same IR operations that will be installed on a successful proof.
enum Form {
    Copy(ValueId),
    Constant(u64),
    Unary(Unary, ValueId),
    Binary(Binary, ValueId, ValueId),
    Linear(ValueId, u64, Option<(ValueId, u64)>, u64),
}

fn inverse(odd: u64) -> u64 {
    let mut inv = 1u64;
    for _ in 0..6 { inv = inv.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(inv))); }
    inv
}

fn propose(root: &Node, width: Width, nodes: &HashMap<ValueId, Node>, widths: &HashMap<ValueId, Width>) -> Option<Form> {
    let m = mask(width);
    let z = &root.samples;
    if z.iter().all(|&v| v == z[0]) { return Some(Form::Constant(z[0])); }
    if root.depth < 2 { return None; }
    // Walk through casts and carry chains, but also try intermediate bases.
    let mut todo = Vec::from_iter(root.args.into_iter().flatten());
    let mut seen = Vec::new();
    let mut inputs = Vec::new();
    while let Some(id) = todo.pop() {
        if seen.contains(&id) { continue; }
        if seen.len() == MAX_DEPTH { return None; }
        seen.push(id);
        let node = &nodes[&id];
        if widths[&id] == width {
            if node.samples == *z { return Some(Form::Copy(id)); }
            inputs.push(id);
        }
        todo.extend(node.args.into_iter().flatten());
    }
    inputs.sort_by_key(|id| nodes[id].depth);
    inputs.truncate(MAX_INPUTS);
    for (i, &a) in inputs.iter().enumerate() {
        let x = &nodes[&a].samples;
        let matches = |f: &dyn Fn(usize) -> u64| (0..POINTS).all(|p| f(p) & m == z[p]);
        if nodes[&a].depth + 1 < root.depth {
            if matches(&|p| !x[p]) { return Some(Form::Unary(Unary::Not, a)); }
            if matches(&|p| x[p].wrapping_neg()) { return Some(Form::Unary(Unary::Neg, a)); }
            let k = z[0].wrapping_sub(x[0]) & m;
            if matches(&|p| x[p].wrapping_add(k)) { return Some(Form::Linear(a, 1, None, k)); }
            if let Some(p) = (1..POINTS).find(|&p| (x[p] ^ x[0]) & 1 != 0) {
                let scale = z[p].wrapping_sub(z[0]).wrapping_mul(inverse(x[p].wrapping_sub(x[0]))) & m;
                let k = z[0].wrapping_sub(x[0].wrapping_mul(scale)) & m;
                if nodes[&a].depth + 1 + usize::from(k != 0) < root.depth
                    && matches(&|p| x[p].wrapping_mul(scale).wrapping_add(k))
                { return Some(Form::Linear(a, scale, None, k)); }
            }
        }
        for &b in &inputs[i+1..] {
            let depth = nodes[&b].depth;
            if depth + 1 >= root.depth { break; }
            let y = &nodes[&b].samples;
            if matches(&|p| x[p].wrapping_add(y[p])) { return Some(Form::Binary(Binary::Add, a, b)); }
            if matches(&|p| x[p].wrapping_sub(y[p])) { return Some(Form::Binary(Binary::Sub, a, b)); }
            if matches(&|p| y[p].wrapping_sub(x[p])) { return Some(Form::Binary(Binary::Sub, b, a)); }
            if matches(&|p| x[p] ^ y[p]) { return Some(Form::Binary(Binary::Xor, a, b)); }
            if matches(&|p| x[p] & y[p]) { return Some(Form::Binary(Binary::And, a, b)); }
            if matches(&|p| x[p] | y[p]) { return Some(Form::Binary(Binary::Or, a, b)); }
            if depth + 2 >= root.depth { continue; }
            // Solve two differences modulo 2^w only for a unit determinant.
            let delta = |v: &Samples, p: usize| v[p].wrapping_sub(v[0]);
            let Some(p) = (1..POINTS).find(|&p| (delta(x,p) | delta(y,p)) & 1 != 0) else { continue };
            let det = |u: &Samples, v: &Samples, q| delta(u,p).wrapping_mul(delta(v,q)).wrapping_sub(delta(u,q).wrapping_mul(delta(v,p)));
            let Some(q) = (p+1..POINTS).find(|&q| det(x,y,q) & 1 != 0) else { continue };
            let inv = inverse(det(x,y,q));
            let ax = det(z,y,q).wrapping_mul(inv) & m;
            let by = det(x,z,q).wrapping_mul(inv) & m;
            let sum = |p: usize| x[p].wrapping_mul(ax).wrapping_add(y[p].wrapping_mul(by));
            let k = z[0].wrapping_sub(sum(0)) & m;
            if ax != 0 && by != 0 && depth + 1 + usize::from(ax != 1 || by != 1) + usize::from(k != 0) < root.depth
                && matches(&|p| sum(p).wrapping_add(k))
            { return Some(Form::Linear(a, ax, Some((b, by)), k)); }
        }
    }
    None
}

struct Family<'a> {
    solver: Solver,
    budget: QueryBudget<'a>,
    nodes: HashMap<ValueId, Node>,
    widths: &'a HashMap<ValueId, Width>,
    scratch: Vec<Bits>,
}

impl Family<'_> {
    fn encode(&mut self, inst: &Inst) -> Result<bool, String> {
        if !inst.op.is_total_pure() || matches!(inst.op, Op::ByteSelect | Op::LaneMap { .. })
            || inst.results.iter().any(|b| b.width.bits() > 64) { return Ok(false); }
        let mut args = [None; 3];
        let mut terms = Vec::with_capacity(inst.args.len());
        let mut depth = 1;
        for (slot, arg) in args.iter_mut().zip(&inst.args) {
            terms.push(match arg {
                Operand::Imm(bits) if bits.width().bits() <= 64 => word::constant(&mut self.solver, bits),
                Operand::Imm(_) => return Ok(false),
                Operand::Value(id) => {
                    let width = self.widths[id];
                    if width.bits() > 64 { return Ok(false); }
                    let node = self.nodes.entry(*id).or_insert_with(|| input(&mut self.solver, Binding { id: *id, width }));
                    *slot = Some(*id);
                    depth = depth.max(node.depth + 1);
                    node.word
                }
            });
        }
        if depth > MAX_DEPTH { return Ok(false); }
        let words = word::lower(&mut self.solver, &inst.op, &terms)?;
        let mut samples = [[0; POINTS]; 3];
        let mut values = std::array::from_fn::<_, 3, _>(|_| Bits::from_u64(Width::B1, 0));
        for p in 0..POINTS {
            for (dst, arg) in values.iter_mut().zip(&inst.args) {
                *dst = match arg {
                    Operand::Imm(bits) => bits.clone(),
                    Operand::Value(id) => Bits::from_u64(self.widths[id], self.nodes[id].samples[p]),
                };
            }
            let refs = values.each_ref();
            eval_pure(&inst.op, &refs[..inst.args.len()], &mut self.scratch).map_err(String::from)?;
            for (row, value) in samples.iter_mut().zip(self.scratch.drain(..)) { row[p] = value.low_u64(); }
        }
        for ((result, word), samples) in inst.results.iter().zip(words).zip(samples) {
            self.nodes.insert(result.id, Node { word, samples, depth, args });
        }
        Ok(true)
    }

    fn prove(&mut self, original: ValueId, steps: &[Inst], result: &Operand) -> Result<Answer, String> {
        let mut temps = HashMap::new();
        let term = |solver: &mut Solver, temps: &HashMap<ValueId, Word>, arg: &Operand| match arg {
            Operand::Imm(bits) => word::constant(solver, bits),
            Operand::Value(id) => temps.get(id).copied().unwrap_or_else(|| self.nodes[id].word),
        };
        for inst in steps {
            let args: Vec<_> = inst.args.iter().map(|arg| term(&mut self.solver, &temps, arg)).collect();
            let word = word::lower(&mut self.solver, &inst.op, &args)?[0];
            temps.insert(inst.results[0].id, word);
        }
        let candidate = term(&mut self.solver, &temps, result);
        let equal = self.solver.eq(self.nodes[&original].word, candidate);
        let different = self.solver.not(equal);
        // Per-point charging does not bound the cost of a long word cone.
        self.budget.solve_with_enumeration(&mut self.solver, &[different], 0)
    }
}

fn build(form: Form, width: Width, fresh: &mut impl Iterator<Item=ValueId>) -> Result<(Vec<Inst>, Operand), String> {
    let mut steps = Vec::new();
    let lit = |k| Operand::Imm(Bits::from_u64(width, k));
    let mut step = |op, args| -> Result<Operand, String> {
        let id = fresh.next().ok_or("SSA namespace exhausted")?;
        steps.push(Inst { results: vec![Binding { id, width }], op, args });
        Ok(Operand::Value(id))
    };
    let out = match form {
        Form::Constant(k) => lit(k),
        Form::Copy(x) => Operand::Value(x),
        Form::Unary(op, x) => step(Op::Unary(op), vec![Operand::Value(x)])?,
        Form::Binary(op, x, y) => step(Op::Binary(op), vec![Operand::Value(x), Operand::Value(y)])?,
        Form::Linear(x, scale, other, k) => {
            let mut multiply = |id, factor| if factor == 1 { Ok(Operand::Value(id)) }
                else { step(Op::Binary(Binary::Mul), vec![Operand::Value(id), lit(factor)]) };
            let mut out = multiply(x, scale)?;
            if let Some((y, scale)) = other {
                let rhs = multiply(y, scale)?;
                out = step(Op::Binary(Binary::Add), vec![out, rhs])?;
            }
            if k != 0 { out = step(Op::Binary(Binary::Add), vec![out, lit(k)])?; }
            out
        }
    };
    Ok((steps, out))
}

// Bit equality does not imply equality of dynamic input validity. Follow the
// same pure dataflow and parallel block arguments as replay, including loops.
fn input_dependent(f: &Function) -> HashSet<ValueId> {
    let mut pending: Vec<_> = f.blocks.iter().flat_map(|b| &b.insts)
        .filter(|inst| matches!(inst.op, Op::ReadInput(..))).map(|inst| inst.results[0].id).collect();
    let mut tracked = HashSet::new();
    if pending.is_empty() { return tracked; }
    let mut users = HashMap::<_, Vec<ValueId>>::new();
    for block in &f.blocks {
        for inst in block.insts.iter().filter(|inst| inst.op.is_total_pure()) {
            for arg in &inst.args {
                if let Operand::Value(id) = arg {
                    users.entry(*id).or_default().extend(inst.results.iter().map(|b| b.id));
                }
            }
        }
        for edge in block.term.edges() {
            for (arg, param) in edge.args.iter().zip(&f.blocks[edge.block.0 as usize].params) {
                if let Operand::Value(id) = arg { users.entry(*id).or_default().push(param.id); }
            }
        }
    }
    while let Some(id) = pending.pop() {
        if tracked.insert(id) && let Some(next) = users.get(&id) { pending.extend(next); }
    }
    tracked
}

/// Rebind uses only. A multi-output producer stays live for every flag still
/// consumed. Cleanup removes only dead pure instructions and remaps event PCs.
pub fn simplify(f: &mut Function, source: &mut Provenance, observation: &ir_core::observation::ObservationContract) -> Result<Stats, String> {
    verify_observed(f, observation)?;
    if observation.commits() == ir_core::observation::CommitPoint::Instruction { return Ok(Stats::default()); }
    let tracked = input_dependent(f);
    let widths: HashMap<_, _> = f.params.iter().chain(f.blocks.iter().flat_map(|b| &b.params))
        .chain(f.blocks.iter().flat_map(|b| &b.insts).flat_map(|i| &i.results)).map(|b| (b.id, b.width)).collect();
    let mut fresh = (0..=u32::MAX).map(ValueId).filter(|id| !widths.contains_key(id));
    let shared = SolverBudget::new(CALLS, TICKS);
    let mut stats = Stats::default();
    let mut remaining = MAX_NODES;
    let mut shifts = Vec::new();
    let mut replacements = HashMap::new();
    let replace = |arg: &mut Operand, map: &HashMap<ValueId, Operand>| {
        if let Operand::Value(id) = arg && let Some(value) = map.get(id) { *arg = value.clone(); }
    };
    for (i, block) in f.blocks.iter_mut().enumerate() {
        if stats.budget_hit { break; }
        let mut solver = Solver::with_config(Config { gate_limit: 100_000, ..Config::default() });
        solver.begin_family();
        let mut family = Family { solver, budget: QueryBudget::new(CALLS, TICKS).with_shared(Some(&shared)),
            nodes: HashMap::new(), widths: &widths, scratch: Vec::new() };
        let mut inserts = Vec::new();
        for (at, inst) in block.insts.iter().enumerate() {
            let (calls, ticks) = shared.remaining();
            if remaining == 0 || calls == 0 || ticks < 4 { stats.budget_hit = true; break; }
            remaining -= 1;
            if inst.results.first().is_some_and(|b| tracked.contains(&b.id)) { continue; }
            if !family.encode(inst)? || matches!(inst.op, Op::Const(_)) { continue; }
            let root = inst.results[0];
            let Some(form) = propose(&family.nodes[&root.id], root.width, &family.nodes, &widths) else { continue };
            let (mut steps, mut result) = build(form, root.width, &mut fresh)?;
            match family.prove(root.id, &steps, &result)? {
                Answer::Unsat => {
                    stats.proved += 1;
                    replace(&mut result, &replacements);
                    replacements.insert(root.id, result);
                    for inst in &mut steps { for arg in &mut inst.args { replace(arg, &replacements); } }
                    if !steps.is_empty() { inserts.push((at, steps)); }
                }
                Answer::Sat(_) => stats.rejected += 1,
                Answer::Unknown(_) => stats.unknown += 1,
            }
        }
        if !inserts.is_empty() {
            let id = BlockId(i as u32);
            let mut inserts = inserts.into_iter().peekable();
            let mut out = Vec::with_capacity(block.insts.len());
            for (at, inst) in block.insts.drain(..).enumerate() {
                out.push(inst);
                if let Some((_, steps)) = inserts.next_if(|(p, _)| *p == at) {
                    out.extend(steps);
                    shifts.push((Site::Inst(id, at), out.len() - at - 1));
                }
            }
            block.insts = out;
        }
    }
    if !shifts.is_empty() {
        // Insertions follow their producer. Relocate all old witnesses once,
        // leaving the freshly synthesized pure instructions unsourced.
        let mut shifts = shifts.into_iter().peekable();
        let mut prior = None;
        *source = source.remap(|site| {
            while let Some(shift) = shifts.next_if(|(at, _)| *at < site) { prior = Some(shift); }
            Some(match (site, prior) {
                (Site::Inst(block, i), Some((Site::Inst(at, _), n))) if block == at => Site::Inst(block, i + n),
                _ => site,
            })
        });
    }
    if !replacements.is_empty() {
        for block in &mut f.blocks {
            for inst in &mut block.insts { for arg in &mut inst.args { replace(arg, &replacements); } }
            block.term.visit_operands_mut(|arg| replace(arg, &replacements));
        }
        verify_observed(f, observation)?;
    }
    stats.ticks = shared.work().1;
    Ok(stats)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::text::parse;

    #[test]
    fn bit_identity_does_not_define_an_input_dependent_status_bit() -> Result<(), String> {
        let mut f = parse("fn @flags() -> () {
            entry:
              %x:bv16 = read_input[0, bv16]
              %u:bv1 = extract[6, bv1] %x
              jump join(%u)
            join(%v:bv1):
              %n:bv1 = not %v
              %z:bv1 = and %v, %n
              write_reg[11, bv1] %z
              ret
        }")?;
        let original = f.clone();
        simplify(&mut f, &mut Provenance::new(), &ir_passes::CANONICAL)?;
        assert_eq!(f, original);
        Ok(())
    }

    #[test]
    fn sparse_word_probe_avoids_exhaustive_point_work() -> Result<(), String> {
        let mut f = parse("fn @late(%x:bv16) -> bv1 {
            entry:
              %y:bv16 = mul %x, 3:bv16
              %p:bv1 = eq %y, 65530:bv16
              ret %p
        }")?;
        let original = f.clone();
        let stats = simplify(&mut f, &mut Provenance::new(), &ir_passes::CANONICAL)?;
        assert_eq!(stats.rejected, 1, "{stats:?}");
        assert!(stats.ticks < 65_534, "{stats:?}");
        assert_eq!(f, original);
        Ok(())
    }

    #[test]
    fn sparse_triggers_pass_samples_but_are_sat() -> Result<(), String> {
        for (extra, guard, rejected) in [
            ("", "%p", 2),
            ("%q:bv1 = eq %y, 0x87654321:bv32\n %both:bv1 = and %p, %q", "%both", 4),
        ] {
            let mut f = parse(&format!("fn @sparse(%x:bv32, %y:bv32) -> bv32 {{
                entry:
                  %p:bv1 = eq %x, 0x12345678:bv32
                  {extra}
                  %v:bv32 = select {guard}, %x, %y
                  ret %v
            }}"))?;
            let original = f.clone();
            let stats = simplify(&mut f, &mut Provenance::new(), &ir_passes::CANONICAL)?;
            // Each SAT result was queried only after 64/64 matching probes.
            assert_eq!(stats.rejected, rejected, "{stats:?}");
            assert_eq!(f, original);
        }
        Ok(())
    }

    #[test]
    fn masked_address_and_live_carry_have_independent_proofs() -> Result<(), String> {
        let mut f = parse("fn @masked(%base:bv64, %x:bv32, %y:bv32) -> bv32 {
            entry:
              %lo:bv64 = and %base, 255:bv64
              %hi:bv64 = and %base, 0xffffffffffffff00:bv64
              %mid:bv64 = xor %lo, %hi
              %a:bv64 = add %mid, 37:bv64
              %addr:bv64 = sub %a, 45:bv64
              %v:bv32 = xor %x, %y
              %n:bv32 = not %x
              %b:bv32 = and %n, %y
              %twice:bv32 = add %b, %b
              %diff:bv32, %cf:bv1, %of:bv1 = sbb %v, %twice, 0:bv1
              write_mem[bv32, le, align=1] %addr, %v
              write_reg[11, bv1] %cf
              write_reg[12, bv1] %of
              ret %diff
        }")?;
        let before = f.clone();
        use ir_core::provenance::{Address, MachineOrigin, SiteOrigin, SourceInst};
        let address = Address { context: ContextId(0), pc: 0x1000 };
        let site = |i| Site::Inst(BlockId(0), i);
        let mut source = Provenance::from([(site(10), vec![SourceInst { address, bytes: [1].into() }].into())]);
        let origin = |i| SiteOrigin::Original(MachineOrigin { window_address: address, original_local_site: site(i), phase: 0 });
        for i in [10, 11] { source.set_inst_origin(BlockId(0), i, origin(i)); }
        let stats = simplify(&mut f, &mut source, &ir_passes::CANONICAL)?;
        let write = f.blocks[0].insts.iter().position(|i| matches!(i.op, Op::WriteMem(_))).ok_or("lost store")?;
        assert!(write > 10);
        assert_eq!(source[&site(write)][0].address, address);
        assert_eq!(source.origin(site(write)), origin(10));
        assert_eq!(source.origin(site(write + 1)), origin(11));
        assert!(!source.contains_key(&site(write + 1)));
        ir_passes::simplify::simplify(&mut f)?;
        assert!(stats.proved >= 3, "{stats:?}\n{f}");
        let b = &f.blocks[0];
        let base = Operand::Value(f.params[0].id);
        assert!(b.insts.iter().any(|i| i.op == Op::Binary(Binary::Add)
            && i.args == [base.clone(), Operand::Imm(Bits::from_u64(Width::B64, u64::MAX - 7))]), "{f}");
        assert!(b.insts.iter().any(|i| i.op == Op::Binary(Binary::Sub)
            && b.term == Term::Return(vec![Operand::Value(i.results[0].id)])), "{f}");
        assert!(crate::equiv::equivalence(&before, &f)?.is_none());
        Ok(())
    }
}
