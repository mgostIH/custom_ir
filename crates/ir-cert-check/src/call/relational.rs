//! A callee exports one relation, not separate existential claims for each
//! projection. Its return and frame are checked at every reachable transfer.
use super::Invocation;
use crate::error::Result;
use crate::induction::{
    ArmProof, Bindings, Environment, Fact, Forall, Generalization, Instance, Predicate, Procedure,
    Progress, Sequent,
};
use crate::machine::{Builder, Slice, Terminator};
use crate::theorem_v2::{Evidence, Kernel};
use crate::{DeclId, ExprId, Op, Ownership, Sort};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Relation {
    pub registers: Vec<DeclId>,
    pub ram: DeclId,
    pub exports: Vec<DeclId>,
    pub ensures: Predicate,
    /// forall j:BV64. !writable(j) => post[j] = entry[j].
    pub frame: Forall,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StackProof {
    pub token: ExprId,
    pub valid: Fact,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReturnProof {
    pub stack: StackProof,
    pub restored: Fact,
    pub preserved: Vec<Evidence>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Application {
    pub requested: Vec<Generalization>,
    pub slices: Vec<Slice>,
    pub footprint: Fact,
    pub stack: StackProof,
    pub resume: ExprId,
    /// Exact image of the independently checked terminal ABI guarantee.
    pub restored: ExprId,
    pub preserved: Vec<ExprId>,
    pub ensures: ExprId,
    pub instances: Vec<Instance>,
}

impl Relation {
    fn outputs(&self) -> impl Iterator<Item = DeclId> + '_ {
        self.registers
            .iter()
            .copied()
            .chain([self.ram])
            .chain(self.exports.iter().copied())
    }

    pub(crate) fn check(&self, k: &mut Kernel<'_>, p: &Procedure) -> Result<()> {
        let ram = k
            .ram()
            .ok_or_else(|| k.at.invalid("relation without symbolic RAM"))?;
        if self.registers.len() != p.registers.len()
            || self.exports.len() != p.exports.len()
            || k.expr(self.ensures.scalar)?.sort != Sort::Bool
        {
            return Err(k.at.invalid("relation signature"));
        }
        let mut locals = k
            .budget
            .reserve(self.registers.len() + self.exports.len() + 1, k.at)?;
        let types = p
            .entry
            .regs
            .iter()
            .copied()
            .chain([p.entry.memory[0]])
            .chain(p.exports.iter().map(|&i| p.entry.ghosts[i as usize]));
        for (d, x) in self.outputs().zip(types) {
            k.parameter(d, k.expr(x)?.sort)?;
            locals.push(d);
        }
        k.budget.charge(locals.len().saturating_mul(32), k.at)?;
        locals.sort_unstable();
        if !locals.is_sorted_by(|a, b| a < b) {
            return Err(k.at.invalid("aliased relation formal"));
        }
        k.scoped([self.ensures.scalar], &locals, true)?;
        for u in self.ensures.universal.iter().chain([&self.frame]) {
            u.check(k, &locals)?;
        }
        let body = k.expr(self.frame.body)?;
        if body.op != Op::Eq {
            return Err(k.at.invalid("missing physical frame"));
        }
        let post = k.expr(body.args[0])?;
        let pre = k.expr(body.args[1])?;
        if post.op != Op::Select
            || pre.op != Op::Select
            || k.expr(post.args[0])?.op != Op::Var(self.ram)
            || pre.args[0] != p.entry.memory[0]
            || post.args[1] != pre.args[1]
            || k.expr(post.args[1])?.op != Op::Var(self.frame.binder)
            || k.width(post.args[1])? != 64
        {
            return Err(k.at.invalid("wrong frame snapshot or binder"));
        }
        if ram.slices.iter().any(|s| s.write) {
            Builder::new(&k.core.expressions, k.budget, k.at)
                .frame_guard(post.args[1], &ram.slices)?
                .check(k, &[], Some(self.frame.guard))?;
        } else if k.expr(self.frame.guard)?.op != Op::Bool(true) {
            return Err(k.at.invalid("a full physical frame includes UINT64_MAX"));
        }
        Ok(())
    }
}

impl StackProof {
    fn check(
        &self,
        k: &mut Kernel<'_>,
        p: &Procedure,
        state: &Environment,
        slices: &[Slice],
        resume: Option<u64>,
        facts: &[ExprId],
    ) -> Result<ExprId> {
        let abi = p
            .original
            .abi
            .as_ref()
            .ok_or_else(|| k.at.invalid("missing stack ABI"))?;
        let sp = state.regs[k.reg(p, abi.stack)?];
        Builder::new(&k.core.expressions, k.budget, k.at)
            .stack(abi, sp, state.memory[0], slices, resume)?
            .check(k, &[self.token], Some(self.valid.term))?;
        k.fact(self.valid, facts)?;
        Ok(sp)
    }
}

pub(crate) fn terminal(
    k: &mut Kernel<'_>,
    p: &Procedure,
    env: &Environment,
    term: &Terminator,
    proof: &ArmProof,
    seq: &mut Sequent<'_>,
) -> Result<()> {
    if !proof.universal.is_empty() || !proof.rank.is_empty() {
        return Err(k.at.invalid("successor obligation at exit"));
    }
    match (term, k.ram(), &proof.returned) {
        (Terminator::Transfer { context, target }, Some(ram), Some(r)) => {
            let sp = r
                .stack
                .check(k, p, &p.entry, &ram.slices, None, &seq.facts)?;
            let abi = p
                .original
                .abi
                .as_ref()
                .ok_or_else(|| k.at.invalid("transfer without ABI"))?;
            if k.number(k.operand(env, *context)?, 32)? != u64::from(p.original.context)
                || r.preserved.len() != abi.preserved.len()
            {
                return Err(k.at.invalid("return context or register frame"));
            }
            let target = k.operand(env, *target)?;
            let post = [env.regs[k.reg(p, abi.stack)?], env.memory[0]];
            Builder::new(&k.core.expressions, k.budget, k.at)
                .restoration(
                    [sp, p.entry.memory[0]],
                    post,
                    target,
                    p.original.image.is_some(),
                )?
                .check(k, &[], Some(r.restored.term))?;
            k.fact(r.restored, &seq.facts)?;
            for (&reg, &evidence) in abi.preserved.iter().zip(&r.preserved) {
                let i = k.reg(p, reg)?;
                k.equal(env.regs[i], p.entry.regs[i], evidence, &seq.facts)?;
            }
        }
        (Terminator::Transfer { .. }, Some(_), None) | (_, _, Some(_)) => {
            return Err(k.at.invalid("missing or extra return linkage"));
        }
        (_, _, None) => (),
    }
    match (
        k.spec().and_then(|s| s.relation.as_ref()),
        &proof.ensures,
        &proof.frame,
    ) {
        (None, None, None) => Ok(()),
        (Some(r), Some(post), Some(frame)) => {
            let mut map = k
                .budget
                .reserve(r.registers.len() + 1 + r.exports.len(), k.at)?;
            let values = env
                .regs
                .iter()
                .copied()
                .chain([env.memory[0]])
                .chain(p.exports.iter().map(|&i| env.ghosts[i as usize]));
            map.extend(r.outputs().zip(values));
            let map = k.bindings(map)?;
            seq.entails(k, &r.ensures, &map, post)?;
            seq.generalize(k, &r.frame, &map, frame)
        }
        _ => Err(k.at.invalid("missing or extra relation or frame")),
    }
}

impl Application {
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn apply(
        &self,
        k: &mut Kernel<'_>,
        prior: &[Procedure],
        p: &Procedure,
        term: &Terminator,
        phase: usize,
        inv: &Invocation,
        input: &Environment,
        env: &mut Environment,
        seq: &mut Sequent<'_>,
    ) -> Result<Vec<(DeclId, ExprId)>> {
        let Terminator::Call {
            context,
            target,
            site,
            ..
        } = term
        else {
            return Err(k.at.invalid("not a call"));
        };
        let i = inv.callee as usize;
        let profile = k
            .profile
            .ok_or_else(|| k.at.invalid("missing symbolic profile"))?;
        let callee = prior
            .get(i)
            .ok_or_else(|| k.at.invalid("cyclic or future dependency"))?;
        let spec = &profile.contracts[i];
        let rel = spec
            .relation
            .as_ref()
            .ok_or_else(|| k.at.invalid("missing checked relation"))?;
        let layout = &profile.machines[i]
            .ram
            .as_ref()
            .ok_or_else(|| k.at.invalid("no callee RAM"))?
            .slices;
        let abi = p
            .original
            .abi
            .as_ref()
            .ok_or_else(|| k.at.invalid("call without ABI"))?;
        k.budget.charge(
            p.registers.len()
                + abi.arguments.len()
                + abi.preserved.len()
                + inv.bindings.len()
                + layout.len()
                + 32,
            k.at,
        )?;
        if site.dependencies.binary_search(&inv.callee).is_err()
            || inv.context as usize != phase
            || profile.namespaces[i] != profile.namespaces[k.subject]
            || p.original.context != callee.original.context
            || p.original.abi != callee.original.abi
            || p.registers != callee.registers
            || !callee.entry.ssa.is_empty()
            || (p.progress == Progress::Ranked && callee.progress != Progress::Ranked)
            || k.number(k.operand(input, *context)?, 32)? != u64::from(callee.original.context)
            || k.number(k.operand(input, *target)?, 64)? != callee.original.pc
            || k.number(self.resume, 64)? != site.resume
            || inv.actuals.len() != abi.arguments.len()
            || site.imports.len() != callee.imports as usize
            || inv.imports.len() != site.imports.len()
            || site.exports.len() != rel.exports.len()
            || inv.post.exports.len() != site.exports.len()
            || inv.post.memory.len() != 1
            || inv.post.registers.len() != p.registers.len()
            || self.preserved.len() != abi.preserved.len()
            || layout.len() != self.slices.len()
            || !inv.bindings.is_sorted_by(|a, b| a.0 < b.0)
        {
            return Err(k
                .at
                .invalid("relational call target, continuation, termination or signature"));
        }
        // No post variable is in scope while proving any precondition.
        for &(d, x) in &inv.bindings {
            let formal = &k.core.declarations[d.0 as usize];
            if formal.ownership != Ownership::ImmutableFormal || formal.sort != k.expr(x)?.sort {
                return Err(k.at.invalid("invalid actual parameter"));
            }
        }
        k.scoped(inv.bindings.iter().map(|x| x.1), &seq.visible, true)?;
        for (&formal, &actual) in callee.entry.regs.iter().zip(&input.regs) {
            k.instance(formal, actual, &inv.bindings)?;
        }
        k.instance(callee.entry.memory[0], input.memory[0], &inv.bindings)?;
        for (&r, &x) in abi.arguments.iter().zip(&inv.actuals) {
            if input.regs[k.reg(p, r)?] != x {
                return Err(k.at.invalid("ABI argument order"));
            }
        }
        for (j, (&source, &x)) in site.imports.iter().zip(&inv.imports).enumerate() {
            if input.ghosts.get(source as usize) != Some(&x) {
                return Err(k.at.invalid("reselected call witness"));
            }
            k.instance(callee.entry.ghosts[j], x, &inv.bindings)?;
        }
        match (callee.domain, inv.requires) {
            (None, None) => (),
            (Some(prop), Some((term, evidence))) => {
                k.instance(prop, term, &inv.bindings)?;
                k.fact(Fact { term, evidence }, &seq.facts)?;
            }
            _ => return Err(k.at.invalid("callee precondition")),
        }
        seq.prove(
            k,
            spec.plan.as_ref().map_or(&[], |c| c.requested.as_slice()),
            &inv.bindings,
            &self.requested,
        )?;
        for (s, x) in layout.iter().zip(&self.slices) {
            if (s.read, s.write) != (x.read, x.write) {
                return Err(k.at.invalid("changed callee footprint permission"));
            }
            k.instance(s.base, x.base, &inv.bindings)?;
            k.instance(s.length, x.length, &inv.bindings)?;
        }
        let caller = k.ram().ok_or_else(|| k.at.invalid("call without RAM"))?;
        Builder::new(&k.core.expressions, k.budget, k.at)
            .footprint(&self.slices, &caller.slices)?
            .check(k, &[], Some(self.footprint.term))?;
        k.fact(self.footprint, &seq.facts)?;
        let sp = self
            .stack
            .check(k, p, input, &self.slices, Some(site.resume), &seq.facts)?;
        let mut map = k.budget.reserve(
            inv.bindings.len() + p.registers.len() + 1 + rel.exports.len(),
            k.at,
        )?;
        map.extend_from_slice(&inv.bindings);
        let post = &inv.post;
        let values = post
            .registers
            .iter()
            .chain(&post.memory)
            .chain(&post.exports)
            .copied();
        for (d, x) in rel.outputs().zip(values) {
            let id = k.fresh_symbol(x, k.core.declarations[d.0 as usize].sort)?;
            k.budget.push(&mut seq.visible, id, k.at)?;
            map.push((d, x));
        }
        let map = k.bindings(map)?;
        k.instance(rel.ensures.scalar, self.ensures, &map)?;
        let out = [post.registers[k.reg(p, abi.stack)?], post.memory[0]];
        // Every transfer of the callee independently proved this exact
        // relation. The only possible return target is the linked token.
        Builder::new(&k.core.expressions, k.budget, k.at)
            .restoration(
                [sp, input.memory[0]],
                out,
                self.resume,
                p.original.image.is_some(),
            )?
            .check(k, &[], Some(self.restored))?;
        for (&r, &eq) in abi.preserved.iter().zip(&self.preserved) {
            let j = k.reg(p, r)?;
            let e = k.expr(eq)?;
            if e.op != Op::Eq || e.args != [post.registers[j], input.regs[j]] {
                return Err(k.at.invalid("forged ABI frame"));
            }
            seq.add(k, eq)?;
        }
        seq.add(k, self.restored)?;
        seq.add(k, self.ensures)?;
        for (&dst, &x) in site.exports.iter().zip(&post.exports) {
            let slot = &mut env.ghosts[dst as usize];
            if k.expr(*slot)?.sort != k.expr(x)?.sort {
                return Err(k.at.invalid("wrong witness sort"));
            }
            *slot = x;
        }
        env.regs.copy_from_slice(&post.registers);
        env.memory[0] = post.memory[0];
        Ok(map)
    }

    pub(crate) fn open<'a, 'k: 'a>(
        &self,
        k: &mut Kernel<'k>,
        callee: usize,
        map: &'a Bindings,
        seq: &mut Sequent<'a>,
    ) -> Result<()> {
        let rel = k
            .profile
            .and_then(|s| s.contracts[callee].relation.as_ref())
            .ok_or_else(|| k.at.invalid("missing callee relation"))?;
        seq.premises(k, &rel.ensures.universal, map)?;
        seq.premises(k, std::slice::from_ref(&rel.frame), map)?;
        seq.instantiate(k, &self.instances)
    }
}
