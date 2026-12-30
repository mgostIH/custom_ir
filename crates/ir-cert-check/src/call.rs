//! Stack-token calls. Finite summaries substitute checked definitions;
//! symbolic summaries open a checked relation at fresh outputs.
mod relational;
use crate::error::Result;
use crate::induction::{Environment, Induction, Procedure, Progress};
use crate::machine::{Operand, Terminator, Update, canonical};
use crate::theorem_v2::{Evidence, Kernel};
use crate::{DeclId, ExprId, Ownership};
pub use relational::*;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Abi {
    pub stack: u16,
    pub alignment: u16,
    pub residue: u16,
    pub arguments: Vec<u16>,
    pub preserved: Vec<u16>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Site {
    pub resume: u64,
    /// Exact permitted original subject indices in the external statement.
    pub dependencies: Vec<u32>,
    /// Caller ghost indices in callee signature order.
    pub imports: Vec<u32>,
    pub exports: Vec<u32>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Summary {
    pub registers: Vec<ExprId>,
    pub memory: Vec<ExprId>,
    pub exports: Vec<ExprId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Invocation {
    pub callee: u32,
    pub context: u32,
    pub actuals: Vec<ExprId>,
    pub imports: Vec<ExprId>,
    /// One simultaneous substitution for the entire invocation. Bindings
    /// apply to inputs, precondition, returned state and exported witnesses.
    pub bindings: Vec<(DeclId, ExprId)>,
    pub requires: Option<(ExprId, Evidence)>,
    /// Binder identities are implicit (caller, phase, slot). Their checked
    /// defining expressions are substituted immediately in the continuation.
    pub post: Summary,
}

/// A call resolver may choose several contracts but only one executable
/// body per target. An independently pinned root participates at its entry
/// address only if its own declared call closure resolves that address.
pub(crate) fn check_targets(
    k: &mut Kernel<'_>,
    subjects: &[Procedure],
    roots: [Option<u32>; 2],
    scratch: &mut [bool],
    statement_bytes: usize,
    namespaces: Option<&[u32]>,
) -> Result<()> {
    let key = |i: usize| {
        let o = &subjects[i].original;
        (namespaces.map_or(0, |ids| ids[i]), o.context, o.pc)
    };
    let mut targets = Vec::new();
    for root in roots.into_iter().flatten() {
        let root = root as usize;
        let reachable = &mut scratch[..=root];
        k.budget.charge(reachable.len(), k.at)?;
        reachable.fill(false);
        reachable[root] = true;
        let mut aliases_root = false;
        // Site::check requires each dependency to precede its caller. One
        // reverse pass thus visits every transitive target once per root.
        for i in (0..=root).rev() {
            if !reachable[i] {
                continue;
            }
            if i != root {
                if key(i).0 != key(root).0 {
                    return Err(k.at.invalid("call crosses executable namespaces"));
                }
                aliases_root |= key(i) == key(root);
                k.budget.push(&mut targets, i, k.at)?;
            }
            let blocks = &subjects[i].original.blocks;
            k.budget.charge(blocks.len(), k.at)?;
            for block in blocks {
                if let Terminator::Call { site, .. } = &block.term {
                    k.budget.charge(site.dependencies.len(), k.at)?;
                    for &id in &site.dependencies {
                        reachable[id as usize] = true;
                    }
                }
            }
        }
        // Unlike finite v2's independently pinned roots, every v3 subject
        // is an entry in an explicitly named executable namespace.
        if aliases_root || namespaces.is_some() {
            k.budget.push(&mut targets, root, k.at)?;
        }
    }
    let n = targets.len();
    if n < 2 {
        return Ok(());
    }
    k.budget
        .charge(n.saturating_mul(usize::BITS as usize), k.at)?;
    targets.sort_unstable_by_key(|&i| (key(i), i));
    targets.dedup(); // The two roots may share callees.
    // Each original appears on the right of at most one comparison.
    // Arena literal contents are charged separately on every dereference.
    k.budget.charge(statement_bytes, k.at)?;
    for pair in targets.windows(2) {
        let (a, b) = (pair[0], pair[1]);
        if namespaces.is_some()
            && key(a).0 == key(b).0
            && subjects[a].original.image != subjects[b].original.image
        {
            return Err(k
                .at
                .invalid("inconsistent image within executable namespace"));
        }
        if key(a) == key(b) && !subjects[a].original.same_body(&subjects[b].original, k)? {
            return Err(k
                .at
                .invalid("conflicting original bodies for one call target"));
        }
    }
    Ok(())
}

impl Site {
    /// Check once per original call edge, even if a proof excludes the edge.
    pub(crate) fn check(
        &self,
        k: &mut Kernel<'_>,
        caller: &Procedure,
        index: usize,
        updates: &[Update],
    ) -> Result<()> {
        if caller.original.image.is_some() && !canonical(self.resume) {
            return Err(k.at.invalid("noncanonical lifted resume"));
        }
        k.budget.charge(self.dependencies.len(), k.at)?;
        if !self.dependencies.is_sorted_by(|a, b| a < b)
            || self
                .dependencies
                .last()
                .is_some_and(|&i| i as usize >= index)
        {
            return Err(k.at.invalid("non-topological dependency"));
        }
        if self.exports.is_empty() {
            return Ok(());
        }
        k.budget.charge(updates.len() + self.exports.len(), k.at)?;
        let mut used = k.budget.filled(caller.entry.ghosts.len(), false, k.at)?;
        for &dst in &self.exports {
            let j = dst as usize;
            if dst < caller.imports || j >= used.len() || std::mem::replace(&mut used[j], true) {
                return Err(k.at.invalid("nonfresh witness target"));
            }
        }
        for rule in updates {
            // A call has only its continuation edge.
            if rule.ordinal != 0 || used.get(rule.slot as usize) != Some(&false) {
                return Err(k.at.invalid("invalid call update or overlapping export"));
            }
        }
        Ok(())
    }
}

fn token(k: &mut Kernel<'_>, p: &Procedure, env: &Environment) -> Result<(u64, u64)> {
    let abi = p
        .original
        .abi
        .as_ref()
        .ok_or_else(|| k.at.invalid("missing stack ABI"))?;
    let sp = k.number(env.regs[k.reg(p, abi.stack)?], 64)?;
    if !abi.alignment.is_power_of_two()
        || sp % u64::from(abi.alignment) != u64::from(abi.residue)
        || sp.checked_add(8).is_none()
    {
        return Err(k.at.invalid("invalid stack range or alignment"));
    }
    let mut slot = 0;
    k.budget.charge(256, k.at)?;
    for i in 0..8 {
        let index = k.cell(p, sp + i)?;
        if !p.cells[index].read {
            return Err(k.at.invalid("unreadable return slot"));
        }
        slot |= k.number(env.memory[index], 8)? << (8 * i);
    }
    Ok((sp, slot))
}

pub(crate) fn returned(
    k: &mut Kernel<'_>,
    p: &Procedure,
    env: &Environment,
    context: Operand,
    target: Operand,
) -> Result<()> {
    let (sp, slot) = token(k, p, &p.entry)?;
    let abi = p
        .original
        .abi
        .as_ref()
        .ok_or_else(|| k.at.invalid("missing return ABI"))?;
    let address = k.number(k.operand(env, target)?, 64)?;
    if p.original.image.is_some() && !canonical(address) {
        return Err(k.at.invalid("noncanonical lifted return target"));
    }
    if k.number(k.operand(env, context)?, 32)? != u64::from(p.original.context)
        || address != slot
        || k.number(env.regs[k.reg(p, abi.stack)?], 64)? != sp + 8
    {
        return Err(k.at.invalid("return token, context or stack pop"));
    }
    for offset in 0..8 {
        let i = k.cell(p, sp + offset)?;
        if !k.same(env.memory[i], p.entry.memory[i])? {
            return Err(k.at.invalid("clobbered return slot"));
        }
    }
    for &r in &abi.preserved {
        k.budget.charge(16, k.at)?;
        let i = k.reg(p, r)?;
        if !k.same(env.regs[i], p.entry.regs[i])? {
            return Err(k.at.invalid("ABI register frame"));
        }
    }
    Ok(())
}

pub(crate) fn seal(
    k: &mut Kernel<'_>,
    p: &Procedure,
    env: &Environment,
    out: &Summary,
) -> Result<()> {
    k.budget.charge(
        out.registers.len() + out.memory.len() + out.exports.len(),
        k.at,
    )?;
    if out.registers != env.regs || out.memory != env.memory || out.exports.len() != p.exports.len()
    {
        return Err(k.at.invalid("callee post-state"));
    }
    for (&source, &x) in p.exports.iter().zip(&out.exports) {
        if env.ghosts[source as usize] != x {
            return Err(k.at.invalid("forged existential export"));
        }
    }
    for &x in out.registers.iter().chain(&out.memory).chain(&out.exports) {
        k.fixed(x)?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn apply(
    k: &mut Kernel<'_>,
    prior: &[Procedure],
    checked: &[Induction],
    p: &Procedure,
    term: &Terminator,
    phase: usize,
    inv: &Invocation,
    input: &Environment,
    env: &mut Environment,
    facts: &[ExprId],
) -> Result<()> {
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
    let callee = prior
        .get(i)
        .ok_or_else(|| k.at.invalid("cyclic or future call dependency"))?;
    let summary = checked[i]
        .summary
        .as_ref()
        .ok_or_else(|| k.at.invalid("uncertified post-state"))?;
    let abi = p
        .original
        .abi
        .as_ref()
        .ok_or_else(|| k.at.invalid("call without ABI"))?;
    let cost = p.original.image.as_ref().map_or(0, |x| x.bytes.len());
    k.budget.charge(
        cost.saturating_add(
            abi.arguments.len()
                + abi.preserved.len()
                + p.registers.len()
                + callee.cells.len()
                + summary.memory.len()
                + summary.registers.len()
                + summary.exports.len(),
        ),
        k.at,
    )?;
    if inv.context as usize != phase
        || site.dependencies.binary_search(&inv.callee).is_err()
        || p.original.context != callee.original.context
        || p.original.abi != callee.original.abi
        || p.original.image != callee.original.image
        || p.registers != callee.registers
        || !callee.entry.ssa.is_empty()
        || (p.progress == Progress::Ranked && callee.progress != Progress::Ranked)
        || k.number(k.operand(input, *context)?, 32)? != u64::from(callee.original.context)
        || k.number(k.operand(input, *target)?, 64)? != callee.original.pc
        || token(k, p, input)?.1 != site.resume
    {
        return Err(k.at.invalid("call subject, context, ABI or continuation"));
    }
    if k.profile
        .and_then(|prof| prof.contracts.get(i))
        .and_then(|c| c.plan.as_ref())
        .is_some_and(|plan| !plan.requested.is_empty())
    {
        return Err(k
            .at
            .invalid("quantified precondition on finite-cell call"));
    }
    // Compare the entire input bank in addition to the ABI argument vector.
    // Imports are read simultaneously before ANY opened witness is installed.
    k.budget.charge(inv.bindings.len(), k.at)?;
    if !inv.bindings.is_sorted_by(|a, b| a.0 < b.0)
        || inv.actuals.len() != abi.arguments.len()
        || site.imports.len() != callee.imports as usize
        || inv.imports.len() != site.imports.len()
        || site.exports.len() != callee.exports.len()
        || inv.post.registers.len() != summary.registers.len()
        || inv.post.memory.len() != summary.memory.len()
        || inv.post.exports.len() != summary.exports.len()
    {
        return Err(k.at.invalid("call binding or forged witness"));
    }
    for &(d, x) in &inv.bindings {
        let formal = k
            .core
            .declarations
            .get(d.0 as usize)
            .ok_or_else(|| k.at.invalid("unknown call formal"))?;
        if formal.ownership != Ownership::ImmutableFormal || formal.sort != k.expr(x)?.sort {
            return Err(k.at.invalid("invalid call parameter"));
        }
        k.fixed(x)?;
    }
    for (&formal, &actual) in callee.entry.regs.iter().zip(&input.regs) {
        k.instance(formal, actual, &inv.bindings)?;
    }
    for (&r, &x) in abi.arguments.iter().zip(&inv.actuals) {
        k.budget.charge(16, k.at)?;
        if input.regs[k.reg(p, r)?] != x {
            return Err(k.at.invalid("ABI argument order"));
        }
    }
    for (j, (&source, &image)) in site.imports.iter().zip(&inv.imports).enumerate() {
        k.budget.charge(1, k.at)?;
        if input.ghosts.get(source as usize) != Some(&image) {
            return Err(k.at.invalid("simultaneous import image"));
        }
        k.instance(callee.entry.ghosts[j], image, &inv.bindings)?;
    }
    match (callee.domain, inv.requires) {
        (None, None) => (),
        (Some(prop), Some((image, proof))) => {
            k.instance(prop, image, &inv.bindings)?;
            k.establish(image, proof, facts)?;
        }
        _ => return Err(k.at.invalid("missing invocation precondition")),
    }
    for (j, c) in callee.cells.iter().enumerate() {
        k.budget.charge(64, k.at)?;
        let parent = k.cell(p, c.address)?;
        let allowed = p.cells[parent];
        if (c.write && !allowed.write) || (c.read && !allowed.read) {
            return Err(k.at.invalid("callee footprint"));
        }
        k.instance(callee.entry.memory[j], input.memory[parent], &inv.bindings)?;
    }
    fn outputs(out: &Summary) -> impl Iterator<Item = ExprId> + '_ {
        out.registers
            .iter()
            .chain(&out.memory)
            .chain(&out.exports)
            .copied()
    }
    for (formal, image) in outputs(summary).zip(outputs(&inv.post)) {
        k.instance(formal, image, &inv.bindings)?;
    }
    for (&dst, &x) in site.exports.iter().zip(&inv.post.exports) {
        let j = dst as usize;
        if k.expr(env.ghosts[j])?.sort != k.expr(x)?.sort {
            return Err(k.at.invalid("witness width"));
        }
        env.ghosts[j] = x;
    }
    env.regs.copy_from_slice(&inv.post.registers);
    for (j, c) in callee.cells.iter().enumerate() {
        if c.write {
            env.memory[k.cell(p, c.address)?] = inv.post.memory[j];
        }
    }
    Ok(())
}
