//! One nominal substitution per call. Exported values and RAM remain the
//! same terms when opening the relation and when continuing the caller.
use super::*;
use k::call::{Application, Invocation, ReturnProof, StackProof, Summary};
use logic::Seq;
use segment::{Subject, operand};

fn reg(p: &i::Procedure, r: u16) -> Result<usize> {
    p.registers
        .binary_search(&r)
        .map_err(|_| Error::AbiMismatch)
}
impl Dag {
    fn stack(
        &mut self,
        proc: &i::Procedure,
        env: &i::Environment,
        slices: &[m::Slice],
        resume: Option<u64>,
        seq: &Seq,
    ) -> Result<(X, StackProof)> {
        let abi = proc.original.abi.as_ref().ok_or(Error::AbiMismatch)?;
        let sp = env.regs[reg(proc, abi.stack)?];
        let (values, valid) = self.expand(|b| b.stack(abi, sp, env.memory[0], slices, resume))?;
        let valid = self.fact(valid.ok_or(Error::InvalidTerm)?, &seq.facts)?;
        Ok((
            sp,
            StackProof {
                token: values[0],
                valid,
            },
        ))
    }
    pub(super) fn terminal(
        &mut self,
        sub: &Subject<'_>,
        env: &i::Environment,
        term: &m::Terminator,
        proof: &mut i::ArmProof,
        seq: &Seq,
    ) -> Result<()> {
        let p = sub.body;
        if let m::Terminator::Transfer { target, .. } = term {
            let (sp, stack) = self.stack(p, &p.entry, sub.slices, None, seq)?;
            let abi = p.original.abi.as_ref().ok_or(Error::AbiMismatch)?;
            let pre = [sp, p.entry.memory[0]];
            let post = [env.regs[reg(p, abi.stack)?], env.memory[0]];
            let target = operand(env, *target)?;
            let safe = self
                .expand(|b| b.restoration(pre, post, target, p.original.image.is_some()))?
                .1
                .ok_or(Error::InvalidTerm)?;
            let restored = self
                .fact(safe, &seq.facts)
                .map_err(|e| invalid(("restoration", e)))?;
            let mut preserved = vec![];
            for &r in &abi.preserved {
                let j = reg(p, r)?;
                preserved.push(self.equal(env.regs[j], p.entry.regs[j], &seq.facts)?);
            }
            proof.returned = Some(ReturnProof {
                stack,
                restored,
                preserved,
            });
        }
        if let Some(rel) = &sub.contract.relation {
            let values = env
                .regs
                .iter()
                .copied()
                .chain([env.memory[0]])
                .chain(p.exports.iter().map(|&j| env.ghosts[j as usize]));
            let map: Vec<_> = rel
                .registers
                .iter()
                .copied()
                .chain([rel.ram])
                .chain(rel.exports.iter().copied())
                .zip(values)
                .collect();
            proof.ensures = Some(
                self.entails(seq, &rel.ensures, &map)
                    .map_err(|e| invalid(("ensures", e)))?,
            );
            proof.frame = Some(self.generalize(seq, &rel.frame, &map)?);
        }
        Ok(())
    }
    pub(super) fn invocation(
        &mut self,
        sub: &Subject<'_>,
        env: &mut i::Environment,
        site: &k::call::Site,
        phase: u32,
        seq: &mut Seq,
    ) -> Result<(Invocation, Application)> {
        let &[callee] = site.dependencies.as_slice() else {
            return Err(Error::InvalidTransition);
        };
        let child = Subject::new(sub.statement, callee as usize)?;
        let (p, c) = (sub.body, child.body);
        let rel = child
            .contract
            .relation
            .as_ref()
            .ok_or(Error::InvalidTransition)?;
        let abi = p.original.abi.as_ref().ok_or(Error::AbiMismatch)?;
        let actuals = abi
            .arguments
            .iter()
            .map(|&r| Ok(env.regs[reg(p, r)?]))
            .collect::<Result<_>>()?;
        let imports: Vec<_> = site
            .imports
            .iter()
            .map(|&j| env.ghosts[j as usize])
            .collect();
        let mut bindings: Vec<_> = c
            .entry
            .regs
            .iter()
            .zip(&env.regs)
            .chain(c.entry.memory.iter().zip(&env.memory))
            .chain(c.entry.ghosts.iter().zip(&imports))
            .map(|(&formal, &argument)| (self.id(formal), argument))
            .collect();
        bindings.sort_unstable_by_key(|x| x.0);
        let pre = self.subst(c.domain.ok_or(Error::InvalidTerm)?, &bindings);
        let requires = Some((pre, self.establish(pre, &seq.facts)?));
        let requested = self.prove_all(
            seq,
            &child
                .contract
                .plan
                .as_ref()
                .ok_or(Error::InvalidTerm)?
                .requested,
            &bindings,
        )?;
        let slices: Vec<_> = child
            .slices
            .iter()
            .map(|r| m::Slice {
                base: self.subst(r.base, &bindings),
                length: self.subst(r.length, &bindings),
                ..*r
            })
            .collect();
        let fp = self
            .expand(|b| b.footprint(&slices, sub.slices))?
            .1
            .ok_or(Error::InvalidTerm)?;
        let footprint = self.fact(fp, &seq.facts)?;
        let (sp, stack) = self.stack(p, env, &slices, Some(site.resume), seq)?;
        let mut map = bindings.clone();
        let mut open = |d: D| {
            let x = self.fresh(self.decl[d.0 as usize].sort);
            map.push((d, x));
            x
        };
        let post = Summary {
            registers: rel.registers.iter().copied().map(&mut open).collect(),
            memory: vec![open(rel.ram)],
            exports: rel.exports.iter().copied().map(open).collect(),
        };
        let ensures = self.subst(rel.ensures.scalar, &map);
        let resume = self.word(64, site.resume);
        let after = [post.registers[reg(p, abi.stack)?], post.memory[0]];
        let restored = self
            .expand(|b| {
                b.restoration(
                    [sp, env.memory[0]],
                    after,
                    resume,
                    p.original.image.is_some(),
                )
            })?
            .1
            .ok_or(Error::InvalidTerm)?;
        let mut preserved = vec![];
        for &r in &abi.preserved {
            let j = reg(p, r)?;
            let eq = self.prop(Op::Eq, &[post.registers[j], env.regs[j]]);
            preserved.push(eq);
            seq.facts.push(eq);
        }
        seq.facts.extend([restored, ensures]);
        for u in rel.ensures.universal.iter().chain([&rel.frame]) {
            seq.universal.push(self.image(u, &map));
        }
        env.regs.copy_from_slice(&post.registers);
        env.memory[0] = post.memory[0];
        for (&slot, &x) in site.exports.iter().zip(&post.exports) {
            env.ghosts[slot as usize] = x;
        }
        let inv = Invocation {
            callee,
            context: phase,
            actuals,
            imports,
            bindings,
            requires,
            post,
        };
        let proof = Application {
            requested,
            slices,
            footprint,
            stack,
            resume,
            restored,
            preserved,
            ensures,
            instances: vec![],
        };
        Ok((inv, proof))
    }
}
