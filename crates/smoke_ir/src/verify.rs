use std::collections::HashMap;

use crate::{Block, Op, Operand, Program, Term, Verified, Width};

fn predecessors(
    blocks: &[Block],
    labels: &HashMap<&str, usize>,
) -> Result<Vec<Vec<usize>>, String> {
    let mut preds = vec![Vec::new(); blocks.len()];
    let mut seen = vec![false; blocks.len()];
    let mut work = vec![0];
    seen[0] = true;
    while let Some(from) = work.pop() {
        for edge in blocks[from].term.edges() {
            let to = *labels
                .get(edge.target.as_str())
                .ok_or_else(|| format!("unknown block {}", edge.target))?;
            preds[to].push(from);
            if !seen[to] {
                seen[to] = true;
                work.push(to);
            }
        }
    }
    if let Some(index) = seen.iter().position(|&reachable| !reachable) {
        return Err(format!("unreachable block {}", blocks[index].label));
    }
    Ok(preds)
}

fn dominators(preds: &[Vec<usize>]) -> Vec<Vec<bool>> {
    let n = preds.len();
    let mut dom = vec![vec![true; n]; n];
    dom[0][1..].fill(false);
    // Entry dominates only itself at entry. Other rows lose candidates until stable.
    loop {
        let mut changed = false;
        for (block, incoming) in preds.iter().enumerate().skip(1) {
            for candidate in 0..n {
                if dom[block][candidate]
                    && candidate != block
                    && incoming.iter().any(|&pred| !dom[pred][candidate])
                {
                    dom[block][candidate] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            return dom;
        }
    }
}

fn check_width(actual: Width, expected: Width) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!("expected {expected}, found {actual}"))
    }
}

fn literal_width(value: u32, width: Width) -> Result<Width, String> {
    if value <= width.mask() {
        Ok(width)
    } else {
        Err(format!("literal {value} does not fit {width}"))
    }
}

impl Program {
    pub fn verify(&self) -> Result<Verified<'_>, String> {
        let entry = self.blocks.first().ok_or("function has no entry block")?;
        if !entry.params.is_empty() {
            return Err("entry block cannot have block parameters".into());
        }
        let mut blocks = HashMap::with_capacity(self.blocks.len());
        for (index, block) in self.blocks.iter().enumerate() {
            if blocks.insert(block.label.as_str(), index).is_some() {
                return Err(format!("duplicate block {}", block.label));
            }
        }
        let dom = dominators(&predecessors(&self.blocks, &blocks)?);
        let mut defs = HashMap::new();
        let function_params = self.params.iter().map(|binding| (binding, None));
        let block_defs = self.blocks.iter().enumerate().flat_map(|(index, block)| {
            let params = block
                .params
                .iter()
                .map(move |binding| (binding, Some((index, 0))));
            let instructions = block
                .instructions
                .iter()
                .enumerate()
                .map(move |(offset, inst)| (&inst.dst, Some((index, offset + 1))));
            params.chain(instructions)
        });
        for (binding, site) in function_params.chain(block_defs) {
            if defs
                .insert(binding.name.as_str(), (binding.width, site))
                .is_some()
            {
                return Err(format!("duplicate definition of %{}", binding.name));
            }
        }
        for (index, block) in self.blocks.iter().enumerate() {
            let width_at = |operand: &Operand, position| match operand {
                Operand::Literal(value, width) => literal_width(*value, *width),
                Operand::Value(name) => {
                    let &(width, site) = defs
                        .get(name.as_str())
                        .ok_or_else(|| format!("undefined value %{name}"))?;
                    if site.is_some_and(|(def_block, def_pos)| {
                        !dom[index][def_block] || (def_block == index && def_pos >= position)
                    }) {
                        return Err(format!(
                            "%{name} does not dominate its use in {}",
                            block.label
                        ));
                    }
                    Ok(width)
                }
            };
            for (offset, inst) in block.instructions.iter().enumerate() {
                match &inst.op {
                    Op::Const(value) => {
                        literal_width(*value, inst.dst.width)?;
                    }
                    Op::Binary(bin, lhs, rhs) => {
                        let lhs = width_at(lhs, offset + 1)?;
                        check_width(width_at(rhs, offset + 1)?, lhs)?;
                        check_width(inst.dst.width, bin.result_width(lhs))?;
                    }
                }
            }
            let end = block.instructions.len() + 1;
            match &block.term {
                Term::Jump(_) => {}
                Term::BranchIf(cond, _, _) => check_width(width_at(cond, end)?, Width::Bv1)?,
                Term::Ret(value) => check_width(width_at(value, end)?, self.result)?,
            }
            for edge in block.term.edges() {
                let params = &self.blocks[blocks[edge.target.as_str()]].params;
                if edge.args.len() != params.len() {
                    return Err(format!(
                        "{} expects {} arguments, got {}",
                        edge.target,
                        params.len(),
                        edge.args.len()
                    ));
                }
                for (arg, param) in edge.args.iter().zip(params) {
                    check_width(width_at(arg, end)?, param.width)?;
                }
            }
        }
        Ok(Verified {
            program: self,
            blocks,
            value_count: defs.len(),
        })
    }
}
