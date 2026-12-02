use std::collections::HashMap;

use crate::{BinOp, Op, Operand, Program, Term, Verified, Width};

impl BinOp {
    fn eval(self, lhs: u32, rhs: u32, result: Width) -> u32 {
        let value = match self {
            Self::Add => lhs.wrapping_add(rhs),
            Self::Sub => lhs.wrapping_sub(rhs),
            Self::Xor => lhs ^ rhs,
            Self::Ult => u32::from(lhs < rhs),
        };
        value & result.mask()
    }
}

fn known(operand: &Operand, constants: &HashMap<&str, (u32, Width)>) -> Option<(u32, Width)> {
    match operand {
        Operand::Value(name) => constants.get(name.as_str()).copied(),
        Operand::Literal(value, width) => (*value <= width.mask()).then_some((*value, *width)),
    }
}

fn fold(op: &Op, result: Width, constants: &HashMap<&str, (u32, Width)>) -> Option<u32> {
    match op {
        Op::Const(value) => (*value <= result.mask()).then_some(*value),
        Op::Binary(bin, lhs, rhs) => {
            let (lhs, lhs_width) = known(lhs, constants)?;
            let (rhs, rhs_width) = known(rhs, constants)?;
            (lhs_width == rhs_width && bin.result_width(lhs_width) == result)
                .then(|| bin.eval(lhs, rhs, result))
        }
    }
}

impl Program {
    pub fn fold_constants(&mut self) {
        let mut constants = HashMap::new();
        for block in &mut self.blocks {
            constants.clear();
            for inst in &mut block.instructions {
                if let Some(value) = fold(&inst.op, inst.dst.width, &constants) {
                    inst.op = Op::Const(value);
                    constants.insert(inst.dst.name.as_str(), (value, inst.dst.width));
                }
            }
        }
    }
}

fn read(operand: &Operand, values: &HashMap<&str, u32>) -> u32 {
    match operand {
        Operand::Value(name) => values[name.as_str()],
        Operand::Literal(value, _) => *value,
    }
}

impl Verified<'_> {
    pub fn run(&self, args: &[u32], block_budget: usize) -> Result<u32, String> {
        if args.len() != self.program.params.len() {
            return Err(format!(
                "expected {} function arguments, got {}",
                self.program.params.len(),
                args.len()
            ));
        }
        let mut values = HashMap::with_capacity(self.value_count);
        for (param, &arg) in self.program.params.iter().zip(args) {
            if arg > param.width.mask() {
                return Err(format!(
                    "argument %{name} does not fit {width}",
                    name = param.name,
                    width = param.width
                ));
            }
            values.insert(param.name.as_str(), arg);
        }
        let mut block = &self.program.blocks[0];
        let mut incoming = Vec::new();
        for _ in 0..block_budget {
            for inst in &block.instructions {
                let value = match &inst.op {
                    Op::Const(value) => *value,
                    Op::Binary(bin, lhs, rhs) => {
                        bin.eval(read(lhs, &values), read(rhs, &values), inst.dst.width)
                    }
                };
                values.insert(inst.dst.name.as_str(), value);
            }
            let edge = match &block.term {
                Term::Jump(edge) => edge,
                Term::BranchIf(cond, yes, no) => {
                    if read(cond, &values) != 0 {
                        yes
                    } else {
                        no
                    }
                }
                Term::Ret(value) => return Ok(read(value, &values)),
            };
            block = &self.program.blocks[self.blocks[edge.target.as_str()]];
            // Read all outgoing SSA values before overwriting any destination parameters.
            incoming.clear();
            incoming.extend(edge.args.iter().map(|arg| read(arg, &values)));
            for (param, &value) in block.params.iter().zip(&incoming) {
                values.insert(param.name.as_str(), value);
            }
        }
        Err("block execution budget exhausted".into())
    }
}
