use std::fmt::{self, Display, Formatter};

use crate::{BinOp, Binding, Block, Edge, Instruction, Op, Operand, Program, Term, Width};

fn split_token(input: &str) -> (&str, &str) {
    let input = input.trim_start();
    let punctuation = "(),:{}=";
    let len = if input.starts_with("->") {
        2
    } else if input.starts_with(|c| punctuation.contains(c)) {
        1
    } else {
        input
            .find(|c: char| c.is_whitespace() || punctuation.contains(c))
            .unwrap_or(input.len())
    };
    input.split_at(len)
}

struct Parser<'a> {
    head: &'a str,
    tail: &'a str,
}

impl<'a> Parser<'a> {
    fn next(&mut self) -> &'a str {
        let token = self.head;
        (self.head, self.tail) = split_token(self.tail);
        token
    }

    fn take(&mut self, token: &str) -> bool {
        if self.head != token {
            return false;
        }
        self.next();
        true
    }

    fn expect(&mut self, token: &str) -> Result<(), String> {
        if self.take(token) {
            Ok(())
        } else {
            Err(format!("expected {token:?}, found {:?}", self.head))
        }
    }

    fn name(&mut self, prefix: &str) -> Result<String, String> {
        let token = self.next();
        if let Some(name) = token.strip_prefix(prefix) {
            let mut chars = name.chars();
            if chars
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
            {
                return Ok(name.to_owned());
            }
        }
        Err(format!("expected a {prefix}identifier, found {token:?}"))
    }

    fn width(&mut self) -> Result<Width, String> {
        match self.next() {
            "bv1" => Ok(Width::Bv1),
            "bv32" => Ok(Width::Bv32),
            token => Err(format!("expected bv1 or bv32, found {token:?}")),
        }
    }

    fn literal(&mut self) -> Result<u32, String> {
        let token = self.next();
        token
            .parse()
            .map_err(|_| format!("expected a u32 literal, found {token:?}"))
    }

    fn binding(&mut self) -> Result<Binding, String> {
        let name = self.name("%")?;
        self.expect(":")?;
        Ok(Binding {
            name,
            width: self.width()?,
        })
    }

    fn operand(&mut self) -> Result<Operand, String> {
        if self.head.starts_with('%') {
            return Ok(Operand::Value(self.name("%")?));
        }
        let value = self.literal()?;
        self.expect(":")?;
        Ok(Operand::Literal(value, self.width()?))
    }

    fn list<T>(
        &mut self,
        mut item: impl FnMut(&mut Self) -> Result<T, String>,
    ) -> Result<Vec<T>, String> {
        let mut items = Vec::new();
        if !self.take(")") {
            loop {
                items.push(item(self)?);
                if self.take(")") {
                    break;
                }
                self.expect(",")?;
            }
        }
        Ok(items)
    }

    fn edge(&mut self) -> Result<Edge, String> {
        let target = self.name("")?;
        let args = if self.take("(") {
            self.list(Self::operand)?
        } else {
            Vec::new()
        };
        Ok(Edge { target, args })
    }

    fn instruction(&mut self) -> Result<Instruction, String> {
        let dst = self.binding()?;
        self.expect("=")?;
        let op = if self.take("const") {
            Op::Const(self.literal()?)
        } else {
            let bin = match self.next() {
                "add" => BinOp::Add,
                "sub" => BinOp::Sub,
                "xor" => BinOp::Xor,
                "ult" => BinOp::Ult,
                token => return Err(format!("unknown opcode {token:?}")),
            };
            let lhs = self.operand()?;
            self.expect(",")?;
            Op::Binary(bin, lhs, self.operand()?)
        };
        Ok(Instruction { dst, op })
    }

    fn block(&mut self) -> Result<Block, String> {
        let label = self.name("")?;
        let params = if self.take("(") {
            self.list(Self::binding)?
        } else {
            Vec::new()
        };
        self.expect(":")?;
        let mut instructions = Vec::new();
        while self.head.starts_with('%') {
            instructions.push(self.instruction()?);
        }
        let term = match self.next() {
            "jump" => Term::Jump(self.edge()?),
            "br_if" => {
                let cond = self.operand()?;
                self.expect(",")?;
                let yes = self.edge()?;
                self.expect(",")?;
                Term::BranchIf(cond, yes, self.edge()?)
            }
            "ret" => Term::Ret(self.operand()?),
            token => return Err(format!("expected a terminator, found {token:?}")),
        };
        Ok(Block {
            label,
            params,
            instructions,
            term,
        })
    }
}

impl Program {
    pub fn parse(input: &str) -> Result<Self, String> {
        let (head, tail) = split_token(input);
        let mut parser = Parser { head, tail };
        parser.expect("fn")?;
        let name = parser.name("@")?;
        parser.expect("(")?;
        let params = parser.list(Parser::binding)?;
        parser.expect("->")?;
        let result = parser.width()?;
        parser.expect("{")?;
        let mut blocks = Vec::new();
        while !parser.take("}") {
            blocks.push(parser.block()?);
        }
        parser.expect("")?;
        Ok(Self {
            name,
            params,
            result,
            blocks,
        })
    }
}

impl Display for Width {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Bv1 => "bv1",
            Self::Bv32 => "bv32",
        })
    }
}

impl Display for Binding {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "%{}: {}", self.name, self.width)
    }
}

impl Display for Operand {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Value(name) => write!(f, "%{name}"),
            Self::Literal(value, width) => write!(f, "{value}:{width}"),
        }
    }
}

fn list(f: &mut Formatter<'_>, items: &[impl Display]) -> fmt::Result {
    f.write_str("(")?;
    if let Some((first, rest)) = items.split_first() {
        write!(f, "{first}")?;
        for item in rest {
            write!(f, ", {item}")?;
        }
    }
    f.write_str(")")
}

impl Display for Edge {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(&self.target)?;
        if !self.args.is_empty() {
            list(f, &self.args)?;
        }
        Ok(())
    }
}

impl Display for Program {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "fn @{}", self.name)?;
        list(f, &self.params)?;
        writeln!(f, " -> {} {{", self.result)?;
        for (index, block) in self.blocks.iter().enumerate() {
            if index != 0 {
                writeln!(f)?;
            }
            write!(f, "  {}", block.label)?;
            if !block.params.is_empty() {
                list(f, &block.params)?;
            }
            writeln!(f, ":")?;
            for inst in &block.instructions {
                write!(f, "    {} = ", inst.dst)?;
                match &inst.op {
                    Op::Const(value) => writeln!(f, "const {value}")?,
                    Op::Binary(bin, lhs, rhs) => {
                        let name = match bin {
                            BinOp::Add => "add",
                            BinOp::Sub => "sub",
                            BinOp::Xor => "xor",
                            BinOp::Ult => "ult",
                        };
                        writeln!(f, "{name} {lhs}, {rhs}")?;
                    }
                }
            }
            match &block.term {
                Term::Jump(edge) => writeln!(f, "    jump {edge}")?,
                Term::BranchIf(cond, yes, no) => writeln!(f, "    br_if {cond}, {yes}, {no}")?,
                Term::Ret(value) => writeln!(f, "    ret {value}")?,
            }
        }
        writeln!(f, "}}")
    }
}
