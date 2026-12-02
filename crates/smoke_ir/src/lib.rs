use std::collections::HashMap;

mod eval;
mod text;
mod verify;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Width {
    Bv1,
    Bv32,
}

impl Width {
    fn mask(self) -> u32 {
        match self {
            Self::Bv1 => 1,
            Self::Bv32 => u32::MAX,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Binding {
    name: String,
    width: Width,
}

#[derive(Debug, PartialEq, Eq)]
enum Operand {
    Value(String),
    Literal(u32, Width),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BinOp {
    Add,
    Sub,
    Xor,
    Ult,
}

impl BinOp {
    fn result_width(self, input: Width) -> Width {
        match self {
            Self::Add | Self::Sub | Self::Xor => input,
            Self::Ult => Width::Bv1,
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Op {
    Const(u32),
    Binary(BinOp, Operand, Operand),
}

#[derive(Debug, PartialEq, Eq)]
struct Instruction {
    dst: Binding,
    op: Op,
}

#[derive(Debug, PartialEq, Eq)]
struct Edge {
    target: String,
    args: Vec<Operand>,
}

#[derive(Debug, PartialEq, Eq)]
enum Term {
    Jump(Edge),
    BranchIf(Operand, Edge, Edge),
    Ret(Operand),
}

impl Term {
    fn edges(&self) -> impl Iterator<Item = &Edge> {
        match self {
            Self::Jump(edge) => [Some(edge), None],
            Self::BranchIf(_, yes, no) => [Some(yes), Some(no)],
            Self::Ret(_) => [None, None],
        }
        .into_iter()
        .flatten()
    }
}

#[derive(Debug, PartialEq, Eq)]
struct Block {
    label: String,
    params: Vec<Binding>,
    instructions: Vec<Instruction>,
    term: Term,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Program {
    name: String,
    params: Vec<Binding>,
    result: Width,
    blocks: Vec<Block>,
}

pub struct Verified<'a> {
    program: &'a Program,
    blocks: HashMap<&'a str, usize>,
    value_count: usize,
}
