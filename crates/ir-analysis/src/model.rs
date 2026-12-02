//! A finite graph of observed capabilities, not source-language declarations. Evidence can
//! conflict: a value may be both dereferenced and used as a signed integer by optimized code.
use ir_core::ast::Width;
use std::collections::{BTreeMap, BTreeSet};
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Node(pub usize);
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum Tag {
    Integer,
    Signed,
    Unsigned,
    Pointer,
    Float32,
    Float64,
    Boolean,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum AccessKind {
    Load,
    Store,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Field {
    pub offset: i64,
    pub width: Width,
    pub access: AccessKind,
}
#[derive(Clone, Debug, Default)]
pub struct Graph {
    pub count: usize,
    pub subtypes: BTreeSet<(Node, Node)>,
    pub fields: BTreeSet<(Node, Field, Node)>,
    pub requires: BTreeSet<(Node, Tag)>,
    pub produces: BTreeSet<(Node, Tag)>,
}
impl Graph {
    pub fn fresh(&mut self) -> Node {
        let n = Node(self.count);
        self.count += 1;
        n
    }
    pub fn flow(&mut self, sub: Node, sup: Node) {
        if sub != sup {
            self.subtypes.insert((sub, sup));
        }
    }
    pub fn require(&mut self, node: Node, tag: Tag) {
        self.requires.insert((node, tag));
    }
    pub fn produce(&mut self, node: Node, tag: Tag) {
        self.produces.insert((node, tag));
    }
    pub fn field(&mut self, base: Node, field: Field, value: Node) {
        self.require(base, Tag::Pointer);
        self.fields.insert((base, field, value));
    }
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Inferred {
    pub tags: BTreeSet<Tag>,
    pub fields: BTreeMap<Field, BTreeSet<Node>>,
}
