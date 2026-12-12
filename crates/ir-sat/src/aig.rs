use std::{
    collections::{HashMap, hash_map::Entry},
    ops::Not,
};

use ir_core::ast::{Bits, Width};

use crate::{Cdcl, SatSolver};


/// An edge in its originating AIG. Node zero is false; bit zero of the
/// encoding complements the edge (including the two constants).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct Lit(u32);

impl Lit {
    pub const FALSE: Self = Self(0);
    pub const TRUE: Self = Self(1);
    pub const fn constant(v: bool) -> Self {
        Self(v as u32)
    }
    pub const fn as_const(self) -> Option<bool> {
        if self.0 <= 1 { Some(self.0 == 1) } else { None }
    }
    fn node(index: usize) -> Self {
        assert!(
            index < i32::MAX as usize,
            "AIG exceeds the DIMACS variable limit"
        );
        Self((index as u32 + 1) << 1)
    }
    pub(crate) fn dimacs(self) -> i32 {
        debug_assert!(self.as_const().is_none());
        let var = (self.0 >> 1) as i32;
        if self.0 & 1 == 0 { var } else { -var }
    }
}
impl Not for Lit {
    type Output = Self;
    fn not(self) -> Self {
        Self(self.0 ^ 1)
    }
}

/// Bit zero first, regardless of memory endianness.
pub type Word = Vec<Lit>;

#[derive(Debug)]
enum Node {
    Input,
    And(Lit, Lit),
}

#[derive(Debug)]
pub struct Aig {
    nodes: Vec<Node>,
    gates: HashMap<(Lit, Lit), Lit>,
    limit: usize,
    exhausted: bool,
}

impl Default for Aig {
    fn default() -> Self {
        Self::bounded(i32::MAX as usize)
    }
}

impl Aig {
    pub(crate) fn bounded(max_nodes: usize) -> Self {
        Self {
            nodes: Vec::new(),
            gates: HashMap::new(),
            limit: max_nodes.min(i32::MAX as usize),
            exhausted: false,
        }
    }
    pub(crate) fn complete(&self) -> Result<(), String> {
        if self.exhausted { Err("AIG construction budget exhausted".into()) } else { Ok(()) }
    }
    pub(crate) fn exhausted(&self) -> bool {
        self.exhausted
    }
    pub(crate) fn can_add_inputs(&self, count: usize) -> bool {
        !self.exhausted && count <= self.limit - self.nodes.len()
    }
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
    fn push_node(nodes: &mut Vec<Node>, limit: usize, node: Node) -> Lit {
        let index = nodes.len();
        if index == nodes.capacity() {
            let capacity = (index * 2).max(4).min(limit);
            nodes.reserve_exact(capacity - index);
        }
        nodes.push(node);
        Lit::node(index)
    }
    pub fn input(&mut self) -> Lit {
        if !self.can_add_inputs(1) {
            self.exhausted = true;
            // Invalid edge. An exhausted graph cannot be evaluated or encoded,
            // even if later constant folding appears to settle the query.
            return Lit(u32::MAX);
        }
        Self::push_node(&mut self.nodes, self.limit, Node::Input)
    }
    pub fn fresh(&mut self, width: Width) -> Word {
        (0..width.bits()).map(|_| self.input()).collect()
    }
    pub fn constant(value: &Bits) -> Word {
        let n = value.width().bits();
        if let Some(big) = value.as_biguint() {
            (0..n).map(|i| Lit::constant(big.bit(i.into()))).collect()
        } else {
            let x = value.low_u64();
            (0..n).map(|i| Lit::constant(x >> i & 1 != 0)).collect()
        }
    }
    pub fn and(&mut self, a: Lit, b: Lit) -> Lit {
        if self.exhausted {
            return Lit(u32::MAX);
        }
        let (a, b) = if a <= b { (a, b) } else { (b, a) };
        if a == Lit::FALSE || a == !b {
            return Lit::FALSE;
        }
        if a == Lit::TRUE || a == b {
            return b;
        }
        if self.nodes.len() == self.limit {
            if let Some(&known) = self.gates.get(&(a, b)) {
                return known;
            }
            self.exhausted = true;
            return Lit(u32::MAX);
        }
        match self.gates.entry((a, b)) {
            Entry::Occupied(e) => *e.get(),
            Entry::Vacant(e) => {
                let lit = Self::push_node(&mut self.nodes, self.limit, Node::And(a, b));
                *e.insert(lit)
            }
        }
    }
    pub fn or(&mut self, a: Lit, b: Lit) -> Lit {
        !self.and(!a, !b)
    }
    pub fn xor(&mut self, a: Lit, b: Lit) -> Lit {
        let hi = self.and(a, !b);
        let lo = self.and(!a, b);
        self.or(hi, lo)
    }
    pub fn mux(&mut self, select: Lit, yes: Lit, no: Lit) -> Lit {
        if yes == no {
            return yes;
        }
        if let Some(select) = select.as_const() {
            return if select { yes } else { no };
        }
        let yes = self.and(select, yes);
        let no = self.and(!select, no);
        self.or(yes, no)
    }
    /// Evaluate the graph without using its CNF. Inputs are in creation order.
    pub fn evaluate(&self, inputs: &[bool]) -> Result<Model, String> {
        self.complete()?;
        let mut model = Model(Vec::with_capacity(self.nodes.len()));
        let mut inputs = inputs.iter().copied();
        for node in &self.nodes {
            let v = match *node {
                Node::Input => inputs.next().ok_or("missing AIG input")?,
                Node::And(a, b) => model.get(a) && model.get(b),
            };
            model.0.push(v);
        }
        if inputs.next().is_some() {
            return Err("too many AIG inputs".into());
        }
        Ok(model)
    }
    /// Tseitin's three clauses per structurally distinct AND. Inputs are free;
    /// negations and constants need no variables and no clauses.
    pub fn encode<S: SatSolver>(&self) -> Result<Encoded<S>, String> {
        self.encode_with(S::new)
    }
    fn encode_with<S: SatSolver>(&self, make: impl FnOnce(u32) -> Result<S, String>) -> Result<Encoded<S>, String> {
        let solver = self.emit_cnf(&[], |variables, _| make(variables), S::add_clause)?;
        Ok(Encoded {
            solver,
            variables: self.nodes.len() as u32,
            assumptions: Vec::new(),
        })
    }

    /// Send the same Tseitin encoding to any clause sink, followed by permanent
    /// assertions. A false assertion contributes an empty clause; true is omitted.
    pub(crate) fn emit_cnf<S, E: From<String>>(
        &self,
        assertions: &[Lit],
        start: impl FnOnce(u32, u64) -> Result<S, E>,
        mut add: impl FnMut(&mut S, &[i32]) -> Result<(), E>,
    ) -> Result<S, E> {
        self.complete()?;
        let variables = self.nodes.len() as u32;
        let clauses = 3 * self.gates.len() as u64
            + assertions.iter().filter(|&&literal| literal != Lit::TRUE).count() as u64;
        let mut sink = start(variables, clauses)?;
        for (i, node) in self.nodes.iter().enumerate() {
            match *node {
                Node::Input => {}
                Node::And(a, b) => {
                    let z = Lit::node(i).dimacs();
                    let (a, b) = (a.dimacs(), b.dimacs());
                    add(&mut sink, &[-z, a])?;
                    add(&mut sink, &[-z, b])?;
                    add(&mut sink, &[z, -a, -b])?;
                }
            }
        }
        for &literal in assertions {
            if literal.0 >> 1 > variables {
                return Err("literal outside encoded AIG".to_owned().into());
            }
            match literal.as_const() {
                Some(true) => {}
                Some(false) => add(&mut sink, &[])?,
                None => add(&mut sink, &[literal.dimacs()])?,
            }
        }
        Ok(sink)
    }
    pub fn solve(&self, assertions: &[Lit]) -> Result<Option<Model>, String> {
        self.complete()?;
        if assertions.contains(&Lit::FALSE) {
            return Ok(None);
        }
        self.encode::<Cdcl>()?.solve(assertions)
    }
}

/// Reuse permanent gate clauses across queries. Assumptions only apply to one solve.
pub struct Encoded<S> {
    solver: S,
    variables: u32,
    assumptions: Vec<i32>,
}
impl<S: SatSolver> Encoded<S> {
    // Drop neutral constants. An absorbing constant settles the whole
    // conjunction (assumptions) or disjunction (one permanent clause).
    fn prepare(&mut self, literals: &[Lit], absorbing: bool) -> Result<bool, String> {
        self.assumptions.clear();
        let mut settled = false;
        for &lit in literals {
            if lit.0 >> 1 > self.variables {
                return Err("literal outside encoded AIG".into());
            }
            match lit.as_const() {
                Some(value) => settled |= value == absorbing,
                None => self.assumptions.push(lit.dimacs()),
            }
        }
        Ok(!settled)
    }

    /// Add a permanent disjunction, e.g. to exclude an enumerated target.
    pub fn add_clause(&mut self, clause: &[Lit]) -> Result<(), String> {
        if self.prepare(clause, true)? {
            self.solver.add_clause(&self.assumptions)?;
        }
        Ok(())
    }

    pub fn solve(&mut self, assertions: &[Lit]) -> Result<Option<Model>, String> {
        if !self.prepare(assertions, false)? {
            return Ok(None);
        }
        match self.solver.solve(&self.assumptions)? {
            Some(bits) if bits.len() != self.variables as usize => {
                Err("incorrect SAT model length".into())
            }
            model => Ok(model.map(Model)),
        }
    }
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct Model(pub(crate) Vec<bool>);
impl Model {
    pub fn get(&self, lit: Lit) -> bool {
        let var = lit.0 >> 1;
        (var != 0 && self.0[var as usize - 1]) ^ (lit.0 & 1 != 0)
    }
    pub fn bits(&self, word: &[Lit]) -> Bits {
        let width = u16::try_from(word.len())
            .ok()
            .and_then(Width::new)
            .expect("IR word width");
        if word.len() <= 64 {
            let value = word
                .iter()
                .enumerate()
                .fold(0, |v, (i, &lit)| v | (u64::from(self.get(lit)) << i));
            Bits::from_u64(width, value)
        } else {
            let bytes: Vec<_> = word
                .chunks(8)
                .map(|byte| {
                    byte.iter()
                        .enumerate()
                        .fold(0, |v, (i, &lit)| v | (u8::from(self.get(lit)) << i))
                })
                .collect();
            Bits::from_le_bytes(width, &bytes)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhaustion_keeps_the_graph_capped_and_cannot_prove_false() {
        let mut aig = Aig::bounded(2);
        let a = aig.input();
        let b = aig.input();
        assert_eq!(aig.and(a, !a), Lit::FALSE);
        assert!(!aig.exhausted());
        let missing = aig.and(a, b);
        assert!(aig.exhausted());
        assert_eq!(aig.and(missing, !missing), missing);
        assert_eq!(aig.input(), missing);
        assert_eq!(aig.node_count(), 2);
        assert!(aig.solve(&[Lit::FALSE]).is_err());
        assert!(aig.evaluate(&[false, false]).is_err());
    }
}
