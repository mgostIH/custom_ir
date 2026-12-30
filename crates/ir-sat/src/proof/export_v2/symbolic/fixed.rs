//! Fixed placement is not concrete replay. The actual RAM, other registers
//! and every dynamic undefined input remain universally quantified.
use super::*;
use crate::receipt::Program;
use ir_core::ast::RegId;

/// Straight-line specification over raw snapshot reads. The expression
/// IDs, extension widths and product grouping precede live simplification.
pub struct RawMemory {
    pub expressions: RawExprArena,
    pub inputs: Vec<(p::DeclId, u64)>,
    pub outputs: Vec<(u64, p::ExprId)>,
    pub stores: Vec<(p::ExprId, Vec<p::ExprId>)>,
}
#[derive(Default)]
pub struct FixedImage {
    pub registers: BTreeMap<RegId, u64>,
    /// Address and byte length. The return slot is a separate read range.
    pub reads: Vec<(u64, u64)>,
    pub writes: Vec<(u64, u64)>,
    pub data: BTreeMap<u64, u8>,
    /// Initial word parameters, little endian, keyed by their first byte.
    pub inputs: Vec<(u64, Term)>,
    pub outputs: Vec<(u64, Term)>,
    pub raw: Option<RawMemory>,
    /// Optional per-store word equality proposals and abstraction operands.
    /// These are proof hints, not part of the domain or postcondition.
    pub stores: Vec<(Term, Vec<Term>)>,
    pub results: Vec<(RegId, Term)>,
    pub domain: Option<Term>,
    /// Block-entry register probes: block, register, expected low word,
    /// guard under which reaching the probe is mandatory.
    pub probes: Vec<(u32, RegId, Term, Term)>,
}
fn width(s: &Terms, t: Term) -> Result<u16> {
    match dag::sort(s.sort(t))? {
        Sort::Bv(w) => Ok(w.get()),
        Sort::Bool | Sort::Array { .. } => Err(Error::InvalidTerm),
    }
}
impl Dag {
    fn low_word(&mut self, word: X, width: u16) -> Result<X> {
        if width > self.width(word) {
            return Err(Error::InvalidTerm);
        }
        Ok(self.app(
            bv(width),
            Op::Extract {
                low: 0,
                high: width - 1,
            },
            &[word],
        ))
    }
    fn raw_memory(
        &mut self,
        ram: X,
        raw: &RawMemory,
        roots: &[p::ExprId],
        vars: &mut HashMap<p::ExprId, X>,
    ) -> Result<()> {
        let arena = &raw.expressions;
        let needed = arena.topological(roots)?;
        for &(d, at) in &raw.inputs {
            let id = d.expr();
            if !vars.contains_key(&id) && needed.binary_search(&id).is_ok() {
                vars.insert(id, self.load(ram, at, arena.sort(id)?.width()?)?);
            }
        }
        self.import_raw(arena, roots, vars, None)
    }
    fn load(&mut self, ram: X, at: u64, width: u16) -> Result<X> {
        if !width.is_multiple_of(8) {
            return Err(Error::InvalidTerm);
        }
        let mut word = None;
        for j in 0..width / 8 {
            let key = self.word(64, at.checked_add(u64::from(j)).ok_or(Error::InvalidTerm)?);
            let byte = self.app(bv(8), Op::Select, &[ram, key]);
            word = Some(if let Some(prev) = word {
                self.app(bv((j + 1) * 8), Op::Concat, &[byte, prev])
            } else {
                byte
            });
        }
        word.ok_or(Error::InvalidTerm)
    }
}

/// Re-execute the original machine, independent of any specialized live
/// projection. Each unfolded branch has both original successors; closing
/// an arm needs a checked guard refutation, not an iteration budget.
pub fn fixed(
    s: &Terms,
    program: &Program,
    file: &[u8],
    request: &FixedImage,
    mode: LratProfile,
) -> Result<Packet> {
    let mut dag = Dag::new(mode);
    let original = dag.original(program, file, BTreeMap::new())?;
    let machine = program.machine_body().ok_or(Error::AbiMismatch)?;
    if request
        .registers
        .keys()
        .any(|r| !machine.registers.contains_key(r))
    {
        return Err(Error::AbiMismatch);
    }
    let mut entry = i::Environment::default();
    let mut registers = vec![];
    let mut output_regs = vec![];
    for (&r, &w) in &machine.registers {
        let value = if let Some(&v) = request.registers.get(&r) {
            dag.checked_word(w.bits(), v)?
        } else {
            dag.var(bv(w.bits()), Ownership::ImmutableFormal, "register")
        };
        registers.push(r.0);
        entry.regs.push(value);
        let x = dag.mutable(bv(w.bits()));
        output_regs.push(dag.id(x));
    }
    let ram_type = Sort::Array {
        index: NonZeroU16::new(64).expect("index"),
        value: NonZeroU16::new(8).expect("byte"),
    };
    let ram = dag.var(ram_type, Ownership::ImmutableFormal, "ram");
    entry.memory.push(ram);
    let mut map = HashMap::new();
    let roots: Vec<_> = request
        .domain
        .into_iter()
        .chain(request.outputs.iter().map(|x| x.1))
        .chain(request.results.iter().map(|x| x.1))
        .chain(request.probes.iter().flat_map(|x| [x.2, x.3]))
        .collect();
    let needed: HashSet<_> = s.topological(&roots).into_iter().collect();
    let mut seen = HashSet::new();
    for &(addr, t) in &request.inputs {
        if !s.is_var(t) || !seen.insert(t) {
            return Err(Error::InvalidTerm);
        }
        if needed.contains(&t) {
            map.insert(t, dag.load(ram, addr, width(s, t)?)?);
        }
    }
    let mut assumptions = vec![];
    for (&at, &byte) in &request.data {
        let x = dag.load(ram, at, 8)?;
        let v = dag.word(8, byte.into());
        assumptions.push(dag.prop(Op::Eq, &[x, v]));
    }
    if let Some(t) = request.domain {
        assumptions.push(dag.template(s, t, &map)?);
    }
    let domain = dag.and(&assumptions);
    let mut slices = vec![];
    for (ranges, write) in [(&request.reads, false), (&request.writes, true)] {
        for &(at, len) in ranges {
            slices.push(m::Slice {
                base: dag.word(64, at),
                length: dag.word(64, len),
                read: !write,
                write,
            });
        }
    }
    let post = dag.mutable(ram_type);
    let mut claims = vec![];
    for &(addr, t) in &request.outputs {
        let x = dag.load(post, addr, width(s, t)?)?;
        let y = dag.template(s, t, &map)?;
        claims.push(dag.prop(Op::Eq, &[x, y]));
    }
    let mut vars = HashMap::new();
    if let Some(raw) = &request.raw {
        let mut seen = HashSet::new();
        for &(d, _) in &raw.inputs {
            if !matches!(
                raw.expressions.node(d.expr())?.kind,
                RawKind::Declaration(_)
            ) || !seen.insert(d)
            {
                return Err(Error::InvalidTerm);
            }
        }
        let roots: Vec<_> = raw.outputs.iter().map(|p| p.1).collect();
        dag.raw_memory(ram, raw, &roots, &mut vars)?;
        for &(at, t) in &raw.outputs {
            let x = dag.load(post, at, raw.expressions.sort(t)?.width()?)?;
            claims.push(dag.prop(Op::Eq, &[x, vars[&t]]));
        }
    }
    for &(r, t) in &request.results {
        let j = registers.binary_search(&r.0).map_err(invalid)?;
        let reg = dag.vars[output_regs[j].0 as usize];
        let x = dag.low_word(reg, width(s, t)?)?;
        let y = dag.template(s, t, &map)?;
        claims.push(dag.prop(Op::Eq, &[x, y]));
    }
    let mut updates = vec![];
    let mut exports = vec![];
    let mut ghost_outputs = vec![];
    for &(block, r, expected, guard) in &request.probes {
        let j = registers.binary_search(&r.0).map_err(invalid)?;
        let reg = dag.mutable(dag.node(entry.regs[j]).sort);
        let actual = dag.low_word(reg, width(s, expected)?)?;
        let expected = dag.template(s, expected, &map)?;
        let equal = dag.prop(Op::Eq, &[actual, expected]);
        let guard = dag.template(s, guard, &map)?;
        let slot = entry.ghosts.len() as u32;
        let one = dag.word(1, 1);
        let zero = dag.word(1, 0);
        let seen = dag.mutable(bv(1));
        let ok = dag.mutable(bv(1));
        entry.ghosts.extend([zero, one]);
        exports.extend([slot, slot + 1]);
        ghost_outputs.extend([dag.id(seen), dag.id(ok)]);
        let reached = dag.prop(Op::Eq, &[seen, one]);
        claims.push(dag.prop(Op::Implies, &[guard, reached]));
        claims.push(dag.prop(Op::Eq, &[ok, one]));
        let n = if matches!(
            original
                .blocks
                .get(block as usize)
                .ok_or(Error::InvalidTransition)?
                .term,
            m::Terminator::Branch { .. }
        ) {
            2
        } else {
            1
        };
        for ordinal in 0..n {
            updates.push(i::GhostUpdate {
                block,
                ordinal,
                slot,
                parameters: vec![],
                value: one,
            });
            let prior = dag.mutable(bv(1));
            let value = dag.app(bv(1), Op::Ite, &[equal, prior, zero]);
            updates.push(i::GhostUpdate {
                block,
                ordinal,
                slot: slot + 1,
                parameters: vec![
                    (dag.id(reg), m::Source::Register(r.0)),
                    (dag.id(prior), m::Source::Ghost(slot + 1)),
                ],
                value,
            });
        }
    }
    updates.sort_unstable_by_key(|r| (r.block, r.ordinal, r.slot));
    if claims.is_empty() {
        return Err(Error::InvalidTerm);
    }
    let relation = k::call::Relation {
        registers: output_regs,
        ram: dag.id(post),
        exports: ghost_outputs,
        ensures: i::Predicate {
            scalar: dag.and(&claims),
            universal: vec![],
        },
        frame: dag.frame(ram, post, &slices)?,
    };
    let body = i::Procedure {
        original,
        registers,
        progress: i::Progress::Ranked,
        entry,
        domain: Some(domain),
        imports: 0,
        exports,
        cells: vec![],
        post_regs: vec![],
        post_memory: vec![],
        post_return: vec![],
        reference: None,
    };
    let plan = i::ContractPlan {
        requested: vec![],
        required: i::Predicate {
            scalar: dag.bool(true),
            universal: vec![],
        },
    };
    let contract = i::Contract {
        plan: Some(plan),
        stream: None,
        relation: Some(relation),
        updates,
    };
    let machine = m::MachineContract {
        ram: Some(m::Ram { slices, post: None }),
        responses: vec![],
    };
    let statement = dag.freeze(
        Goal::Procedure(0),
        vec![body],
        vec![0],
        vec![machine],
        vec![contract],
    )?;
    if let Some(raw) = &request.raw
        && !raw.stores.is_empty()
    {
        let mut roots = vec![];
        for (x, args) in &raw.stores {
            roots.push(*x);
            roots.extend(args);
        }
        dag.raw_memory(ram, raw, &roots, &mut vars)?;
        for (x, args) in &raw.stores {
            dag.stores
                .push_back((vars[x], args.iter().map(|a| vars[a]).collect()));
        }
    }
    if !request.stores.is_empty() {
        for &(addr, t) in &request.inputs {
            if let std::collections::hash_map::Entry::Vacant(slot) = map.entry(t) {
                slot.insert(dag.load(ram, addr, width(s, t)?)?);
            }
        }
    }
    for (term, inputs) in &request.stores {
        let expected = dag.template(s, *term, &map)?;
        let operands = inputs
            .iter()
            .map(|&x| dag.template(s, x, &map))
            .collect::<Result<_>>()?;
        dag.stores.push_back((expected, operands));
    }
    let plan = procedure::Plan {
        seed: domain,
        cuts: vec![],
        consume: BTreeMap::new(),
        hints: BTreeMap::new(),
    };
    let (proof, trace) = dag.induct(&statement, 0, plan)?;
    dag.package(statement, vec![proof], vec![trace], None)
}
