use std::{
    borrow::Cow,
    collections::{BTreeMap, HashMap, VecDeque},
};

use arch_common::Lifted;
use ir_core::{
    ast::*,
    provenance::{Address, Provenance, Site},
    verify::check_structure,
};
use ir_eval::pure::eval_pure;

/// Link the windows reachable from `entry` by static control transfers.
///
/// Target addresses are resolved from each window's pure SSA operations, not from
/// architectural state. A later analysis of register flow across windows may discover
/// additional targets. Unresolved transfers, calls, and transfers outside `units`
/// remain exits. Only the entry window can declare function parameters.
pub fn link(entry: Address, units: &BTreeMap<Address, Lifted>) -> Result<Function, String> {
    link_impl(entry, units, |_, _| true, |_, _| {})
}

/// Like [`link`], with one source window address per output block, indexed by `BlockId`.
pub fn link_with_origins(
    entry: Address,
    units: &BTreeMap<Address, Lifted>,
) -> Result<(Function, Vec<Address>), String> {
    let mut origins = Vec::new();
    let function = link_impl(entry, units, |_, _| true, |window, _| {
        origins.extend(std::iter::repeat_n(window.address, window.blocks.len()));
    })?;
    Ok((function, origins))
}

/// Like [`link`], preserving the source bundle of each surviving instruction and terminator.
/// A rewritten terminator retains its original bundle; unmapped sites remain unmapped.
pub fn link_with_provenance(
    entry: Address,
    units: &BTreeMap<Address, Lifted>,
) -> Result<(Function, Provenance), String> {
    let mut provenance = Provenance::new();
    let function = link_impl(entry, units, |_, _| true, |window, start| {
        record_provenance(&mut provenance, window, start, |_| true);
    })?;
    Ok((function, provenance))
}

/// Entry-relative block map: each linked block points back to its machine window
/// and the local block within that window.
pub type BlockSources = Vec<(Address, BlockId)>;

/// Track exact window block locations and surviving non-register events for
/// an analysis view. Block locations remain available even without byte provenance.
/// `link_static` can leave a static transfer as a machine exit at particular sites.
pub fn link_with_sources(
    entry: Address,
    units: &BTreeMap<Address, Lifted>,
    link_static: impl Fn(Address, BlockId) -> bool,
) -> Result<(Function, Provenance, BlockSources), String> {
    link_sources(entry, units, link_static, super::readonly::tracked_event)
}

/// Preserve all effect locations, including reads and writes of the register bank.
pub fn link_with_phase_sources(
    entry: Address,
    units: &BTreeMap<Address, Lifted>,
    link_static: impl Fn(Address, BlockId) -> bool,
) -> Result<(Function, Provenance, BlockSources), String> {
    link_sources(entry, units, link_static, |op| !op.is_total_pure())
}

fn link_sources(
    entry: Address,
    units: &BTreeMap<Address, Lifted>,
    link_static: impl Fn(Address, BlockId) -> bool,
    keep: impl Fn(&Op) -> bool,
) -> Result<(Function, Provenance, BlockSources), String> {
    let mut provenance = Provenance::new();
    let mut sources = Vec::new();
    let function = link_impl(entry, units, link_static, |window, start| {
        record_provenance(&mut provenance, window, start, &keep);
        sources.extend(
            window
                .blocks
                .iter()
                .map(|&(local, _)| (window.address, BlockId(local as u32))),
        );
    })?;
    Ok((function, provenance, sources))
}

fn record_provenance(
    provenance: &mut Provenance,
    window: &PlannedWindow<'_>,
    start: usize,
    keep: impl Fn(&Op) -> bool,
) {
    let source = &window.unit.provenance;
    for (index, &(local, _)) in window.blocks.iter().enumerate() {
        let old = BlockId(local as u32);
        let new = BlockId((start + index) as u32);
        let instructions = &window.unit.function.blocks[local].insts;
        for (&site, bundle) in source.range(Site::Inst(old, 0)..Site::Inst(old, instructions.len())) {
            if let Site::Inst(_, j) = site && keep(&instructions[j].op) {
                provenance.insert(Site::Inst(new, j), bundle.clone());
            }
        }
        if let Some(bundle) = source.get(&Site::Term(old)) {
            provenance.insert(Site::Term(new), bundle.clone());
        }
    }
}

/// Inspect one window using the same reachability and constant transfer rules as
/// the linker. The count excludes proven-dead local blocks.
pub fn window_exits(
    address: Address,
    unit: &Lifted,
) -> Result<(usize, Vec<(BlockId, Address)>), String> {
    let window = PlannedWindow::new(address, unit)?;
    let exits = window
        .blocks
        .iter()
        .filter_map(|&(local, action)| match action {
            Action::Indirect(address) => Some((BlockId(local as u32), address)),
            Action::Keep | Action::Branch(_) => None,
        })
        .collect();
    Ok((window.blocks.len(), exits))
}

fn link_impl(
    entry: Address,
    units: &BTreeMap<Address, Lifted>,
    link_static: impl Fn(Address, BlockId) -> bool,
    mut record: impl FnMut(&PlannedWindow<'_>, usize),
) -> Result<Function, String> {
    let root = units
        .get(&entry)
        .ok_or_else(|| format!("missing entry window at {entry:?}"))?;
    let mut linker = Linker {
        entries: HashMap::new(),
        pending: VecDeque::new(),
        block_count: 0,
    };
    linker.schedule(entry, root)?;
    let mut function = Function {
        name: root.function.name.clone(),
        params: Vec::new(),
        returns: Vec::new(),
        blocks: Vec::new(),
    };
    let mut return_types = None;
    let mut next_value = 0usize;
    while let Some(window) = linker.pending.pop_front() {
        let source = &window.unit.function;
        let start = function.blocks.len();
        let mut blocks = vec![BlockId(0); source.blocks.len()];
        let mut values = HashMap::new();
        let mut define = |binding: &Binding| {
            let id = u32::try_from(next_value).map_err(|_| "too many linked SSA values")?;
            next_value += 1;
            values.insert(binding.id, ValueId(id));
            Ok::<_, String>(())
        };
        for binding in &source.params {
            define(binding)?;
        }
        for (index, &(local, _)) in window.blocks.iter().enumerate() {
            blocks[local] = BlockId((start + index) as u32);
            let block = &source.blocks[local];
            for binding in block
                .params
                .iter()
                .chain(block.insts.iter().flat_map(|i| &i.results))
            {
                define(binding)?;
            }
        }

        let relocate = |binding: &mut Binding| binding.id = values[&binding.id];
        let operand = |operand: &mut Operand| {
            if let Operand::Value(id) = operand {
                *id = values[id];
            }
        };
        if start == 0 {
            function.params.clone_from(&source.params);
            function.params.iter_mut().for_each(relocate);
        }
        record(&window, start);
        for (local, action) in window.blocks {
            let block = &source.blocks[local];
            let target = if let Action::Indirect(address) = action
                && link_static(window.address, BlockId(local as u32))
                && let Some(unit) = units.get(&address)
            {
                Some(linker.schedule(address, unit)?)
            } else {
                None
            };
            let term = if let Some(block) = target {
                Term::Jump(Edge {
                    block,
                    args: Vec::new(),
                })
            } else {
                let mut term = match action {
                    Action::Branch(taken) => {
                        let Term::BranchIf { yes, no, .. } = &block.term else {
                            unreachable!("branch action requires a conditional terminator");
                        };
                        Term::Jump(if taken { yes } else { no }.clone())
                    }
                    Action::Keep | Action::Indirect(_) => block.term.clone(),
                };
                for edge in term.edges_mut() {
                    edge.block = blocks[edge.block.0 as usize];
                }
                term.visit_operands_mut(operand);
                term
            };
            if matches!(term, Term::Return(_)) {
                let expected = return_types.get_or_insert_with(|| source.returns.clone());
                if *expected != source.returns {
                    return Err(format!("conflicting return types at {:?}", window.address));
                }
            }
            let mut params = block.params.clone();
            let mut insts = block.insts.clone();
            params.iter_mut().for_each(relocate);
            for inst in &mut insts {
                inst.results.iter_mut().for_each(relocate);
                inst.args.iter_mut().for_each(operand);
            }
            function.blocks.push(Block {
                params,
                insts,
                term,
            });
        }
    }
    function.returns = return_types.unwrap_or_else(|| root.function.returns.clone());
    check_structure(&function)?;
    Ok(function)
}

struct Linker<'a> {
    entries: HashMap<Address, BlockId>,
    pending: VecDeque<PlannedWindow<'a>>,
    block_count: usize,
}

impl<'a> Linker<'a> {
    fn schedule(&mut self, address: Address, unit: &'a Lifted) -> Result<BlockId, String> {
        if let Some(&block) = self.entries.get(&address) {
            return Ok(block);
        }
        if self.block_count != 0 && !unit.function.params.is_empty() {
            return Err(format!(
                "cannot link a jump to parameterized window {address:?}"
            ));
        }
        let window = PlannedWindow::new(address, unit)
            .map_err(|error| format!("window {address:?}: {error}"))?;
        let start = BlockId(u32::try_from(self.block_count).map_err(|_| "too many linked blocks")?);
        self.block_count = self
            .block_count
            .checked_add(window.blocks.len())
            .filter(|&n| u32::try_from(n - 1).is_ok())
            .ok_or("too many linked blocks")?;
        self.entries.insert(address, start);
        self.pending.push_back(window);
        Ok(start)
    }
}

struct PlannedWindow<'a> {
    address: Address,
    unit: &'a Lifted,
    blocks: Vec<(usize, Action)>,
}

#[derive(Clone, Copy)]
enum Action {
    Keep,
    Branch(bool),
    Indirect(Address),
}

impl<'a> PlannedWindow<'a> {
    fn new(address: Address, unit: &'a Lifted) -> Result<Self, String> {
        let (order, cyclic) = local_order(&unit.function)?;
        let function = project_window(&unit.function, &order);
        // The verifier's projection is numbered densely in RPO. Emission must still
        // use original block IDs for both edge relocation and source sites.
        let projected = matches!(function, Cow::Owned(_));
        let ids = || {
            order
                .iter()
                .copied()
                .enumerate()
                .map(|(index, local)| (local, if projected { index } else { local }))
        };
        check_structure(&function)?;
        let (executable, facts) = analyze(&function, ids().map(|(_, id)| id), cyclic)?;
        let blocks = ids()
            .filter(|&(_, id)| executable[id])
            .map(|(local, id)| {
                let action = match &function.blocks[id].term {
                    Term::BranchIf { cond, .. } => match read(&facts, cond) {
                        Fact::Constant(bits) => Action::Branch(bits.low_u64() != 0),
                        Fact::Pending | Fact::Varying => Action::Keep,
                    },
                    Term::IndirectJump { context, target } => {
                        if let (Fact::Constant(context), Fact::Constant(target)) =
                            (read(&facts, context), read(&facts, target))
                        {
                            Action::Indirect(Address {
                                context: ContextId(context.low_u64() as u32),
                                pc: target.low_u64(),
                            })
                        } else {
                            Action::Keep
                        }
                    }
                    Term::Jump(_) | Term::Call { .. } | Term::Return(_) | Term::TrapExit(_) => {
                        Action::Keep
                    }
                };
                (local, action)
            })
            .collect();
        Ok(Self {
            address,
            unit,
            blocks,
        })
    }
}

/// Reverse postorder of the local graph, ignoring blocks that cannot be entered.
fn local_order(function: &Function) -> Result<(Vec<usize>, bool), String> {
    let entry = function.blocks.first().ok_or("missing entry block")?;
    let mut order = Vec::with_capacity(function.blocks.len());
    let mut marks = vec![0; function.blocks.len()];
    let mut stack = vec![(0, entry.term.edges())];
    let mut cyclic = false;
    marks[0] = 1;
    while let Some((id, edges)) = stack.last_mut() {
        if let Some(edge) = edges.next() {
            let target = edge.block.0 as usize;
            let mark = marks
                .get_mut(target)
                .ok_or_else(|| format!("bb{id} targets nonexistent block bb{target}"))?;
            if *mark == 0 {
                *mark = 1;
                stack.push((target, function.blocks[target].term.edges()));
            } else {
                cyclic |= *mark == 1;
            }
        } else {
            marks[*id] = 2;
            order.push(*id);
            stack.pop();
        }
    }
    order.reverse();
    Ok((order, cyclic))
}

// The verifier requires every block to be reachable. Discard structurally detached
// fragments before verifying, without cloning a window that already meets that rule.
fn project_window<'a>(function: &'a Function, order: &[usize]) -> Cow<'a, Function> {
    if function.blocks.len() == order.len() {
        return Cow::Borrowed(function);
    }
    let mut ids = vec![BlockId(0); function.blocks.len()];
    for (new, &old) in order.iter().enumerate() {
        ids[old] = BlockId(new as u32);
    }
    let blocks = order
        .iter()
        .map(|&old| {
            let mut block = function.blocks[old].clone();
            for edge in block.term.edges_mut() {
                edge.block = ids[edge.block.0 as usize];
            }
            block
        })
        .collect();
    Cow::Owned(Function {
        name: String::new(),
        params: function.params.clone(),
        returns: function.returns.clone(),
        blocks,
    })
}

// Each value progresses from pending to constant to varying, never in reverse.
// Only executable incoming edges can contribute to block parameters.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fact<T> {
    Pending,
    Constant(T),
    Varying,
}

type Facts = HashMap<ValueId, Fact<Bits>>;

fn read<'a>(facts: &'a Facts, operand: &'a Operand) -> Fact<&'a Bits> {
    match operand {
        Operand::Imm(bits) => Fact::Constant(bits),
        Operand::Value(id) => match facts.get(id) {
            Some(Fact::Constant(bits)) => Fact::Constant(bits),
            Some(Fact::Varying) => Fact::Varying,
            Some(Fact::Pending) | None => Fact::Pending,
        },
    }
}

fn merge_operand(facts: &mut Facts, id: ValueId, arg: &Operand) -> bool {
    let value = match (facts.get(&id), read(facts, arg)) {
        (_, Fact::Pending) | (Some(Fact::Varying), _) => return false,
        (Some(Fact::Constant(a)), Fact::Constant(b)) if a == b => return false,
        (None | Some(Fact::Pending), Fact::Constant(bits)) => Fact::Constant(bits.clone()),
        (Some(Fact::Constant(_)), Fact::Constant(_)) | (_, Fact::Varying) => Fact::Varying,
    };
    facts.insert(id, value);
    true
}

fn analyze(
    function: &Function,
    order: impl Iterator<Item = usize> + Clone,
    cyclic: bool,
) -> Result<(Vec<bool>, Facts), String> {
    let mut facts = Facts::new();
    for param in &function.params {
        facts.insert(param.id, Fact::Varying);
    }
    let mut executable = vec![false; function.blocks.len()];
    executable[0] = true;
    let mut scratch = Vec::new();
    loop {
        let mut changed = false;
        for id in order.clone() {
            if !executable[id] {
                continue;
            }
            let block = &function.blocks[id];
            for inst in &block.insts {
                changed |= evaluate(inst, &mut facts, &mut scratch)?;
            }
            let successors = match &block.term {
                Term::BranchIf { cond, yes, no } => match read(&facts, cond) {
                    Fact::Constant(bits) => {
                        [Some(if bits.low_u64() != 0 { yes } else { no }), None]
                    }
                    Fact::Varying => [Some(yes), Some(no)],
                    Fact::Pending => [None, None],
                },
                Term::Jump(edge)
                | Term::Call {
                    continuation: edge, ..
                } => [Some(edge), None],
                Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => [None, None],
            };
            for edge in successors.into_iter().flatten() {
                let to = edge.block.0 as usize;
                changed |= !std::mem::replace(&mut executable[to], true);
                for (param, arg) in function.blocks[to].params.iter().zip(&edge.args) {
                    changed |= merge_operand(&mut facts, param.id, arg);
                }
            }
        }
        // Reverse postorder visits every predecessor first in an acyclic window.
        if !cyclic || !changed {
            return Ok((executable, facts));
        }
    }
}

fn evaluate(inst: &Inst, facts: &mut Facts, scratch: &mut Vec<Bits>) -> Result<bool, String> {
    if inst.results.is_empty() {
        return Ok(false);
    }
    if inst.op.is_total_pure() {
        if inst.op == Op::Select
            && let [cond, yes, no] = inst.args.as_slice()
        {
            return Ok(match read(facts, cond) {
                Fact::Constant(bits) => {
                    let selected = if bits.low_u64() != 0 { yes } else { no };
                    merge_operand(facts, inst.results[0].id, selected)
                }
                Fact::Varying => mark_varying(inst, facts),
                Fact::Pending => false,
            });
        }
        let mut args = [Fact::Pending; 3];
        for (slot, arg) in args.iter_mut().zip(&inst.args) {
            *slot = read(facts, arg);
        }
        let args = args
            .get(..inst.args.len())
            .ok_or("unsupported instruction arity")?;
        let values: &[&Bits] = match args {
            [] => &[],
            [Fact::Constant(a)] => &[a],
            [Fact::Constant(a), Fact::Constant(b)] => &[a, b],
            [Fact::Constant(a), Fact::Constant(b), Fact::Constant(c)] => &[a, b, c],
            _ if args.contains(&Fact::Pending) => return Ok(false),
            _ => return Ok(mark_varying(inst, facts)),
        };
        eval_pure(&inst.op, values, scratch)?;
        let mut changed = false;
        for (result, bits) in inst.results.iter().zip(scratch.drain(..)) {
            changed |= set(facts, result.id, Fact::Constant(bits));
        }
        Ok(changed)
    } else {
        Ok(mark_varying(inst, facts))
    }
}

fn mark_varying(inst: &Inst, facts: &mut Facts) -> bool {
    let mut changed = false;
    for result in &inst.results {
        changed |= set(facts, result.id, Fact::Varying);
    }
    changed
}

fn set(facts: &mut Facts, id: ValueId, value: Fact<Bits>) -> bool {
    use std::collections::hash_map::Entry;
    match facts.entry(id) {
        Entry::Occupied(slot) if slot.get() == &value => false,
        Entry::Occupied(mut slot) => {
            slot.insert(value);
            true
        }
        Entry::Vacant(slot) => {
            slot.insert(value);
            true
        }
    }
}
