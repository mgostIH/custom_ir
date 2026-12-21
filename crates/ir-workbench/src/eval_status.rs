//! Preserve defined x86 status bits without choosing architecturally undefined ones.
use std::{collections::{BTreeMap, BTreeSet}, mem};

use arch_common::Lifted;
use arch_common::registers::x86::{AF, CF, OF, PF, SF, ZF};
use arch_x86::UNDEFINED_FLAGS;
use ir_core::{
    ast::{Binary, Binding, Bits, Block, BlockId, Edge, Inst, ObservationOp, Op, Operand, RegId, Term, TrapReason, ValueId, Width},
    provenance::{ExitRole, Provenance, Site, SiteOrigin},
    observation::{Addressing, ExecutionPolicy, HostBus, IoPolicy, ObservationContract, ReadPolicy, ReplayLayout, StatusBinding, StatusSlot},
    MemoryContract,
};

pub const FLAGS: [RegId; 6] = [CF, PF, AF, ZF, SF, OF];

pub static X86_LAYOUT: std::sync::LazyLock<ReplayLayout> = std::sync::LazyLock::new(|| {
    ReplayLayout::new(FLAGS.into_iter().enumerate().map(|(i, reg)|
        StatusBinding::new(StatusSlot::new(i).expect("six slots"), reg)), []).expect("distinct x86 flags")
});

pub fn layout(x86: bool, widths: &[Width]) -> ReplayLayout {
    let status = if x86 { X86_LAYOUT.status() } else { &[] };
    ReplayLayout::new(status.iter().copied(), widths.iter().copied()).expect("validated status bindings")
}

pub fn replay(layout: ReplayLayout) -> ObservationContract {
    ObservationContract::replay(ExecutionPolicy::new(MemoryContract::PreciseFaults, ReadPolicy::Fallible,
        Addressing::Flat, IoPolicy::Ordinary, HostBus::PlainRam), layout).expect("flat machine replay")
}

// One decoded x86 instruction normalizes zeroing idioms before entry reads
// become fallible. Never use this policy on a linked program.
pub static NORMALIZE: std::sync::LazyLock<ObservationContract> = std::sync::LazyLock::new(|| {
    ObservationContract::replay_terminators(ExecutionPolicy::new(MemoryContract::Normal, ReadPolicy::Total,
        Addressing::Flat, IoPolicy::Ordinary, HostBus::GenericBus), X86_LAYOUT.clone()).expect("instruction normalization")
});

fn boolean(value: bool) -> Bits { Bits::from_u64(Width::B1, u64::from(value)) }

fn is_imm_bool(op: &Operand, expected: bool) -> bool {
    matches!(op, Operand::Imm(bits) if bits.width() == Width::B1 && (bits.low_u64() != 0) == expected)
}

struct Alloc {
    used: BTreeSet<ValueId>,
    next: u64,
}

impl Alloc {
    fn new(function: &ir_core::ast::Function) -> Self {
        let used: BTreeSet<ValueId> = function.params.iter().chain(function.blocks.iter().flat_map(|b| {
            b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))
        })).map(|r| r.id).collect();
        let next = used.last().map_or(0, |id| u64::from(id.0) + 1);
        Self { used, next }
    }

    fn fresh(&mut self) -> Result<ValueId, &'static str> {
        if let Ok(id) = u32::try_from(self.next) {
            self.next += 1;
            let value = ValueId(id);
            self.used.insert(value);
            return Ok(value);
        }
        // Sparse high IDs (e.g. %4294967295): scan from 0 for the first unused ID.
        for candidate in 0..=u32::MAX {
            let value = ValueId(candidate);
            if self.used.insert(value) {
                return Ok(value);
            }
        }
        Err("no fresh SSA ID for x86 status guard")
    }
}

struct Tracking {
    roots: BTreeSet<ValueId>,
    shadows: BTreeMap<ValueId, Operand>,
    param_slots: BTreeMap<BlockId, Vec<usize>>,
    inst_valid_id: BTreeMap<(BlockId, usize), ValueId>,
}

/// Instrument every `ReadInput(UNDEFINED_FLAGS, bv16)` root with exact per-SSA-value
/// dynamic validity (`bv1`: `1` = defined, `0` = undefined). Status register writes
/// record their operand's dynamic validity into the register's shadow; `Select` picks
/// the selected arm's validity; non-status writes, memory/trapping ops, and control
/// transfers trap dynamically if and only if an undefined value reaches them.
fn plan_tracking(unit: &mut Lifted, alloc: &mut Alloc) -> Result<Tracking, &'static str> {
    let roots: BTreeSet<_> = unit.function.blocks.iter().flat_map(|b| &b.insts)
        .filter(|i| i.op == Op::ReadInput(UNDEFINED_FLAGS, Width::B16))
        .flat_map(|i| i.results.iter().map(|r| r.id))
        .collect();
    if roots.is_empty() {
        return Ok(Tracking {
            roots,
            shadows: BTreeMap::new(),
            param_slots: BTreeMap::new(),
            inst_valid_id: BTreeMap::new(),
        });
    }

    // 1. Discover all SSA values and block parameters reachable from undefined-flag roots
    //    through total non-trapping operations and block-parameter edges.
    let mut tracked = roots.clone();
    let mut changed = true;
    while changed {
        changed = false;
        for block in &unit.function.blocks {
            for inst in &block.insts {
                if inst.op.is_total_pure()
                    && inst.args.iter().any(|a| matches!(a, Operand::Value(id) if tracked.contains(id)))
                {
                    for res in &inst.results {
                        changed |= tracked.insert(res.id);
                    }
                }
            }
            for edge in block.term.edges() {
                for (arg, param) in edge.args.iter().zip(&unit.function.blocks[edge.block.0 as usize].params) {
                    if matches!(arg, Operand::Value(id) if tracked.contains(id)) {
                        changed |= tracked.insert(param.id);
                    }
                }
            }
        }
    }

    // 2. Identify values that are statically always undefined (`0:bv1`) so no extra
    //    instructions are emitted for straight-line extracts and constants.
    let mut const_false = roots.clone();
    changed = true;
    while changed {
        changed = false;
        for block in &unit.function.blocks {
            for inst in &block.insts {
                if !inst.op.is_total_pure() || inst.results.is_empty() || !tracked.contains(&inst.results[0].id) {
                    continue;
                }
                let is_false = |arg: &Operand| matches!(arg, Operand::Value(id) if const_false.contains(id));
                let result_false = if inst.op == Op::Select && inst.args.len() == 3 {
                    is_false(&inst.args[0]) || (is_false(&inst.args[1]) && is_false(&inst.args[2]))
                } else {
                    inst.args.iter().any(is_false)
                };
                if result_false {
                    for res in &inst.results {
                        changed |= const_false.insert(res.id);
                    }
                }
            }
        }
    }

    // 3. Pre-allocate validity operands for every tracked block parameter and non-constant
    //    tracked instruction so arbitrary block ordering remains SSA-valid.
    let mut shadows: BTreeMap<ValueId, Operand> = const_false.iter()
        .map(|&id| (id, Operand::Imm(boolean(false))))
        .collect();
    let mut param_slots = BTreeMap::<BlockId, Vec<usize>>::new();
    for (i, block) in unit.function.blocks.iter_mut().enumerate() {
        for n in 0..block.params.len() {
            if tracked.contains(&block.params[n].id) {
                let vid = alloc.fresh()?;
                shadows.insert(block.params[n].id, Operand::Value(vid));
                param_slots.entry(BlockId(i as u32)).or_default().push(n);
                block.params.push(Binding { id: vid, width: Width::B1 });
            }
        }
    }
    let mut inst_valid_id = BTreeMap::<(BlockId, usize), ValueId>::new();
    for (i, block) in unit.function.blocks.iter().enumerate() {
        for (idx, inst) in block.insts.iter().enumerate() {
            if inst.op.is_total_pure()
                && !inst.results.is_empty()
                && tracked.contains(&inst.results[0].id)
                && !const_false.contains(&inst.results[0].id)
            {
                let vid = alloc.fresh()?;
                inst_valid_id.insert((BlockId(i as u32), idx), vid);
                for res in &inst.results {
                    shadows.insert(res.id, Operand::Value(vid));
                }
            }
        }
    }

    Ok(Tracking { roots, shadows, param_slots, inst_valid_id })
}

fn status_bit_validity(value: &Operand, shadows: &BTreeMap<ValueId, Operand>) -> Operand {
    if let Operand::Value(id) = value && let Some(valid) = shadows.get(id) { return valid.clone(); }
    Operand::Imm(boolean(true))
}

fn combine_valid(
    args: &[Operand],
    shadows: &BTreeMap<ValueId, Operand>,
    out: &mut Vec<Inst>,
    alloc: &mut Alloc,
) -> Result<Option<Operand>, &'static str> {
    let mut dynamic = Vec::<ValueId>::new();
    for arg in args {
        let valid = status_bit_validity(arg, shadows);
        if is_imm_bool(&valid, false) {
            return Ok(Some(Operand::Imm(boolean(false))));
        }
        if let Operand::Value(id) = valid && !dynamic.contains(&id) {
            dynamic.push(id);
        }
    }
    let mut iter = dynamic.into_iter();
    let Some(first) = iter.next() else { return Ok(None); };
    let mut acc = Operand::Value(first);
    for next in iter {
        let id = alloc.fresh()?;
        out.push(Inst {
            results: vec![Binding { id, width: Width::B1 }],
            op: Op::Binary(Binary::And),
            args: vec![acc, Operand::Value(next)],
        });
        acc = Operand::Value(id);
    }
    Ok(Some(acc))
}

fn emit_validity_binding(
    inst: &Inst,
    target: ValueId,
    shadows: &BTreeMap<ValueId, Operand>,
    out: &mut Vec<Inst>,
    alloc: &mut Alloc,
) -> Result<(), &'static str> {
    let bind = Binding { id: target, width: Width::B1 };
    if inst.op == Op::Select && inst.args.len() == 3 {
        let vc = status_bit_validity(&inst.args[0], shadows);
        let va = status_bit_validity(&inst.args[1], shadows);
        let vb = status_bit_validity(&inst.args[2], shadows);
        if va == vb {
            let rhs = if is_imm_bool(&vc, true) { Operand::Imm(boolean(true)) } else { vc };
            out.push(Inst { results: vec![bind], op: Op::Binary(Binary::And), args: vec![va, rhs] });
        } else if is_imm_bool(&vc, true) {
            out.push(Inst { results: vec![bind], op: Op::Select, args: vec![inst.args[0].clone(), va, vb] });
        } else {
            let sel = alloc.fresh()?;
            out.push(Inst {
                results: vec![Binding { id: sel, width: Width::B1 }],
                op: Op::Select,
                args: vec![inst.args[0].clone(), va, vb],
            });
            out.push(Inst { results: vec![bind], op: Op::Binary(Binary::And), args: vec![vc, Operand::Value(sel)] });
        }
        return Ok(());
    }
    match combine_valid(&inst.args, shadows, out, alloc)? {
        Some(cond) => out.push(Inst {
            results: vec![bind],
            op: Op::Binary(Binary::And),
            args: vec![cond, Operand::Imm(boolean(true))],
        }),
        None => out.push(Inst { results: vec![bind], op: Op::Const(boolean(true)), args: Vec::new() }),
    }
    Ok(())
}

// The new guard observes the originating instruction but never acquires
// the identity of the machine's taken or sequential transfer.
fn guard_source(output: &mut Provenance, input: &Provenance, from: Site, to: Site) {
    if let Some(bundle) = input.get(&from) { output.insert(to, bundle.clone()); }
    if let Some(machine) = input.origin(from).machine() {
        match to {
            Site::Inst(block, index) => output.set_inst_origin(block, index, SiteOrigin::Derived(machine)),
            Site::Term(block) => output.set_term_origin(block, SiteOrigin::Derived(machine), Some(ExitRole::Internal)),
        }
    }
}

fn emit_guard(
    blocks: &mut Vec<Block>,
    provenance: &mut Provenance,
    current: BlockId,
    cond: Operand,
    source: &Provenance,
    from: Site,
) -> BlockId {
    let after = BlockId(blocks.len() as u32);
    let trap = BlockId(after.0 + 1);
    blocks[current.0 as usize].term = Term::BranchIf {
        cond,
        yes: Edge { block: after, args: Vec::new() },
        no: Edge { block: trap, args: Vec::new() },
    };
    for block in [current, trap] {
        guard_source(provenance, source, from, Site::Term(block));
    }
    for id in [after, trap] {
        debug_assert_eq!(id.0 as usize, blocks.len());
        blocks.push(Block { params: Vec::new(), insts: Vec::new(), term: Term::TrapExit(TrapReason::Unimplemented) });
    }
    after
}

/// Instrument raw flag accesses before any simplification. Imported operands
/// are tracked again: an existing observer never exempts a new undefined use.
pub fn guard(unit: &mut Lifted) -> Result<(), &'static str> {
    lower(unit, None)
}

/// The symbolic backend accepts ordinary machine IR only. During native
/// decoding collect a conservative proof that no potentially undefined
/// flag is ever read. Never apply this to supplied IR or replay residuals.
#[derive(Default)]
pub struct ProofStatus {
    undefined: BTreeSet<RegId>,
    reads: BTreeMap<RegId, ir_core::provenance::Address>,
}

impl ProofStatus {
    pub fn prepare(&mut self, unit: &mut Lifted, at: ir_core::provenance::Address) -> Result<(), String> {
        lower(unit, Some((self, at)))?;
        if unit.exits.call_site().is_none() {
            normalize_x86(unit, &ir_passes::CANONICAL)?;
        }
        Ok(())
    }

    pub fn check(&self) -> Result<(), String> {
        for reg in &self.undefined {
            if let Some(source) = self.reads.get(reg) {
                return Err(format!("possibly undefined status read at {:#x}", source.pc));
            }
        }
        Ok(())
    }
}

pub(crate) fn check_discovered(body: ir_core::ast::Function, provenance: &ir_core::provenance::Provenance) -> Result<(), String> {
    let mut graph = Lifted::new(body, provenance.clone(), 0);
    guard(&mut graph)?;
    check_reads_at(&graph.function, Some(&graph.provenance))
}

/// Stronger check when the original executable CFG is available. Track
/// possible invalidity along all edges; only a definite write kills it.
pub fn check_reads(body: &ir_core::ast::Function) -> Result<(), String> {
    check_reads_at(body, None)
}

fn check_reads_at(body: &ir_core::ast::Function, provenance: Option<&ir_core::provenance::Provenance>) -> Result<(), String> {
    let mut inputs = vec![None; body.blocks.len()];
    let mut work = vec![0];
    inputs[0] = Some(0u16);
    while let Some(index) = work.pop() {
        let block = &body.blocks[index];
        let mut invalid = inputs[index].expect("reachable block");
        for (offset, inst) in block.insts.iter().enumerate() {
            if let Op::Observe(op) = inst.op {
                match op {
                    ObservationOp::RequireConcrete(_) => (),
                    ObservationOp::RequireValid(slot) => {
                        if invalid & (1 << slot.index()) != 0 {
                            if let Some(inst) = provenance.and_then(|p| p.get(&Site::Inst(BlockId(index as u32), offset))).and_then(|bundle| bundle.first()) {
                                return Err(format!("possibly undefined status read at {:#x}", inst.address.pc));
                            }
                            return Err("possibly undefined status read".into());
                        }
                    }
                    ObservationOp::Invalidate(slot) => invalid |= 1 << slot.index(),
                    ObservationOp::WriteStatus(slot) => {
                        if is_imm_bool(&inst.args[1], true) { invalid &= !(1 << slot.index()); }
                        else { invalid |= 1 << slot.index(); }
                    }
                }
            }
        }
        if matches!(block.term, Term::Call { .. }) { invalid = u16::MAX; }
        for edge in block.term.edges() {
            let dest = edge.block.0 as usize;
            let merged = Some(inputs[dest].unwrap_or(0) | invalid);
            if inputs[dest] != merged { inputs[dest] = merged; work.push(dest); }
        }
    }
    Ok(())
}

#[allow(clippy::wildcard_enum_match_arm, reason = "only status accesses and undefined inputs need rewriting")]
fn lower(unit: &mut Lifted, mut proof: Option<(&mut ProofStatus, ir_core::provenance::Address)>) -> Result<(), &'static str> {
    let is_status = |op: &Op| matches!(op, Op::ReadReg(reg, _) | Op::WriteReg(reg, _) if X86_LAYOUT.slot(*reg).is_some())
        || matches!(op, Op::ReadInput(UNDEFINED_FLAGS, Width::B16));
    if !unit.function.blocks.iter().flat_map(|b| &b.insts).any(|i| is_status(&i.op)) { return Ok(()); }
    let mut alloc = Alloc::new(&unit.function);
    let tracking = plan_tracking(unit, &mut alloc)?;
    let source = mem::take(&mut unit.provenance);
    for ordinal in 0..unit.function.blocks.len() {
        let blocks = &mut unit.function.blocks;
        let first = BlockId(ordinal as u32);
        let mut current = first;
        let instructions = mem::take(&mut blocks[ordinal].insts);
        let mut term = mem::replace(&mut blocks[ordinal].term, Term::TrapExit(TrapReason::Unimplemented));
        for (index, mut inst) in instructions.into_iter().enumerate() {
            let original = Site::Inst(first, index);
            let mut valid_target = None;
            match inst.op {
                Op::ReadInput(UNDEFINED_FLAGS, Width::B16) if tracking.roots.contains(&inst.results[0].id) => {
                    inst.op = Op::Const(Bits::from_u64(Width::B16, 0));
                }
                Op::WriteReg(reg, Width::B1) if X86_LAYOUT.slot(reg).is_some() => {
                    let slot = X86_LAYOUT.slot(reg).expect("status carrier");
                    let valid = status_bit_validity(&inst.args[0], &tracking.shadows);
                    if let Some((proof, _)) = &mut proof {
                        if !is_imm_bool(&valid, true) { proof.undefined.insert(reg); }
                    } else if is_imm_bool(&valid, false) {
                        inst.op = Op::Observe(ObservationOp::Invalidate(slot));
                        inst.args.clear();
                    } else {
                        inst.op = Op::Observe(ObservationOp::WriteStatus(slot));
                        inst.args.push(valid);
                    }
                }
                Op::ReadReg(reg, Width::B1) if X86_LAYOUT.slot(reg).is_some() => {
                    if let Some((proof, at)) = &mut proof {
                        proof.reads.entry(reg).or_insert(*at);
                    } else {
                        let slot = X86_LAYOUT.slot(reg).expect("status carrier");
                        let check = Op::Observe(ObservationOp::RequireValid(slot));
                        let out = &mut blocks[current.0 as usize].insts;
                        if out.last().is_none_or(|i| i.op != check) {
                            guard_source(&mut unit.provenance, &source, original, Site::Inst(current, out.len()));
                            out.push(Inst { results: vec![], op: check, args: vec![] });
                        }
                    }
                }
                _ => {
                    if let Some(&vid) = tracking.inst_valid_id.get(&(first, index)) {
                        valid_target = Some(vid);
                    } else if !inst.op.is_total_pure()
                        && let Some(cond) = combine_valid(&inst.args, &tracking.shadows, &mut blocks[current.0 as usize].insts, &mut alloc)?
                    {
                        current = emit_guard(blocks, &mut unit.provenance, current, cond, &source, original);
                    }
                }
            }
            let body = &mut blocks[current.0 as usize];
            unit.provenance.copy_site(&source, original, Site::Inst(current, body.insts.len()));
            if let Some(vid) = valid_target {
                let mut valid_insts = Vec::new();
                emit_validity_binding(&inst, vid, &tracking.shadows, &mut valid_insts, &mut alloc)?;
                body.insts.push(inst);
                body.insts.extend(valid_insts);
            } else {
                body.insts.push(inst);
            }
        }
        let term_args: Vec<Operand> = match &term {
            Term::BranchIf { cond, .. } => vec![cond.clone()],
            Term::Return(values) => values.clone(),
            Term::Call { context, target, .. } | Term::IndirectJump { context, target } => vec![context.clone(), target.clone()],
            Term::Jump(_) | Term::TrapExit(_) => Vec::new(),
        };
        if let Some(cond) = combine_valid(&term_args, &tracking.shadows, &mut blocks[current.0 as usize].insts, &mut alloc)? {
            current = emit_guard(blocks, &mut unit.provenance, current, cond, &source, Site::Term(first));
        }
        for edge in term.edges_mut() {
            if let Some(indices) = tracking.param_slots.get(&edge.block) {
                for &n in indices { edge.args.push(status_bit_validity(&edge.args[n], &tracking.shadows)); }
            }
        }
        blocks[current.0 as usize].term = term;
        unit.provenance.copy_site(&source, Site::Term(first), Site::Term(current));
        if current != first {
            unit.exits.remap_blocks(|id| Some(if id == first { current } else { id }));
        }
    }
    Ok(())
}

pub fn may_be_undefined(body: &ir_core::ast::Function, reg: RegId) -> bool {
    X86_LAYOUT.slot(reg).is_some_and(|slot| body.blocks.iter().flat_map(|b| &b.insts).any(|i| {
        i.op == Op::Observe(ObservationOp::Invalidate(slot))
            || i.op == Op::Observe(ObservationOp::WriteStatus(slot)) && !is_imm_bool(&i.args[1], true)
    }))
}

use ir_passes::{ReadOnlyImage, canonicalize};
/// Normalize reads of one machine instruction before linking. A zeroing
/// XOR has no input; an earlier instruction reading that register still
/// must fault if it is unbound. Every output site has the same source PC.
pub fn normalize_x86(unit: &mut Lifted, observation: &ir_passes::ObservationContract) -> Result<(), String> {
    let bundle = unit.provenance.values().next().cloned().ok_or("x86 instruction has no provenance")?;
    let input = ir_passes::VerifiedBody::new(unit.function.clone(), unit.provenance.clone(), observation)?;
    let result = canonicalize(input, &ReadOnlyImage::new(&[])?)?;
    unit.exits.remap_blocks(|id| result.terminators.iter().position(|&old| old == id).map(|i| BlockId(i as u32)));
    (unit.function, unit.provenance) = result.transformed.body.into_parts();
    for (id, block) in unit.function.blocks.iter().enumerate() {
        let id = BlockId(id as u32);
        unit.provenance.extend((0..block.insts.len()).map(|i| (Site::Inst(id, i), bundle.clone())));
        unit.provenance.insert(Site::Term(id), bundle.clone());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalized_cmpxchg_preserves_the_surviving_sequential_exit() -> Result<(), String> {
        use arch_common::{Lifter, Window};
        use ir_core::provenance::Address;
        let address = Address { context: arch_common::registers::x86::LONG, pc: 0x1000 };
        // cmpxchg eax, ecx always compares eax to itself.
        let mut unit = arch_x86::X86.lift(Window { address, bytes: &[0x0f, 0xb1, 0xc8] })?;
        let before = unit.function.blocks.len();
        normalize_x86(&mut unit, &ir_passes::CANONICAL)?;
        assert!(unit.function.blocks.len() < before);
        unit.bind_origins(address);
        let exit = unit.function.blocks.iter().position(|b| matches!(b.term, Term::IndirectJump { .. }))
            .ok_or("missing sequential exit")?;
        let exit = BlockId(exit as u32);
        assert!(unit.exits.is_fallthrough(exit));
        assert_eq!(unit.provenance.transfer(exit).ok_or("missing transfer")?.exit_role, ExitRole::Fallthrough);
        Ok(())
    }

    #[test]
    fn admitted_call_invalidates_status_at_the_resume() -> Result<(), String> {
        use arch_common::{Lifter, Window};
        use ir_core::provenance::Address;
        let entry = Address { context: arch_common::registers::x86::LONG, pc: 0x1000 };
        // call 0x1100; setz al; ret. A raw link sees only the jump to 0x1100.
        let bytes = [0xe8, 0xfb, 0, 0, 0, 0x0f, 0x94, 0xc0, 0xc3];
        let result = ir_analysis::discover::discover_checked(
            entry, &arch_common::abi::SYSV, &[], ir_analysis::discover::Limits { max_functions: 1, ..Default::default() },
            |_, address| {
                let Some(bytes) = bytes.get(address.pc.wrapping_sub(entry.pc) as usize..).filter(|b| !b.is_empty())
                    else { return Ok(None) };
                arch_x86::X86.lift(Window { address, bytes }).map(Some)
            }, &ir_passes::CANONICAL, |body, source| {
                let mut graph = Lifted::new(body.clone(), source.clone(), 0);
                guard(&mut graph)?;
                let resume = Address { pc: 0x1005, context: arch_common::registers::x86::LONG };
                assert!(graph.provenance.records().any(|(site, record)| {
                    let origin = record.origin();
                    let Site::Inst(block, i) = site else { return false };
                    matches!(origin, SiteOrigin::Derived(m) if m.window_address == resume)
                        && matches!(graph.function.blocks[block.0 as usize].insts[i].op, Op::Observe(ObservationOp::RequireValid(_)))
                }));
                check_discovered(body, source)
            },
        );
        assert_eq!(result.err().as_deref(), Some("possibly undefined status read at 0x1005"));
        Ok(())
    }

    #[test]
    fn guarded_status_read_preserves_the_sequential_exit() -> Result<(), String> {
        let body = ir_core::text::parse("fn @guarded() -> () {
            entry:
              %flag:bv1 = read_reg[20, bv1]
              ret
        }")?;
        let exits = arch_common::Exits::new(arch_common::Transfer::Other, [Some(BlockId(0)), None]);
        let mut unit = Lifted::new(body, Default::default(), 0).with_exits(exits);
        guard(&mut unit)?;
        let exit = (0..unit.function.blocks.len()).map(|i| BlockId(i as u32))
            .find(|&block| unit.exits.is_fallthrough(block)).expect("sequential exit");
        assert_eq!(exit, BlockId(0));
        assert_eq!(unit.function.blocks[0].insts[0].op,
            Op::Observe(ObservationOp::RequireValid(X86_LAYOUT.slot(ZF).expect("zero flag"))));
        assert!(matches!(unit.function.blocks[exit.0 as usize].term, Term::Return(_)));
        Ok(())
    }

    #[test]
    fn maximum_ssa_id_allocates_free_lower_id_without_wrapping() -> Result<(), String> {
        let body = ir_core::text::parse("fn @status() -> () {
            entry:
              %0:bv64 = read_reg[0, bv64]
              %4294967295:bv1 = read_reg[20, bv1]
              ret
        }")?;
        ir_core::verify::verify(&body)?;
        let mut unit = Lifted::new(body, Default::default(), 0);
        guard(&mut unit)?;
        ir_core::verify::verify_with_layout(&unit.function, &X86_LAYOUT)?;
        Ok(())
    }

    #[test]
    fn select_and_join_undefined_flag_preserve_defined_arms_and_remove_sentinel() -> Result<(), String> {
        let body = ir_core::text::parse("fn @shift_like(%c: bv1) -> () {
            entry:
              %u:bv16 = read_input[0, bv16]
              %b:bv1 = extract[11, bv1] %u
              %s:bv1 = select %c, 1:bv1, %b
              write_reg[22, bv1] %s
              ret
        }")?;
        ir_core::verify::verify(&body)?;
        let mut unit = Lifted::new(body, Default::default(), 0);
        guard(&mut unit)?;
        ir_core::verify::verify_with_layout(&unit.function, &X86_LAYOUT)?;
        assert!(may_be_undefined(&unit.function, OF));
        assert!(!unit.function.blocks.iter().flat_map(|b| &b.insts)
            .any(|i| i.op == Op::ReadInput(UNDEFINED_FLAGS, Width::B16)));
        Ok(())
    }
}

