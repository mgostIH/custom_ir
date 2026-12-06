use super::{Addr, At, Fact, Reg, SliceMarks, arithmetic_end, arithmetic_start, clean, indexed, list, relation};
use ir_analysis::{Node, effects::Effects, layout::Layout, stride::{IndexKind, Induction}, value::AbsVal};
use crate::dossier::Input;
use ir_analysis::value::{SatSample, SatStatus};
use ir_core::{
    ast::{Binding, BlockId, Function, Op, Operand, Term, ValueId, Width},
    provenance::{Address, Provenance, Site},
    text::display_inst,
};
use ir_index::display::Offset;
use std::{collections::{BTreeMap, HashMap}, io::{self, Write}};

pub(super) fn header(out: &mut impl Write, input: &Input<'_>, function: Address, body: &Function) -> io::Result<()> {
    let name = input.supplements.project.and_then(|project| project.function_name(function))
        .or_else(|| input.supplements.names.and_then(|m| m.get(&function)).map(String::as_str))
        .unwrap_or(body.name.as_str());
    write!(out, "L1 @{} {name:?}(", Addr(function))?;
    list(out, &body.params, ", ", |out, param| write!(out, "{param}"))?;
    write!(out, ") -> (")?;
    list(out, &body.returns, ", ", |out, width| write!(out, "{width}"))?;
    writeln!(out, ") {{")
}

#[derive(Default)]
pub(super) struct Listing<'a> {
    pub marks: Option<&'a SliceMarks<'a>>,
    pub restricted: bool,
    pub clean_effects: Option<&'a BTreeMap<Address, Effects>>,
}

pub(super) fn body(
    out: &mut impl Write, input: &Input<'_>, function: Address, body: &Function, layout: &Layout<'_>,
    Listing { marks, restricted, clean_effects }: Listing<'_>,
) -> io::Result<()> {
    let p = input.provenance.get(&function);
    let ranges = input.analysis.ranges.get(&function);
    let frame = input.analysis.frames.get(&function);
    let in_slice = |site| marks.is_some_and(|marks| marks.sites.contains(&site));
    let inductions = input.analysis.inductions.get(&function).map(Vec::as_slice).unwrap_or_default();
    let mut induction_vars = BTreeMap::new();
    for induction in inductions { induction_vars.insert(induction.variable, induction); }
    let mut samples = BTreeMap::<_, Vec<_>>::new();
    for sample in input.supplements.sat.iter().filter(|sample| sample.function == function) {
        samples.entry(sample.block).or_default().push(sample);
    }
    let compare: HashMap<_, _> = body.blocks.iter().flat_map(|block| &block.insts)
        .filter_map(|inst| match (&inst.op, inst.results.as_slice(), inst.args.as_slice()) {
            (Op::Binary(op), [result], [lhs, rhs]) if op.is_comparison() => Some((result.id, [lhs, rhs])),
            _ => None,
        }).collect();
    let mut relevant = Vec::new();
    let mut relation_values = Vec::new();
    let mut predecessors = None;
    let mut live_predecessors = Vec::new();
    let dead = clean_effects.and_then(|effects| clean::dead_at_calls(input, body, effects));
    // Only calculate SSA aliases for bases actually described in an indexed access.
    let mut bases: BTreeMap<Node, Option<ValueId>> = input.analysis.strided.range(
        (function, Site::Inst(BlockId(0), 0))..=(function, Site::Term(BlockId(u32::MAX))),
    ).filter(|(_, stride)| stride.constant_base.is_none()).map(|(_, stride)| (stride.base, None)).collect();
    if !bases.is_empty() {
        for (&(_, id), node) in input.analysis.values.range((function, ValueId(0))..=(function, ValueId(u32::MAX))) {
            if let Some(base) = bases.get_mut(node) { base.get_or_insert(id); }
        }
    }
    for param in &body.params {
        let mut notes = Notes::new(out);
        binding(&mut notes, input, layout, function, param, false, None)?;
        if notes.started { writeln!(out)?; }
    }
    for (index, block) in body.blocks.iter().enumerate() {
        let block_id = BlockId(index as u32);
        if restricted && !marks.is_some_and(|marks| marks.blocks.contains(&block_id)) { continue; }
        let reachable = ranges.is_some_and(|ranges| ranges.reachable(block_id));
        write!(out, "  bb{index}")?;
        if !block.params.is_empty() {
            write!(out, "(")?;
            list(out, &block.params, ", ", |out, param| write!(out, "{param}"))?;
            write!(out, ")")?;
        }
        write!(out, ":")?;
        let mut notes = Notes::new(out);
        for param in &block.params {
            binding(&mut notes, input, layout, function, param, true, induction_vars.get(&param.id).copied())?;
        }
        if ranges.is_some() && !reachable { write!(notes.next()?, "unreachable")?; }
        writeln!(out)?;
        let dead = dead.as_ref().map_or(0, |dead| dead[index]);
        let hidden = clean::suffix_start(block, dead);
        for (index, inst) in block.insts.iter().enumerate() {
            let site = Site::Inst(block_id, index);
            let selected = in_slice(site);
            if restricted && !selected { continue; }
            if !selected && index >= hidden && let Op::WriteReg(reg, _) = inst.op
                && dead & clean::mask(input, reg) != 0
            {
                continue;
            }
            let location = (function, site);
            let literal = input.analysis.immutable_literals.get(&location);
            write!(out, "    {}", display_inst(inst, input.supplements.reg_names))?;
            let mut notes = Notes::new(out);
            if selected { write!(notes.next()?, "in-slice {}", At(site))?; }
            note_provenance(&mut notes, p, site)?;
            if let Some(literal) = literal {
                let out = notes.next()?;
                write!(out, "immutable [{}] => ", indexed::address(input, literal.address))?;
                match literal.value.as_biguint() {
                    Some(value) => write!(out, "{value:#x}")?,
                    None => write!(out, "{:#x}", literal.value.low_u64())?,
                }
                write!(out, " (successful read)")?;
            }
            if let Some(access) = input.analysis.constant_accesses.get(&location) {
                let hw = input.supplements.hardware.and_then(|hw| hw(access.address, access.field.width));
                let immediate = inst.args.first().is_some_and(|arg| matches!(arg, Operand::Imm(bits) if bits.width().bits() <= 64 && bits.low_u64() == access.address));
                if let Some(hw) = hw {
                    write!(notes.next()?, "MMIO {hw:?} [{}]", indexed::address(input, access.address))?;
                } else if literal.is_none() && (!immediate || indexed::has_label(input, access.address)) {
                    write!(notes.next()?, "addr={}", indexed::address(input, access.address))?;
                }
            }
            if let Some(strided) = input.analysis.strided.get(&location) {
                let width = ranges.and_then(|ranges| ranges.operand(block_id, &inst.args[0])).map(AbsVal::width);
                strided_note(notes.next()?, input, strided, bases.get(&strided.base).copied().flatten(), width)?;
            }
            for result in &inst.results {
                let show_fact = literal.is_none() && !matches!(inst.op, Op::Const(_));
                binding(&mut notes, input, layout, function, result, show_fact, None)?;
            }
            writeln!(out)?;
        }
        let site = Site::Term(block_id);
        let selected = in_slice(site);
        if restricted && !selected { continue; }
        write!(out, "    {}", block.term)?;
        let mut notes = Notes::new(out);
        if selected { write!(notes.next()?, "in-slice {}", At(site))?; }
        note_provenance(&mut notes, p, site)?;
        if let Some(proof) = frame.and_then(|frame| frame.machine_returns.get(&block_id)) {
            write!(notes.next()?, "machine-return (proved under ABI)")?;
            if let Some(reg) = proof.scratch {
                write!(notes.out, "; return scratch={}", Reg(input.supplements.reg_names, reg))?;
            }
        }
        if matches!(block.term, Term::Call { .. }) {
            note_indirect(&mut notes, input, function, p, site)?;
        }
        if let Term::Call { context, target, .. } = &block.term
            && let Some(target_addr) = input.analysis.calls.get(&(function, block_id)).and_then(|call| call.target) {
            let name = input.supplements.names.and_then(|m| m.get(&target_addr));
            if name.is_some() || !matches!((context, target), (Operand::Imm(_), Operand::Imm(_))) {
                write!(notes.next()?, "call target={}", Addr(target_addr))?;
                if let Some(name) = name { write!(notes.out, " {name:?}")?; }
            }
        }
        if let Some(ranges) = ranges.filter(|_| reachable) {
            relevant.clear();
            block.term.visit_operands(|arg| {
                if let Operand::Value(value) = *arg { relevant.push(value); }
            });
            if let Term::BranchIf { cond: Operand::Value(cond), .. } = block.term
                && let Some(args) = compare.get(&cond) {
                relevant.extend(args.iter().filter_map(|arg| match arg { Operand::Value(id) => Some(*id), _ => None }));
            }
            relevant.sort_unstable();
            relevant.dedup();
            for &id in &relevant {
                if let Some(fact) = ranges.operand(block_id, &Operand::Value(id))
                    && fact != AbsVal::top(fact.width()) && Some(fact) != def_fact(input, function, id) {
                    write!(notes.next()?, "term %{id_num} {fact}", id_num = id.0, fact = Fact(fact))?;
                }
            }
            let mut have_live_predecessors = false;
            let mut have_local_values = false;
            for (lhs, rhs, cmp) in ranges.relations(block_id) {
                // Keep relations that explain this block, or that first become
                // guaranteed here. Compare to predecessor terminators, not
                // output order: incomparable branches can each add evidence.
                if !have_local_values {
                    relation_values.clear();
                    relation_values.extend(&relevant);
                    relation_values.extend(block.params.iter().map(|param| param.id));
                    for (i, inst) in block.insts.iter().enumerate() {
                        if !restricted || in_slice(Site::Inst(block_id, i)) {
                            relation_values.extend(inst.results.iter().map(|result| result.id));
                            relation_values.extend(inst.args.iter().filter_map(value_id));
                        }
                    }
                    relation_values.sort_unstable();
                    have_local_values = true;
                }
                let local = relation_values.binary_search(&lhs).is_ok() || relation_values.binary_search(&rhs).is_ok();
                if !local && index != 0 && !have_live_predecessors {
                    let predecessors = predecessors.get_or_insert_with(|| cfg_predecessors(body));
                    live_predecessors.clear();
                    live_predecessors.extend(predecessors[index].iter().filter_map(|&(from, edge)| {
                        ranges.reachable_edge(body, from, edge).then_some(from)
                    }));
                    have_live_predecessors = true;
                }
                let inherited = !local && have_live_predecessors && !live_predecessors.is_empty()
                    && live_predecessors.iter().all(|&from| ranges.relation(from, lhs, rhs, cmp));
                if !inherited {
                    write!(notes.next()?, "term %{} {} %{}", lhs.0, relation(cmp), rhs.0)?;
                }
            }
        }
        if let Some(samples) = samples.get(&block_id) {
            for sample in samples { sat_note(notes.next()?, sample)?; }
        }
        writeln!(out)?;
    }
    writeln!(out, "}}")
}

/// The function-level parts of [`body`] without any block listing: entry
/// parameter notes and supplied SAT samples (by block), then the omission line.
pub(super) fn summary(
    out: &mut impl Write, input: &Input<'_>, function: Address, body: &Function, layout: &Layout<'_>, reason: &str,
) -> io::Result<()> {
    for param in &body.params {
        let mut notes = Notes::new(out);
        binding(&mut notes, input, layout, function, param, false, None)?;
        if notes.started { writeln!(out)?; }
    }
    let mut samples: Vec<_> = input.supplements.sat.iter().filter(|sample| sample.function == function).collect();
    samples.sort_by_key(|sample| sample.block);
    for sample in samples {
        write!(out, "  bb{}:", sample.block.0)?;
        sat_note(Notes::new(out).next()?, sample)?;
        writeln!(out)?;
    }
    writeln!(out, "  L1 blocks omitted ({reason})\n}}")
}

fn value_id(operand: &Operand) -> Option<ValueId> {
    match operand { Operand::Value(id) => Some(*id), Operand::Imm(_) => None }
}

pub(super) fn cfg_predecessors(body: &Function) -> Vec<Vec<(BlockId, usize)>> {
    let mut predecessors = vec![Vec::new(); body.blocks.len()];
    for (from, block) in body.blocks.iter().enumerate() {
        for (index, edge) in block.term.edges().enumerate() {
            predecessors[edge.block.0 as usize].push((BlockId(from as u32), index));
        }
    }
    predecessors
}

struct Notes<'a, W> {
    out: &'a mut W,
    started: bool,
}

impl<'a, W: Write> Notes<'a, W> {
    fn new(out: &'a mut W) -> Self { Self { out, started: false } }
    fn next(&mut self) -> io::Result<&mut W> {
        if self.started { write!(self.out, "; ")?; }
        else { write!(self.out, "  // ")?; self.started = true; }
        Ok(self.out)
    }
}

fn note_provenance<W: Write>(notes: &mut Notes<'_, W>, map: Option<&Provenance>, site: Site) -> io::Result<()> {
    if let Some(bundle) = map.and_then(|map| map.get(&site)).filter(|bundle| !bundle.is_empty()) {
        // Unlike a summary witness, the instruction line carries the whole bundle.
        let out = notes.next()?;
        write!(out, "@")?;
        list(out, &**bundle, "+", |out, source| write!(out, "{}", Addr(source.address)))?;
    }
    Ok(())
}

fn note_indirect<W: Write>(
    notes: &mut Notes<'_, W>, input: &Input<'_>, function: Address, provenance: Option<&Provenance>, site: Site,
) -> io::Result<()> {
    let Some(index) = input.supplements.index else { return Ok(()); };
    // The index keys a call by the first source instruction of its terminator,
    // including the first halfword of a Thumb BL to a register trampoline.
    let Some(source) = provenance.and_then(|map| map.get(&site)).and_then(|bundle| bundle.first()) else { return Ok(()); };
    for edge in index.indirect_at(function, source.address) {
        let confidence = match edge.kind.as_str() {
            "indirect:table" | "indirect:constant" => "exhaustive",
            "indirect:table_run" | "indirect:field" | "indirect:param" => "corroborated",
            _ => continue,
        };
        let target = edge.target.into();
        let out = notes.next()?;
        write!(out, "indexed {} ({confidence})", edge.kind)?;
        if let Some(address) = edge.location {
            write!(out, " from {}", indexed::address(input, address))?;
        }
        write!(out, " -> {}", Addr(target))?;
        let name = input.supplements.project.and_then(|project| project.function_name(target))
            .or_else(|| input.supplements.names.and_then(|names| names.get(&target)).map(String::as_str))
            .or_else(|| index.function_name(target));
        if let Some(name) = name { write!(out, " {name:?}")?; }
    }
    Ok(())
}

fn def_fact(input: &Input<'_>, function: Address, id: ValueId) -> Option<AbsVal> {
    input.analysis.values.get(&(function, id)).and_then(|node| input.analysis.facts.get(node)).copied()
}

fn binding<W: Write>(notes: &mut Notes<'_, W>, input: &Input<'_>, layout: &Layout<'_>, function: Address,
    binding: &Binding, show_fact: bool, induction: Option<&Induction>,
) -> io::Result<()> {
    let node = input.analysis.values.get(&(function, binding.id)).copied();
    let fact = if show_fact { node.and_then(|node| input.analysis.facts.get(&node)).copied() } else { None }
        .filter(|&value| value != AbsVal::top(value.width()));
    let ty = node.and_then(|node| super::objects::annotation(layout, node));
    if ty.is_some() || fact.is_some() || induction.is_some() {
        let out = notes.next()?;
        write!(out, "%{}", binding.id.0)?;
        if let Some(ty) = ty {
            write!(out, " {ty}")?;
            if let Some(node) = node { super::objects::conflicts(out, layout, node, function)?; }
        }
        if let Some(fact) = fact { write!(out, " {}", Fact(fact))?; }
        if let Some(induction) = induction {
            write!(out, " induction {}{:+}{:+}*k (k=backedges, mod {})", induction.initial, induction.offset, induction.step, binding.width)?;
        }
    }
    Ok(())
}

fn strided_note(out: &mut impl Write, input: &Input<'_>, access: &ir_analysis::StridedAccess, base: Option<ValueId>, width: Option<Width>) -> io::Result<()> {
    write!(out, "strided ")?;
    arithmetic_start(out, access.arithmetic)?;
    if let Some(base) = access.constant_base { write!(out, "{}", indexed::address(input, base))?; }
    else if let Some(base) = base { write!(out, "%{}", base.0)?; }
    else { write!(out, "node#{}", access.base.0)?; }
    if access.offset != 0 { write!(out, "{}", Offset(i128::from(access.offset)))?; }
    match access.index_kind {
        IndexKind::Value => write!(out, "{:+}*%{}", access.stride, access.index.0)?,
        IndexKind::Iteration => write!(out, "{:+}*k (k via phi %{})", access.stride, access.index.0)?,
    }
    arithmetic_end(out, access.arithmetic, width)?;
    if let Some((lo, hi)) = access.count_bound { write!(out, "; index-bounds={lo}..{hi}")?; }
    if let Some(bound) = access.symbolic_bound {
        write!(out, "; index {} %{}", relation(bound.relation), bound.rhs.0)?;
    }
    Ok(())
}

fn sat_note(out: &mut impl Write, sample: &SatSample) -> io::Result<()> {
    let status = match sample.status {
        SatStatus::Unreachable => "unreachable", SatStatus::NotProjected => "not projected; baseline only",
        SatStatus::Partial => "partial outer bounds", SatStatus::Complete => "optimal for projection",
    };
    write!(out, "SAT {}: {status} ({} queries", sample.operand, sample.calls)?;
    if sample.projection_exact { write!(out, ", exact projection")?; }
    else if matches!(sample.status, SatStatus::Partial | SatStatus::Complete) { write!(out, ", abstract projection")?; }
    write!(out, ")")?;
    if let Some(baseline) = sample.baseline { write!(out, " baseline {}", Fact(baseline))?; }
    if let Some(outer) = sample.outer {
        if Some(outer) != sample.baseline { write!(out, " outer {}", Fact(outer))?; }
        else { write!(out, " outer unchanged")?; }
    }
    if !sample.witnesses.is_empty() {
        write!(out, " witnesses ")?;
        list(out, &sample.witnesses, ",", |out, value| write!(out, "{value:#x}"))?;
    }
    Ok(())
}
