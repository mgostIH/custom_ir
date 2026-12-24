use super::{Focus, Input, RegId, SliceDirection};
use ir_analysis::{AccessKind, slice::MemoryPolicy};
use arch_common::ReturnAddress;
use ir_core::{
    ast::{BlockId, Function, Op, Term},
    memory::RegisterEffect,
    provenance::{Address, Site},
};
use std::collections::{BTreeMap, BTreeSet};

/// Name only ABI registers and registers mentioned by these bodies. Unrelated
/// registers and architecture-specific holes need not be probed by the caller.
pub(super) fn register_names(input: &Input<'_>) -> BTreeMap<u16, &'static str> {
    let Some(name) = input.supplements.reg_names else { return BTreeMap::new() };
    let abi = input.abi;
    let mut ids = BTreeSet::from([abi.stack_pointer]);
    ids.extend(abi.all_arg_registers_with_companions().chain(abi.all_result_registers_with_companions()).chain(abi.callee_saved.iter().copied()));
    match abi.return_address {
        ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. } => { ids.insert(reg); }
        ReturnAddress::Stack { .. } | ReturnAddress::None => {}
    }
    for inst in input.functions.values().flat_map(|f| &f.blocks).flat_map(|b| &b.insts) {
        if let Op::ReadReg(reg, _) | Op::WriteReg(reg, _) = inst.op { ids.insert(reg); }
    }
    ids.into_iter().filter_map(|reg| Some((reg.0, name(reg)?))).collect()
}

#[derive(Clone, Copy)]
enum Query { Return, Hardware, Register(RegId), Site(Site) }

impl Query {
    fn parse(input: &Input<'_>, seed: &str) -> Result<Self, String> {
        if let Some(name) = seed.strip_prefix("reg:") {
            if let Ok(id) = name.parse::<u16>() { return Ok(Self::Register(RegId(id))) }
            let lookup = input.supplements.reg_names.ok_or("no ISA register names supplied; use reg:<numeric ID>")?;
            // A register bank can be sparse; absence from the body (or a hole
            // in the numbering) is not evidence that a name is invalid.
            let mut ids = (0..=u16::MAX).filter(|&id| lookup(RegId(id)).is_some_and(|s| s.eq_ignore_ascii_case(name)));
            let id = ids.next().ok_or_else(|| format!("unknown register in this ISA: {name}"))?;
            if ids.next().is_some() { return Err(format!("ambiguous register name: {name}; use reg:<numeric ID>")) }
            return Ok(Self::Register(RegId(id)));
        }
        if let Some(site) = seed.strip_prefix("site:") {
            let (block, inst) = site.split_once(':').ok_or("expected site:bN:I or site:bN:term")?;
            let block = block.strip_prefix("bb").or_else(|| block.strip_prefix('b')).ok_or("expected bN")?;
            let id = BlockId(block.parse().map_err(|_| "invalid IR block index")?);
            return Ok(Self::Site(if inst == "term" { Site::Term(id) } else {
                Site::Inst(id, inst.parse().map_err(|_| "invalid IR instruction index")?)
            }));
        }
        match seed {
            "return" => Ok(Self::Return), "mmio" => Ok(Self::Hardware),
            _ => Err("slice seed must be return, reg:NAME, mmio or site:bN:I".into()),
        }
    }
}

type Seeds = BTreeSet<(Address, Site, SliceDirection, &'static str)>;

/// Walk *backwards* to the writes that may supply each ABI result at a proved
/// machine return. A definite register write kills earlier definitions; an
/// opaque event or call may replace OR preserve the old value. An entry value
/// is not a fabricated `WriteReg` site. Control/target is a separate seed.
fn result_writes(
    input: &Input<'_>, addr: Address, f: &Function, reverse: &[Vec<usize>], seeds: &mut Seeds,
) {
    let frame = &input.analysis.frames[&addr];
    for reg in input.abi.all_result_registers_with_companions().filter(|r| input.analysis.signatures[&addr].outputs.contains_key(r)) {
        let mut pending = frame.machine_returns.iter().filter(|(_, r)| r.scratch != Some(reg))
            .map(|(block, _)| block.0 as usize).collect::<Vec<_>>();
        let mut visited = vec![false; f.blocks.len()];
        while let Some(i) = pending.pop() {
            if std::mem::replace(&mut visited[i], true) { continue }
            let b = &f.blocks[i];
            let id = BlockId(i as u32);
            let mut killed = false;
            for (j, inst) in b.insts.iter().enumerate().rev() {
                if matches!(inst.op, Op::WriteReg(r, _) if r == reg) {
                    seeds.insert((addr, Site::Inst(id, j), SliceDirection::Backward, "reaching ABI result write"));
                    killed = true;
                    break;
                }
                if input.memory.register_effect(&inst.op) == RegisterEffect::Clobber {
                    seeds.insert((addr, Site::Inst(id, j), SliceDirection::Backward, "possible opaque result definition"));
                }
            }
            if !killed {
                for &pred in &reverse[i] {
                    if matches!(f.blocks[pred].term, Term::Call { .. }) {
                        seeds.insert((addr, Site::Term(BlockId(pred as u32)), SliceDirection::Backward, "possible call result definition"));
                    }
                    pending.push(pred);
                }
            }
        }
    }
}

/// Resolve an inspector selector in the exact analyzed site namespace, scoped
/// to the requested entries. Memory queries use only explicitly classified
/// hardware addresses, and never infer an IO register from a numeric range.
/// Each result is labeled separately: a slice of a register write is not a
/// slice of an entire machine state. Valid selectors may match zero sites.
pub fn query_focus(input: &Input<'_>, roots: &[Address], seed: &str) -> Result<Vec<Focus<'static>>, String> {
    let query = Query::parse(input, seed)?;
    let mut seeds = Seeds::new();
    for &addr in roots.iter().collect::<BTreeSet<_>>() {
        let f = input.functions.get(&addr).ok_or_else(|| format!("query root {} not discovered", ir_analysis::Pc::from(addr)))?;
        match query {
            Query::Site(site) => {
                let (id, index) = match site { Site::Term(id) => (id,None), Site::Inst(id, i) => (id,Some(i)) };
                let exists = f.blocks.get(id.0 as usize).is_some_and(|b| index.is_none_or(|i| i < b.insts.len()));
                if !exists { return Err(format!("{seed} does not exist in {}", ir_analysis::Pc::from(addr))) }
                seeds.insert((addr, site, SliceDirection::Backward, "queried L1 site"));
            }
            Query::Register(reg) => {
                for (i,b) in f.blocks.iter().enumerate() {
                    for (j, inst) in b.insts.iter().enumerate() {
                        let (direction, label) = if matches!(inst.op, Op::ReadReg(r, _) if r == reg) {
                            (SliceDirection::Forward, "register read")
                        } else if matches!(inst.op, Op::WriteReg(r, _) if r == reg) {
                            (SliceDirection::Backward, "register write")
                        } else {
                            continue;
                        };
                        seeds.insert((addr, Site::Inst(BlockId(i as u32), j), direction, label));
                    }
                }
            }
            Query::Return => {
                let machine = &input.analysis.frames[&addr].machine_returns;
                let mut reverse = if machine.is_empty() { Vec::new() } else { vec![Vec::new(); f.blocks.len()] };
                for (i, b) in f.blocks.iter().enumerate() {
                    let id = BlockId(i as u32);
                    if matches!(&b.term, Term::Return(_)) {
                        seeds.insert((addr, Site::Term(id), SliceDirection::Backward, "explicit return"));
                    } else if machine.contains_key(&id) {
                        seeds.insert((addr, Site::Term(id), SliceDirection::Backward, "ABI return control/target"));
                    }
                    if !reverse.is_empty() {
                        for edge in b.term.edges() { reverse[edge.block.0 as usize].push(i); }
                    }
                }
                if !reverse.is_empty() { result_writes(input, addr, f, &reverse, &mut seeds); }
            }
            Query::Hardware => {
                let Some(label) = input.supplements.hardware else { continue };
                for (&(_, site), access) in input.analysis.constant_accesses.range((addr, Site::Inst(BlockId(0),0))..)
                    .take_while(|((a,_),_)| *a == addr) {
                    if label(access.address, access.field.width).is_none() { continue }
                    let (direction, kind) = match access.field.access {
                        AccessKind::Load => (SliceDirection::Forward, "hardware read"),
                        AccessKind::Store => (SliceDirection::Backward, "hardware write"),
                    };
                    seeds.insert((addr, site, direction, kind));
                }
            }
        }
    }
    Ok(seeds.into_iter().map(|(function,seed,direction,label)| Focus {
        function, seed, direction, policy: MemoryPolicy::Generic, label,
    }).collect())
}
