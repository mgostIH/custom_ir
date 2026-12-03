use std::collections::{BTreeMap, BTreeSet, VecDeque};

use arch_common::Abi;
use ir_core::{MemoryContract, ast::*, memory::RegisterEffect, provenance::Address, verify::verify};

use crate::{discover::{DiagnosticKind, Discovery, EdgeEvidence}, extract::destination, frame::{self, FrameContract}};

/// Argument registers that the canonical callee body may consume before an
/// explicit overwrite. A missing entry means no narrower claim. This is not a
/// purity, termination, return-value, or clobber proof. Use only with the same
/// machine image, independently admitted code, normal memory and ABI used for
/// discovery; there is no support for relocated/cross-image reuse.
#[derive(Default)]
pub struct CalleeInputs {
    args: Vec<RegId>,
    narrowed: BTreeMap<Address, BTreeSet<RegId>>,
}

impl CalleeInputs {
    pub fn len(&self) -> usize { self.narrowed.len() }
    pub fn is_empty(&self) -> bool { self.narrowed.is_empty() }
    pub fn get(&self, address: &Address) -> Option<&BTreeSet<RegId>> { self.narrowed.get(address) }

    pub(super) fn for_abi(&self, address: &Address, abi: &Abi<'_>) -> Option<&BTreeSet<RegId>> {
        if abi.args == self.args { self.get(address) } else { None }
    }

    /// Solve from conservative full input sets. Only verified whole bodies can
    /// narrow a set. Missing child bodies, incomplete local code and unresolved
    /// transfers are never observations of only the paths discovered so far.
    pub fn recover(discovery: &Discovery, abi: &Abi<'_>) -> Result<Self, String> {
        if abi.args.len() > u64::BITS as usize { return Err("callee-input analysis supports at most 64 ABI arguments".into()); }
        let registers: BTreeMap<_, _> = abi.args.iter().enumerate().map(|(i, &r)| (r, 1u64 << i)).collect();
        let bit = |r: RegId| registers.get(&r).copied().unwrap_or(0);
        let all: u64 = registers.values().fold(0, |a, b| a | b);
        let mut incomplete: BTreeSet<_> = discovery.diagnostics.iter().filter(|d| !matches!(d.kind,
            DiagnosticKind::MachineReturn | DiagnosticKind::ResidualIndirect
        )).map(|d| d.function).collect();
        incomplete.extend(discovery.edges().iter().filter(|e| !matches!(e.evidence,
            EdgeEvidence::Direct | EdgeEvidence::RomStatic { .. }
        )).map(|e| e.function));
        let complete: Vec<_> = discovery.functions.iter().filter(|(a, _)| !incomplete.contains(a)).collect();
        let indices: BTreeMap<_, _> = complete.iter().enumerate().map(|(i, (a, _))| (**a, i)).collect();
        let mut callers = vec![vec![]; complete.len()];
        let mut bodies = Vec::with_capacity(complete.len());
        for (i, (&address, f)) in complete.iter().copied().enumerate() {
            verify(f)?;
            let recovered = if f.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. })) {
                Some(frame::recover_verified(f, abi, FrameContract::AbiPrivateLocals, Some(address.context))?)
            } else { None };
            let mut predecessors = vec![vec![]; f.blocks.len()];
            let mut nodes = Vec::with_capacity(f.blocks.len());
            for (n, b) in f.blocks.iter().enumerate() {
                let mut reads = 0;
                let mut writes = 0;
                for inst in b.insts.iter().rev() {
                    if let Op::ReadReg(r, _) = inst.op {
                        reads |= bit(r);
                    } else if let Op::WriteReg(r, _) = inst.op {
                        reads &= !bit(r);
                        writes |= bit(r);
                    } else if MemoryContract::Normal.register_effect(&inst.op) != RegisterEffect::Preserve {
                        reads = all;
                    }
                }
                let term = match &b.term {
                    Term::Call { .. } => {
                        match destination(&b.term).and_then(|a| indices.get(&a).copied()) {
                            Some(target) => { callers[target].push(i); Use::Call(target) }
                            None => Use::All,
                        }
                    }
                    Term::IndirectJump { .. } if recovered.as_ref().is_some_and(|r| r.machine_returns.contains_key(&BlockId(n as u32))) => Use::None,
                    Term::IndirectJump { .. } | Term::TrapExit(_) => Use::All,
                    Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) => Use::None,
                };
                for edge in b.term.edges() { predecessors[edge.block.0 as usize].push(n); }
                nodes.push(Node { reads, writes, term, successors: {
                    let mut edges = b.term.edges().map(|e| e.block.0 as usize);
                    [edges.next(), edges.next()]
                }});
            }
            bodies.push(Body { nodes, predecessors });
        }
        let mut demanded = vec![all; bodies.len()];
        let mut pending: VecDeque<_> = (0..bodies.len()).rev().collect();
        let mut queued = vec![true; bodies.len()];
        while let Some(i) = pending.pop_front() {
            queued[i] = false;
            let need = bodies[i].entry(all, &demanded);
            debug_assert_eq!(need & !demanded[i], 0);
            if need == demanded[i] { continue; }
            demanded[i] = need;
            for &caller in &callers[i] {
                if !std::mem::replace(&mut queued[caller], true) { pending.push_back(caller); }
            }
        }
        let narrowed = complete.into_iter().zip(demanded).filter(|(_, need)| *need != all).map(|((&a, _), need)| {
            (a, abi.args.iter().copied().filter(|&r| need & bit(r) != 0).collect())
        }).collect();
        Ok(Self { args: abi.args.to_vec(), narrowed })
    }
}

enum Use { None, All, Call(usize) }

struct Node {
    reads: u64,
    writes: u64,
    term: Use,
    successors: [Option<usize>; 2],
}

struct Body { nodes: Vec<Node>, predecessors: Vec<Vec<usize>> }

impl Body {
    fn entry(&self, all: u64, demanded: &[u64]) -> u64 {
        let mut incoming = vec![0; self.nodes.len()];
        let mut pending: VecDeque<_> = (0..self.nodes.len()).rev().collect();
        let mut queued = vec![true; self.nodes.len()];
        while let Some(i) = pending.pop_front() {
            queued[i] = false;
            let node = &self.nodes[i];
            let term = match node.term { Use::None => 0, Use::All => all, Use::Call(target) => demanded[target] };
            let after = node.successors.into_iter().flatten().fold(term, |acc, b| acc | incoming[b]);
            // Neither known nor unknown calls prove that a register is overwritten.
            let need = node.reads | (after & !node.writes);
            if need != incoming[i] {
                incoming[i] = need;
                if incoming[0] == all { return all; }
                for &p in &self.predecessors[i] {
                    if !std::mem::replace(&mut queued[p], true) { pending.push_back(p); }
                }
            }
        }
        incoming[0]
    }
}
