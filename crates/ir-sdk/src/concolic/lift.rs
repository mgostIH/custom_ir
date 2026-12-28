//! Bounded multi-function lifting and W^X overlap checking for concolic exploration.

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    sync::Arc,
};

use ir_core::{
    ast::{BlockId, ContextId, Function, Operand, Term},
    provenance::{Address, Provenance, Site},
};
use ir_eval::sandbox::ResolvedFunction;
use ir_image::AdmittedImage;
use ir_sat::concolic::TargetGoal;

use crate::eval::{Guest, guard_loader_bytes, lift_body, unverified_instruction};

use super::host::{GuestLayout, MAX_CALLEES, RETURN_SENTINEL};

/// Lifted root function, optional bounded callees, and pre-link decoded code spans.
pub struct LiftedProgram {
    /// Linked root function and provenance.
    pub root: ResolvedFunction,
    /// Callee bodies indexed by entry address.
    pub callees: BTreeMap<Address, Function>,
    /// Provenance maps for each lifted callee.
    pub callee_provenance: BTreeMap<Address, Arc<Provenance>>,
    /// Architectural resume PCs keyed by `(caller_scope, call_terminator_site)`.
    pub call_returns: BTreeMap<(Option<Address>, Site), Address>,
    /// Pre-link decoded `(pc, byte_len)` windows across root and committed callees.
    ///
    /// Preserves instructions (such as MIPS delay slots) even when linking drops
    /// their provenance so W^X checks always fail closed.
    pub decoded_windows: Vec<(u64, usize)>,
}

fn normalize_zero_idioms(unit: &mut arch_common::Lifted) -> std::result::Result<(), String> {
    let Some(bundle) = unit.provenance.values().next().cloned() else {
        return Ok(());
    };
    let input = ir_passes::VerifiedBody::canonical(unit.function.clone(), unit.provenance.clone())?;
    let result = ir_passes::canonicalize(input, &ir_passes::ReadOnlyImage::new(&[])?)?;
    unit.exits.remap_blocks(|id| {
        result
            .terminators
            .iter()
            .position(|&old| old == id)
            .map(|i| BlockId(i as u32))
    });
    (unit.function, unit.provenance) = result.transformed.body.into_parts();
    for (id, block) in unit.function.blocks.iter().enumerate() {
        let id = BlockId(id as u32);
        unit.provenance
            .extend((0..block.insts.len()).map(|i| (Site::Inst(id, i), bundle.clone())));
        unit.provenance.insert(Site::Term(id), bundle.clone());
    }
    Ok(())
}

struct LiftedOne {
    resolved: ResolvedFunction,
    call_resumes: BTreeMap<Address, Address>,
    decoded_windows: Vec<(u64, usize)>,
}

fn lift_one(
    image: &AdmittedImage,
    guest: &Guest<'_, '_>,
    entry: Address,
) -> std::result::Result<LiftedOne, String> {
    let x86 = guest.x86();
    let mut call_resume_by_pc = BTreeMap::new();
    let mut decoded_windows = Vec::new();
    let resolved = lift_body(entry, guest.abi.pointer_width, crate::eval::CallNormalization::Preserve, |at| {
        if at.pc == RETURN_SENTINEL {
            return Ok(None);
        }
        let unit = guard_loader_bytes(
            image,
            at,
            || {
                let mut unit = match guest.decode_machine(entry, at)? {
                    Some(unit) => Some(unit),
                    None => guest.decode_machine(at, at)?,
                };
                if let Some(unit) = &mut unit {
                    if let Some((call_block, resume)) = unit.exits.call_site() {
                        if let Some(call_pc) = unit
                            .provenance
                            .get(&Site::Term(call_block))
                            .and_then(|bundle| bundle.last())
                            .map(|src| src.address)
                        {
                            call_resume_by_pc.insert(call_pc, resume);
                        }
                    } else if x86 {
                        normalize_zero_idioms(unit)?;
                    }
                }
                Ok(unit)
            },
            |bundle, len| Ok(Some(unverified_instruction(bundle, len))),
        )?;
        if let Some(unit) = &unit
            && unit.len > 0
        {
            decoded_windows.push((at.pc, unit.len));
        }
        Ok(unit)
    })?
    .ok_or_else(|| format!("no executable body at {:#x}", entry.pc))?;
    Ok(LiftedOne {
        resolved,
        call_resumes: call_resume_by_pc,
        decoded_windows,
    })
}

fn const_address(context: &Operand, target: &Operand) -> Option<Address> {
    let (Operand::Imm(ctx), Operand::Imm(pc)) = (context, target) else {
        return None;
    };
    Some(Address {
        context: ContextId(ctx.low_u64() as u32),
        pc: pc.low_u64(),
    })
}

/// Lift the root function and up to `inline_depth` levels of direct callees.
pub fn lift_program(
    image: &AdmittedImage,
    guest: &Guest<'_, '_>,
    entry: Address,
    inline_depth: usize,
) -> std::result::Result<LiftedProgram, String> {
    let LiftedOne {
        resolved: root,
        call_resumes: mut call_resume_by_pc,
        mut decoded_windows,
    } = lift_one(image, guest, entry)?;
    let mut callees = BTreeMap::new();
    let mut callee_provenance = BTreeMap::new();
    let mut call_returns = BTreeMap::new();
    if inline_depth == 0 {
        return Ok(LiftedProgram {
            root,
            callees,
            callee_provenance,
            call_returns,
            decoded_windows,
        });
    }

    struct PendingLift {
        scope: Option<Address>,
        depth: usize,
        function: Arc<Function>,
        provenance: Arc<Provenance>,
    }
    let mut queue = VecDeque::from([PendingLift {
        scope: None,
        depth: 0,
        function: Arc::clone(&root.function),
        provenance: Arc::clone(&root.provenance),
    }]);
    let mut visited_callees = BTreeSet::new();

    while let Some(PendingLift {
        scope,
        depth,
        function,
        provenance,
    }) = queue.pop_front()
    {
        for (idx, block) in function.blocks.iter().enumerate() {
            let Term::Call {
                context, target, ..
            } = &block.term
            else {
                continue;
            };
            let site = Site::Term(BlockId(idx as u32));
            if let Some(call_pc) = provenance
                .get(&site)
                .and_then(|bundle| bundle.last())
                .map(|src| src.address)
                && let Some(&resume_pc) = call_resume_by_pc.get(&call_pc)
            {
                call_returns.insert((scope, site), resume_pc);
            }
            if depth >= inline_depth {
                continue;
            }
            let Some(callee_addr) = const_address(context, target) else {
                continue;
            };
            if !visited_callees.insert(callee_addr) {
                continue;
            }
            if callees.len() >= MAX_CALLEES {
                return Err(format!("exceeded {MAX_CALLEES} lifted callees"));
            }
            if let Ok(LiftedOne {
                resolved,
                call_resumes: callee_resumes,
                decoded_windows: callee_windows,
            }) = lift_one(image, guest, callee_addr)
            {
                call_resume_by_pc.extend(callee_resumes);
                decoded_windows.extend(callee_windows);
                callees.insert(callee_addr, resolved.function.as_ref().clone());
                callee_provenance.insert(callee_addr, Arc::clone(&resolved.provenance));
                queue.push_back(PendingLift {
                    scope: Some(callee_addr),
                    depth: depth + 1,
                    function: resolved.function,
                    provenance: resolved.provenance,
                });
            }
        }
    }

    Ok(LiftedProgram {
        root,
        callees,
        callee_provenance,
        call_returns,
        decoded_windows,
    })
}

fn format_target_pc(address: Address, include_context: bool) -> String {
    if include_context || address.context.0 != 0 {
        format!("{:#x}/ctx{}", address.pc, address.context.0)
    } else {
        format!("{:#x}", address.pc)
    }
}

impl LiftedProgram {
    /// Resolve a CLI reach target (`bbN` or `0xPC[/ctxN]`) against this lifted program.
    pub fn resolve_reach(
        &self,
        guest: &Guest<'_, '_>,
        spec: &str,
    ) -> std::result::Result<(TargetGoal, String), String> {
        if let Some(raw) = spec.strip_prefix("bb") {
            let id: u32 = raw
                .parse()
                .map_err(|_| format!("invalid block target {spec:?}"))?;
            if id as usize >= self.root.function.blocks.len() {
                return Err(format!("block bb{id} is out of range"));
            }
            return Ok((
                TargetGoal::Block {
                    function: None,
                    block: BlockId(id),
                },
                format!("bb{id}"),
            ));
        }
        let sel = ir_index::overlay::PcSelector::parse(spec)
            .ok_or_else(|| format!("invalid --reach target {spec:?}; use 0xPC or bbN"))?;
        let target_addr = guest.code_pc(sel.pc, sel.context)?;
        self.resolve_reach_address(target_addr, sel.context.is_some())
    }

    /// Resolve a validated guest [`Address`] against lifted root and callee provenance.
    pub fn resolve_reach_address(
        &self,
        target_addr: Address,
        include_context: bool,
    ) -> std::result::Result<(TargetGoal, String), String> {
        let mut matches = Vec::new();
        for site in find_sites_for_pc(&self.root.provenance, target_addr) {
            matches.push(TargetGoal::Site {
                function: None,
                site,
            });
        }
        for (&callee_addr, prov) in &self.callee_provenance {
            for site in find_sites_for_pc(prov, target_addr) {
                matches.push(TargetGoal::Site {
                    function: Some(callee_addr),
                    site,
                });
            }
        }
        let goal = match matches.len() {
            0 => {
                return Err(format!(
                    "target PC {:#x} was not found in the lifted root or callees (try increasing --inline-depth)",
                    target_addr.pc
                ));
            }
            1 => matches.pop().ok_or("missing single target match")?,
            2.. => TargetGoal::Any(matches),
        };
        let label = format_target_pc(target_addr, include_context);
        Ok((goal, label))
    }

    /// Enforce strict W^X separation between writable layout spans and lifted code.
    pub fn check_writable_code_overlap(
        &self,
        layout: &GuestLayout,
    ) -> std::result::Result<(), String> {
        let writable: Vec<(u64, u64)> = layout
            .writable_base
            .iter()
            .filter_map(|r| Some((r.start, r.end_inclusive()?)))
            .collect();
        let norm = |pc: u64| {
            if layout.sign_extended_pointers {
                pc as i32 as i64 as u64
            } else {
                pc
            }
        };
        let check_span = |pc: u64, len: usize| -> std::result::Result<(), String> {
            if len == 0 {
                return Ok(());
            }
            let start = norm(pc);
            let end = start
                .checked_add((len - 1) as u64)
                .ok_or("lifted instruction span overflows address space")?;
            for &(ws, we) in &writable {
                if start <= we && end >= ws {
                    return Err(format!(
                        "writable memory {ws:#x}..={we:#x} overlaps executable code at {start:#x}..={end:#x}"
                    ));
                }
            }
            Ok(())
        };
        for &(pc, len) in &self.decoded_windows {
            check_span(pc, len)?;
        }
        let check_prov = |prov: &Provenance| -> std::result::Result<(), String> {
            for bundle in prov.values() {
                for src in bundle.iter() {
                    check_span(src.address.pc, src.bytes.len())?;
                }
            }
            Ok(())
        };
        check_prov(&self.root.provenance)?;
        for prov in self.callee_provenance.values() {
            check_prov(prov)?;
        }
        Ok(())
    }

    /// Look up the first source machine address recorded for `(function, site)`.
    pub fn pc_of_site(&self, function: Option<Address>, site: Site) -> Option<Address> {
        let prov = match function {
            None => &self.root.provenance,
            Some(addr) => self.callee_provenance.get(&addr)?,
        };
        prov.get(&site)?.first().map(|src| src.address)
    }

    /// Total syntactic two-way branch outcomes in the root function.
    pub fn site_count_branches(&self) -> usize {
        self.root
            .function
            .blocks
            .iter()
            .filter(|b| matches!(b.term, Term::BranchIf { .. }))
            .count()
            * 2
    }
}

fn find_sites_for_pc(prov: &Provenance, target: Address) -> Vec<Site> {
    let mut best_per_block: BTreeMap<BlockId, Site> = BTreeMap::new();
    for (&site, bundle) in prov {
        if !bundle.iter().any(|src| src.address == target) {
            continue;
        }
        let block = match site {
            Site::Inst(block, _) | Site::Term(block) => block,
        };
        best_per_block
            .entry(block)
            .and_modify(|cur| match (*cur, site) {
                (Site::Term(_), Site::Inst(..)) => *cur = site,
                (Site::Inst(_, a), Site::Inst(_, b)) if b < a => *cur = site,
                (Site::Inst(..) | Site::Term(_), _) => {}
            })
            .or_insert(site);
    }
    best_per_block.into_values().collect()
}
