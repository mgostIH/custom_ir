use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

use ir_core::ast::{BlockId, ContextId, Function, Operand, Term};
use ir_core::provenance::{Address, Provenance, Site};
use ir_eval::sandbox::ResolvedFunction;
use ir_sat::concolic::TargetGoal;

use crate::eval::{self, Guest};
use crate::eval_lift;
use crate::image_bytes::Image;

use super::host::{GuestLayout, MAX_CALLEES, RETURN_SENTINEL};

pub(super) struct LiftedProgram {
    pub(super) root: ResolvedFunction,
    pub(super) callees: BTreeMap<Address, Function>,
    pub(super) callee_provenance: BTreeMap<Address, Arc<Provenance>>,
    pub(super) call_returns: BTreeMap<(Option<Address>, Site), Address>,
    /// Pre-link decoded `(pc, byte_len)` windows across root and callees, preserving
    /// instructions such as branch delay slots even when linking drops their provenance.
    pub(super) decoded_windows: Vec<(u64, usize)>,
}

fn normalize_zero_idioms(unit: &mut arch_common::Lifted) -> Result<(), String> {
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
    image: &Image,
    guest: &Guest<'_, '_>,
    entry: Address,
) -> Result<LiftedOne, String> {
    // Lift raw machine IR without replay observers (`Op::Observe`), matching `eval`'s SMT path,
    // while canonicalizing per-instruction zeroing idioms (`xor reg, reg`) without a replay
    // contract so `GuestHost::read_reg` can fail closed on genuinely uninitialized registers.
    // Collect call resume PCs and decoded instruction windows locally so failed optional
    // callee lifts never pollute `decoded_windows` or `call_resume_by_pc`.
    let x86 = guest.x86();
    let mut call_resume_by_pc = BTreeMap::new();
    let mut decoded_windows = Vec::new();
    let resolved = eval_lift::body(entry, guest.abi.pointer_width, false, |at| {
        if at.pc == RETURN_SENTINEL {
            return Ok(None);
        }
        let unit = eval::guard_loader_bytes(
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
            |bundle, len| Ok(Some(eval::unverified_instruction(bundle, len))),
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

pub(super) fn lift_program(
    image: &Image,
    guest: &Guest<'_, '_>,
    entry: Address,
    inline_depth: usize,
) -> Result<LiftedProgram, String> {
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
    pub(super) fn resolve_reach(
        &self,
        guest: &Guest<'_, '_>,
        spec: &str,
    ) -> Result<(TargetGoal, String), String> {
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
            1 => matches.pop().expect("one match"),
            2.. => TargetGoal::Any(matches),
        };
        let label = format_target_pc(target_addr, sel.context.is_some());
        Ok((goal, label))
    }

    pub(super) fn check_writable_code_overlap(&self, layout: &GuestLayout) -> Result<(), String> {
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
        let check_span = |pc: u64, len: usize| -> Result<(), String> {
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
        let check_prov = |prov: &Provenance| -> Result<(), String> {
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

    pub(super) fn pc_of_site(&self, function: Option<Address>, site: Site) -> Option<Address> {
        let prov = match function {
            None => &self.root.provenance,
            Some(addr) => self.callee_provenance.get(&addr)?,
        };
        prov.get(&site)?.first().map(|src| src.address)
    }

    pub(super) fn site_count_branches(&self) -> usize {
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
    // Pick the earliest IR site per block matching `target` so duplicated/inlined
    // copies of a shared machine PC all trigger target detection cleanly.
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::concolic::host::MemRegion;
    use std::sync::atomic::AtomicU64;

    fn synthetic_call_nop_elf() -> Vec<u8> {
        let mut buf = vec![0u8; 0x1020];
        // ELF64 header (ET_EXEC, EM_X86_64, entry 0x401000, 1 PT_LOAD phdr at 0x40).
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
        buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
        buf[24..32].copy_from_slice(&0x401000u64.to_le_bytes()); // e_entry
        buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        buf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
        // PT_LOAD: offset 0, vaddr 0x400000, filesz/memsz 0x1020, PF_R|PF_X (5), align 0x1000.
        let ph = 64;
        buf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        buf[ph + 4..ph + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
        buf[ph + 8..ph + 16].copy_from_slice(&0u64.to_le_bytes()); // p_offset
        buf[ph + 16..ph + 24].copy_from_slice(&0x400000u64.to_le_bytes()); // p_vaddr
        buf[ph + 24..ph + 32].copy_from_slice(&0x400000u64.to_le_bytes()); // p_paddr
        buf[ph + 32..ph + 40].copy_from_slice(&0x1020u64.to_le_bytes()); // p_filesz
        buf[ph + 40..ph + 48].copy_from_slice(&0x1020u64.to_le_bytes()); // p_memsz
        buf[ph + 48..ph + 56].copy_from_slice(&0x1000u64.to_le_bytes()); // p_align
        // 0x401000: call 0x401010 (rel32 = 0x0b); 0x401005: nop; 0x401006: mov eax, 1; 0x40100b: ret
        let code = [
            0xe8, 0x0b, 0x00, 0x00, 0x00, // call +0x0b -> 0x401010
            0x90, // nop (architectural return PC = 0x401005)
            0xb8, 0x01, 0x00, 0x00, 0x00, // mov eax, 1
            0xc3, // ret
        ];
        buf[0x1000..0x1000 + code.len()].copy_from_slice(&code);
        // 0x401010: ret
        buf[0x1010] = 0xc3;
        buf
    }

    #[test]
    fn lift_program_records_architectural_return_pc_at_nop_after_call() {
        let path = std::env::temp_dir().join(format!(
            "custom_ir_call_nop_{}_{}.elf",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        std::fs::write(&path, synthetic_call_nop_elf()).expect("write synthetic elf");
        let mut opts = crate::concolic::ImageOptions::default();
        let args = vec![path.to_str().expect("utf8 path").to_owned()];
        let mut it = args.into_iter().peekable();
        assert!(opts.take("--elf", &mut it).expect("take --elf"));
        let image = opts.load().expect("load").expect("some image");
        let guest = Guest::new(&image, None).expect("guest");
        let entry = Address {
            context: ContextId(0),
            pc: 0x401000,
        };
        let program = lift_program(&image, &guest, entry, 1).expect("lift_program");
        let _ = std::fs::remove_file(&path);
        assert_eq!(program.call_returns.len(), 1, "{:?}", program.call_returns);
        let &resume = program.call_returns.values().next().expect("resume");
        assert_eq!(resume.pc, 0x401005, "call must resume at nop (0x401005), not mov");

        let layout = GuestLayout {
            initial_regs: BTreeMap::new(),
            immutable: Arc::new(Vec::new()),
            writable_base: vec![MemRegion {
                start: 0x401004,
                bytes: vec![0; 4],
                writable: true,
            }],
            ram_ranges: Vec::new(),
            sym_ram_addrs: Vec::new(),
            seed_memory: BTreeMap::new(),
            sign_extended_pointers: false,
            link_reg: None,
            pc_reg: None,
            assume_default_mxcsr: false,
            record_traps: false,
            x86_undefined_flags: false,
            undefined_flags_reads: Arc::new(AtomicU64::new(0)),
            sym_regs: BTreeSet::new(),
            sym_reg_widths: BTreeMap::new(),
        };
        let err = program
            .check_writable_code_overlap(&layout)
            .expect_err("expected writable code overlap rejection");
        assert!(err.contains("overlaps executable code"), "unexpected error: {err}");

        // Pre-link decoded window (with empty surviving provenance) must still fail closed.
        let mut prov_empty = program;
        prov_empty.root = ResolvedFunction {
            function: prov_empty.root.function,
            provenance: Arc::new(Provenance::new()),
        };
        prov_empty.callee_provenance.clear();
        prov_empty.decoded_windows = vec![(0x500000, 8)];
        let window_layout = GuestLayout {
            writable_base: vec![MemRegion {
                start: 0x500004,
                bytes: vec![0; 4],
                writable: true,
            }],
            ..layout
        };
        let err = prov_empty
            .check_writable_code_overlap(&window_layout)
            .expect_err("expected pre-link decoded window overlap rejection");
        assert!(err.contains("0x500004"), "unexpected error: {err}");
    }

    #[test]
    fn failed_optional_callee_lift_does_not_commit_decoded_windows() {
        let mut buf = synthetic_call_nop_elf();
        // Resize the single PT_LOAD segment and fill 0x401010.. with > MAX_BLOCKS (4096) nops
        // so lifting callee 0x401010 decodes thousands of windows and then fails.
        let new_size = 0x2200usize;
        buf.resize(new_size, 0x90);
        let ph = 64;
        buf[ph + 32..ph + 40].copy_from_slice(&(new_size as u64).to_le_bytes());
        buf[ph + 40..ph + 48].copy_from_slice(&(new_size as u64).to_le_bytes());
        buf[0x1010] = 0x90;
        let path = std::env::temp_dir().join(format!(
            "custom_ir_failed_callee_{}_{}.elf",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("clock")
                .as_nanos()
        ));
        std::fs::write(&path, buf).expect("write synthetic elf");
        let mut opts = crate::concolic::ImageOptions::default();
        let args = vec![path.to_str().expect("utf8 path").to_owned()];
        let mut it = args.into_iter().peekable();
        assert!(opts.take("--elf", &mut it).expect("take --elf"));
        let image = opts.load().expect("load").expect("some image");
        let guest = Guest::new(&image, None).expect("guest");
        let entry = Address {
            context: ContextId(0),
            pc: 0x401000,
        };
        let program = lift_program(&image, &guest, entry, 1).expect("lift_program");
        let _ = std::fs::remove_file(&path);
        assert!(program.callees.is_empty(), "callee lift should have failed");
        assert!(
            program.decoded_windows.iter().all(|&(pc, _)| pc < 0x401010),
            "failed optional callee leaked decoded windows: {:?}",
            program.decoded_windows
        );
    }
}
