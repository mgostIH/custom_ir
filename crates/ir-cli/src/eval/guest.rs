use ir_image::ImageBytes;
use super::*;

fn x86_subregister_hint(name: &str) -> Option<String> {
    let lower = name.to_ascii_lowercase();
    let parent = match lower.as_str() {
        "eax" | "ax" | "al" | "ah" => "rax",
        "ebx" | "bx" | "bl" | "bh" => "rbx",
        "ecx" | "cx" | "cl" | "ch" => "rcx",
        "edx" | "dx" | "dl" | "dh" => "rdx",
        "esi" | "si" | "sil" => "rsi",
        "edi" | "di" | "dil" => "rdi",
        "ebp" | "bp" | "bpl" => "rbp",
        "esp" | "sp" | "spl" => "rsp",
        "r8d" | "r8w" | "r8b" => "r8",
        "r9d" | "r9w" | "r9b" => "r9",
        "r10d" | "r10w" | "r10b" => "r10",
        "r11d" | "r11w" | "r11b" => "r11",
        "r12d" | "r12w" | "r12b" => "r12",
        "r13d" | "r13w" | "r13b" => "r13",
        "r14d" | "r14w" | "r14b" => "r14",
        "r15d" | "r15w" | "r15b" => "r15",
        _ => return None,
    };
    Some(format!("subregister alias; use full architectural register {parent}"))
}

pub(crate) struct Guest<'a, 'e> {
    pub(super) image: &'a Image,
    pub(crate) cartridge: Option<gba_image::ExecutableRom<'e, 'a>>,
    pub(crate) lifter: &'static dyn Lifter,
    pub(crate) abi: &'static Abi<'static>,
}

impl<'a, 'e> Guest<'a, 'e> {
    pub(crate) fn new(image: &'a Image, elf: Option<&'e gba_image::Elf<'e>>) -> Result<Self, String> {
        let (lifter, abi): (&dyn Lifter, _) = match image.bytes() {
            ImageBytes::Pe(_) => (&arch_x86::X86, &arch_common::abi::WIN64),
            ImageBytes::Elf(_) => (&arch_x86::X86, &arch_common::abi::SYSV),
            ImageBytes::Gba { .. } => (&arch_gba::Gba, &arch_common::abi::AAPCS),
            ImageBytes::N64(_) => (&arch_mips::Vr4300, &arch_common::abi::O32),
        };
        let cartridge = match (image.bytes(), elf) {
            (ImageBytes::Gba { rom: bytes, .. }, Some(elf)) if !image.is_patched() => {
                Some(gba_image::ExecutableRom::new(elf, bytes)?)
            }
            _ => None,
        };
        Ok(Self { image, cartridge, lifter, abi })
    }

    pub(crate) fn register(&self, text: &str) -> Result<RegDesc, String> {
        let needle = text.trim_start_matches('$');
        if let Some(reg) = (0..=u16::from(u8::MAX))
            .filter_map(|id| self.lifter.register(RegId(id)))
            .find(|r| r.name.trim_start_matches('$').eq_ignore_ascii_case(needle))
        {
            return Ok(reg);
        }
        if self.x86()
            && let Some(hint) = x86_subregister_hint(needle)
        {
            return Err(format!("unknown architectural register {text:?} ({hint})"));
        }
        Err(format!("unknown architectural register {text:?}"))
    }

    pub(crate) fn reg_name(&self, id: RegId) -> Result<&'static str, String> {
        self.lifter.register(id).map(|reg| reg.name).ok_or_else(|| format!("unknown register ID {}", id.0))
    }

    pub(crate) fn code_pc(&self, raw: u64, context: Option<u32>) -> Result<Address, String> {
        ir_index::GuestCodePc::resolve(self.abi, ir_index::overlay::PcSelector { pc: raw, context })
            .map(ir_index::GuestCodePc::address)
    }

    // A placed capture contains machine bits, not an analyst's abbreviation.
    // Only the ARM interworking tag is decoded separately from the PC.
    pub(super) fn captured_pc(&self, raw: u64) -> Result<Address, String> {
        let at = self.code_pc(raw, None)?;
        if !matches!(self.image.bytes(), ImageBytes::Gba { .. }) && at.pc != raw {
            return Err(format!("non-canonical captured instruction address {raw:#x}"));
        }
        Ok(at)
    }

    pub(crate) fn symbol(&self, text: &str) -> Result<Address, String> {
        match self.image.bytes() {
            ImageBytes::Elf(image) => executable::elf_symbol(image, text),
            ImageBytes::Pe(image) => executable::pe_symbol(image, text),
            ImageBytes::Gba { .. } => {
                if let Some(rom) = &self.cartridge {
                    let selected = rom.select(&[text.to_owned()], &[], None)?;
                    let &[entry] = selected.roots.as_slice() else {
                        return Err(format!("ambiguous cartridge symbol {text:?}"));
                    };
                    return Ok(entry);
                }
                if self.image.is_patched() && self.image.identity().matched_symbols() {
                    let hits: Vec<Address> = self
                        .image
                        .symbols()
                        .functions()
                        .iter()
                        .filter(|(_, (name, _))| name == text)
                        .map(|(&addr, _)| addr)
                        .collect();
                    return match hits.as_slice() {
                        &[entry] => Ok(entry),
                        [] => Err(format!("unknown patched cartridge symbol {text:?}")),
                        _ => Err(format!("ambiguous cartridge symbol {text:?}")),
                    };
                }
                Err("cartridge symbols require a matched image directory or index".into())
            }
            ImageBytes::N64(_) => Err(format!("symbol {text:?} needs a matching index")),
        }
    }

    pub(crate) fn select(&self, value: &Literal, index: Option<&mut WorkspaceSession>) -> Result<Address, String> {
        self.select_with_names(value, index, None, None).map(ir_index::GuestCodePc::address)
    }

    pub(crate) fn select_with_names(
        &self,
        value: &Literal,
        index: Option<&mut WorkspaceSession>,
        project: Option<&ir_analysis::project::Project>,
        overlay: Option<&ir_index::overlay::Overlay>,
    ) -> Result<ir_index::GuestCodePc, String> {
        let at = self.lookup(value, index, project, overlay)?;
        ir_index::GuestCodePc::resolve(
            self.abi,
            ir_index::overlay::PcSelector { pc: at.pc, context: Some(at.context.0) },
        )
    }

    fn lookup(
        &self,
        value: &Literal,
        index: Option<&mut WorkspaceSession>,
        project: Option<&ir_analysis::project::Project>,
        overlay: Option<&ir_index::overlay::Overlay>,
    ) -> Result<Address, String> {
        let text = match value {
            Literal::Number(raw) => return self.select_pc((*raw, None), index),
            Literal::Text(text) => text,
        };
        name(text)?;
        let symbols = presentation_symbols(index.as_deref(), project, overlay)?;
        let image_matches = |query, coord| self.symbol_matches(query, coord, &symbols);
        // Prioritize an exact decorated name before coordinate parsing so an
        // exact alias with a non-coordinate @suffix is never rejected early.
        if let Some((_, suffix)) = text.rsplit_once('@')
            && !ir_index::overlay::PcSelector::explicit_coordinate(suffix)
        {
            let mut exact = image_matches(text, None);
            exact.retain(|_, names| names.contains(text.as_str()));
            match exact.len() {
                1 => return Ok(*exact.keys().next().expect("one candidate")),
                0 => (),
                _ => {
                    return Err(format!(
                        "ambiguous function {text:?}: {:?}; use PC/context",
                        exact.keys().take(12).collect::<Vec<_>>()
                    ));
                }
            }
        }
        let mut wanted = text.as_str();
        let mut coordinate = None;
        let mut bare_coordinate = None;
        if let Some(pc) = ir_index::overlay::PcSelector::function(text)? {
            let Some((prefix, suffix)) = text.rsplit_once('@') else {
                return self.select_pc((pc.pc, pc.context), index);
            };
            let normalized = ir_index::GuestSite::resolve(self.abi, pc)?.selector();
            if ir_index::overlay::PcSelector::explicit_coordinate(suffix) {
                wanted = prefix;
                coordinate = Some(normalized);
            } else {
                bare_coordinate = Some((prefix, normalized));
            }
        }
        // Rank all names together. A partial index may have a weaker
        // substring match, or an exact alias but no body for that address.
        if coordinate.is_some()
            || bare_coordinate.is_some()
            || index.is_some()
            || project.is_some()
            || overlay.is_some()
        {
            let matches = if let Some((prefix, coord)) = bare_coordinate {
                image_matches(prefix, Some(coord))
            } else {
                image_matches(wanted, coordinate)
            };
            match matches.len() {
                1 => return Ok(*matches.keys().next().expect("one candidate")),
                0 => (),
                _ => {
                    return Err(format!(
                        "ambiguous function {text:?}: {:?}; use PC/context",
                        matches.keys().take(12).collect::<Vec<_>>()
                    ));
                }
            }
            if text.contains('@')
                && let Some(index) = index
            {
                return index.select_entry(text, overlay).map(Into::into);
            }
            if coordinate.is_some() || bare_coordinate.is_some() {
                return Err(format!("no matching function at {text:?}"));
            }
        }
        self.symbol(text).or_else(|error| match ir_index::overlay::PcSelector::parse(text) {
            Some(pc) => self.code_pc(pc.pc, pc.context),
            None => Err(error),
        })
    }

    fn symbol_matches<'b>(
        &'b self,
        query: &str,
        coord: Option<ir_index::overlay::PcSelector>,
        symbols: &[(&'b str, Address)],
    ) -> BTreeMap<Address, BTreeSet<&'b str>> {
        let symbols = symbols.iter().copied();
        match self.image.bytes() {
            ImageBytes::Pe(image) => executable::symbol_matches(query, coord, symbols.chain(executable::pe_symbols(image))),
            ImageBytes::Elf(image) => {
                executable::symbol_matches(query, coord, symbols.chain(executable::elf_symbols(image)))
            }
            ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                let patched_syms = (self.cartridge.is_none() && self.image.is_patched() && self.image.identity().matched_symbols())
                    .then(|| {
                        self.image
                            .symbols()
                            .functions()
                            .iter()
                            .map(|(&addr, (name, _))| (name.as_str(), addr))
                    });
                executable::symbol_matches(
                    query,
                    coord,
                    symbols
                        .chain(self.cartridge.iter().flat_map(|c| c.executable_symbols()))
                        .chain(patched_syms.into_iter().flatten()),
                )
            }
        }
    }

    fn select_pc(
        &self,
        (pc, context): (u64, Option<u32>),
        index: Option<&mut WorkspaceSession>,
    ) -> Result<Address, String> {
        if context.is_none() && matches!(self.image.bytes(), ImageBytes::Gba { .. }) {
            ir_index::GuestSite::resolve(self.abi, ir_index::overlay::PcSelector { pc, context })?;
            if let Some(cartridge) = &self.cartridge {
                let selected = cartridge.select(&[], &[pc], None)?;
                return selected.roots.first().copied().ok_or_else(|| "no executable cartridge entry".into());
            }
            if self.image.is_patched() && self.image.identity().matched_symbols() {
                let ctx = if pc & 1 != 0 {
                    arch_common::registers::gba::THUMB
                } else {
                    let mut found = std::collections::BTreeSet::new();
                    for r in self.image.executable().ranges() {
                        if (r.start..r.end).contains(&pc) {
                            found.insert(r.context);
                        }
                    }
                    if found.len() != 1 {
                        return Err(format!(
                            "patched GBA entry {pc:#x} requires explicit ARM/Thumb context ({} matching ranges)",
                            found.len()
                        ));
                    }
                    ir_core::ast::ContextId(*found.iter().next().expect("one range"))
                };
                let norm = if ctx == arch_common::registers::gba::THUMB { pc & !1 } else { pc };
                return self.image.target().pc(ctx, norm).map(|p| p.address()).map_err(|e| e.to_string());
            }
            if pc & 1 == 0
                && let Some(index) = index
            {
                match index.select_entry(&format!("{pc:#x}"), None) {
                    Ok(entry) => return Ok(entry.into()),
                    Err(error) if !error.starts_with("no indexed function or target matching") => return Err(error),
                    Err(_) => (),
                }
            }
        }
        self.code_pc(pc, context)
    }

    pub(crate) fn x86(&self) -> bool {
        matches!(self.image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_))
    }

    pub(crate) fn decode(&self, root: Address, at: Address) -> Result<Option<Lifted>, String> {
        let mut unit = self.decode_machine(root, at)?;
        if self.x86()
            && let Some(unit) = &mut unit
        {
            eval_lift::prepare_x86(unit)?;
        }
        Ok(unit)
    }

    pub(crate) fn decode_machine(&self, root: Address, at: Address) -> Result<Option<Lifted>, String> {
        match self.image.bytes() {
            ImageBytes::Pe(image) => image.decode_scoped(root, at, self.lifter),
            ImageBytes::Elf(image) => executable::elf_decode(image, root, at, self.lifter),
            ImageBytes::N64(image) => image.decode(at, None),
            ImageBytes::Gba { .. } => {
                let Ok(pc) = self.image.target().pc(at.context, at.pc) else { return Ok(None) };
                self.image.decode(pc).map_err(|error| error.to_string())
            }
        }
    }

    pub(crate) fn config(
        &self,
        max_steps: usize,
        assume_mxcsr: bool,
        initial_data: bool,
    ) -> Result<SandboxConfig, String> {
        let (endian, link_reg, encode_return_pointer) = match self.abi.return_address {
            ReturnAddress::Stack { endian, .. } => (endian, None, None),
            ReturnAddress::Interwork { reg } => {
                (Endian::Little, Some(reg), Some(interwork_return as fn(Address) -> Option<u64>))
            }
            ReturnAddress::Link { reg, .. } => (Endian::Big, Some(reg), None),
            ReturnAddress::None => return Err("guest ABI has no return address model".into()),
        };
        if assume_mxcsr && !self.x86() {
            return Err("default MXCSR applies only to x86 guests".into());
        }
        let mut config = SandboxConfig {
            addr_bits: self.abi.pointer_width.bits(),
            sign_extended_pointers: matches!(self.abi.pointer_displacement, PointerDisplacement::SignExtended(_)),
            endian,
            sp_reg: self.abi.stack_pointer,
            link_reg,
            encode_return_pointer,
            pc_reg: self.abi.program_counter,
            stack_home_size: self.abi.call_stack_home,
            has_delay_slots: matches!(self.image.bytes(), ImageBytes::N64(_)),
            max_steps,
            assume_default_mxcsr: assume_mxcsr,
            mxcsr_reg: self.x86().then_some(arch_common::registers::x86::MXCSR),
            ..Default::default()
        };
        config.callee_saved = self
            .abi
            .callee_saved
            .iter()
            .filter_map(|&id| self.lifter.register(id).map(|reg| (id, reg.width)))
            .collect();
        config.result_regs = self.abi.all_result_registers_with_companions().collect();
        config.register_name = Some(match self.image.bytes() {
            ImageBytes::Pe(_) | ImageBytes::Elf(_) => |id| arch_x86::X86.register(id).map(|r| r.name),
            ImageBytes::Gba { .. } => |id| arch_gba::Gba.register(id).map(|r| r.name),
            ImageBytes::N64(_) => |id| arch_mips::Vr4300.register(id).map(|r| r.name),
        });
        let widths = eval_lift::token_widths(self.abi, self.lifter);
        config.replay = Some(status::layout(self.x86(), &widths));
        let (immutable, initial) = match self.image.bytes() {
            ImageBytes::Pe(image) => {
                (concrete_readonly(self.image), if initial_data { image.initial_data_spans() } else { Vec::new() })
            }
            ImageBytes::Elf(image) => {
                (concrete_readonly(self.image), if initial_data { image.initial_data_spans() } else { Vec::new() })
            }
            ImageBytes::Gba { .. } => (concrete_readonly(self.image), Vec::new()),
            ImageBytes::N64(image) => {
                if initial_data {
                    // This entire boot span is decodable. Writes would invalidate
                    // the image-backed instruction fetch and cached lifts.
                    let range = image.kernel_range();
                    let bytes = image.payload();
                    config.regions.push(MemoryRegion {
                        start: range.start,
                        bytes: bytes.to_vec(),
                        writable: false,
                        name: INITIAL_CODE.into(),
                    });
                }
                (Vec::new(), Vec::new())
            }
        };
        let mut remaining = MAX_MAPPED_BYTES;
        for (spans, writable, label) in [(immutable, false, IMMUTABLE), (initial, true, INITIAL)] {
            for (start, bytes) in spans {
                remaining =
                    remaining.checked_sub(bytes.len()).ok_or("guest image mappings exceed the 128 MiB eval cap")?;
                config.regions.push(MemoryRegion { start, bytes: bytes.to_vec(), writable, name: label.into() });
            }
        }
        Ok(config)
    }

    pub(super) fn verdict(&self, verdict: &Verdict, can_opt_in: bool) -> Value {
        let mut result = declared_verdict(verdict);
        if can_opt_in
            && let Verdict::UnmappedRead { addr, size, .. } = verdict
            && let ImageBytes::Elf(image) = self.image.bytes()
            && image.has_initial_data(*addr, *size)
        {
            result["detail"] = json!(
                "initial writable image data (including RELRO not admitted as immutable) is unmapped by default; use --include-initial-data to map a private copy"
            );
        }
        result
    }
}

fn presentation_symbols<'a>(
    index: Option<&'a WorkspaceSession>,
    project: Option<&'a ir_analysis::project::Project>,
    overlay: Option<&'a ir_index::overlay::Overlay>,
) -> Result<Vec<(&'a str, Address)>, String> {
    Ok(index
        .map(WorkspaceSession::presentation_symbols)
        .transpose()?
        .into_iter()
        .flatten()
        .map(|(name, pc)| (name, pc.into()))
        .chain(project.into_iter().flat_map(|p| p.entries.iter().map(|(&at, name)| (name.as_str(), at))))
        .chain(overlay.into_iter().flat_map(|o| {
            o.functions
                .iter()
                .filter_map(|(key, note)| Some((note.name_str()?, ir_index::overlay::parse_pc(key)?.into())))
        }))
        .collect())
}

pub(super) fn interwork_return(at: Address) -> Option<u64> {
    match at.context {
        arch_common::registers::gba::ARM => Some(at.pc),
        arch_common::registers::gba::THUMB => Some(at.pc | 1),
        _ => None,
    }
}
