use super::*;

/// Build an owned copy of an unmodified [`Program<T>`]'s admitted image.
pub(crate) fn admit_program_copy<T: Target>(
    program: &Program<T>,
    placement_base: Option<u64>,
) -> Result<AdmittedImage> {
    let image = program.image();
    let placement = |is_pie: bool| {
        if let Some(base) = placement_base {
            PlacementRequest::at(base)
        } else if is_pie {
            PlacementRequest::at(image.load_base())
        } else {
            PlacementRequest::default()
        }
    };
    let admitted = match image.bytes() {
        ImageBytes::Elf(elf) => ir_image::admit(
            ImageSource::Elf(program.source_bytes()),
            placement(elf.pie),
            AdmissionPolicy::default(),
        )?,
        ImageBytes::Pe(_) => ir_image::admit(
            ImageSource::Pe(program.source_bytes()),
            placement(true),
            AdmissionPolicy::default(),
        )?,
        ImageBytes::N64(_) => ir_image::admit(
            ImageSource::N64(program.source_bytes().to_vec()),
            PlacementRequest::default(),
            AdmissionPolicy::default(),
        )?,
        ImageBytes::Gba { rom, symbols } => ir_image::admit_cartridge(
            rom.clone(),
            symbols.clone(),
            PlacementRequest::default(),
            AdmissionPolicy::AllowRawCartridge,
        )?,
    };
    Ok(admitted)
}

/// Build an owned admitted image copy matching a patched [`Revision<T>`].
pub(crate) fn admit_revision_copy<T: Target>(
    rev: &Revision<T>,
    placement_base: Option<u64>,
) -> Result<(AdmittedImage, AdmittedImage)> {
    let base_copy = admit_program_copy(&rev.base(), placement_base)?;
    let patched_base = admit_program_copy(&rev.base(), placement_base)?;
    let patched = patched_base
        .with_patch_set(rev.patches().clone())?
        .into_admitted();
    Ok((base_copy, patched))
}

#[cfg(unix)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_session<T: Target, B: LiveBackend>(
    session_id: u64,
    mut process: AdapterProcess,
    op_timeout: Duration,
    base_image: AdmittedImage,
    image: AdmittedImage,
    evidence_image: Option<AdmittedImage>,
    active_revision: RevisionId,
    active_patches: PatchSet,
    mgba_scope: Option<MgbaReplayScope>,
) -> Result<Session<T, B>> {
    let contract = process.machine().contract().clone();
    let attestation = process.machine().attestation();
    let inventory = process.machine().loaded_objects();
    let retained = inventory_bytes(inventory);
    if retained > MAX_HISTORY_BYTES {
        return Err(SdkError::analysis(
            "initial object inventory exceeds journal retention limit",
        ));
    }
    let sid = SessionId::new(session_id).map_err(|e| SdkError::analysis(e.to_string()))?;
    let mut journal = EventJournal::new_with_attestation(
        sid,
        contract,
        inventory.to_vec(),
        attestation.clone(),
    )
    .map_err(|e| SdkError::analysis(e.to_string()))?;
    if !active_revision.is_base() {
        journal
            .set_initial_revision(Some(*active_revision.as_bytes()))
            .map_err(|e| SdkError::analysis(e.to_string()))?;
    }
    let initial_thread = if B::NAME == Gdb::NAME {
        match process.machine().list_threads() {
            Ok(list) => list.into_iter().find(|t| t.current).map(|t| t.id),
            Err(e) if is_fatal_transport_error(&e) => {
                return Err(SdkError::analysis(format!(
                    "session startup thread query failed: {e}"
                )));
            }
            Err(_) => None,
        }
    } else {
        None
    };
    let diverged_or_mutated =
        attestation.evidence_level == EvidenceLevel::Diverged || attestation.code_generation.0 > 0;
    let owner_id = next_session_owner()?;
    Ok(Session {
        process: Some(process),
        owner_id,
        op_timeout,
        terminal_reason: None,
        base_image,
        image,
        evidence_image,
        active_revision,
        active_patches,
        checkpoint_revisions: BTreeMap::new(),
        next_checkpoint_token: 1,
        live_checkpoints: BTreeMap::new(),
        mappings: super::super::MappingJournal::new(T::MACHINE, journal.cursor()),
        journal,
        last_observation_epoch: Epoch(0),
        retained,
        probes: BTreeMap::new(),
        active_thread: initial_thread,
        thread_epoch: 0,
        snapshot_threads: BTreeMap::new(),
        diverged_or_mutated_code: diverged_or_mutated,
        cleanup_result: None,
        revision_history: VecDeque::new(),
        raw_code_mutations: Vec::new(),
        raw_code_mutations_overflow: false,
        mgba_scope,
        _target: PhantomData,
        _backend: PhantomData,
    })
}

/// Distinguish fatal transport/protocol errors (must reap adapter) from
/// recoverable remote errors that leave the framed session usable.
pub fn is_fatal_transport_error(err: &RuntimeError) -> bool {
    matches!(
        err,
        RuntimeError::Io(_)
            | RuntimeError::Protocol(_)
            | RuntimeError::RemoteIo
            | RuntimeError::EventQueueFull
            | RuntimeError::DrainPageLimit
    )
}

pub use arch_common::hex_bytes;

/// Decode a non-empty hexadecimal byte string up to [`MAX_MEM_READ_BYTES`] bytes.
pub fn decode_hex(text: &str) -> Result<Vec<u8>> {
    let raw = text
        .strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))
        .unwrap_or(text);
    if raw.is_empty() {
        return Err(SdkError::invalid_argument("hex payload must be non-empty"));
    }
    if !raw.len().is_multiple_of(2) {
        return Err(SdkError::invalid_argument(
            "hex payload must have an even number of digits",
        ));
    }
    if raw.len() / 2 > MAX_MEM_READ_BYTES as usize {
        return Err(SdkError::invalid_argument(format!(
            "write length exceeds maximum ({MAX_MEM_READ_BYTES} bytes)"
        )));
    }
    let bytes = raw.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.as_chunks::<2>().0 {
        let hi = (pair[0] as char).to_digit(16).ok_or_else(|| {
            SdkError::invalid_argument(format!("invalid hex digit {:?}", pair[0] as char))
        })? as u8;
        let lo = (pair[1] as char).to_digit(16).ok_or_else(|| {
            SdkError::invalid_argument(format!("invalid hex digit {:?}", pair[1] as char))
        })? as u8;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

/// Default execution context ID for `arch` (`1` Thumb for GBA, `0` otherwise).
pub fn default_context(arch: MachineTarget) -> u32 {
    u32::from(arch.profile().isa() == arch_common::Isa::Gba)
}

/// Validate and parse a register name or numeric alias (`r0`/`reg0`) for `arch`.
pub fn parse_reg_name(arch: MachineTarget, name: &str) -> Result<RegId> {
    if let Some(num) = name.strip_prefix("reg").or_else(|| name.strip_prefix('r'))
        && let Ok(id) = num.parse::<u16>()
        && !(arch.profile().isa() == arch_common::Isa::X86_64
            && matches!(name, "r8" | "r9" | "r10" | "r11" | "r12" | "r13" | "r14" | "r15"))
    {
        let reg = RegId(id);
        if arch.bank().width(reg).is_some() {
            return Ok(reg);
        }
        return Err(SdkError::invalid_argument(format!(
            "register ID {id} is not valid for {}",
            arch.profile().isa()
        )));
    }
    if arch.profile().isa() == arch_common::Isa::X86_64 && name == "rflags" {
        return Ok(arch_common::registers::x86::RFLAGS);
    }
    if arch.profile().isa() == arch_common::Isa::Gba && name.eq_ignore_ascii_case("cpsr") {
        return Err(SdkError::invalid_argument(
            "GBA does not expose a packed 'cpsr' register; use the individual flag registers: n, z, c, v, t",
        ));
    }
    arch.bank()
        .physical()
        .map(|(r, _)| r)
        .find(|&r| arch.bank().name(r) == Some(name))
        .ok_or_else(|| {
            SdkError::invalid_argument(format!("unknown {} register {name:?}", arch.profile().isa()))
        })
}

/// Parse a map of register names to decimal/hex values into a validated [`StateDelta`].
pub fn parse_write_regs(
    arch: MachineTarget,
    registers: &BTreeMap<String, String>,
) -> Result<StateDelta> {
    let mut delta = StateDelta::default();
    for (name, val_s) in registers {
        let reg = parse_reg_name(arch, name)?;
        let width = arch.bank().width(reg).ok_or_else(|| {
            SdkError::invalid_argument(format!("unknown register width for {name:?}"))
        })?;
        let bits = if width.bits() > 64 {
            Bits::parse(width, val_s).map_err(|e| {
                SdkError::invalid_argument(format!(
                    "invalid {}-bit value {val_s:?} for register {name:?}: {e}",
                    width.bits()
                ))
            })?
        } else {
            let (radix, digits) = if let Some(h) = val_s
                .strip_prefix("0x")
                .or_else(|| val_s.strip_prefix("0X"))
            {
                (16, h)
            } else {
                (10, val_s.as_str())
            };
            let val = u64::from_str_radix(digits, radix).map_err(|e| {
                SdkError::invalid_argument(format!("invalid register value {val_s:?}: {e}"))
            })?;
            if width.bits() < 64 && (val >> width.bits()) != 0 {
                return Err(SdkError::invalid_argument(format!(
                    "value {val_s:?} exceeds {}-bit width of register {name:?}",
                    width.bits()
                )));
            }
            Bits::from_u64(width, val)
        };
        if delta.regs.insert(reg, bits).is_some() {
            return Err(SdkError::invalid_argument(format!(
                "duplicate or conflicting register assignment for {name:?} (RegId({}))",
                reg.0
            )));
        }
    }
    Ok(delta)
}
