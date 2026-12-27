//! Replay-verified witness seed emission, `Base` vs `Revision` binding checks,
//! and atomic publication compatible with `eval --seed` schema v1.

use std::{
    collections::BTreeMap,
    io::Write,
    path::Path,
    sync::atomic::{AtomicU64, Ordering},
};

use ir_core::{
    ast::{Bits, BlockId, RegId, Width},
    observation::CommitPoint,
    provenance::{Address, Site},
};
use ir_image::{AdmittedImage, ImageBytes};
use ir_sat::{
    check::{InputReply, Scope, Witness},
    concolic::Inputs,
    path::Limits,
};
use ir_workbench::claim::{MachineMemory, MachinePreparation, MachineSubject, pc_site, prepare_machine};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::{
    error::{Result, SdkError},
    eval::Guest,
    program::{Code, CodeState},
    target::Target,
};

use super::host::{GuestLayout, isa_name};

/// Provenance tag stored inside verified schema v1 seed files.
pub const SEED_PROVENANCE: &str = "smt-replayed-witness";
/// Maximum inline call depth admitted by seed schema v1.
pub const MAX_INLINE_DEPTH: usize = 4;
/// Maximum serialized byte size of a schema v1 seed JSON file (16 MiB).
pub const MAX_SEED_JSON_BYTES: usize = 16 << 20;
const MAX_SEED_REGS: usize = 64;
const MAX_SEED_MEMORY: usize = 1 << 20;
const MAX_SEED_STEPS: usize = 1_000_000;

/// Distinguishes whether a verified seed is bound to a `Base` image or a patched `Revision`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SeedBindingKind {
    /// Bound to an unmodified `Program<T>` base image digest.
    Base,
    /// Bound to a patched `Revision<T>` effective digest (distinct from base).
    Revision,
}

/// Binding identity tying a [`VerifiedSeed`] to a specific image state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SeedBinding {
    /// Whether the seed originated from a `Base` program or patched `Revision`.
    pub kind: SeedBindingKind,
    /// Active image digest recorded inside `image_sha1` (base or effective SHA-1).
    pub active_digest: String,
    /// Original unpatched base digest when `kind == SeedBindingKind::Revision`.
    pub base_digest: Option<String>,
    /// Loaded guest image base address.
    pub image_base: u64,
}

/// One recorded `read_input` reply inside a schema v1 seed.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SeedInputEntry {
    /// Block index owning the `read_input` instruction.
    pub block: u32,
    /// Instruction index inside `block`.
    pub inst: usize,
    /// `read_input` source ID.
    pub source: u32,
    /// Bit width of the reply value.
    pub width: Width,
    /// Hex-formatted reply value.
    pub value: String,
}

/// Owned, replay-verified schema v1 seed witness.
///
/// Seeds are concrete replay witnesses tied strictly to one image digest
/// (`Base` SHA-1 or `Revision` effective SHA-1). They are never proof tokens.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VerifiedSeed {
    /// Schema version (always `1`).
    pub seed_version: u32,
    /// Provenance marker (always [`SEED_PROVENANCE`]).
    pub provenance: String,
    /// True only after independent `Scope::replay_reach` verification succeeded.
    pub replayed: bool,
    /// Hex-formatted entry PC (with Thumb bit set on raw GBA Thumb entries).
    pub entry: String,
    /// Active image SHA-1 (base SHA-1 for `Base`, effective SHA-1 for `Revision`).
    pub image_sha1: String,
    /// Hex-formatted load base (`0x0` for GBA cartridges).
    pub image_base: String,
    /// Canonical ISA string (`"x86"`, `"gba"`, or `"mips"`).
    pub isa: String,
    /// ABI identifier (`"sysv"`, `"win64"`, `"aapcs"`, or `"o32"`).
    pub abi: String,
    /// Target PC label (`0xPC` or `0xPC/ctxN`).
    pub target: String,
    /// Canonical architectural register names mapped to hex values.
    pub registers: BTreeMap<String, String>,
    /// Concrete writable memory bytes keyed by guest address.
    pub memory: BTreeMap<u64, u8>,
    /// Ordered `read_input` replies.
    pub inputs: Vec<SeedInputEntry>,
    /// Whether private stack modeling was enabled during replay.
    pub private_stack: bool,
    /// Whether ordinary byte RAM modeling was enabled during replay.
    pub ram: bool,
    /// Whether N64 aligned-loads assumption was enabled during replay.
    pub aligned: bool,
    /// Whether default x86 MXCSR assumption was enabled during replay.
    pub mxcsr: bool,
    /// Direct-call inlining depth used during replay.
    pub inline_depth: usize,
    /// Explicit `Base` vs `Revision` binding metadata (not serialized into v1 JSON).
    pub binding: SeedBinding,
}

impl VerifiedSeed {
    /// Strictly decode a schema v1 artifact and replay it before returning.
    /// V1 does not encode patch ancestry; only the typed seed carries that binding.
    pub fn replay_json<T:Target>(code:&Code<T,crate::program::Base>, data:&[u8], max_steps:usize) -> Result<Self> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Wire {
            seed_version:u32,provenance:String,replayed:bool,entry:String,image_sha1:String,
            image_base:String,isa:String,abi:String,target:String,registers:BTreeMap<String,String>,
            memory:BTreeMap<u64,u8>,inputs:Vec<SeedInputEntry>,private_stack:bool,ram:bool,
            aligned:bool,mxcsr:bool,inline_depth:usize,
        }
        if data.len()>MAX_SEED_JSON_BYTES {
            return Err(SdkError::invalid_argument("oversized reach seed; exceeds 16 MiB limit"));
        }
        let w:Wire=serde_json::from_slice(data).map_err(|e|SdkError::invalid_argument(format!("invalid reach seed: {e}")))?;
        let image_base=crate::inspect::parse_address(&w.image_base).ok_or_else(||SdkError::invalid_argument("invalid seed load base"))?;
        let seed=Self{
            binding:SeedBinding{kind:SeedBindingKind::Base,active_digest:w.image_sha1.clone(),base_digest:None,image_base},
            seed_version:w.seed_version,provenance:w.provenance,replayed:w.replayed,entry:w.entry,image_sha1:w.image_sha1,
            image_base:w.image_base,isa:w.isa,abi:w.abi,target:w.target,registers:w.registers,memory:w.memory,inputs:w.inputs,
            private_stack:w.private_stack,ram:w.ram,aligned:w.aligned,mxcsr:w.mxcsr,inline_depth:w.inline_depth,
        };
        seed.verify_on(code,max_steps)?;
        Ok(seed)
    }

    /// Serialize strictly into the `eval --seed` schema v1 JSON object.
    ///
    /// Keeps exact schema v1 field names so `#[serde(deny_unknown_fields)]`
    /// seed consumers continue to accept the emitted file verbatim.
    pub fn to_json_value(&self) -> Value {
        json!({
            "seed_version": self.seed_version,
            "provenance": self.provenance,
            "replayed": self.replayed,
            "entry": self.entry,
            "image_sha1": self.image_sha1,
            "image_base": self.image_base,
            "isa": self.isa,
            "abi": self.abi,
            "target": self.target,
            "registers": self.registers,
            "memory": self.memory,
            "inputs": self.inputs,
            "private_stack": self.private_stack,
            "ram": self.ram,
            "aligned": self.aligned,
            "mxcsr": self.mxcsr,
            "inline_depth": self.inline_depth,
        })
    }

    /// Check that this seed matches `code` (`Base` vs `Revision` digest, base, ISA, ABI)
    /// and independently replay it against `code.image()`.
    pub fn verify_on<T: Target, K: CodeState>(
        &self,
        code: &Code<T, K>,
        max_steps: usize,
    ) -> Result<()> {
        replay_seed_on_code(code, self, max_steps)
    }
}

/// Replay-verify `witness` directly on a prepared [`MachineSubject`].
pub fn replay_seed_on_subject(
    subject: &MachineSubject<'_>,
    abi: &arch_common::Abi<'_>,
    target: &str,
    witness: &Witness,
    max_steps: usize,
) -> std::result::Result<(), String> {
    let site = if target.starts_with("0x") {
        let guest_site = ir_index::GuestSite::resolve(
            abi,
            ir_index::overlay::PcSelector::parse(target)
                .ok_or_else(|| format!("invalid target PC {target:?}"))?,
        )?;
        pc_site(&subject.provenance, subject.prepared.facts(), guest_site)?.1
    } else {
        let block = ir_workbench::claim::parse::resolve_block(
            None,
            subject.prepared.function().blocks.len(),
            target,
        )?;
        Site::Term(block)
    };
    let limits = Limits {
        max_blocks: max_steps,
        ..Limits::default()
    };
    Scope::new(&subject.prepared, limits)
        .with_replay_steps(max_steps)
        .replay_reach(site, witness)
}

/// Whether seed replay assumes naturally aligned guest loads.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum SeedAlignment {
    /// Leave loads unaligned.
    #[default]
    Unaligned,
    /// Assume naturally aligned loads (N64 only).
    Aligned,
}

/// Whether the originating exploration included initial writable/boot data.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum SeedInitialData {
    /// No initial data was mapped (required by seed schema v1).
    #[default]
    Omitted,
    /// Initial data was mapped (rejected by seed schema v1).
    Included,
}

/// Build and independently replay-verify a schema v1 seed from a winning concolic witness.
///
/// Mirrors `concolic/seed.rs` replay semantics: constructs `MachinePreparation`
/// with `private_stack = true`, `ordinary_ram = !memory.is_empty()`, `alignment`,
/// `mxcsr`, `inline_depth`, and `CommitPoint::Exit`, then verifies reachability
/// through `ir_sat::check::Scope::replay_reach` before setting `replayed = true`.
#[allow(clippy::too_many_arguments)]
pub fn build_and_verify_seed(
    image: &AdmittedImage,
    guest: &Guest<'_, '_>,
    entry: Address,
    layout: &GuestLayout,
    target_label: &str,
    witness: &Inputs,
    inline_depth: usize,
    alignment: SeedAlignment,
    initial_data: SeedInitialData,
    max_steps: usize,
    base_digest: Option<&str>,
) -> std::result::Result<VerifiedSeed, String> {
    if initial_data == SeedInitialData::Included {
        return Err("seed v1 does not carry --include-initial-data".into());
    }
    let aligned = alignment == SeedAlignment::Aligned;
    if target_label.starts_with("bb") {
        return Err(
            "--emit-seed requires a guest PC target (0xPC), not raw block index bbN".into(),
        );
    }
    if inline_depth > MAX_INLINE_DEPTH {
        return Err(format!(
            "--emit-seed requires --inline-depth <= {MAX_INLINE_DEPTH} (eval --seed limit)"
        ));
    }
    let isa = isa_name(image);
    if inline_depth > 0 && isa != "gba" {
        return Err(
            "--emit-seed with --inline-depth > 0 is only supported by eval --seed on GBA images"
                .into(),
        );
    }
    let mut replay_regs: BTreeMap<RegId, Bits> = BTreeMap::new();
    let mut registers = BTreeMap::new();
    for (&id, value) in &layout.initial_regs {
        if Some(id) == layout.link_reg || Some(id) == layout.pc_reg {
            continue;
        }
        let name = guest.reg_name(id)?;
        replay_regs.insert(id, value.clone());
        registers.insert(name.to_owned(), ir_workbench::claim::hex(value));
    }
    for (&id, value) in &witness.registers {
        if Some(id) == layout.link_reg || Some(id) == layout.pc_reg {
            continue;
        }
        let name = guest.reg_name(id)?;
        replay_regs.insert(id, value.clone());
        registers.insert(name.to_owned(), ir_workbench::claim::hex(value));
    }
    let mut memory_map = layout.seed_memory.clone();
    for (&addr, &byte) in &witness.memory {
        memory_map.insert(addr, byte);
    }
    let pc = entry.pc
        | u64::from(isa == "gba" && entry.context == arch_common::registers::gba::THUMB);
    let image_base = if matches!(image.bytes(), ImageBytes::Gba { .. }) {
        0
    } else {
        image.load_base()
    };
    let ram = !memory_map.is_empty();

    let memory = MachineMemory::new(image, None)
        .map_err(|e| format!("cannot emit unverified seed for target {target_label}: {e}"))?;
    let mut prep = MachinePreparation::new(&memory, entry);
    prep.private_stack = true;
    prep.ordinary_ram = ram;
    prep.aligned = aligned;
    prep.mxcsr = layout.assume_default_mxcsr;
    prep.inline_depth = inline_depth;
    prep.observe = CommitPoint::Exit;
    let subject = prepare_machine(image, prep)
        .map_err(|e| format!("cannot emit unverified seed for target {target_label}: {e}"))?;
    let checked_witness = Witness {
        registers: replay_regs,
        memory: memory_map.clone(),
        ..Witness::default()
    };
    replay_seed_on_subject(&subject, guest.abi, target_label, &checked_witness, max_steps)
        .map_err(|error| format!("cannot emit unverified seed for target {target_label}: {error}"))?;

    let binding_kind = if image.is_patched() {
        SeedBindingKind::Revision
    } else {
        SeedBindingKind::Base
    };
    let seed = VerifiedSeed {
        seed_version: 1,
        provenance: SEED_PROVENANCE.to_owned(),
        replayed: true,
        entry: format!("{pc:#x}"),
        image_sha1: image.digest().to_owned(),
        image_base: format!("{image_base:#x}"),
        isa: isa.to_owned(),
        abi: guest.abi.name.to_owned(),
        target: target_label.to_owned(),
        registers,
        memory: memory_map,
        inputs: Vec::new(),
        private_stack: true,
        ram,
        aligned,
        mxcsr: layout.assume_default_mxcsr,
        inline_depth,
        binding: SeedBinding {
            kind: binding_kind,
            active_digest: image.digest().to_owned(),
            base_digest: match binding_kind {
                SeedBindingKind::Base => None,
                SeedBindingKind::Revision => base_digest.map(str::to_owned),
            },
            image_base,
        },
    };
    validate_seed(&seed)
        .map_err(|e| format!("emitted seed failed seed v1 admission check: {e}"))?;
    Ok(seed)
}

/// Validate that `seed` matches the active digest (`Base` vs `Revision`), load base,
/// ISA, and ABI of `image`.
pub fn verify_seed_binding(image: &AdmittedImage, seed: &VerifiedSeed) -> Result<()> {
    let expected_kind = if image.is_patched() {
        SeedBindingKind::Revision
    } else {
        SeedBindingKind::Base
    };
    if seed.binding.kind != expected_kind {
        return Err(SdkError::invalid_argument(format!(
            "seed binding mismatch: seed is bound to {:?} ({}), image is {:?} ({})",
            seed.binding.kind,
            seed.image_sha1,
            expected_kind,
            image.digest()
        )));
    }
    if seed.binding.active_digest != seed.image_sha1 {
        return Err(SdkError::invalid_argument(format!(
            "seed binding active_digest ({}) does not match image_sha1 ({})",
            seed.binding.active_digest, seed.image_sha1
        )));
    }
    if seed.binding.kind == SeedBindingKind::Base && seed.binding.base_digest.is_some() {
        return Err(SdkError::invalid_argument(
            "base seed binding must not carry a separate base_digest",
        ));
    }
    if seed.binding.kind == SeedBindingKind::Revision
        && seed.binding.base_digest.as_deref() == Some(seed.image_sha1.as_str())
    {
        return Err(SdkError::invalid_argument(
            "revision seed base_digest must differ from active effective digest",
        ));
    }
    if seed.image_sha1 != image.digest() {
        return Err(SdkError::invalid_argument(format!(
            "seed image_sha1 mismatch: seed expects {}, active image is {}",
            seed.image_sha1,
            image.digest()
        )));
    }
    let active_base = if matches!(image.bytes(), ImageBytes::Gba { .. }) {
        0
    } else {
        image.load_base()
    };
    let seed_base = crate::inspect::parse_address(&seed.image_base)
        .ok_or_else(|| SdkError::invalid_argument(format!("invalid seed image_base {:?}", seed.image_base)))?;
    if seed.binding.image_base != seed_base {
        return Err(SdkError::invalid_argument(format!(
            "seed binding image_base ({:#x}) does not match seed image_base ({seed_base:#x})",
            seed.binding.image_base
        )));
    }
    if active_base != seed_base {
        return Err(SdkError::invalid_argument(format!(
            "seed image_base mismatch: seed expects {seed_base:#x}, active image base is {active_base:#x}"
        )));
    }
    if seed.isa != image.target_identity().0 {
        return Err(SdkError::invalid_argument(format!(
            "seed ISA mismatch: seed expects {:?}, active image is {:?}",
            seed.isa,
            image.target_identity().0
        )));
    }
    if seed.abi != image.abi().name {
        return Err(SdkError::invalid_argument(format!(
            "seed ABI mismatch: seed expects {:?}, active image is {:?}",
            seed.abi,
            image.abi().name
        )));
    }
    Ok(())
}

/// Check `Base` vs `Revision` binding and replay `seed` against `code`.
pub fn replay_seed_on_code<T: Target, K: CodeState>(
    code: &Code<T, K>,
    seed: &VerifiedSeed,
    max_steps: usize,
) -> Result<()> {
    validate_seed(seed).map_err(SdkError::invalid_argument)?;
    if !(1..=MAX_SEED_STEPS).contains(&max_steps) {
        return Err(SdkError::invalid_argument(format!("max_steps must be in 1..={MAX_SEED_STEPS}")));
    }
    let image = code.image();
    verify_seed_binding(image, seed)?;
    if image.is_patched()
        && let Some(ref recorded_base) = seed.binding.base_digest
        && recorded_base != code.base.admitted().digest()
    {
        return Err(SdkError::invalid_argument(format!(
            "seed base_digest mismatch: seed expects {recorded_base}, base image is {}",
            code.base.admitted().digest()
        )));
    }
    let entry_pc = crate::inspect::parse_address(&seed.entry)
        .ok_or_else(|| SdkError::invalid_argument(format!("invalid seed entry {:?}", seed.entry)))?;
    let elf = crate::eval::cartridge_elf(image).map_err(SdkError::analysis)?;
    let guest = Guest::new(image, elf.as_ref()).map_err(SdkError::analysis)?;
    let entry = guest.code_pc(entry_pc, None).map_err(SdkError::target)?;
    let memory = MachineMemory::new(image, None).map_err(SdkError::workspace)?;
    let mut prep = MachinePreparation::new(&memory, entry);
    prep.private_stack = seed.private_stack;
    prep.ordinary_ram = seed.ram;
    prep.aligned = seed.aligned;
    prep.mxcsr = seed.mxcsr;
    prep.inline_depth = seed.inline_depth;
    prep.observe = CommitPoint::Exit;
    let subject = prepare_machine(image, prep)?;
    let mut witness = Witness {
        memory: seed.memory.clone(),
        ..Witness::default()
    };
    for (name, value) in &seed.registers {
        let reg = guest.register(name).map_err(SdkError::target)?;
        if name != reg.name {
            return Err(SdkError::invalid_argument(format!(
                "non-canonical seed register {name:?}"
            )));
        }
        witness.registers.insert(
            reg.id,
            Bits::parse(reg.width, value).map_err(SdkError::invalid_argument)?,
        );
    }
    for input in &seed.inputs {
        witness.inputs.push(InputReply {
            invocation: Default::default(),
            site: (BlockId(input.block), input.inst),
            source: input.source,
            value: Bits::parse(input.width, &input.value).map_err(SdkError::invalid_argument)?,
        });
    }
    replay_seed_on_subject(&subject, guest.abi, &seed.target, &witness, max_steps)
        .map_err(SdkError::analysis)
}

/// Validate a typed [`VerifiedSeed`] against schema v1 bounds without JSON scraping.
pub fn validate_seed(seed: &VerifiedSeed) -> std::result::Result<(), String> {
    let Some(seed_base) = crate::inspect::parse_address(&seed.image_base) else {
        return Err(format!("invalid seed image_base {:?}", seed.image_base));
    };
    if seed.seed_version != 1
        || seed.provenance != SEED_PROVENANCE
        || !seed.replayed
        || seed.binding.active_digest != seed.image_sha1
        || seed.binding.image_base != seed_base
        || (seed.binding.kind == SeedBindingKind::Base && seed.binding.base_digest.is_some())
        || (seed.binding.kind == SeedBindingKind::Revision
            && seed.binding.base_digest.as_deref() == Some(seed.image_sha1.as_str()))
        || seed.inline_depth > MAX_INLINE_DEPTH
        || seed.registers.len() > MAX_SEED_REGS
        || seed.memory.len() > MAX_SEED_MEMORY
        || seed.inputs.len() > MAX_SEED_STEPS
    {
        return Err(
            "unsupported or oversized reach seed; use a replayed version 1 witness from check"
                .into(),
        );
    }
    Ok(())
}

/// Atomically publish a JSON seed payload using a same-directory hard link.
///
/// Never replaces an existing destination file.
pub fn publish_seed(path: &Path, payload: &Value) -> std::result::Result<(), String> {
    static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);
    let mut encoded = serde_json::to_vec(payload).map_err(|e| format!("{}: {e}", path.display()))?;
    encoded.push(b'\n');
    if encoded.len() > MAX_SEED_JSON_BYTES {
        return Err(format!(
            "oversized reach seed; exceeds {MAX_SEED_JSON_BYTES} byte limit"
        ));
    }
    let mut name = path
        .file_name()
        .ok_or("seed output needs a filename")?
        .to_owned();
    let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    name.push(format!(".{}.{seq}.tmp", std::process::id()));
    let tmp = path.with_file_name(name);
    let mut file =
        std::fs::File::create_new(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
    let result = (|| -> std::io::Result<()> {
        file.write_all(&encoded)?;
        file.sync_all()?;
        drop(file);
        std::fs::hard_link(&tmp, path)
    })();
    let cleanup = std::fs::remove_file(&tmp);
    result
        .and(cleanup)
        .map_err(|e| format!("{}: {e}", path.display()))
}
