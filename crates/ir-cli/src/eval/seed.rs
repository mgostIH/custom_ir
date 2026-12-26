use super::*;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SeedInput {
    block: u32,
    inst: usize,
    source: u32,
    width: ir_core::ast::Width,
    value: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Seed {
    seed_version: u32,
    provenance: String,
    replayed: bool,
    entry: String,
    image_sha1: String,
    image_base: String,
    isa: String,
    abi: String,
    target: String,
    registers: BTreeMap<String, String>,
    memory: BTreeMap<u64, u8>,
    inputs: Vec<SeedInput>,
    private_stack: bool,
    ram: bool,
    aligned: bool,
    mxcsr: bool,
    inline_depth: usize,
}

pub(crate) fn validate_seed_json(data: &[u8]) -> Result<(), String> {
    if data.len() > 16 << 20 {
        return Err("oversized reach seed; exceeds 16 MiB limit".into());
    }
    let seed: Seed = serde_json::from_slice(data).map_err(|e| format!("invalid reach seed: {e}"))?;
    if seed.seed_version != 1
        || seed.provenance != crate::check::SEED_PROVENANCE
        || !seed.replayed
        || seed.inline_depth > crate::check::MAX_INLINE_DEPTH
        || seed.registers.len() > MAX_REGS
        || seed.memory.len() > 1 << 20
        || seed.inputs.len() > MAX_STEPS
    {
        return Err("unsupported or oversized reach seed; use a replayed version 1 witness from check".into());
    }
    Ok(())
}

pub(super) fn replay_seed(
    path: &str,
    image: Options,
    entry: Option<&Literal>,
    max_steps: usize,
) -> Result<Value, String> {
    bounded("max_steps", max_steps, MAX_STEPS)?;
    let data = ir_core::io::read_file(path.as_ref(), 16 << 20).map_err(|e| format!("{path}: {e}"))?;
    validate_seed_json(&data).map_err(|e| format!("{path}: {e}"))?;
    let seed: Seed = serde_json::from_slice(&data).map_err(|e| format!("{path}: invalid reach seed: {e}"))?;
    let pc = image_bytes::parse_address(&seed.entry).ok_or("invalid seed entry")?;
    let base = image_bytes::parse_address(&seed.image_base).ok_or("invalid seed base")?;
    if image.base().is_some_and(|b| b != base) {
        return Err(format!("{path}: seed load base mismatch; omit --base to use the recorded base {base:#x}"));
    }
    let image = image
        .load_bound(
            false,
            Some(&mut |digest| {
                if digest != seed.image_sha1 {
                    return Err(format!("{path}: seed image_sha1 mismatch; use the original image with SHA-1 {}", seed.image_sha1));
                }
                Ok(base)
            }),
        )?
        .ok_or("--seed requires a guest image")?;
    if image.load_base() != base || seed.isa != image.target_identity().0 {
        return Err("seed placement or ISA mismatch".into());
    }
    if let Some(selector) = entry {
        let guest = Guest::new(&image, None)?;
        let (raw, context) = coordinate(selector)?;
        if guest.code_pc(raw, context)? != guest.code_pc(pc, None)? {
            return Err(format!("{path}: seed entry mismatch; omit --entry to use the recorded PC {pc:#x}"));
        }
    }
    crate::guest::with_image(&image, None, None, |bound| {
        if bound.abi().name != seed.abi {
            return Err("seed ABI mismatch".into());
        }
        let settings = crate::check::BoundOptions {
            private_stack: seed.private_stack,
            ordinary_ram: seed.ram,
            aligned: seed.aligned,
            mxcsr: seed.mxcsr,
            inline_depth: seed.inline_depth,
            ..Default::default()
        };
        let root = format!("{pc:#x}");
        bound.with_subject(root.as_str().into(), settings, ir_core::observation::CommitPoint::Exit, |subject, arch, _| {
            let mut witness = ir_sat::check::Witness { memory: seed.memory, ..Default::default() };
            for (name, value) in &seed.registers {
                let id = crate::check::register(name, Some(arch))?;
                let reg = arch.register(id).ok_or("unknown seed register")?;
                if name != reg.name { return Err("non-canonical seed register".into()); }
                witness.registers.insert(id, Bits::parse(reg.width, value)?);
            }
            for input in seed.inputs {
                witness.inputs.push(ir_sat::check::InputReply { invocation: Default::default(), site: (BlockId(input.block), input.inst),
                    source: input.source, value: Bits::parse(input.width, &input.value)? });
            }
            crate::check::replay_seed(subject, bound.abi(), &seed.target, &witness, max_steps)?;
            Ok(json!({"verdict":"reached","replayed":true,"entry":root,"target":seed.target,"image_sha1":image.digest(),
                "provenance":seed.provenance,"witness":crate::check::witness_json(&witness)}))
        })
    })
}
