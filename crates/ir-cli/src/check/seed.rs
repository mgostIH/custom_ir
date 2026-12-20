use ir_image::ImageBytes;
use super::*;

pub(crate) const SEED_PROVENANCE: &str = "smt-replayed-witness";

/// Same-directory hard links publish a complete file without replacing an
/// existing destination. Never remove the destination, even on an I/O error.
pub(super) fn publish_seed(path: &Path, payload: &Value) -> Result<(), String> {
    let mut name = path.file_name().ok_or("seed output needs a filename")?.to_owned();
    name.push(format!(".{}.tmp", std::process::id()));
    let tmp = path.with_file_name(name);
    let mut file = std::fs::File::create_new(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
    let result = (|| -> std::io::Result<()> {
        let mut writer = std::io::BufWriter::new(&mut file);
        writeln!(writer, "{payload}")?;
        writer.flush()?;
        drop(writer);
        file.sync_all()?;
        drop(file);
        std::fs::hard_link(&tmp, path)
    })();
    let cleanup = std::fs::remove_file(&tmp);
    result.and(cleanup).map_err(|e| format!("{}: {e}", path.display()))
}

pub(super) fn reach_seed(
    options: &Options<'_>,
    subject: &Subject<'_, '_>,
    target: &str,
    w: &Witness,
) -> Result<Value, String> {
    let entry = subject.entry.ok_or("seed requires a guest entry")?;
    let digest = subject.image_sha1.as_deref().ok_or("seed requires a bound image")?;
    let arch = options.source.arch().ok_or("seed requires a guest architecture")?;
    let abi = options.source.abi().ok_or("seed requires a guest ABI")?;
    let Source::Bound { image, .. } = options.source else {
        return Err("seed requires a guest image".into());
    };
    let isa = match image.bytes() {
        ImageBytes::Gba { .. } => "gba",
        ImageBytes::N64(_) => "mips",
        ImageBytes::Elf(_) | ImageBytes::Pe(_) => "x86",
    };
    if subject.uses_receipts() || !w.params.is_empty() || options.inline_depth > MAX_INLINE_DEPTH {
        return Err(format!(
            "seed requires a replayable guest prefix without summary projections or SSA parameters and inline depth <= {MAX_INLINE_DEPTH}"
        ));
    }
    let mut registers = BTreeMap::new();
    for (&id, value) in &w.registers {
        let desc = arch.register(id).ok_or_else(|| format!("unknown seed register {}", id.0))?;
        if desc.width != value.width() || registers.insert(desc.name, hex(value)).is_some() {
            return Err("incompatible seed register".into());
        }
    }
    let inputs = w
        .inputs
        .iter()
        .map(|r| {
            json!({"block":r.site.0.0,"inst":r.site.1,"source":r.source,
        "width":r.value.width(),"value":hex(&r.value)})
        })
        .collect::<Vec<_>>();
    let pc = entry.pc | u64::from(isa == "gba" && entry.context == THUMB);
    Ok(json!({"seed_version":1,"provenance":SEED_PROVENANCE,"replayed":true,
        "entry":format!("{pc:#x}"),"image_sha1":digest,"image_base":format!("{:#x}",
            if matches!(subject.placement,ir_index::ImagePlacement::Cartridge { .. }) { 0 } else { subject.placement.load_base() }),
        "isa":isa,"abi":abi.name,"target":target,"registers":registers,"memory":w.memory,"inputs":inputs,
        "private_stack":subject.prepared.frame().is_some(),"ram":options.ordinary_ram,
        "aligned":options.source.aligned(),"inline_depth":options.inline_depth,
        "mxcsr":options.source.mxcsr()}))
}

pub(crate) fn replay_seed(
    subject: &Subject<'_, '_>,
    abi: &arch_common::Abi<'_>,
    target: &str,
    witness: &Witness,
    max_steps: usize,
) -> Result<(), String> {
    let site = if target.starts_with("0x") {
        pc_site(&subject.provenance, subject.prepared.facts(), guest_site(abi, target)?)?.1
    } else {
        Site::Term(subject.resolve_query_block(target, abi)?)
    };
    let limits = Limits { max_blocks: max_steps, ..Limits::default() };
    Scope::new(&subject.prepared, limits).with_replay_steps(max_steps).replay_reach(site, witness)
}
