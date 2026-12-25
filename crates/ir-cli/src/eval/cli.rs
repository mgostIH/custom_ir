use super::*;

use std::path::Path;

pub(crate) const USAGE: &str = "\
Usage: custom-ir eval IMAGE --entry TARGET [--index INDEX] [--reg REG=VALUE]...
           [--mem ADDR=HEX]... [buffers] [observe] [image options]
           [--alloc TARGET [--free TARGET]] [--smt-concretize REG]
           [--patch FILE | --write-overlay PATH]
       custom-ir eval IMAGE --index INDEX --eval-call-sites TARGET [--force]
           [--max-sites N] [--max-total-steps N] [image options] [--write-overlay PATH]
       custom-ir eval IMAGE --snapshot TRACE --snapshot-id ID [--entry TARGET]
           [--index INDEX] [--reg REG=VALUE]... [observe] [--assume-default-mxcsr]
           [--write-overlay PATH]
       custom-ir eval IMAGE --seed FILE [--entry PC]
       custom-ir eval --ir FILE.ir [--abi o32|aapcs|sysv|win64] [--arg NAME=VALUE]...
           [--reg REG=VALUE]... [buffers] [--inspect-mem REG[:LEN]]...
       custom-ir eval --ir FILE.ir IMAGE --entry TARGET [--input ID=VALUE]...
           [--reg REG=VALUE]... [buffers] [--inspect-mem REG[:LEN]]... [image options]

Run a guest function or L1 IR in a sandbox. Check the verdict, not just the
exit code: a trap, missing mapping or step limit can be a reported result.
Example: custom-ir eval --elf app.elf --entry add_one --reg rdi=5 --format json

All modes:
  --format text|json  Print the result to stdout (default: text).
  --max-steps N       Budget per run: 1 to 1000000 IR steps (default 100000).
                      Supplied IR charges extra for wide or multi-value operations.

Image and entry:
  IMAGE is --elf FILE | --pe FILE | --n64 ROM | --real [ROM|DIR] | --real --checkout DIR.
  --real reads a GBA ROM or matched ELF/ROM directory (default: configured checkout).
  --base HEX places a PIE or PE (default: 0x555555554000 or PE preferred base,
  except when replaying a snapshot or seed).
  TARGET is a symbol or hex PC[/ctxN]. --symbol is an alias for --entry.
  On a raw GBA ROM, set bit 0 for Thumb. --index adds names from a matching index.
  --patch FILE applies a JSON patch set in memory for one guest entry.
  Omit --index: the file is still opened but index lookups are disabled.

Inputs and observations (where shown above):
  --reg REG=VALUE sets a register (up to 64). Use full architectural names on
  images; SP, PC and link registers are reserved. Values for --reg, --arg and
  --input are unsigned decimal, 0x hex or 0b binary and must fit the width.
  --mem ADDR=HEX maps writable bytes at a hex guest address (up to 256 disjoint
  regions, 1 MiB total). Gaps stay unmapped. Do not overlap code or other mappings.
  buffers: repeat --buf REG=SIZE for zeroed bytes or --buf-hex REG=HEX for
  initial bytes. Bind the pointer to a register (integer argument on images),
  not an SSA parameter. Up to 8 buffers, 1 to 65536 bytes each. SIZE is decimal.
  HEX byte strings use pairs without spaces or 0x.
  observe: --stop-at PC stops before the instruction when its boundary is known.
  Repeat --inspect-mem REG[:LEN] up to 8 times to read through final pointers
  (default 64 bytes, range 1 to 4096). Buffer previews show up to 4096 bytes.
  --write-overlay PATH creates or updates an overlay with at most one nonempty
  memory or buffer preview per return or requested stop. It records a site note
  with text when decodable. Existing values win. These are not proof premises.

Image options and single-entry models:
  An ordinary run starts with immutable image data and a private 64 KiB stack.
  --include-initial-data adds a private copy of writable ELF/PE data or maps
  the N64 boot payload read-only. The mapping limit is 128 MiB.
  --assume-default-mxcsr supplies default x86 floating-point controls unless
  explicitly set with --reg.
  --alloc TARGET models calls with a private 1 MiB heap. --free TARGET models
  a successful return without reclaiming storage. Both are off by default.
  --smt-concretize REG asks whether the observed register value is unique
  under the supplied inputs and limits. Unknown is not a proof.

Batch and replay:
  --eval-call-sites runs the target with arguments recovered at indexed calls.
  --force bypasses only target eligibility checks, not argument or sandbox checks.
  --max-sites N selects the first N sites in caller/PC order (1 to 256, default 256).
  --max-total-steps N caps the batch (1 to 10000000, default 2000000).
  --snapshot and --snapshot-id replay captured registers, memory and return
  boundary. --reg overrides captured values. Omit --base or use --base auto on
  relocatable images to use the recorded module base. Any index, explicit base
  or entry must match. No synthetic buffers or initial data.
  --seed replays a check witness to its L1 target using the recorded placement
  and state. Optional --entry checks a PC, not a symbol. No state overrides.

IR:
  Standalone --ir reads one function (16 MiB), with scratch buffers only and
  no external callees. Bind each parameter once with --arg (up to 64). Use
  zero-based N or pN, %N, %name or name; positions take priority over bare names.
  Registers use N or rN; --abi also enables architectural names. Up to 64
  combined register and buffer bindings.
  With IMAGE and --entry, supply machine L1 (256 KiB) without SSA parameters
  or returns. Preserve call-site metadata. --input binds decimal root read_input
  IDs (up to 64). The sandbox runs the supplied IR, not a fresh lift of the entry.";

#[derive(Default)]
struct CliArgs {
    image: Options,
    single: SingleOptions,
    batch: BatchOptions,
    pub(super) patch_file: Option<String>,
    index: Option<String>,
    overlay: Option<String>,
    snapshot_file: Option<String>,
    snapshot_id: Option<String>,
    seed: Option<String>,
    ir: Option<String>,
    abi: Option<String>,
    ssa_args: BTreeMap<String, Literal>,
    inputs: BTreeMap<u32, Literal>,
    seen: BTreeSet<String>,
    auto_base: bool,
    json: bool,
}

enum MachineRun {
    Single(ValidatedSingle),
    Batch(ValidatedBatch),
    Snapshot { path: String, request: ValidatedSnapshot },
}

pub(crate) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut cli = parse(args)?;
    if !cli.single.memory.is_empty()
        && let Some(flag) = ["--snapshot", "--snapshot-id", "--seed", "--eval-call-sites", "--ir"]
            .into_iter()
            .find(|f| cli.seen.contains(*f))
    {
        return Err(format!("--mem cannot be combined with {flag}"));
    }
    let json = cli.json;
    if let Some(path) = cli.seed.take() {
        let result = cli.replay_seed(&path)?;
        return if json {
            write_json(out, &result)
        } else {
            writeln!(out, "REACHED {} from {} (replayed seed)", result["target"], result["entry"])
                .map_err(|e| e.to_string())
        };
    }
    let result =
        if let Some(path) = cli.ir.take() { cli.evaluate_ir(Path::new(&path))? } else { cli.evaluate_machine()? };
    if json { write_json(out, &result) } else { write_text(out, &result).map_err(|err| err.to_string()) }
}

impl CliArgs {
    fn replay_seed(self, path: &str) -> Result<Value, String> {
        if !self.single.regs.is_empty()
            || !self.single.buffers.is_empty()
            || !self.inputs.is_empty()
            || !self.ssa_args.is_empty()
            || !self.single.inspect_mem.is_empty()
            || self
                .seen
                .iter()
                .any(|f| !matches!(f.as_str(), "--seed" | "--entry" | "--base" | "--max-steps" | "--format"))
        {
            return Err("--seed cannot be combined with state overrides or other evaluation modes".into());
        }
        replay_seed(
            path,
            self.image,
            self.seen.contains("--entry").then_some(&self.single.entry),
            self.single.max_steps,
        )
    }

    fn evaluate_ir(self, path: &Path) -> Result<Value, String> {
        if self.image.is_set() && self.seen.contains("--entry") {
            if self.auto_base
                || !self.ssa_args.is_empty()
                || self.seen.iter().any(|flag| {
                    !matches!(
                        flag.as_str(),
                        "--ir"
                            | "--entry"
                            | "--base"
                            | "--max-steps"
                            | "--format"
                            | "--include-initial-data"
                            | "--assume-default-mxcsr"
                    )
                })
            {
                return Err("image-backed --ir accepts --entry, a numeric --base, --reg, --input, buffers, --inspect-mem, --include-initial-data, --assume-default-mxcsr, --max-steps and --format; omit other options".into());
            }
            let image = self.image.load()?.ok_or("image-backed --ir requires a guest image")?;
            let data =
                ir_core::io::read_file(path, crate::standalone::MAX_INLINE_IR_BYTES).map_err(|e| format!("{}: {e}", path.display()))?;
            let text = std::str::from_utf8(&data).map_err(|e| format!("{}: invalid UTF-8 IR: {e}", path.display()))?;
            return standalone_eval::image_eval(&image, text, self.inputs, self.single);
        }
        if !self.inputs.is_empty() {
            return Err("--input requires image-backed --ir and --entry".into());
        }
        if self.image.is_set()
            || self.seen.iter().any(|flag| !matches!(flag.as_str(), "--ir" | "--abi" | "--max-steps" | "--format"))
        {
            return Err("standalone --ir cannot be combined with image or machine-only options; to replay machine IR, supply both an image and --entry".into());
        }
        let abi = self.abi.as_deref().map(standalone_eval::parse_abi).transpose()?;
        let input = crate::standalone::load(path)?;
        standalone_eval::evaluate(&input, abi, &self.ssa_args, self.single)
    }

    fn choose_machine(&mut self) -> Result<MachineRun, String> {
        if !self.inputs.is_empty() {
            return Err("--input requires image-backed --ir and --entry".into());
        }
        if self.abi.is_some() || !self.ssa_args.is_empty() {
            return Err("--abi and --arg require --ir".into());
        }
        if self.auto_base && self.snapshot_file.is_none() {
            return Err("--base auto requires --snapshot".into());
        }
        let explicit_entry = self.seen.contains("--entry");
        let call_sites = self.seen.contains("--eval-call-sites");
        let opts = std::mem::take(&mut self.single);
        if self.snapshot_file.is_some() || self.snapshot_id.is_some() {
            if [
                "--eval-call-sites",
                "--alloc",
                "--free",
                "--max-total-steps",
                "--max-sites",
                "--force",
                "--smt-concretize",
            ]
            .iter()
            .any(|flag| self.seen.contains(*flag))
            {
                return Err("snapshot replay cannot use call-site batch, allocator or SMT options".into());
            }
            let path = self.snapshot_file.take().ok_or("--snapshot-id requires --snapshot")?;
            let snapshot_id = self.snapshot_id.take().ok_or("--snapshot requires --snapshot-id")?;
            if !opts.buffers.is_empty() || opts.include_initial_data {
                return Err("snapshot replay cannot map synthetic buffers or initial writable image data".into());
            }
            let request = SnapshotOptions {
                snapshot_id,
                entry: explicit_entry.then_some(opts.entry),
                assume_default_mxcsr: opts.assume_default_mxcsr,
                regs: opts.regs,
                max_steps: opts.max_steps,
                stop_at: opts.stop_at,
                inspect_mem: opts.inspect_mem,
            }
            .validate()?;
            return Ok(MachineRun::Snapshot { path, request });
        }
        match (explicit_entry, call_sites) {
            (true, false) => {
                if ["--force", "--max-total-steps", "--max-sites"].iter().any(|&flag| self.seen.contains(flag)) {
                    return Err("--force, --max-total-steps and --max-sites require --eval-call-sites".into());
                }
                opts.validate().map(MachineRun::Single)
            }
            (false, true) => {
                if !opts.regs.is_empty()
                    || !opts.buffers.is_empty()
                    || !opts.inspect_mem.is_empty()
                    || opts.stop_at.is_some()
                    || opts.smt_concretize.is_some()
                    || opts.alloc.is_some()
                    || opts.free.is_some()
                {
                    return Err("single-run input, observation and allocator options require --entry".into());
                }
                if self.index.is_none() {
                    return Err("--eval-call-sites requires --index".into());
                }
                std::mem::take(&mut self.batch).validate().map(MachineRun::Batch)
            }
            _ => Err("select exactly one of --entry or --eval-call-sites".into()),
        }
    }

    fn evaluate_machine(mut self) -> Result<Value, String> {
        let request = self.choose_machine()?;
        let open_index = || self.index.as_deref().map(WorkspaceSession::open).transpose();
        if let Some(patch_path) = self.patch_file.take() {
            if self.overlay.is_some() {
                return Err("--patch cannot be combined with --write-overlay; omit --write-overlay to keep patched observations out of the base image's notes".into());
            }
            let MachineRun::Single(single) = request else {
                return Err("--patch in eval supports single-function evaluation only (not --eval-call-sites or --snapshot)".into());
            };
            let base = self.image.load()?.ok_or("eval --patch requires --elf, --pe, --real or --n64")?;
            let (patched, meta) = crate::patch::apply_to_image(base, Path::new(&patch_path))?;
            let index_joins = if let Some(idx_path) = self.index.as_deref() {
                let hdr = WorkspaceSession::open(idx_path)?;
                Some(meta.unavailable_note(&hdr.header().semantic_contract.sha1))
            } else {
                None
            };
            if let Some(note) = &index_joins {
                eprintln!("note: index_joins={note}");
            }
            let mut result = single.evaluate(&patched, None)?;
            if let Some(obj) = result.as_object_mut() {
                obj.insert("patch".into(), meta.json(index_joins.as_deref()));
            }
            return Ok(result);
        }
        let (image, trace, mut index) = match &request {
            MachineRun::Snapshot { path, .. } => {
                let (image, trace, index) = load_snapshot(self.image, Path::new(path), self.auto_base, open_index)?;
                (image, Some(trace), index)
            }
            MachineRun::Single(_) | MachineRun::Batch(_) => {
                let image = self.image.load()?.ok_or("eval requires --elf, --pe, --real or --n64")?;
                (image, None, open_index()?)
            }
        };
        let _overlay = self.overlay.as_deref().map(Path::new).map(|path| load_overlay(path, &image)).transpose()?;
        let result = match request {
            MachineRun::Single(request) => request.evaluate(&image, index.as_mut())?,
            MachineRun::Batch(request) => request.evaluate(&image, index.as_mut().expect("validated index option"))?,
            MachineRun::Snapshot { request, .. } => {
                request.evaluate(&image, index.as_mut(), &trace.expect("bound trace"))?
            }
        };
        if let Some(path) = &self.overlay {
            let mut ops = record_overlay_ops(&result)?;
            if !ops.is_empty() {
                ops.insert(0, ir_workbench::workspace::tx::EditOp::SetImageBase { base: image.load_base() });
                let res = ir_workbench::workspace::tx::commit(
                    Path::new(path),
                    image.digest(),
                    Some(image.load_base()),
                    None,
                    ir_workbench::workspace::tx::ConflictPolicy::Merge,
                    &ops,
                )
                .map_err(|e| format!("evaluation finished, but --write-overlay {path:?} failed: {e}"))?;
                if !res.preview.conflicts.is_empty() {
                    eprintln!(
                        "warning: eval --write-overlay kept {} conflicting field(s) in {path:?}: {}",
                        res.preview.conflicts.len(),
                        res.preview.conflicts.join("; ")
                    );
                }
            } else {
                eprintln!(
                    "warning: eval --write-overlay wrote no site notes to {path:?}; a return or requested stop with a nonempty memory or buffer preview is required"
                );
            }
        }
        Ok(result)
    }
}

fn load_snapshot(
    options: Options,
    path: &Path,
    auto: bool,
    open_index: impl Fn() -> Result<Option<WorkspaceSession>, String>,
) -> Result<(Image, ir_index::trace::Trace, Option<WorkspaceSession>), String> {
    let explicit_base = options.base();
    let mut capture = None;
    let mut index = None;
    let image = options
        .load_bound(
            auto,
            Some(&mut |digest| {
                index = open_index()?;
                if let Some(index) = &index
                    && !index.header().semantic_contract.sha1.eq_ignore_ascii_case(digest)
                {
                    return Err(format!(
                        "index image SHA-1 mismatch: index {}, active image {digest}",
                        index.header().semantic_contract.sha1
                    ));
                }
                let trace = ir_index::trace::Trace::load_runtime(path, digest)?;
                let runtime = trace.module_base;
                if let Some(index) = &index {
                    let index_base = crate::trace_audit::index_base(index.header())
                        .ok_or("cannot determine index image base for --snapshot")?;
                    if let Some(base) = explicit_base
                        && base != index_base
                    {
                        return Err(format!("--base {base:#x} disagrees with index image base {index_base:#x}"));
                    }
                    if index_base != runtime {
                        return Err(format!(
                            "index image base {index_base:#x} disagrees with snapshot runtime base {runtime:#x}"
                        ));
                    }
                }
                if let Some(base) = explicit_base
                    && base != runtime
                {
                    return Err(format!("--base {base:#x} disagrees with snapshot runtime base {runtime:#x}"));
                }
                capture = Some(trace);
                Ok(runtime)
            }),
        )?
        .ok_or("eval requires --elf, --pe, --real or --n64")?;
    let trace = capture.ok_or("image missing snapshot binding")?.bind_isa(crate::trace_audit::isa(&image))?;
    Ok((image, trace, index))
}

fn load_overlay(path: &Path, image: &Image) -> Result<ir_index::overlay::Overlay, String> {
    let mut overlay = crate::overlay::update(path, Some(image.digest()))?;
    overlay.check_base(Some(image.load_base()))?;
    overlay.image_base = Some(image.load_base());
    Ok(overlay)
}

fn parse(args: Vec<String>) -> Result<CliArgs, String> {
    let mut opts = CliArgs::default();
    let mut args = args.into_iter().peekable();
    while let Some(flag) = args.next() {
        if flag == "--base" {
            if !opts.seen.insert(flag) {
                return Err("repeated --base".into());
            }
            opts.auto_base = args.next_if(|value| value == "auto").is_some();
            if !opts.auto_base {
                opts.image.take("--base", &mut args)?;
            }
            continue;
        }
        if opts.image.take(&flag, &mut args)? {
            continue;
        }
        let flag_text = if flag == "--symbol" { "--entry" } else { flag.as_str() };
        if !matches!(flag_text, "--reg" | "--arg" | "--input" | "--buf" | "--buf-hex" | "--inspect-mem" | "--mem")
            && !opts.seen.insert(flag_text.to_owned())
        {
            if flag_text == "--entry" {
                return Err("specify only one --entry or --symbol".into());
            }
            return Err(format!("repeated {flag}"));
        }
        let mut value = || image_bytes::value(&flag, &mut args);
        match flag_text {
            "--patch" => opts.patch_file = Some(value()?),
            "--index" => opts.index = Some(value()?),
            "--write-overlay" => opts.overlay = Some(value()?),
            "--entry" => opts.single.entry = Literal::Text(value()?),
            "--seed" => opts.seed = Some(value()?),
            "--snapshot" => opts.snapshot_file = Some(value()?),
            "--snapshot-id" => opts.snapshot_id = Some(value()?),
            "--eval-call-sites" => opts.batch.target = value()?,
            "--ir" => opts.ir = Some(value()?),
            "--abi" => opts.abi = Some(value()?),
            "--input" | "--arg" | "--reg" | "--buf" | "--buf-hex" => bind_option(&mut opts, flag_text, &value()?)?,
            "--mem" => {
                check_region_count(opts.single.memory.len() + 1)?;
                opts.single.memory.push(value()?);
            }
            "--inspect-mem" => opts.single.inspect_mem.push(value()?),
            "--stop-at" => opts.single.stop_at = Some(Literal::Text(value()?)),
            "--smt-concretize" => opts.single.smt_concretize = Some(value()?),
            "--alloc" => opts.single.alloc = Some(Literal::Text(value()?)),
            "--free" => opts.single.free = Some(Literal::Text(value()?)),
            "--assume-default-mxcsr" => {
                opts.single.assume_default_mxcsr = true;
                opts.batch.assume_default_mxcsr = true;
            }
            "--include-initial-data" => {
                opts.single.include_initial_data = true;
                opts.batch.include_initial_data = true;
            }
            "--max-steps" => {
                opts.single.max_steps = parse_count(&flag, &value()?)?;
                opts.batch.max_steps = opts.single.max_steps;
            }
            "--max-total-steps" => opts.batch.max_total_steps = parse_count(&flag, &value()?)?,
            "--max-sites" => opts.batch.max_sites = parse_count(&flag, &value()?)?,
            "--force" => opts.batch.force = true,
            "--format" => {
                opts.json = match value()?.as_str() {
                    "text" => false,
                    "json" => true,
                    _ => return Err("--format expects text or json".into()),
                }
            }
            _ => return Err(format!("unknown option {flag}\n{USAGE}")),
        }
    }
    Ok(opts)
}

fn bind_option(opts: &mut CliArgs, flag: &str, pair: &str) -> Result<(), String> {
    let (name, value) = pair.split_once('=').ok_or_else(|| {
        let field = if flag == "--input" { "ID" } else { "NAME" };
        format!("{flag} expects {field}=VALUE")
    })?;
    if flag == "--input" {
        let id = name.parse::<u32>().map_err(|_| "--input expects a decimal input ID")?;
        if opts.inputs.insert(id, Literal::Text(value.into())).is_some() {
            return Err(format!("duplicate input {id}"));
        }
        return Ok(());
    }
    let previous = match flag {
        "--arg" => opts.ssa_args.insert(name.into(), Literal::Text(value.into())).is_some(),
        "--reg" => opts.single.regs.insert(name.into(), Literal::Text(value.into())).is_some(),
        "--buf" => opts.single.buffers.insert(name.into(), Buffer::Size(parse_count(flag, value)?)).is_some(),
        "--buf-hex" => opts.single.buffers.insert(name.into(), Buffer::Hex(value.into())).is_some(),
        _ => unreachable!("binding option"),
    };
    if previous {
        let what = if flag == "--arg" { "argument" } else { "input register" };
        return Err(format!("duplicate {what} {name:?}"));
    }
    Ok(())
}

fn parse_count(flag: &str, text: &str) -> Result<usize, String> {
    text.parse().map_err(|_| format!("{flag} expects an unsigned decimal count"))
}
