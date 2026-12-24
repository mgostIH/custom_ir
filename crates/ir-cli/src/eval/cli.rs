use super::*;

use std::path::Path;

pub(crate) const USAGE: &str = "\
Usage: custom-ir eval ((--pe|--elf|--n64) PATH | --real [PATH]) [--base HEX] [--index INDEX]
    (--entry TARGET | --symbol TARGET) [--reg NAME=VALUE]... [--mem ADDR=HEX]...
    [--buf NAME=SIZE | --buf-hex NAME=HEX]...
    [--stop-at PC] [--inspect-mem REG[:LEN]]... [--smt-concretize REG]
    [--alloc TARGET [--free TARGET]] [common options]
  or: custom-ir eval ((--pe|--elf|--n64) PATH | --real [PATH]) --seed FILE [--base HEX] [--entry ADDR]
    [--max-steps N] [--format text|json]   replay a check witness up to its precise L1 target
  or: custom-ir eval ((--pe|--elf|--n64) PATH | --real [PATH]) [--base HEX|auto] [--index INDEX]
    --snapshot FILE --snapshot-id ID [--entry TARGET] [--reg NAME=VALUE]... [--max-steps N]
  or: custom-ir eval ((--pe|--elf|--n64) PATH | --real [PATH]) [--base HEX] --index INDEX
    --eval-call-sites TARGET [--force] [--max-total-steps N] [--max-sites N] [common options]
  or: custom-ir eval --ir FILE.ir [--abi o32|aapcs|sysv|win64]
    [--arg NAME=VALUE]... [--reg NAME=VALUE]... [--buf NAME=SIZE | --buf-hex NAME=HEX]...
    [--inspect-mem REG[:LEN]]... [--max-steps N] [--format text|json]
  or: custom-ir eval --ir FILE.ir ((--pe|--elf|--n64) PATH | --real [PATH]) [--base HEX] --entry TARGET
    [--input ID=VALUE]... [--reg NAME=VALUE]... [--buf NAME=SIZE | --buf-hex NAME=HEX]...
    [--inspect-mem REG[:LEN]]... [--assume-default-mxcsr] [--include-initial-data]
    [--max-steps N] [--format text|json]
    Replay machine L1 with image mappings, stack, call-site provenance and explicit root read_input values.
    Status checks apply to reads present in L1, not dead reads removed before export.

--real DIR accepts a matched cartridge pair (also --real --checkout DIR; omit DIR to use the configured checkout).
For standalone IR, use name, %name or %N for SSA names or IDs, and N or pN for positions.
Positions take precedence over bare SSA names. Registers use numeric IDs (N or rN), or
architectural names with --abi. Only scratch buffers are mapped; they bind registers, not SSA parameters.

Common machine options (without --ir): --max-steps N --assume-default-mxcsr --include-initial-data --format text|json --write-overlay PATH
Default: 100000 IR steps/run, 2000000 steps/batch, at most 256 sites. Buffers: 64 KiB each.
Only immutable image data is mapped by default. Initial writable data and allocation are opt-in.
--symbol is an alias for --entry. --mem maps writable bytes at a hexadecimal guest address
(single machine runs only, up to 256 disjoint regions, 1 MiB total). Gaps remain unmapped.
--write-overlay saves observed bytes and decoded text from successful runs as presentation-only site notes.
With --snapshot, omit --base or use --base auto to load PIE/relocatable PE at the recorded module_base.
An explicit base and any supplied index must agree with the snapshot.
A raw cartridge PC uses the ARM/Thumb pointer convention (set bit zero for Thumb).";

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
                return Err("image-backed --ir requires ordinary single-entry replay options".into());
            }
            let image = self.image.load()?.ok_or("image-backed --ir requires a guest image")?;
            let data =
                ir_core::io::read_file(path, crate::standalone::MAX_INLINE_IR_BYTES).map_err(|e| e.to_string())?;
            let text = std::str::from_utf8(&data).map_err(|e| e.to_string())?;
            return standalone_eval::image_eval(&image, text, self.inputs, self.single);
        }
        if !self.inputs.is_empty() {
            return Err("--input requires image-backed --ir and --entry".into());
        }
        if self.image.is_set()
            || self.seen.iter().any(|flag| !matches!(flag.as_str(), "--ir" | "--abi" | "--max-steps" | "--format"))
        {
            return Err("--ir cannot be combined with guest image or execution options".into());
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
                return Err("--patch cannot be combined with --write-overlay (Overlay v2 stays bound to BaseImage)".into());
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
                )?;
                if !res.preview.conflicts.is_empty() {
                    eprintln!(
                        "warning: eval --write-overlay skipped {} conflicting site note(s): {}",
                        res.preview.conflicts.len(),
                        res.preview.conflicts.join("; ")
                    );
                }
            } else {
                eprintln!(
                    "warning: eval --write-overlay wrote no site notes (no inspected bytes or decoded output recorded)"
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
