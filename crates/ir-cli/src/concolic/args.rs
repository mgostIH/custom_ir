use std::path::PathBuf;

use ir_core::ast::{Bits, RegId, Width};

use crate::eval::{self, Literal};
use crate::format::TextFormat;
use crate::image_bytes;

use super::ImageOptions;
use super::host::{self, SymRamSpec};

pub(crate) const MAX_SYM_REGS: usize = 16;
pub(crate) const MAX_SYM_RAM_REGIONS: usize = 16;
pub(crate) const MAX_INLINE_DEPTH: usize = 4;
pub(crate) const MAX_RUNS: usize = 1024;
pub(crate) const MAX_STEPS: usize = 100_000;
pub(crate) const MAX_TICKS: u64 = 200_000_000;
pub(crate) const MAX_GATES: usize = 2_000_000;
pub(crate) const MAX_INDIRECT_TARGETS: usize = 64;

pub(crate) const USAGE: &str = "\
Explore paths, indirect targets and traps concretely with sat-smt bitvectors.
Usage: custom-ir concolic IMAGE --symbol NAME|--entry ADDR [OPTIONS]
       custom-ir concolic --ir FILE.ir [OPTIONS]

Inputs (choose one):
  --ir FILE                  Standalone L1 IR function (symbolizes SSA parameters).
  --elf FILE | --pe FILE     x86-64 ELF64 or PE32+ image.
  --real [PATH]              GBA ROM or matched cartridge directory.
  --n64 PATH --entry 0xPC    N64 O32 ROM and boot code address.
  --base HEX                 Load base for PIE ELF or PE.
  --symbol NAME | --entry PC Entry function symbol or hexadecimal address.

Symbolic and concrete inputs:
  --sym-reg REG              Symbolize an entry architectural register (repeatable).
  --sym-ram ADDR:LEN         Symbolize writable byte RAM (repeatable, hex ADDR, decimal LEN).
  --reg REG=VAL              Fix an initial register (or seed a symbolic register).
  --mem ADDR=HEX             Map writable bytes (initializes --sym-ram if inside one).
  --include-initial-data     Map writable ELF/PE initial data as private RAM.
  --assume-default-mxcsr     Set default x86 MXCSR controls unless overridden.

Targets and budgets:
  --reach 0xPC|bbN           Steer toward a PC or block and stop on verified hit.
  --sink trap                Steer toward any trap (e.g. ud2 / TrapExit).
  --inline-depth N           Bounded interprocedural callee dispatch depth (0..=4, default 0).
  --max-runs N               Total attempted runs (1..=1024, default 64).
  --max-steps N              IR step fuel per run (1..=100000, default 10000).
  --max-ticks N              sat-smt tick budget per path analysis (default 20000000).
  --max-gates N              sat-smt gate budget per analyzed run (default 500000).
  --indirect-targets N       Max uncovered indirect targets per path (0..=64, default 16).

Output:
  --emit-seed FILE           Atomically save a verified witness compatible with eval --seed.
  --format text|json         Output format (default: text).";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Sink {
    Trap,
}

pub(crate) struct Request {
    pub(crate) entry: Option<Literal>,
    pub(crate) sym_regs: Vec<String>,
    pub(crate) sym_ram: Vec<String>,
    pub(crate) regs: Vec<(String, Literal)>,
    pub(crate) mem: Vec<String>,
    pub(crate) reach: Option<String>,
    pub(crate) sink: Option<Sink>,
    pub(crate) inline_depth: usize,
    pub(crate) max_runs: usize,
    pub(crate) max_steps: usize,
    pub(crate) max_ticks: u64,
    pub(crate) max_gates: usize,
    pub(crate) indirect_targets: usize,
    pub(crate) assume_default_mxcsr: bool,
    pub(crate) include_initial_data: bool,
    pub(crate) emit_seed: Option<PathBuf>,
    pub(crate) format: TextFormat,
}

impl Default for Request {
    fn default() -> Self {
        Self {
            entry: None,
            sym_regs: Vec::new(),
            sym_ram: Vec::new(),
            regs: Vec::new(),
            mem: Vec::new(),
            reach: None,
            sink: None,
            inline_depth: 0,
            max_runs: 64,
            max_steps: 10_000,
            max_ticks: 20_000_000,
            max_gates: 500_000,
            indirect_targets: 16,
            assume_default_mxcsr: false,
            include_initial_data: false,
            emit_seed: None,
            format: TextFormat::Text,
        }
    }
}

impl Request {
    pub(crate) fn validate(&self) -> Result<(), String> {
        if self.sym_regs.len() > MAX_SYM_REGS {
            return Err(format!("at most {MAX_SYM_REGS} --sym-reg flags allowed"));
        }
        if self.sym_ram.len() > MAX_SYM_RAM_REGIONS {
            return Err(format!("at most {MAX_SYM_RAM_REGIONS} --sym-ram flags allowed"));
        }
        if self.inline_depth > MAX_INLINE_DEPTH {
            return Err(format!("--inline-depth must be 0..={MAX_INLINE_DEPTH}"));
        }
        if !(1..=MAX_RUNS).contains(&self.max_runs) {
            return Err(format!("--max-runs must be 1..={MAX_RUNS}"));
        }
        if !(1..=MAX_STEPS).contains(&self.max_steps) {
            return Err(format!("--max-steps must be 1..={MAX_STEPS}"));
        }
        if !(1..=MAX_TICKS).contains(&self.max_ticks) {
            return Err(format!("--max-ticks must be 1..={MAX_TICKS}"));
        }
        if !(1..=MAX_GATES).contains(&self.max_gates) {
            return Err(format!("--max-gates must be 1..={MAX_GATES}"));
        }
        if self.indirect_targets > MAX_INDIRECT_TARGETS {
            return Err(format!("--indirect-targets must be 0..={MAX_INDIRECT_TARGETS}"));
        }
        if self.reach.is_some() && self.sink.is_some() {
            return Err("use either --reach or --sink, not both".into());
        }
        Ok(())
    }
}

pub(super) fn parse_ir_reg_id(text: &str) -> Result<RegId, String> {
    let raw = text
        .strip_prefix("reg")
        .or_else(|| text.strip_prefix('r'))
        .unwrap_or(text);
    raw.parse::<u16>()
        .map(RegId)
        .map_err(|_| format!("invalid standalone register ID {text:?}; use N or rN"))
}

pub(super) fn parse_literal_bits(width: Width, lit: &Literal) -> Result<Bits, String> {
    match lit {
        Literal::Text(s) => Bits::parse(width, s),
        Literal::Number(n) => {
            if width.bits() < 64 && (*n >> width.bits()) != 0 {
                return Err(format!("value {n:#x} does not fit width {width}"));
            }
            Ok(Bits::from_u64(width, *n))
        }
    }
}

pub(super) fn parse_sym_ram(specs: &[String]) -> Result<Vec<SymRamSpec>, String> {
    let mut out = Vec::with_capacity(specs.len());
    let mut total = 0usize;
    for spec in specs {
        let (addr_s, len_s) = spec
            .split_once(':')
            .ok_or_else(|| format!("invalid --sym-ram {spec:?}; expected ADDR:LEN"))?;
        let start = image_bytes::parse_address(addr_s)
            .ok_or_else(|| format!("invalid --sym-ram address {addr_s:?}"))?;
        let len: usize = len_s
            .parse()
            .map_err(|_| format!("invalid --sym-ram length {len_s:?}"))?;
        if len == 0 || len > host::MAX_SYM_RAM_REGION {
            return Err(format!(
                "--sym-ram length must be 1..={}",
                host::MAX_SYM_RAM_REGION
            ));
        }
        total = total
            .checked_add(len)
            .filter(|&n| n <= host::MAX_SYM_RAM_TOTAL)
            .ok_or_else(|| format!("--sym-ram exceeds {} total bytes", host::MAX_SYM_RAM_TOTAL))?;
        start
            .checked_add((len - 1) as u64)
            .ok_or("--sym-ram range overflows address space")?;
        out.push(SymRamSpec { start, len });
    }
    Ok(out)
}

pub(crate) fn parse_mem_regions(specs: &[String]) -> Result<Vec<(u64, Vec<u8>)>, String> {
    if specs.len() > eval::MAX_MEMORY_REGIONS {
        return Err(format!(
            "at most {} --mem regions are allowed",
            eval::MAX_MEMORY_REGIONS
        ));
    }
    let mut remaining = eval::MAX_MEMORY_BYTES;
    let mut out = Vec::with_capacity(specs.len());
    for spec in specs {
        let (addr_s, hex_s) = spec
            .split_once('=')
            .ok_or_else(|| format!("invalid --mem {spec:?}; expected ADDR=HEX"))?;
        let start = image_bytes::parse_address(addr_s)
            .ok_or_else(|| format!("invalid --mem address {addr_s:?}"))?;
        if hex_s.is_empty() || !hex_s.len().is_multiple_of(2) || !hex_s.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("invalid --mem hex bytes in {spec:?}"));
        }
        let byte_len = hex_s.len() / 2;
        remaining = remaining
            .checked_sub(byte_len)
            .ok_or("--mem exceeds the 1 MiB memory cap")?;
        start
            .checked_add((byte_len - 1) as u64)
            .ok_or("--mem range overflows address space")?;
        let bytes = hex_s
            .as_bytes()
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[hi, lo]| {
                let nib = |b: u8| char::from(b).to_digit(16).expect("validated hex") as u8;
                (nib(hi) << 4) | nib(lo)
            })
            .collect();
        out.push((start, bytes));
    }
    Ok(out)
}

pub(super) fn parse_args(args: Vec<String>) -> Result<(ImageOptions, Option<String>, Request), String> {
    let mut image = ImageOptions::default();
    let mut ir_path = None;
    let mut req = Request::default();
    let mut it = args.into_iter().peekable();
    while let Some(arg) = it.next() {
        let next = |it: &mut std::iter::Peekable<std::vec::IntoIter<String>>, flag: &str| {
            it.next().ok_or_else(|| format!("missing value for {flag}"))
        };
        if image.take(&arg, &mut it)? {
            continue;
        }
        match arg.as_str() {
            "--ir" => {
                if ir_path.replace(next(&mut it, "--ir")?).is_some() {
                    return Err("duplicate --ir".into());
                }
            }
            "--symbol" | "--entry" => {
                let val = next(&mut it, &arg)?;
                if req.entry.replace(Literal::Text(val)).is_some() {
                    return Err("duplicate --symbol/--entry".into());
                }
            }
            "--sym-reg" => req.sym_regs.push(next(&mut it, "--sym-reg")?),
            "--sym-ram" => req.sym_ram.push(next(&mut it, "--sym-ram")?),
            "--reg" => {
                let spec = next(&mut it, "--reg")?;
                let (name, val) = spec
                    .split_once('=')
                    .ok_or_else(|| format!("invalid --reg {spec:?}; expected REG=VAL"))?;
                req.regs.push((name.to_owned(), Literal::Text(val.to_owned())));
            }
            "--mem" => req.mem.push(next(&mut it, "--mem")?),
            "--reach" => {
                if req.reach.replace(next(&mut it, "--reach")?).is_some() {
                    return Err("duplicate --reach".into());
                }
            }
            "--sink" => {
                let val = next(&mut it, "--sink")?;
                match val.as_str() {
                    "trap" => req.sink = Some(Sink::Trap),
                    other => return Err(format!("invalid --sink {other:?}; expected trap")),
                }
            }
            "--inline-depth" => {
                req.inline_depth = next(&mut it, "--inline-depth")?
                    .parse()
                    .map_err(|_| "invalid --inline-depth")?;
            }
            "--max-runs" => {
                req.max_runs = next(&mut it, "--max-runs")?
                    .parse()
                    .map_err(|_| "invalid --max-runs")?;
            }
            "--max-steps" => {
                req.max_steps = next(&mut it, "--max-steps")?
                    .parse()
                    .map_err(|_| "invalid --max-steps")?;
            }
            "--max-ticks" => {
                req.max_ticks = next(&mut it, "--max-ticks")?
                    .parse()
                    .map_err(|_| "invalid --max-ticks")?;
            }
            "--max-gates" => {
                req.max_gates = next(&mut it, "--max-gates")?
                    .parse()
                    .map_err(|_| "invalid --max-gates")?;
            }
            "--indirect-targets" => {
                req.indirect_targets = next(&mut it, "--indirect-targets")?
                    .parse()
                    .map_err(|_| "invalid --indirect-targets")?;
            }
            "--emit-seed" => {
                let val = next(&mut it, "--emit-seed")?;
                if req.emit_seed.replace(PathBuf::from(val)).is_some() {
                    return Err("duplicate --emit-seed".into());
                }
            }
            "--include-initial-data" => req.include_initial_data = true,
            "--assume-default-mxcsr" => req.assume_default_mxcsr = true,
            "--format" => {
                let val = next(&mut it, "--format")?;
                req.format = match val.as_str() {
                    "text" => TextFormat::Text,
                    "json" => TextFormat::Json,
                    other => return Err(format!("invalid --format {other:?}; use text or json")),
                };
            }
            other => return Err(format!("unknown option {other:?}")),
        }
    }
    Ok((image, ir_path, req))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_mem_regions_enforces_byte_region_and_address_caps() {
        let chunk_hex = "aa".repeat(32 * 1024);
        let huge: Vec<String> = (0..33u64)
            .map(|i| format!("{:#x}={chunk_hex}", 0x10_0000 + i * 32 * 1024))
            .collect();
        let err = parse_mem_regions(&huge).expect_err("expected >1 MiB rejection");
        assert!(err.contains("1 MiB"), "unexpected error: {err}");

        let many: Vec<String> = (0..257u64)
            .map(|i| format!("{:#x}=aa", 0x1000 + i))
            .collect();
        let err = parse_mem_regions(&many).expect_err("expected >256 regions rejection");
        assert!(err.contains("256"), "unexpected error: {err}");

        let err = parse_mem_regions(&["0xffffffffffffffff=aabb".to_owned()])
            .expect_err("expected address overflow rejection");
        assert!(err.contains("overflow"), "unexpected error: {err}");

        let err = parse_mem_regions(&["0x1000=".to_owned()])
            .expect_err("expected empty hex rejection");
        assert!(err.contains("hex"), "unexpected error: {err}");
    }
}
