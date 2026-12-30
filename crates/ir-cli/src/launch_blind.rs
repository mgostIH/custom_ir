//! Thin CLI entry point for `custom-ir blind-equiv`.
//! All admission, discovery, replay, and serialization live in `ir-sdk::blind`.

use std::{
    ffi::OsString,
    fs,
    io::{self, Write},
    path::PathBuf,
    process::ExitCode,
    str::FromStr,
};

use ir_sdk::blind::{
    AdvancedEngineHook, BlindArm, BlindCliArgs, BlindTaskSpec, CERTIFICATE_FILENAME, SUPPORTED_ABI,
    run_blind_equiv_with_hook,
};

pub(crate) fn help_blind() -> &'static str {
    "Usage:
  custom-ir blind-equiv --arm <ARM>
  custom-ir blind-equiv --arm <ARM> --ref PATH --cand PATH --min-len N [OPTIONS]

Modes:
  Harness mode (no --ref/--cand): reads ./public_task.json and uses ./cache
  Standalone mode: compares two stripped ELF64 subjects directly

Options:
  --arm A|B|C|D|E|F|E0|E1|F0|F1  Evaluation arm selector (required)
  --public-task PATH             Override public_task.json path (default ./public_task.json)
  --ref PATH                     Reference stripped ELF64 path
  --ref-entry HEX                Optional reference entry PC (hex or decimal)
  --cand PATH                    Candidate stripped ELF64 path
  --cand-entry HEX               Optional candidate entry PC (hex or decimal)
  --min-len N                    Minimum input byte length (default 0)
  --max-len N|none               Maximum input byte length (default none)
  --max-wall-s F                 Wall-clock deadline in seconds (default 30.0)
  --max-work-units N             Aggregate work unit budget (default 1000000)
  --cache-dir DIR                Output cache directory (harness default: cache)
  --out-json PATH                Write JSON submission to PATH instead of stdout
  --cert-out PATH                Copy emitted certificate.bin to PATH if present"
}

fn next_val<'a>(args: &'a [OsString], idx: &mut usize, flag: &str) -> Result<&'a OsString, String> {
    *idx += 1;
    args.get(*idx)
        .ok_or_else(|| format!("missing value for {flag}"))
}

fn parse_u64_hex_or_dec(raw: &str, label: &str) -> Result<u64, String> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid hex {label} {raw:?}: {e}"))
    } else {
        trimmed
            .parse::<u64>()
            .map_err(|e| format!("invalid {label} {raw:?}: {e}"))
    }
}

fn parse_opt_str(val: &OsString, flag: &str) -> Result<String, String> {
    val.to_str()
        .map(str::to_owned)
        .ok_or_else(|| format!("non-UTF-8 value for {flag}"))
}

fn run_inner(args: &[OsString]) -> Result<(), String> {
    let mut arm: Option<BlindArm> = None;
    let mut public_task: Option<PathBuf> = None;
    let mut ref_path: Option<PathBuf> = None;
    let mut ref_entry: Option<u64> = None;
    let mut cand_path: Option<PathBuf> = None;
    let mut cand_entry: Option<u64> = None;
    let mut min_len: u64 = 0;
    let mut max_len: Option<u64> = None;
    let mut max_wall_s: f64 = 30.0;
    let mut max_work_units: u64 = 1_000_000;
    let mut cache_dir: Option<PathBuf> = None;
    let mut out_json: Option<PathBuf> = None;
    let mut cert_out: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i]
            .to_str()
            .ok_or_else(|| format!("non-UTF-8 argument {:?}", args[i]))?;
        match flag {
            "--arm" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                arm = Some(BlindArm::from_str(&s).map_err(|e| e.to_string())?);
            }
            "--public-task" => {
                public_task = Some(PathBuf::from(next_val(args, &mut i, flag)?));
            }
            "--ref" => ref_path = Some(PathBuf::from(next_val(args, &mut i, flag)?)),
            "--ref-entry" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                ref_entry = Some(parse_u64_hex_or_dec(&s, flag)?);
            }
            "--cand" => cand_path = Some(PathBuf::from(next_val(args, &mut i, flag)?)),
            "--cand-entry" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                cand_entry = Some(parse_u64_hex_or_dec(&s, flag)?);
            }
            "--min-len" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                min_len = s
                    .parse::<u64>()
                    .map_err(|e| format!("invalid {flag} {s:?}: {e}"))?;
            }
            "--max-len" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                max_len = if s == "none" || s == "null" {
                    None
                } else {
                    Some(
                        s.parse::<u64>()
                            .map_err(|e| format!("invalid {flag} {s:?}: {e}"))?,
                    )
                };
            }
            "--max-wall-s" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                max_wall_s = s
                    .parse::<f64>()
                    .map_err(|e| format!("invalid {flag} {s:?}: {e}"))?;
            }
            "--max-work-units" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                max_work_units = s
                    .parse::<u64>()
                    .map_err(|e| format!("invalid {flag} {s:?}: {e}"))?;
            }
            "--cache-dir" => cache_dir = Some(PathBuf::from(next_val(args, &mut i, flag)?)),
            "--out-json" => out_json = Some(PathBuf::from(next_val(args, &mut i, flag)?)),
            "--cert-out" => cert_out = Some(PathBuf::from(next_val(args, &mut i, flag)?)),
            other => return Err(format!("unknown option {other:?}; see custom-ir help blind-equiv")),
        }
        i += 1;
    }

    let arm = arm.ok_or_else(|| "missing required --arm <ARM>".to_owned())?;
    let spec = match (ref_path, cand_path) {
        (None, None) => {
            let task_path = public_task.unwrap_or_else(|| PathBuf::from("public_task.json"));
            let eff_cache = cache_dir.unwrap_or_else(|| PathBuf::from("cache"));
            BlindTaskSpec::from_public_task(&task_path, Some(eff_cache))
                .map_err(|e| e.to_string())?
        }
        (Some(rp), Some(cp)) => {
            if public_task.is_some() {
                return Err("cannot combine --public-task with --ref/--cand".to_owned());
            }
            BlindTaskSpec::from_cli(BlindCliArgs {
                ref_path: rp,
                ref_entry,
                cand_path: cp,
                cand_entry,
                min_len,
                max_len,
                abi: SUPPORTED_ABI.to_owned(),
                max_wall_s,
                max_work_units,
                cache_dir,
            })
            .map_err(|e| e.to_string())?
        }
        _ => return Err("standalone mode requires both --ref and --cand".to_owned()),
    };

    let mut hook = AdvancedEngineHook::new();
    let submission = run_blind_equiv_with_hook(&spec, arm, Some(&mut hook));
    if let (Some(cert_dst), Some(cdir), Some(rel)) =
        (&cert_out, &spec.cache_dir, &submission.certificate_path)
    {
        if rel != CERTIFICATE_FILENAME {
            return Err(format!("unexpected certificate relative path {rel:?}"));
        }
        let src = cdir.join(CERTIFICATE_FILENAME);
        let src_meta = fs::symlink_metadata(&src)
            .map_err(|e| format!("failed to stat certificate {}: {e}", src.display()))?;
        if !src_meta.file_type().is_file() {
            return Err(format!("certificate source is not a regular file: {}", src.display()));
        }
        if let Ok(dst_meta) = fs::symlink_metadata(cert_dst)
            && dst_meta.file_type().is_symlink()
        {
            return Err(format!("refusing symlink certificate destination {}", cert_dst.display()));
        }
        fs::copy(&src, cert_dst)
            .map_err(|e| format!("failed to copy certificate {}: {e}", cert_dst.display()))?;
    }

    let json = submission.to_json_pretty().map_err(|e| e.to_string())?;
    if let Some(path) = out_json {
        fs::write(&path, format!("{json}\n"))
            .map_err(|e| format!("failed to write {}: {e}", path.display()))?;
    } else {
        let mut out = io::stdout().lock();
        writeln!(out, "{json}").map_err(|e| format!("failed to write stdout: {e}"))?;
    }
    Ok(())
}

pub(crate) fn run_blind(args: &[OsString]) -> ExitCode {
    match run_inner(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("custom-ir blind-equiv: {msg}");
            ExitCode::from(2)
        }
    }
}
