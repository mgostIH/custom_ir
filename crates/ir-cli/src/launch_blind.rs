//! Thin CLI entry point for `custom-ir blind-equiv`.
//! All admission, discovery, replay, and serialization live in `ir-sdk::blind`.

use std::{
    collections::BTreeSet,
    ffi::OsString,
    io::{self, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    str::FromStr,
};

use ir_sdk::blind::{
    AdvancedEngineHook, BlindArm, BlindCliArgs, BlindTaskSpec, CERTIFICATE_FILENAME,
    PublishedCertificate, SUPPORTED_ABI, copy_certificate_checked, run_blind_equiv_with_protected,
    write_output_atomic_for_inputs,
};

const MAX_JSON_OUTPUT_BYTES: usize = 4 << 20;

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

fn parse_u64_strict(raw: &str, label: &str, allow_hex: bool) -> Result<u64, String> {
    if raw.is_empty() || raw.starts_with('+') || raw.starts_with('-') {
        return Err(format!("invalid {label} {raw:?}"));
    }
    if allow_hex
        && let Some(hex) = raw
            .strip_prefix("0x")
            .or_else(|| raw.strip_prefix("0X"))
    {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("invalid hex {label} {raw:?}"));
        }
        return u64::from_str_radix(hex, 16)
            .map_err(|e| format!("invalid hex {label} {raw:?}: {e}"));
    }
    if !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("invalid {label} {raw:?}"));
    }
    raw.parse::<u64>()
        .map_err(|e| format!("invalid {label} {raw:?}: {e}"))
}

fn parse_pos_f64_strict(raw: &str, label: &str) -> Result<f64, String> {
    if raw.is_empty()
        || raw.trim() != raw
        || raw.starts_with('+')
        || raw.starts_with('-')
    {
        return Err(format!("invalid {label} {raw:?}: must be unsigned finite > 0"));
    }
    let parsed = raw
        .parse::<f64>()
        .map_err(|e| format!("invalid {label} {raw:?}: {e}"))?;
    if !parsed.is_finite() || parsed <= 0.0 {
        return Err(format!("invalid {label} {raw:?}: must be finite and > 0"));
    }
    Ok(parsed)
}

fn parse_opt_str(val: &OsString, flag: &str) -> Result<String, String> {
    val.to_str()
        .map(str::to_owned)
        .ok_or_else(|| format!("non-UTF-8 value for {flag}"))
}

fn run_inner(args: &[OsString]) -> Result<(), String> {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut arm: Option<BlindArm> = None;
    let mut public_task: Option<PathBuf> = None;
    let mut ref_path: Option<PathBuf> = None;
    let mut ref_entry: Option<u64> = None;
    let mut cand_path: Option<PathBuf> = None;
    let mut cand_entry: Option<u64> = None;
    let mut min_len: Option<u64> = None;
    let mut max_len: Option<Option<u64>> = None;
    let mut max_wall_s: Option<f64> = None;
    let mut max_work_units: Option<u64> = None;
    let mut cache_dir: Option<PathBuf> = None;
    let mut out_json: Option<PathBuf> = None;
    let mut cert_out: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i]
            .to_str()
            .ok_or_else(|| format!("non-UTF-8 argument {:?}", args[i]))?;
        if !seen.insert(flag.to_owned()) {
            return Err(format!("duplicate option {flag:?}"));
        }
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
                ref_entry = Some(parse_u64_strict(&s, flag, true)?);
            }
            "--cand" => cand_path = Some(PathBuf::from(next_val(args, &mut i, flag)?)),
            "--cand-entry" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                cand_entry = Some(parse_u64_strict(&s, flag, true)?);
            }
            "--min-len" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                min_len = Some(parse_u64_strict(&s, flag, false)?);
            }
            "--max-len" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                max_len = Some(if s == "none" || s == "null" {
                    None
                } else {
                    Some(parse_u64_strict(&s, flag, false)?)
                });
            }
            "--max-wall-s" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                max_wall_s = Some(parse_pos_f64_strict(&s, flag)?);
            }
            "--max-work-units" => {
                let s = parse_opt_str(next_val(args, &mut i, flag)?, flag)?;
                let parsed = parse_u64_strict(&s, flag, false)?;
                if parsed == 0 {
                    return Err(format!("invalid {flag}: must be >= 1"));
                }
                max_work_units = Some(parsed);
            }
            "--cache-dir" => cache_dir = Some(PathBuf::from(next_val(args, &mut i, flag)?)),
            "--out-json" => out_json = Some(PathBuf::from(next_val(args, &mut i, flag)?)),
            "--cert-out" => cert_out = Some(PathBuf::from(next_val(args, &mut i, flag)?)),
            other => return Err(format!("unknown option {other:?}; see custom-ir help blind-equiv")),
        }
        i += 1;
    }

    let arm = arm.ok_or_else(|| "missing required --arm <ARM>".to_owned())?;
    let mut public_task_path: Option<PathBuf> = None;
    let spec = match (ref_path, cand_path) {
        (None, None) => {
            if ref_entry.is_some()
                || cand_entry.is_some()
                || min_len.is_some()
                || max_len.is_some()
                || max_wall_s.is_some()
                || max_work_units.is_some()
            {
                return Err(
                    "harness mode cannot combine standalone flags (--ref-entry/--cand-entry/--min-len/--max-len/--max-wall-s/--max-work-units)"
                        .to_owned(),
                );
            }
            let task_path = public_task.unwrap_or_else(|| PathBuf::from("public_task.json"));
            public_task_path = Some(task_path.clone());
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
                min_len: min_len.unwrap_or(0),
                max_len: max_len.unwrap_or(None),
                abi: SUPPORTED_ABI.to_owned(),
                max_wall_s: max_wall_s.unwrap_or(30.0),
                max_work_units: max_work_units.unwrap_or(1_000_000),
                cache_dir,
            })
            .map_err(|e| e.to_string())?
        }
        _ => return Err("standalone mode requires both --ref and --cand".to_owned()),
    };

    // Build full protected input list covering subjects, public_task.json, and cache/certificate.bin.
    let mut protected_owned: Vec<PathBuf> = vec![
        spec.subjects[0].path.clone(),
        spec.subjects[1].path.clone(),
    ];
    if let Some(ref task_path) = public_task_path {
        protected_owned.push(task_path.clone());
    }
    if let Some(cdir) = &spec.cache_dir {
        protected_owned.push(cdir.join(CERTIFICATE_FILENAME));
    }

    let mut hook = AdvancedEngineHook::new();
    // Pass only public_task.json (never cache/certificate.bin itself) to the driver.
    let driver_protected: Vec<&Path> = public_task_path.iter().map(PathBuf::as_path).collect();
    let submission =
        run_blind_equiv_with_protected(&spec, arm, Some(&mut hook), None, &driver_protected);

    let cert_pub: Option<PublishedCertificate> =
        if let (Some(cert_dst), Some(cdir), Some(rel)) =
            (&cert_out, &spec.cache_dir, &submission.certificate_path)
        {
            let mut protected_refs: Vec<&Path> =
                protected_owned.iter().map(PathBuf::as_path).collect();
            if let Some(json_dst) = &out_json {
                protected_refs.push(json_dst.as_path());
            }
            Some(
                copy_certificate_checked(cdir, rel, cert_dst, &protected_refs)
                    .map_err(|e| format!("failed to copy certificate {}: {e}", cert_dst.display()))?,
            )
        } else {
            None
        };

    let json = match submission.to_json_pretty() {
        Ok(json) => json,
        Err(e) => {
            if let Some(published) = cert_pub {
                published.rollback();
            }
            return Err(e.to_string());
        }
    };
    if let Some(path) = out_json {
        let mut protected_refs: Vec<&Path> =
            protected_owned.iter().map(PathBuf::as_path).collect();
        if let Some(cert_dst) = &cert_out {
            protected_refs.push(cert_dst.as_path());
        }
        let payload = format!("{json}\n");
        if let Err(err) = write_output_atomic_for_inputs(
            &path,
            payload.as_bytes(),
            &protected_refs,
            MAX_JSON_OUTPUT_BYTES,
        ) {
            if let Some(published) = cert_pub {
                published.rollback();
            }
            return Err(format!("failed to write {}: {err}", path.display()));
        }
    } else {
        let mut out = io::stdout().lock();
        if let Err(e) = writeln!(out, "{json}") {
            if let Some(published) = cert_pub {
                published.rollback();
            }
            return Err(format!("failed to write stdout: {e}"));
        }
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
