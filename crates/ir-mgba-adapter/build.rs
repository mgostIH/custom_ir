use std::{
    env,
    fs,
    path::PathBuf,
    process::Command,
};

fn parse_flag_line(flags_make: &str, key: &str) -> Vec<String> {
    let prefix = format!("{key} =");
    let Some(line) = flags_make.lines().find(|l| l.starts_with(&prefix)) else {
        return Vec::new();
    };
    line[prefix.len()..]
        .split_whitespace()
        .filter(|tok| !tok.is_empty() && *tok != "-flto")
        .map(str::to_owned)
        .collect()
}

fn unescape_ninja_token(tok: &str) -> String {
    let mut out = String::with_capacity(tok.len());
    let mut chars = tok.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\'
            && let Some(next) = chars.next()
        {
            out.push(next);
        } else if ch == '$' {
            match chars.next() {
                Some('$') => out.push('$'),
                Some(' ') => out.push(' '),
                Some(':') => out.push(':'),
                Some(other) => {
                    out.push('$');
                    out.push(other);
                }
                None => out.push('$'),
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn parse_ninja_flags(build_ninja: &str) -> (Vec<String>, Vec<String>) {
    let mut in_mgba = false;
    let mut defines = Vec::new();
    let mut includes = Vec::new();
    for line in build_ninja.lines() {
        if let Some(rest) = line.strip_prefix("build ") {
            if in_mgba {
                break;
            }
            in_mgba = rest.starts_with("CMakeFiles/mgba.dir/src/");
            continue;
        }
        if !in_mgba {
            continue;
        }
        let trimmed = line.trim_start();
        if trimmed.is_empty() {
            if !defines.is_empty() && !includes.is_empty() {
                break;
            }
            continue;
        }
        if let Some(val) = trimmed.strip_prefix("DEFINES =") {
            defines = val
                .split_whitespace()
                .filter(|tok| !tok.is_empty())
                .map(unescape_ninja_token)
                .collect();
        } else if let Some(val) = trimmed.strip_prefix("INCLUDES =") {
            includes = val
                .split_whitespace()
                .filter(|tok| !tok.is_empty())
                .map(unescape_ninja_token)
                .collect();
        }
    }
    (defines, includes)
}

fn default_mgba_build_dir() -> Option<PathBuf> {
    default_mgba_candidate_dir().filter(|dir| dir.is_dir())
}

fn find_mgba_build_dir() -> (Option<PathBuf>, Option<(PathBuf, bool)>) {
    let (dir, explicit) = match env::var_os("MGBA_BUILD_DIR") {
        // Explicit empty string opts out of live mGBA linking so portable
        // release builds never pick up a workstation checkout implicitly.
        Some(val) if val.is_empty() => return (None, None),
        Some(val) => (PathBuf::from(val), true),
        None => match default_mgba_build_dir() {
            Some(dir) => (dir, false),
            None => return (None, default_mgba_candidate_dir().map(|d| (d, false))),
        },
    };
    let lib = dir.join("libmgba.so");
    let flags = dir.join("CMakeFiles/mgba.dir/flags.make");
    let ninja = dir.join("build.ninja");
    if lib.is_file() && (flags.is_file() || ninja.is_file()) {
        (Some(dir), None)
    } else {
        (None, Some((dir, explicit)))
    }
}

fn is_safe_bounded_watch_dir(dir: &std::path::Path) -> bool {
    if !dir.is_dir() {
        return false;
    }
    let Ok(canon_dir) = fs::canonicalize(dir) else {
        return false;
    };
    if canon_dir.parent().is_none() {
        return false;
    }
    if fs::canonicalize("/tmp").is_ok_and(|tmp| canon_dir == tmp) {
        return false;
    }
    if let Some(home) = env::var_os("HOME").map(PathBuf::from)
        && fs::canonicalize(home).is_ok_and(|h| canon_dir == h)
    {
        return false;
    }
    for var in ["CARGO_MANIFEST_DIR", "OUT_DIR"] {
        if let Some(val) = env::var_os(var)
            && fs::canonicalize(val).is_ok_and(|p| p.starts_with(&canon_dir))
        {
            return false;
        }
    }
    true
}

fn default_mgba_candidate_dir() -> Option<PathBuf> {
    let manifest = env::var_os("CARGO_MANIFEST_DIR")?;
    Some(PathBuf::from(manifest).join("../../../Github/mgba/build"))
}

fn main() {
    println!("cargo::rustc-check-cfg=cfg(has_mgba)");
    println!("cargo::rerun-if-env-changed=MGBA_BUILD_DIR");
    println!("cargo::rerun-if-env-changed=CC");
    println!("cargo::rerun-if-env-changed=AR");
    println!("cargo::rerun-if-changed=c/mgba_shim.h");
    println!("cargo::rerun-if-changed=c/mgba_shim.c");

    let (found, watch_absent) = find_mgba_build_dir();
    let Some(build_dir) = found else {
        if let Some((dir, explicit)) = watch_absent {
            let abs_dir = if dir.is_absolute() {
                dir
            } else {
                PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR set"))
                    .join(dir)
            };
            if abs_dir.is_dir() {
                println!("cargo::rerun-if-changed={}", abs_dir.display());
            } else if let Some(safe) = abs_dir.ancestors().find(|p| is_safe_bounded_watch_dir(p)) {
                // Watch a bounded existing ancestor disjoint from `/`, `/tmp`, $HOME,
                // CARGO_MANIFEST_DIR, and OUT_DIR so creating the build dir triggers a rebuild.
                println!("cargo::rerun-if-changed={}", safe.display());
            } else if explicit {
                // Explicitly configured MGBA_BUILD_DIR with no safe bounded ancestor:
                // watch the target path directly so creating it never leaves a cached stub.
                println!("cargo::rerun-if-changed={}", abs_dir.display());
            }
        }
        println!(
            "cargo::warning=libmgba.so not found (set MGBA_BUILD_DIR); building ir-mgba-adapter without live mGBA support"
        );
        return;
    };
    println!("cargo::rerun-if-changed={}", build_dir.join("libmgba.so").display());

    let flags_path = build_dir.join("CMakeFiles/mgba.dir/flags.make");
    let ninja_path = build_dir.join("build.ninja");
    let (defines, includes, source_label) = if flags_path.is_file() {
        println!("cargo::rerun-if-changed={}", flags_path.display());
        let Ok(flags_make) = fs::read_to_string(&flags_path) else {
            println!("cargo::warning=failed to read {}", flags_path.display());
            return;
        };
        (
            parse_flag_line(&flags_make, "C_DEFINES"),
            parse_flag_line(&flags_make, "C_INCLUDES"),
            flags_path,
        )
    } else {
        println!("cargo::rerun-if-changed={}", ninja_path.display());
        let Ok(build_ninja) = fs::read_to_string(&ninja_path) else {
            println!("cargo::warning=failed to read {}", ninja_path.display());
            return;
        };
        let (defines, includes) = parse_ninja_flags(&build_ninja);
        (defines, includes, ninja_path)
    };
    if defines.is_empty() || includes.is_empty() {
        println!(
            "cargo::warning=missing C_DEFINES/C_INCLUDES in {}",
            source_label.display()
        );
        return;
    }

    let out_dir = PathBuf::from(env::var_os("OUT_DIR").expect("OUT_DIR must be set by Cargo"));
    let obj_path = out_dir.join("mgba_shim.o");
    let lib_path = out_dir.join("libmgba_shim.a");
    let cc = env::var("CC").unwrap_or_else(|_| "cc".to_owned());

    let mut cmd = Command::new(&cc);
    cmd.arg("-std=c11")
        .arg("-O2")
        .arg("-fPIC")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror=implicit-function-declaration")
        .arg("-Werror=incompatible-pointer-types")
        .arg("-Wno-unused-parameter")
        .arg("-Wno-missing-field-initializers");
    for d in &defines {
        cmd.arg(d);
    }
    for inc in &includes {
        cmd.arg(inc);
    }
    cmd.arg("-I")
        .arg("c")
        .arg("-c")
        .arg("c/mgba_shim.c")
        .arg("-o")
        .arg(&obj_path);

    let status = cmd
        .status()
        .unwrap_or_else(|err| panic!("failed to invoke C compiler `{cc}`: {err}"));
    if !status.success() {
        panic!("compiling c/mgba_shim.c failed with status {status}");
    }

    let ar = env::var("AR").unwrap_or_else(|_| "ar".to_owned());
    let ar_status = Command::new(&ar)
        .arg("rcs")
        .arg(&lib_path)
        .arg(&obj_path)
        .status()
        .unwrap_or_else(|err| panic!("failed to invoke `{ar}`: {err}"));
    if !ar_status.success() {
        panic!("archiving libmgba_shim.a failed with status {ar_status}");
    }

    let source_dir = build_dir.canonicalize().expect("resolve mGBA build directory");
    let source_str = source_dir
        .to_str()
        .expect("canonical MGBA_BUILD_DIR must be valid UTF-8");
    println!("cargo::rustc-link-search=native={}", out_dir.display());
    println!("cargo::rustc-link-lib=static=mgba_shim");
    // Link arguments (including the adapter's rpath) do not propagate to
    // downstream integration tests. Cargo adds native search paths under
    // target/ to their loader path, so expose the same build there.
    #[cfg(unix)]
    {
        let search = out_dir.join("mgba");
        if search.read_link().as_ref().ok() != Some(&source_dir) {
            if search.is_symlink() {
                fs::remove_file(&search).expect("unlink previous mGBA build");
            }
            std::os::unix::fs::symlink(&source_dir, &search).expect("link mGBA build");
        }
        println!("cargo::rustc-link-search=native={}", search.display());
    }
    #[cfg(not(unix))]
    println!("cargo::rustc-link-search=native={source_str}");
    println!("cargo::rustc-link-lib=dylib=mgba");
    // Pass rpath via -Xlinker so canonical paths containing commas are not split by -Wl,.
    println!("cargo::rustc-link-arg=-Xlinker");
    println!("cargo::rustc-link-arg=-rpath");
    println!("cargo::rustc-link-arg=-Xlinker");
    println!("cargo::rustc-link-arg={source_str}");
    println!("cargo::rustc-cfg=has_mgba");
}
