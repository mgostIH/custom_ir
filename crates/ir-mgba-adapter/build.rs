use std::{
    env,
    fs,
    path::{Path, PathBuf},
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
    let manifest = env::var_os("CARGO_MANIFEST_DIR")?;
    let candidate = PathBuf::from(manifest).join("../../../Github/mgba/build");
    candidate.is_dir().then_some(candidate)
}

fn find_mgba_build_dir() -> Option<PathBuf> {
    let dir = env::var_os("MGBA_BUILD_DIR")
        .map(PathBuf::from)
        .or_else(default_mgba_build_dir)?;
    let lib = dir.join("libmgba.so");
    let flags = dir.join("CMakeFiles/mgba.dir/flags.make");
    let ninja = dir.join("build.ninja");
    (lib.is_file() && (flags.is_file() || ninja.is_file())).then_some(dir)
}

fn main() {
    println!("cargo::rustc-check-cfg=cfg(has_mgba)");
    println!("cargo::rerun-if-env-changed=MGBA_BUILD_DIR");
    println!("cargo::rerun-if-env-changed=CC");
    println!("cargo::rerun-if-changed=c/mgba_shim.h");
    println!("cargo::rerun-if-changed=c/mgba_shim.c");

    let Some(build_dir) = find_mgba_build_dir() else {
        println!(
            "cargo::warning=libmgba.so not found (set MGBA_BUILD_DIR); building ir-mgba-adapter without live mGBA support"
        );
        return;
    };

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

    let build_dir_str = Path::new(&build_dir)
        .to_str()
        .expect("MGBA_BUILD_DIR must be valid UTF-8");
    println!("cargo::rustc-link-search=native={}", out_dir.display());
    println!("cargo::rustc-link-lib=static=mgba_shim");
    // Link arguments (including the adapter's rpath) do not propagate to
    // downstream integration tests. Cargo adds native search paths under
    // target/ to their loader path, so expose the same build there.
    #[cfg(unix)]
    {
        let search = out_dir.join("mgba");
        let source = build_dir.canonicalize().expect("resolve mGBA build directory");
        if search.read_link().as_ref().ok() != Some(&source) {
            if search.is_symlink() {
                fs::remove_file(&search).expect("unlink previous mGBA build");
            }
            std::os::unix::fs::symlink(source, &search).expect("link mGBA build");
        }
        println!("cargo::rustc-link-search=native={}", search.display());
    }
    #[cfg(not(unix))]
    println!("cargo::rustc-link-search=native={build_dir_str}");
    println!("cargo::rustc-link-lib=dylib=mgba");
    println!("cargo::rustc-link-arg=-Wl,-rpath,{build_dir_str}");
    println!("cargo::rustc-cfg=has_mgba");
}
