#!/usr/bin/env python3
"""Verify that every ``compile_fail,E####`` doctest emits its exact rustc code.

Stable rustdoc confirms compilation fails but does not enforce annotated
``E####`` codes. This script builds ``ir-sdk`` (offline/locked) to resolve the
exact matching ``.rlib`` artifacts (compatible with both ``deps/`` and Rust
1.100+ ``build/<crate>/<hash>/out/`` layouts), extracts every
``compile_fail,E####`` block from ``crates/ir-sdk/src/lib.rs``, compiles each
with ``rustc --error-format=json``, and fails if any snippet exits zero, omits
its annotated code, or emits any other error code.
"""

from __future__ import annotations

import argparse
import glob
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

FENCE_OPEN_RE = re.compile(r"^\s*//[/!]\s*```(.*)$")
ERR_CODE_RE = re.compile(r"^E\d{4}$")
CLOSE_RE = re.compile(r"^\s*//[/!]\s*```\s*$")
STRIP_DOC_RE = re.compile(r"^\s*//[/!]\s?")
EXTERN_CRATES = ("ir_sdk", "serde_json", "ir_protocol")


def _parse_compile_fail_code(source: Path, lineno: int, info: str) -> str | None:
    """Return the unique ``E####`` code for a compile_fail fence, or ``None`` otherwise."""
    tokens = [tok for tok in re.split(r"[,\s]+", info.strip()) if tok]
    if "compile_fail" not in tokens:
        return None
    codes = [tok for tok in tokens if ERR_CODE_RE.match(tok)]
    unexpected = [tok for tok in tokens if tok not in {"compile_fail", "rust"} and not ERR_CODE_RE.match(tok)]
    if unexpected or len(codes) != 1:
        raise ValueError(
            f"{source}:{lineno}: compile_fail fence {info.strip()!r} must specify exactly one valid E#### code"
        )
    return codes[0]


def extract_compile_fail_blocks(source: Path) -> list[tuple[int, str, str]]:
    """Extract ``(line_number, expected_code, rust_source)`` from doc comments."""
    lines = source.read_text(encoding="utf-8").splitlines()
    blocks: list[tuple[int, str, str]] = []
    idx = 0
    while idx < len(lines):
        match = FENCE_OPEN_RE.match(lines[idx])
        if not match:
            idx += 1
            continue
        start_line = idx + 1
        info = match.group(1)
        expected = _parse_compile_fail_code(source, start_line, info)
        idx += 1
        body: list[str] = []
        while idx < len(lines) and not CLOSE_RE.match(lines[idx]):
            body.append(STRIP_DOC_RE.sub("", lines[idx]))
            idx += 1
        if idx >= len(lines):
            raise ValueError(f"{source}:{start_line}: unclosed fenced doc block")
        idx += 1
        if expected is None:
            continue
        code = "\n".join(body) + "\n"
        if "fn " not in code:
            code = f"fn main() {{\n{code}}}\n"
        blocks.append((start_line, expected, code))
    return blocks


def resolve_externs(
    repo_root: Path,
    target_dir: Path | None,
    profile: str,
) -> tuple[dict[str, Path], list[Path]]:
    """Resolve exact matching extern rlibs via offline locked cargo JSON."""
    cmd = [
        "cargo",
        "build",
        "--locked",
        "--offline",
        "-p",
        "ir-sdk",
        "--lib",
        "--message-format=json-render-diagnostics",
    ]
    if profile == "release":
        cmd.append("--release")
    if target_dir is not None:
        cmd.extend(["--target-dir", str(target_dir)])

    proc = subprocess.run(
        cmd,
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        raise RuntimeError(f"cargo build failed with exit code {proc.returncode}")

    externs: dict[str, Path] = {}
    dep_dirs: set[Path] = set()
    for line in proc.stdout.splitlines():
        if not line.startswith("{"):
            continue
        msg = json.loads(line)
        if msg.get("reason") != "compiler-artifact":
            continue
        pkg_name = msg.get("target", {}).get("name", "").replace("-", "_")
        for raw_file in msg.get("filenames", []):
            path = Path(raw_file)
            if path.suffix != ".rlib":
                continue
            dep_dirs.add(path.parent)
            if pkg_name in EXTERN_CRATES:
                externs[pkg_name] = path

    missing = [name for name in EXTERN_CRATES if name not in externs]
    if missing:
        raise RuntimeError(f"missing extern rlib(s) from cargo output: {missing}")

    profile_dir = (target_dir if target_dir is not None else repo_root / "target") / profile
    legacy_deps = profile_dir / "deps"
    if legacy_deps.is_dir():
        dep_dirs.add(legacy_deps)
    for out_dir in glob.glob(str(profile_dir / "build" / "*" / "*" / "out")):
        p = Path(out_dir)
        if p.is_dir():
            dep_dirs.add(p)

    return externs, sorted(dep_dirs)


def check_blocks(
    repo_root: Path,
    blocks: list[tuple[int, str, str]],
    externs: dict[str, Path],
    dep_dirs: list[Path],
    edition: str,
) -> int:
    """Compile each snippet with rustc JSON diagnostics and return mismatch count."""
    base_args = ["rustc", "--edition", edition, "--crate-type", "lib", "--error-format=json"]
    for dep_dir in dep_dirs:
        base_args.extend(["-L", f"dependency={dep_dir}"])
    for name in EXTERN_CRATES:
        base_args.extend(["--extern", f"{name}={externs[name]}"])

    mismatches = 0
    with tempfile.TemporaryDirectory(prefix="custom-ir-doctest-codes-") as tmp:
        tmp_path = Path(tmp)
        for idx, (lineno, expected, code) in enumerate(blocks, 1):
            src_path = tmp_path / f"cf_{idx:02d}.rs"
            out_path = tmp_path / f"libcf_{idx:02d}.rlib"
            src_path.write_text(code, encoding="utf-8")
            proc = subprocess.run(
                [*base_args, str(src_path), "-o", str(out_path)],
                cwd=repo_root,
                capture_output=True,
                text=True,
                check=False,
            )
            error_codes: set[str] = set()
            unattributed_errors: list[str] = []
            for line in proc.stderr.splitlines():
                if not line.startswith("{"):
                    continue
                diag = json.loads(line)
                if diag.get("level") != "error":
                    continue
                code_obj = diag.get("code")
                if isinstance(code_obj, dict) and isinstance(code_obj.get("code"), str):
                    error_codes.add(code_obj["code"])
                else:
                    msg = diag.get("message", "")
                    if not msg.startswith("aborting due to "):
                        unattributed_errors.append(msg)

            ok = (
                proc.returncode != 0
                and error_codes == {expected}
                and not unattributed_errors
            )
            actual = sorted(error_codes)
            status = "OK" if ok else "MISMATCH"
            print(f"#{idx:02d} line {lineno:3d}: expected={expected} actual={actual} {status}")
            if not ok:
                mismatches += 1
                if unattributed_errors:
                    print(f"    unattributed errors: {unattributed_errors}")
                if proc.returncode == 0:
                    print("    snippet unexpectedly compiled!")
    return mismatches


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--source",
        type=Path,
        default=Path("crates/ir-sdk/src/lib.rs"),
        help="Rust source file containing compile_fail,E#### doctests",
    )
    parser.add_argument(
        "--target-dir",
        type=Path,
        default=None,
        help="Optional Cargo target directory override",
    )
    parser.add_argument(
        "--profile",
        choices=("debug", "release"),
        default="debug",
        help="Cargo profile to resolve rlibs from",
    )
    parser.add_argument(
        "--edition",
        default="2024",
        help="Rust edition passed to rustc",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    source = args.source if args.source.is_absolute() else repo_root / args.source
    blocks = extract_compile_fail_blocks(source)
    if not blocks:
        print(f"no compile_fail,E#### doctests found in {source}", file=sys.stderr)
        return 1

    externs, dep_dirs = resolve_externs(repo_root, args.target_dir, args.profile)
    mismatches = check_blocks(repo_root, blocks, externs, dep_dirs, args.edition)
    passed = len(blocks) - mismatches
    print(f"Verified {passed}/{len(blocks)} compile_fail doctests")
    return 0 if mismatches == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
