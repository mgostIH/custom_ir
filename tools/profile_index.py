#!/usr/bin/env python3
"""Measure the prebuilt release `custom-ir` index and query commands on Linux (no build step)."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import signal
import sys
import time


def index_run(out, name, command, args, inputs=()):
    """`command` is the binary and its subcommand, e.g. [custom-ir, "inspect"]."""
    index = f"{name}.index"
    profile = f"{name}.profile.json"
    return {
        "kind": "index",
        "argv": [*map(str, command), *args, "--index-all", "--index-out", str(out / index),
                 "--profile-out", str(out / profile)],
        "warm_inputs": [str(command[0]), *map(str, inputs)],
        "index": index,
        "profile": profile,
    }


def query_run(out, binary, source, args):
    index = out / f"{source}.index"
    return {
        "kind": "query",
        "argv": [str(binary), "query", str(index), *args],
        "warm_inputs": [str(binary), str(index)],
        "source": source,
    }


def write_jal_roots(rom, project):
    """A project whose entries are the targets of `jal` words in a linear decode of the
    1 MiB boot payload (`.n64`/`.v64`/`.z64`): call targets inside the mapped payload,
    not proof that any of them runs. N64 ROMs carry no symbols."""
    raw = rom.read_bytes()
    order = {b"\x80\x37\x12\x40": (0, 1, 2, 3), b"\x37\x80\x40\x12": (1, 0, 3, 2),
             b"\x40\x12\x37\x80": (3, 2, 1, 0)}.get(raw[:4])
    if order is None or len(raw) % 4:
        raise ValueError(f"{rom}: not a .z64, .v64 or .n64 image")
    image = bytes(raw[i - i % 4 + order[i % 4]] for i in range(len(raw)))
    entry = int.from_bytes(image[8:12], "big")
    start, end = 0x1000, min(0x101000, len(image))
    targets = set()
    for offset in range(start, end, 4):
        word = int.from_bytes(image[offset:offset + 4], "big")
        if word >> 26 == 3:
            # The jump region is that of the delay slot (pc + 4), as in the lifter.
            pc = entry + offset - start
            target = ((pc + 4) & 0xF000_0000) | ((word & 0x03FF_FFFF) << 2)
            if entry <= target < entry + end - start:
                targets.add(target)
    (project / "facts").mkdir(parents=True)
    manifest = {"version": 1, "sha1": hashlib.sha1(image).hexdigest(), "isa": "mips", "abi": "o32",
                "contracts": [], "rule_packs": [], "code": [], "memory": []}
    (project / "manifest.json").write_text(json.dumps(manifest) + "\n", encoding="utf-8")
    with (project / "facts" / "entries.jsonl").open("w", encoding="utf-8") as stream:
        for target in sorted(targets):
            # 32-bit addresses are sign-extended to the 64-bit MIPS pointer width.
            wide = target | 0xFFFF_FFFF_0000_0000 if target & 0x8000_0000 else target
            stream.write(json.dumps({"address": [0, wide],
                                     "name": f"jal_{target:08x}"}) + "\n")
    return len(targets)


def matrix(args, out, binary):
    emerald_cli, n64_cli = [binary, "inspect"], [binary, "n64"]
    guarded = ["--index-private-stack-values"] if args.private_stack_values else []
    if args.smoke:
        return {
            "smoke-emerald-thumb": index_run(out, "smoke-emerald-thumb", emerald_cli,
                                             ["--fixture", "thumb", *guarded]),
            "smoke-sm64-fixture": index_run(out, "smoke-sm64-fixture", n64_cli,
                                          ["--fixture", "--max-functions", "1"]),
            "query-smoke-emerald": query_run(out, binary, "smoke-emerald-thumb",
                                            ["--stats", "--top-globals", "10"]),
            "query-smoke-n64": query_run(out, binary, "smoke-sm64-fixture",
                                        ["--stats", "--top-globals", "10"]),
        }

    emerald = args.emerald.resolve()
    rom = args.sm64.resolve()
    inputs = (emerald / "pokeemerald.elf", emerald / "pokeemerald.gba")
    for path in (*inputs, rom):
        if not path.is_file():
            raise ValueError(f"missing benchmark input: {path}")
    real = ["--real", "--checkout", str(emerald), *guarded]
    runs = {"emerald-all": index_run(out, "emerald-all", emerald_cli, real, inputs)}
    for name, symbol, cap in (
        ("emerald-cb2-overworld", "CB2_Overworld", "358"),
        ("emerald-agb-main", "AgbMain", "358"),
        ("emerald-calculate-base-damage", "CalculateBaseDamage", "1"),
        ("emerald-summary-getter", "ExtractMonDataToSummaryStruct", "64"),
    ):
        runs[name] = index_run(out, name, emerald_cli,
                               [*real, "--symbol", symbol, "--max-functions", cap], inputs)
    runs["sm64-boot"] = index_run(out, "sm64-boot", n64_cli,
                                ["--n64", str(rom), "--max-functions", "32"], (rom,))
    # Entries from a linear `jal`-target sweep, written before timing (see `write_jal_roots`).
    project = out / "sm64-jal-roots.project"
    runs["sm64-jal-roots"] = index_run(out, "sm64-jal-roots", n64_cli,
                                     ["--n64", str(rom), "--project", str(project), "--max-functions", "4096"],
                                     (rom,))
    runs["sm64-jal-roots"]["jal_roots"] = {"rom": str(rom), "project": str(project)}

    queries = {
        "query-who-touches-03005d90": ["--who-touches", "0x03005d90"],
        "query-global-struct-03005d8c": ["--global-struct", "0x03005d8c"],
        "query-global-struct-02024084": ["--global-struct", "0x02024084"],
        "query-callers-ReadKeys": ["--callers", "ReadKeys"],
    }
    for symbol in ("gSaveBlock1Ptr", "gSaveBlock2Ptr", "gMain", "gBattleMons", "gBattleMoves",
                   "gSprites", "gTasks"):
        queries[f"query-global-struct-{symbol}"] = ["--global-struct", symbol]
    queries["query-stats-top-globals"] = ["--stats", "--top-globals", "10"]
    runs.update((name, query_run(out, binary, "emerald-all", flags))
                for name, flags in queries.items())
    return runs


def measure(out, run):
    # Prime inputs outside the timer; do not assume that a previous workload ran.
    buffer = bytearray(1 << 20)
    for path in run["warm_inputs"]:
        with open(path, "rb", buffering=0) as stream:
            while stream.readinto(buffer):
                pass
    argv = run["argv"]
    with (out / run["stdout"]).open("xb") as stdout, (out / run["stderr"]).open("xb") as stderr:
        redirects = ((os.POSIX_SPAWN_DUP2, stdout.fileno(), 1),
                     (os.POSIX_SPAWN_DUP2, stderr.fileno(), 2))
        start = time.perf_counter_ns()
        pid = os.posix_spawn(argv[0], argv, os.environ, file_actions=redirects,
                            setsigdef=(signal.SIGPIPE,))
        try:
            _, status, usage = os.wait4(pid, 0)
        except KeyboardInterrupt:
            try:
                os.kill(pid, signal.SIGKILL)
                os.wait4(pid, 0)
            except (ProcessLookupError, ChildProcessError):
                pass
            raise
        wall_us = (time.perf_counter_ns() - start) // 1_000
    run.update(returncode=os.waitstatus_to_exitcode(status), wall_us=wall_us,
               user_us=round(usage.ru_utime * 1_000_000), sys_us=round(usage.ru_stime * 1_000_000),
               peak_rss_kib=usage.ru_maxrss)


def execute(args):
    out = args.out.resolve()
    binaries = args.bin_dir.resolve()
    binary = binaries / "custom-ir"
    if not binary.is_file() or not os.access(binary, os.X_OK):
        raise ValueError(f"missing prebuilt release executable: {binary} (cargo build --release -p ir-cli)")
    runs = matrix(args, out, binary)
    for name, run in runs.items():
        run.update(name=name, command=shlex.join(run["argv"]), stdout=f"{name}.stdout.txt",
                   stderr=f"{name}.stderr.txt", status="pending")
    report = {
        "schema_version": 1,
        "mode": "smoke" if args.smoke else "full",
        "cwd": str(Path.cwd()),
        "filesystem_cache": "Warm attempt: pre-read each listed warm_inputs file before timing; "
                            "no cache drop or guarantee of residency.",
        "process_model": "Serial, fresh prebuilt process per run; OS page cache shared. "
                         "Build and input pre-read excluded. Wall = spawn through wait4; "
                         "user/sys CPU and peak RSS are Linux wait4 child rusage.",
        "runs": runs,
    }

    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError(f"refusing nonempty output directory (prior results are not reused): {out}")
    result = out / "timings.json"
    # Exclusive initial creation also prevents two runners from using this directory concurrently.
    with result.open("x") as stream:
        stream.write(json.dumps(report, indent=2) + "\n")
    for run in runs.values():
        if "jal_roots" in run:
            roots = run["jal_roots"]
            roots["entries"] = write_jal_roots(Path(roots["rom"]), Path(roots["project"]))

    def save():
        temporary = out / "timings.json.tmp"
        temporary.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        temporary.replace(result)

    failed = False
    for name, run in runs.items():
        source = run.get("source")
        if source is not None and runs[source]["status"] != "completed":
            run.update(status="skipped", error=f"{source} did not complete successfully")
        else:
            try:
                measure(out, run)
                if run["returncode"] != 0:
                    run.update(status="failed", error=f"exit status {run['returncode']}; see {run['stderr']}")
                elif run["kind"] == "index" and not all((out / run[key]).is_file() for key in ("index", "profile")):
                    run.update(status="failed", error="index or profile output missing")
                else:
                    run["status"] = "completed"
            except OSError as error:
                run.update(status="failed", error=str(error))
            except KeyboardInterrupt:
                run["status"] = "interrupted"
                save()
                return 130
        save()
        if run["status"] == "completed":
            print(f"completed {name} wall_us={run['wall_us']} user_us={run['user_us']} "
                  f"sys_us={run['sys_us']} peak_rss_kib={run['peak_rss_kib']}", flush=True)
        else:
            failed = True
            print(f"{run['status']} {name}: {run['error']}", flush=True)
    return int(failed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new or empty output directory")
    parser.add_argument("--emerald", type=Path, default=os.environ.get("POKEEMERALD_DIR"),
                        help="checkout containing pokeemerald.elf and pokeemerald.gba (default: $POKEEMERALD_DIR)")
    parser.add_argument("--sm64", type=Path, help="Super Mario 64 ROM")
    parser.add_argument("--bin-dir", type=Path, default=Path("target/release"),
                        help="directory holding the prebuilt release custom-ir (default: %(default)s)")
    parser.add_argument("--smoke", action="store_true", help="run small embedded fixtures without ROMs")
    parser.add_argument("--private-stack-values", action="store_true",
                        help="assume aligned private stack byte RAM for Emerald guarded interfaces")
    args = parser.parse_args()
    if sys.platform != "linux":
        parser.error("Linux is required (wait4 ru_maxrss in KiB)")
    if not args.smoke and (args.emerald is None or args.sm64 is None):
        parser.error("--emerald (or POKEEMERALD_DIR) and --sm64 are required for the full matrix")
    if args.emerald is not None:
        args.emerald = Path(args.emerald)
    try:
        return execute(args)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{parser.prog}: {error}\n")


if __name__ == "__main__":
    sys.exit(main())
