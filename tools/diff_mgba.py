# /// script
# requires-python = ">=3.11"
# dependencies = ["pyelftools==0.32"]
# ///
"""Capture real Emerald windows, then verify them independently using the Rust trace reader.

    uv run tools/diff_mgba.py --real [--output-dir /tmp/new-directory]

No existing save, Python binding, BIOS image, display or changes to the ROM are used.
The frame schedule and intraprocedural offsets below were measured on the named ROM;
use capture_mgba.py for a different build. Default Cargo tests use no external files.
"""
import argparse
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from elftools.elf.elffile import ELFFile

ROOT = Path(__file__).resolve().parents[1]
SHA1 = "f3ae088181bf583e55daf962a92bb46f4f1d07b7"
# Label, frame, symbol (None = frame boundary), byte offset (or skipped instructions), steps.
# Keys: A on frames 1 mod 30, released on all other frames. Each case boots cleanly.
CASES = (
    ("sound-init", 0, "SoundInit", 0x38, 14),
    ("irq", 285, None, 0, 1),
    ("irq-post", 284, None, 41584, 4),
    ("title-keys", 285, "ReadKeys", 0, 17),
    ("title-callback", 285, "CallCallbacks", 0, 13),
    ("title-ppu", 285, "CopyBufferedValueToGpuReg", 0, 12),
    ("palette-dma", 285, "TransferPlttBuffer", 0x14, 9),
    ("menu-keys", 421, "ReadKeys", 0, 17),
    ("menu-callback", 421, "CallCallbacks", 0, 13),
    ("menu-task", 421, "RunTasks", 0, 42),
    ("menu-select", 421, "Task_HandleMainMenuInput", 0, 12),
    ("new-game", 502, "Task_NewGameBirchSpeech_Init", 0, 8),
)


def example(name, *args, env, collect=False, package="emerald-save"):
    return subprocess.run(
        ["cargo", "run", "--quiet", "--release", "--locked", "-p", package,
         "--example", name, "--", *args],
        cwd=ROOT, env=env, check=True, text=True, stdout=subprocess.PIPE if collect else None,
    ).stdout


def custom_ir(*args, env):
    subprocess.run(
        ["cargo", "run", "--quiet", "--release", "--locked", "-p", "ir-cli", "--bin", "custom-ir", "--", *args],
        cwd=ROOT, env=env, check=True,
    )


def counterfactual(capture, original, out, env):
    result = example("solve_mgba", original, env=env, collect=True)
    print(result, end="", flush=True)
    masks = re.findall(r"^override-keys=([0-9a-fA-F]{1,3})$", result, re.MULTILINE)
    if len(masks) != 1 or int(masks[0], 16) > 0x3ff:
        raise ValueError("solver did not produce exactly one ten-button override")
    alternate = out / "menu-keys-counterfactual.trace"
    # Repeat the same boot, frame schedule and trigger, changing *only* the
    # hardware keypad at capture start. Neither PC nor RAM is injected.
    command = capture.copy()
    command[command.index("--output") + 1] = alternate
    subprocess.run([*command, "--override-keys", masks[0]], check=True, cwd=ROOT, env=env)
    example("solve_mgba", original, alternate, env=env)


def run(args, out):
    rom = args.checkout / "pokeemerald.gba"
    elf = args.checkout / "pokeemerald.elf"
    with rom.open("rb") as image:
        digest = hashlib.file_digest(image, "sha1").hexdigest()
    if digest != SHA1:
        raise ValueError(f"frame/offset recipe requires {SHA1}; got {digest}. Use capture_mgba.py for other builds.")
    with elf.open("rb") as file:
        symtab = ELFFile(file).get_section_by_name(".symtab")
        if symtab is None:
            raise ValueError("capture recipe requires an unstripped Emerald ELF")
        entries = {}
        for _, _, name, offset, _ in CASES:
            if name is None:
                continue
            found = symtab.get_symbol_by_name(name) or []
            if len(found) != 1 or found[0]["st_info"]["type"] != "STT_FUNC" or offset >= found[0]["st_size"]:
                raise ValueError(f"ambiguous or missing function extent: {name}+{offset:#x}")
            entries[name] = found[0]["st_value"] & ~1
    env = {**os.environ, "CARGO_NET_OFFLINE": "true"}
    observations = []
    for label, frame, name, offset, steps in CASES:
        if args.case and label not in args.case:
            continue
        trace = out / f"{label}.trace"
        if trace.exists():
            raise ValueError(f"refusing to overwrite {trace}")
        start = f"{name}+{offset:#x}" if name else f"frame boundary + {offset} instructions"
        print(f"\n{label}: frame {frame}, {start}, {steps} steps", flush=True)
        capture = [sys.executable, ROOT / "tools/capture_mgba.py", "--rom", rom, "--output", trace,
                   "--pulse-a", "--frame", str(frame), "--steps", str(steps)]
        if name:
            capture += ["--pc", f"{entries[name] + offset:08x}"]
        elif offset:
            capture += ["--skip-steps", str(offset)]
        if args.mgba_build:
            capture += ["--mgba-build", args.mgba_build]
        subprocess.run(capture, check=True, cwd=ROOT, env=env)
        example("replay_mgba", trace, env=env, package="gba-replay")
        if label == "menu-keys":
            counterfactual(capture, trace, out, env)
        if label in ("sound-init", "title-keys", "title-ppu", "palette-dma", "title-callback", "menu-keys", "menu-callback", "menu-task"):
            observations.append(trace)
    if observations:
        custom_ir("inspect", "--hardware", "--checkout", args.checkout, *observations, env=env)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--real", action="store_true", help="opt into an external emulator and ROM")
    p.add_argument("--checkout", type=Path, default=os.environ.get("POKEEMERALD_DIR"),
                   help="pokeemerald checkout with the ROM and ELF (default: $POKEEMERALD_DIR)")
    p.add_argument("--mgba-build", type=Path)
    p.add_argument("--case", action="append", choices=[c[0] for c in CASES])
    p.add_argument("--output-dir", type=Path, help="retain local traces; files must not already exist")
    args = p.parse_args()
    if not args.real:
        print("SKIP: pass --real with the local pokeemerald ROM and ELF")
        return 0
    if args.checkout is None:
        print("error: --real requires --checkout DIR or POKEEMERALD_DIR", file=sys.stderr)
        return 2
    args.checkout = Path(args.checkout)
    missing = [f for f in ("pokeemerald.gba", "pokeemerald.elf") if not (args.checkout / f).is_file()]
    if missing:
        print(f"error: --real requires {', '.join(missing)} in {args.checkout}", file=sys.stderr)
        return 2
    args.checkout = args.checkout.resolve()
    if args.mgba_build:
        args.mgba_build = args.mgba_build.resolve()
    try:
        if args.output_dir:
            args.output_dir.mkdir(parents=True, exist_ok=True)
            run(args, args.output_dir.resolve())
        else:
            with tempfile.TemporaryDirectory(prefix="ir-mgba-") as temp:
                run(args, Path(temp))
    except (OSError, ValueError, subprocess.CalledProcessError) as e:
        print(e, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
