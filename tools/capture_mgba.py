#!/usr/bin/env python3
"""Compile and run the headless trace driver against a prebuilt mGBA.

Requires the shared GBA core from a Unix Makefiles CMake build. The generated
flags.h is not sufficient: flags such as ENABLE_DIRECTORIES affect the layout
of mGBA's structures. Use the actual library target's compiler definitions.
"""

import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
DEFAULT_BUILD = HERE.parent.parent / "Github" / "mgba" / "build"


def compiler_flags(build):
    flags_make = build / "CMakeFiles" / "mgba.dir" / "flags.make"
    required = ("C_DEFINES", "C_INCLUDES", "C_FLAGS")
    flags = {}
    for line in flags_make.read_text().splitlines():
        key, sep, value = line.partition("=")
        key = key.strip()
        if sep and key in required:
            if key in flags:
                raise ValueError(f"duplicate {key} in {flags_make}")
            flags[key] = shlex.split(value)
    missing = [key for key in required if key not in flags]
    if missing:
        raise ValueError(f"missing {', '.join(missing)} in {flags_make}")
    return [arg for key in required for arg in flags[key]]


def main():
    parser = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    parser.add_argument("--mgba-build", type=Path, default=DEFAULT_BUILD)
    args, capture = parser.parse_known_args()
    if not capture or "--help" in capture or "-h" in capture:
        print(
            "Usage: capture_mgba.py [--mgba-build DIR] --rom FILE --output FILE "
            "--frame N --steps N\n"
            "       [--pc HEX] [--skip-steps N] [--pulse-a]\n"
            "       [--keys FIRST[:LAST]=HEX]... [--override-keys HEX]\n\n"
            f"Default --mgba-build: {DEFAULT_BUILD}\n"
            "Frames and inclusive ranges are zero-based decimal; key masks are active-high hex.\n"
            "Key ranges do not overlap and replace defaults (no keys or A when frame%30==1).\n"
            "Skip instructions, then look for PC within the selected frame; PC is an address,\n"
            "not a Thumb function pointer. Overrides take effect only at the capture boundary.\n"
            "The capture holds one key mask for its entire window and will not overwrite output."
        )
        return 0 if capture else 2
    build = args.mgba_build.resolve()
    library = build / "libmgba.so"
    try:
        flags = compiler_flags(build)
        if not library.is_file():
            raise ValueError(f"missing shared library {library}; build the mGBA target first")
        cc = shlex.split(os.environ.get("CC", "cc"))
        if not cc:
            raise ValueError("CC is empty")
        with tempfile.TemporaryDirectory(prefix="capture-mgba-") as temp:
            driver = str(Path(temp) / "mgba_trace")
            subprocess.run(
                [
                    *cc, *flags, "-Wall", "-Wextra", "-Werror",
                    str(HERE / "mgba_trace.c"), str(library),
                    "-Xlinker", "-rpath", "-Xlinker", str(build), "-o", driver,
                ],
                check=True,
                timeout=20,
            )
            return subprocess.run([driver, *capture], timeout=95).returncode
    except (OSError, ValueError, subprocess.SubprocessError) as err:
        print(f"capture_mgba: {err}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
