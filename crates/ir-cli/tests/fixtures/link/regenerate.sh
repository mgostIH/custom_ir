#!/usr/bin/env bash
# x86 GCC 16.2/binutils 2.47. Run from any directory.
set -euo pipefail
export LC_ALL=C
cd -- "$(dirname -- "$0")"
flags=(-O1 -nostdlib -fno-asynchronous-unwind-tables -fno-stack-protector -fcf-protection=none
       -Wl,--build-id=none -Wl,--hash-style=gnu)
cc "${flags[@]}" -fPIC -shared -Wl,-soname,libfill.so -o libfill.so fill.c
cc "${flags[@]}" -fPIC -shared -Wl,-soname,libfill.so -o libfill2.so fill2.c
cc "${flags[@]}" -fPIE -pie -o host.elf host.c -L. -l:libfill.so
