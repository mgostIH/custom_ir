#!/usr/bin/env bash
# SPDX-License-Identifier: CC0-1.0
# Independent Thumb-1 compilations and distinct ROM and RAM placements.
set -euo pipefail
export LC_ALL=C SOURCE_DATE_EPOCH=0
cd "$(dirname "$0")"
scratch=${TMPDIR:-/tmp/r8}
mkdir -p "$scratch"
tmp=$(mktemp -d "$scratch/multi-opt.XXXXXX"); trap 'rm -rf "$tmp"' EXIT
for build in A B C; do
  case $build in
    A) opt=-O0; code=0x08000100; data=0x02000100;;
    B) opt=-O2; code=0x08000400; data=0x02001000;;
    C) opt=-Os; code=0x08000800; data=0x02002000;;
  esac
  arm-none-eabi-gcc -mcpu=arm7tdmi -mthumb "$opt" -ffreestanding -fomit-frame-pointer \
    -fno-optimize-sibling-calls -fno-toplevel-reorder -c workload.c -o "$tmp/workload.o"
  cat >"$tmp/image.ld" <<EOF
ENTRY(helper)
SECTIONS {
  .header 0x08000000 : { BYTE(0) }
  .text $code : { *(.text .text.*) }
  .rodata : { *(.rodata .rodata.*) }
  .bss $data (NOLOAD) : { *(.bss .bss.* COMMON) }
  /DISCARD/ : { *(.comment .note* .eh_frame .ARM.attributes) }
}
EOF
  arm-none-eabi-gcc -mcpu=arm7tdmi -mthumb -nostdlib -Wl,--build-id=none,-T,"$tmp/image.ld" "$tmp/workload.o" -lgcc -o "$tmp/$build.elf"
  arm-none-eabi-objcopy -O binary -j .text -j .rodata -j .header "$tmp/$build.elf" "$tmp/$build.gba"
  for ext in elf gba; do cp "$tmp/$build.$ext" "$build.$ext"; done
done

# Clang's integrated assembler and LLD provide a freestanding O32 cross-toolchain.
cat >"$tmp/o32.ld" <<EOF
ENTRY(install)
SECTIONS {
  .text 0x80000400 : { *(.text .text.*) }
  .bss 0x80002000 (NOLOAD) : { *(.bss .bss.* COMMON) }
  /DISCARD/ : { *(.comment .note* .pdr .mdebug.*) }
}
EOF
for opt in 0 2; do
  clang --target=mips-unknown-elf -march=mips3 -mabi=32 -mno-abicalls -fno-pic -G0 \
    -ffreestanding -fomit-frame-pointer -fno-optimize-sibling-calls -O"$opt" -c o32.c -o "$tmp/o32.o"
  ld.lld -m elf32btsmip --build-id=none -z max-page-size=4096 -T "$tmp/o32.ld" "$tmp/o32.o" -o "$tmp/o32-O$opt.elf"
  cp "$tmp/o32-O$opt.elf" "o32-O$opt.elf"
done
