#!/usr/bin/env bash
# SPDX-License-Identifier: CC0-1.0
# Same Thumb-1 compiler flags, independent ROM and RAM placements.
set -euo pipefail
export LC_ALL=C SOURCE_DATE_EPOCH=0
cd "$(dirname "$0")"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/two-build.XXXXXX"); trap 'rm -rf "$tmp"' EXIT
arm-none-eabi-gcc -mcpu=arm7tdmi -mthumb -O1 -ffreestanding -fomit-frame-pointer -fno-optimize-sibling-calls -fno-toplevel-reorder -c workload.c -o "$tmp/workload.o"
for build in A B; do
  case $build in A) code=0x08000100; data=0x02000100;; B) code=0x08000400; data=0x02001000;; esac
  cat >"$tmp/image.ld" <<EOF
ENTRY(helper)
SECTIONS {
  .header 0x08000000 : { BYTE(0) }
  .text $code : { *(.text .text.*) }
  .bss $data (NOLOAD) : { *(.bss .bss.* COMMON) }
  /DISCARD/ : { *(.comment .note* .eh_frame .ARM.attributes) }
}
EOF
  arm-none-eabi-gcc -mcpu=arm7tdmi -mthumb -nostdlib -Wl,--build-id=none,-T,"$tmp/image.ld" "$tmp/workload.o" -lgcc -o "$tmp/$build.elf"
  arm-none-eabi-objcopy -O binary -j .text -j .header "$tmp/$build.elf" "$tmp/$build.gba"
  for ext in elf gba; do cp "$tmp/$build.$ext" "$build.$ext"; done
done
