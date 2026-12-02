#!/usr/bin/env bash
# ARM GCC 15.2/binutils 2.45; x86 GCC 16.2/binutils 2.47.
# Run from any directory. Pass --disassemble to also print the linked instructions.
set -euo pipefail
export LC_ALL=C
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cat > "$tmp/image.ld" <<'EOF'
ENTRY(inspect_fixture)
SECTIONS {
    . = 0x08000000;
    inspect_image = .;
    .text : { *(.text .text.*) }
    .rodata : {
        inspect_ro_start = .;
        *(.rodata .rodata.*)
        inspect_ro_end = .;
    }
    .data : { *(.data .data.*) }
    /DISCARD/ : { *(.eh_frame .note* .comment) }
}
EOF

for mode in arm thumb x86; do
    tool=arm-none-eabi-
    arch=(-mcpu=arm7tdmi "-m$mode")
    if [[ $mode == x86 ]]; then
        tool=
        arch=(-m64 -march=x86-64 -mabi=sysv -fcf-protection=none)
    fi
    "${tool}gcc" "${arch[@]}" -O2 -ffreestanding -fomit-frame-pointer \
        -fno-stack-protector -fno-pic -fno-pie -fno-unwind-tables \
        -fno-asynchronous-unwind-tables -fno-optimize-sibling-calls \
        -fno-if-conversion -fno-if-conversion2 -fno-ivopts \
        -fno-align-functions -fno-align-jumps -fno-align-labels -fno-align-loops \
        -c inspect.c -o "$tmp/$mode.o"
    "${tool}ld" -T "$tmp/image.ld" --no-warn-rwx-segments \
        "$tmp/$mode.o" -o "$tmp/$mode.elf"
    "${tool}readelf" -Wr "$tmp/$mode.elf" > "$tmp/relocations"
    grep -qx 'There are no relocations in this file.' "$tmp/relocations"
    if [[ ${1:-} == --disassemble ]]; then
        "${tool}objdump" -dr "$tmp/$mode.elf"
    fi
    "${tool}objcopy" -O binary -j .text -j .rodata -j .data \
        "$tmp/$mode.elf" "$tmp/$mode.bin"
    od -An -v -tx1 -w16 "$tmp/$mode.bin" > "inspect-$mode.hex"

    # ELF Thumb function values have bit 0 set. Mapping symbols delimit literal
    # pools in .text; intersect them with function extents and never decode pools.
    "${tool}readelf" -Ws "$tmp/$mode.elf" | sort -k2,2 -k1,1 | gawk -v mode="$mode" '
        BEGIN { nf = nm = no = 0 }
        $1 ~ /^[0-9]+:$/ {
            addr = strtonum("0x" $2)
            if ($4 == "FUNC" && $3 > 0) {
                start[nf] = addr - addr % 2 * (mode == "thumb")
                end[nf] = start[nf] + $3
                name[nf++] = $8
            } else if ($8 ~ /^\$[atd](\.|$)/ && $7 ~ /^[0-9]+$/) {
                map[nm] = addr
                mapping[nm++] = substr($8, 2, 1)
            } else if ($8 == "inspect_ro_start") {
                ro = addr
            } else if ($8 == "inspect_ro_end") {
                ro_end = addr
            } else if ($8 == "inspect_image") {
                base = addr
            } else if ($4 == "OBJECT" && $3 > 0) {
                obj_start[no] = addr
                obj_end[no] = addr + $3
                object[no++] = $8
            }
        }
        # Do not let a .rodata/.data mapping symbol terminate a .text interval.
        END {
            if (!base || !ro || ro_end <= ro || !nf || !no) exit 1
            printf "image %08x\n", base
            for (i = 0; i < nf; i++) {
                printf "%s %08x %08x %s\n", (name[i] == "inspect_fixture" ? "root" : "fn"), start[i], end[i], name[i]
                if (mode == "x86") {
                    printf "code %08x %08x\n", start[i], end[i]
                } else {
                    for (m = 0; m < nm; m++) {
                        if (map[m] >= ro) break
                        lo = (start[i] > map[m] ? start[i] : map[m])
                        limit = (m + 1 < nm && map[m+1] < ro ? map[m+1] : ro)
                        hi = (end[i] < limit ? end[i] : limit)
                        if (lo < hi) printf "%s %08x %08x\n", (mapping[m] == "d" ? "readonly" : "code"), lo, hi
                    }
                }
            }
            printf "readonly %08x %08x\n", ro, ro_end
            for (i = 0; i < no; i++) printf "object %08x %08x %s\n", obj_start[i], obj_end[i], object[i]
        }
    ' > "inspect-$mode.map"
done
