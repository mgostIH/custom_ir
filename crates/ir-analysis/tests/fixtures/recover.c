/*
 * Regenerate from this directory (GCC 15.2.0, GNU binutils 2.45):
 *   for mode in arm thumb; do
 *     arm-none-eabi-gcc -mcpu=arm7tdmi -m"$mode" -O2 -ffreestanding \
 *       -fomit-frame-pointer -c recover.c -o "/tmp/recover-$mode.o"
 *     arm-none-eabi-gcc -mcpu=arm7tdmi -m"$mode" -nostdlib -Wl,-Ttext=0x08000000,-e,recover \
 *       "/tmp/recover-$mode.o" -o "/tmp/recover-$mode.elf"
 *     arm-none-eabi-objdump -dr "/tmp/recover-$mode.elf"
 *     arm-none-eabi-objcopy -O binary -j .text "/tmp/recover-$mode.elf" "/tmp/recover-$mode.bin"
 *     od -An -v -tx1 -w8 "/tmp/recover-$mode.bin" > "recover-$mode.hex"
 *   done
 * The leaf function starts at byte zero of .text. The ELF disassembly has no relocations.
 *
 * SysV AMD64 (GCC 16.2.1 20261029, Red Hat 16.2.1-3; GNU binutils 2.47.20260726):
 *   gcc -m64 -march=x86-64 -mabi=sysv -O2 -ffreestanding -fomit-frame-pointer \
 *     -fno-stack-protector -fcf-protection=none -c recover.c -o /tmp/recover-x86.o
 *   gcc -m64 -nostdlib -no-pie -Wl,-Ttext=0x08000000,-e,recover \
 *     /tmp/recover-x86.o -o /tmp/recover-x86.elf
 *   objdump -dr /tmp/recover-x86.elf
 *   objcopy -O binary -j .text /tmp/recover-x86.elf /tmp/recover-x86.bin
 *   od -An -v -tx1 -w8 /tmp/recover-x86.bin > recover-x86.hex
 */

struct link {
    const struct link *next;
    signed char delta;
    unsigned char weight;
};

unsigned recover(const struct link *p, unsigned bias)
{
    volatile unsigned spill = bias;
    return ((unsigned)p->delta + p->weight + (unsigned)p->next->delta) ^ spill;
}
