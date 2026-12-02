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
