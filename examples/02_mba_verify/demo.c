// SPDX-License-Identifier: MIT
// Demo 02: MBA-obfuscated addition vs. clean spec (+ mutant counterexample).
#include <stdint.h>

__attribute__((noinline))
uint64_t mba_add(uint64_t x, uint64_t y) {
    return (x ^ y) + ((x & y) << 1);
}

int main(void) {
    return (int)(mba_add(19, 23) - 42);
}
