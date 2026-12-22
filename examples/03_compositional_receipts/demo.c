// SPDX-License-Identifier: MIT
// Demo 03: compositional helper + caller for receipt-backed inspection.
#include <stdint.h>

__attribute__((noinline))
uint64_t double_plus_one(uint64_t x) {
    return (x << 1) + 1;
}

__attribute__((noinline))
uint64_t caller(uint64_t x) {
    return double_plus_one(x) + double_plus_one(x + 1);
}

int main(void) {
    return (int)(caller(10) - 44);
}
