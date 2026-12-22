// SPDX-License-Identifier: MIT
// Demo 01: incremental RE with structs, enums, overlay apply-batch, undo, and pseudo-json.
#include <stdint.h>

struct Item {
    uint32_t kind;
    uint32_t value;
};

__attribute__((noinline))
uint32_t sum_items(const struct Item *items, uint64_t n) {
    uint32_t total = 0;
    for (uint64_t i = 0; i < n; i++) {
        if (items[i].kind == 2u) {
            total += items[i].value;
        }
    }
    return total;
}

int main(void) {
    struct Item xs[3] = { {1u, 10u}, {2u, 32u}, {2u, 10u} };
    return (int)(sum_items(xs, 3) - 42u);
}
