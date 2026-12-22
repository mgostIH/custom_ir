// SPDX-License-Identifier: MIT
// Demo 01 C header imported with `custom-ir overlay import-c`.
#ifndef DEMO_TYPES_H
enum ItemKind {
    ITEM_NONE = 0,
    ITEM_SKIP = 1,
    ITEM_SCORE = 2,
};

struct Item {
    uint32_t kind;
    uint32_t value;
};
#endif
