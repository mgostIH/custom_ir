// SPDX-License-Identifier: MIT
// Demo 04/05: indirect function-pointer dispatch for live ptrace and GDB RSP loops.
#include <stdint.h>
#include <stdlib.h>

typedef int (*Handler)(int);

__attribute__((noinline)) int handler_add(int x) { return x + 7; }
__attribute__((noinline)) int handler_mul(int x) { return x * 3; }

static Handler TABLE[2] = { handler_add, handler_mul };

__attribute__((noinline))
int dispatch(int idx, int val) {
    Handler fn = TABLE[idx & 1];
    return fn(val);
}

int main(int argc, char **argv) {
    int idx = (argc > 1) ? atoi(argv[1]) : 0;
    return dispatch(idx, 10) & 0x7f;
}
