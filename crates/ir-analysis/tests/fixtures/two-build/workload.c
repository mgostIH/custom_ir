/* SPDX-License-Identifier: CC0-1.0 */
typedef unsigned word;
typedef word (*callback)(word);
volatile word counter, state;
callback volatile slot;

/* Volatile-qualified access forces an actual load even in optimized builds;
   the underlying object is defined const and linked into ROM. */
const word key[] = {0x12345678u, 0x87654321u, 0x89abcdefu, 0x10203040u};
__attribute__((noinline)) word helper(word value) { return value ^ ((const volatile word *)key)[value & 3u]; }
word caller(word value) { return helper(value) + 1; }
void install(void) { slot = helper; }
word dispatch(word value) { return slot(value); }
word choose(word selector) {
    switch (selector) {
    case 0: return counter + 17u;
    case 1: return state ^ 79u;
    case 2: return counter - 13u;
    case 3: return state << 5;
    case 4: return counter >> 7;
    case 5: return state | 37u;
    case 6: return counter & 91u;
    case 7: return state * 9u;
    default: return 3;
    }
}
word sample(void) { return counter; }
word bounded(word count) {
    word sum = 0;
    for (word i = 0; i < (count & 7); ++i) sum += i + 1;
    return sum;
}
