/* SPDX-License-Identifier: CC0-1.0 */
typedef unsigned word;
typedef word (*callback)(word);
volatile word counter, state;
callback volatile slot;

__attribute__((noinline)) word helper(word value) { return value ^ 0x12345678u; }
word caller(word value) { return helper(value) + 1; }
void install(void) { slot = helper; }
word dispatch(word value) { return slot(value); }
word sample(void) { return counter; }
word bounded(word count) {
    word sum = 0;
    for (word i = 0; i < (count & 7); ++i) sum += state;
    return sum;
}
