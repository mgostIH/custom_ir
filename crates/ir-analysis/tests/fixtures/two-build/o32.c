/* SPDX-License-Identifier: CC0-1.0 */
typedef unsigned word;
typedef word (*callback)(word);
callback volatile slot;

__attribute__((noinline)) word target(word value) { return value ^ 83u; }
__attribute__((noinline)) void set_callback(callback value) { slot = value; }
void install(void) { set_callback(target); }
word dispatch(word value) {
    callback target = slot; /* -O0 spills the loaded pointer before jalr. */
    return target(value);
}
