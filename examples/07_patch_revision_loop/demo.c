/* SPDX-License-Identifier: MIT */
__attribute__((noinline)) int answer(void) {
    return 41;
}

int main(void) {
    return answer() - 41;
}
