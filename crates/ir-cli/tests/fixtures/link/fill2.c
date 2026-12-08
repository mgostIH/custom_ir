/* libfill.so, second version: fill stores to another field of its argument
   and then calls a hook the library keeps. Everything else is as in fill.c. */
int fill_count;
void (*fill_hook)(void);

void fill(int *slot) {
    slot[3] = 42;
    fill_count += 1;
    fill_hook();
}

int peek(const int *slot) { return slot[1]; }

/* Calls back into whatever the caller passes. */
void visit(void (*callback)(int *), int *slot) { callback(slot); }
