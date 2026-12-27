/* A shared library with state of its own. Indexed alone, its globals sit at
   the same load addresses as the host's. */
int fill_count;

void fill(int *slot) {
    slot[2] = 42;
    fill_count += 1;
}

int peek(const int *slot) { return slot[1]; }

/* Calls back into whatever the caller passes. */
void visit(void (*callback)(int *), int *slot) { callback(slot); }
