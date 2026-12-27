/* An executable importing every function of libfill.so by name. */
void fill(int *slot);
int peek(const int *slot);
void visit(void (*callback)(int *), int *slot);

int host_slot[4];

void host_fill(void) { fill(host_slot); }
int host_peek(void) { return peek(host_slot); }
static void bump(int *slot) { slot[0] += 1; }
void host_visit(void) { visit(bump, host_slot); }

void _start(void) {
    host_fill();
    host_peek();
    host_visit();
    for (;;) {}
}
