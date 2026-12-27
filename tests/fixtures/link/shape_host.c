/* An executable using libshape.so's objects without touching their fields. */
struct shape;
void shape_init(struct shape *s, int w, int h);
int shape_area(const struct shape *s);
int shape_height(const struct shape *s);

void host_make(struct shape *s) { shape_init(s, 3, 4); }
int host_height(const struct shape *s) { return shape_height(s); }
int host_area(const struct shape *s) { return shape_area(s); }

void _start(void) {
    struct { void *ops; int w, h; } object;
    host_make((struct shape *)&object);
    host_height((struct shape *)&object);
    host_area((struct shape *)&object);
    for (;;) {}
}
