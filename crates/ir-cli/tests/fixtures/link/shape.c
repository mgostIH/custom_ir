/* A shared library with a C "vtable": a constructor installs a read-only ops
   table in the object's first word, a dispatcher calls through its slot, and
   an accessor reads one field of its argument. */
struct shape;
struct shape_ops {
    int (*area)(const struct shape *);
    int (*perimeter)(const struct shape *);
};
struct shape {
    const struct shape_ops *ops;
    int w;
    int h;
};

static int rect_area(const struct shape *s) { return s->w * s->h; }
static int rect_perimeter(const struct shape *s) { return 2 * (s->w + s->h); }
static const struct shape_ops rect_ops = { rect_area, rect_perimeter };

void shape_init(struct shape *s, int w, int h) {
    s->ops = &rect_ops;
    s->w = w;
    s->h = h;
}

int shape_area(const struct shape *s) { return s->ops->area(s); }

int shape_height(const struct shape *s) { return s->h; }
