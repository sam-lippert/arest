/*
 * The database and the clock for Lean's own run of the definitions, which the hosts are compared with.
 *
 * SQLite is the one the system has (winsqlite3.dll, libsqlite3), found when the program starts. Lean's own compiler
 * builds this file, and it brings no C library headers, so the few functions used are declared here.
 */
#include <lean/lean.h>

void *malloc(size_t);
void *realloc(void *, size_t);
void free(void *);
void *memcpy(void *, const void *, size_t);
int memcmp(const void *, const void *, size_t);
size_t strlen(const char *);
int strcmp(const char *, const char *);
int snprintf(char *, size_t, const char *, ...);
double strtod(const char *, char **);

#ifdef _WIN32
__declspec(dllimport) void *__stdcall LoadLibraryA(const char *);
__declspec(dllimport) void *__stdcall GetProcAddress(void *, const char *);
__declspec(dllimport) void __stdcall GetSystemTimeAsFileTime(uint64_t *);
static void *lib_open(const char *n) { return LoadLibraryA(n); }
static void *lib_sym(void *l, const char *n) { return GetProcAddress(l, n); }
static const char *SQLITE[] = {"winsqlite3.dll", 0};
#else
void *dlopen(const char *, int);
void *dlsym(void *, const char *);
struct ts { long s; long ns; };
int clock_gettime(int, struct ts *);
static void *lib_open(const char *n) { return dlopen(n, 2); }
static void *lib_sym(void *l, const char *n) { return dlsym(l, n); }
static const char *SQLITE[] = {"libsqlite3.so.0", "libsqlite3.so", "libsqlite3.dylib", "/usr/lib/libsqlite3.dylib", 0};
#endif

static lean_obj_res ok(lean_obj_arg v) { return lean_io_result_mk_ok(v); }
static lean_obj_res fail(const char *m) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(m)));
}

/* ---- the database ---- */

typedef struct sqlite3 sqlite3;
typedef struct sqlite3_stmt sqlite3_stmt;
static int (*q_open)(const char *, sqlite3 **, int, const char *);
static int (*q_close)(sqlite3 *);
static int (*q_exec)(sqlite3 *, const char *, void *, void *, char **);
static int (*q_prepare)(sqlite3 *, const char *, int, sqlite3_stmt **, const char **);
static int (*q_step)(sqlite3_stmt *);
static int (*q_reset)(sqlite3_stmt *);
static int (*q_finalize)(sqlite3_stmt *);
static int (*q_bind_text)(sqlite3_stmt *, int, const char *, int, void *);
static int (*q_bind_int64)(sqlite3_stmt *, int, int64_t);
static int (*q_bind_double)(sqlite3_stmt *, int, double);
static int (*q_bind_null)(sqlite3_stmt *, int);
static int (*q_bind_count)(sqlite3_stmt *);
static int (*q_columns)(sqlite3_stmt *);
static int (*q_type)(sqlite3_stmt *, int);
static const unsigned char *(*q_text)(sqlite3_stmt *, int);
static int (*q_bytes)(sqlite3_stmt *, int);
static double (*q_double)(sqlite3_stmt *, int);
static const char *(*q_errmsg)(sqlite3 *);
static int (*q_busy)(sqlite3 *, int);

static int sqlite_load(void) {
    static int state = 0;
    if (state) return state > 0;
    void *l = 0;
    for (int i = 0; SQLITE[i] && !l; i++) l = lib_open(SQLITE[i]);
    if (!l) { state = -1; return 0; }
#define S(f, n) f = lib_sym(l, "sqlite3_" n)
    S(q_open, "open_v2"); S(q_close, "close_v2"); S(q_exec, "exec"); S(q_prepare, "prepare_v2"); S(q_step, "step");
    S(q_reset, "reset"); S(q_finalize, "finalize"); S(q_bind_text, "bind_text"); S(q_bind_int64, "bind_int64");
    S(q_bind_double, "bind_double"); S(q_bind_null, "bind_null"); S(q_bind_count, "bind_parameter_count");
    S(q_columns, "column_count"); S(q_type, "column_type"); S(q_text, "column_text"); S(q_bytes, "column_bytes");
    S(q_double, "column_double"); S(q_errmsg, "errmsg"); S(q_busy, "busy_timeout");
    state = 1;
    return 1;
}

/* The files that are open, each with two connections: one for the step, one that reads what was there before it. Their
   prepared statements are found by their text. */
typedef struct { char *sql; size_t len; sqlite3_stmt *st; uint64_t used; } Slot;
enum { SLOTS = 512, FILES = 16 };
typedef struct { sqlite3 *db; Slot slot[SLOTS]; uint64_t tick; } Db;
typedef struct { char *path; Db *side[2]; } File;
static File file[FILES];

static void db_free(Db *d) {
    if (!d) return;
    for (int i = 0; i < SLOTS; i++) if (d->slot[i].st) { q_finalize(d->slot[i].st); free(d->slot[i].sql); }
    q_close(d->db);
    free(d);
}

static Db *db_at(const char *path, int old) {
    if (!sqlite_load()) return 0;
    int k = -1;
    for (int i = 0; i < FILES; i++) if (file[i].path && !strcmp(file[i].path, path)) k = i;
    for (int i = 0; k < 0 && i < FILES; i++) if (!file[i].path) {
        k = i;
        file[i].path = malloc(strlen(path) + 1);
        memcpy(file[i].path, path, strlen(path) + 1);
        file[i].side[0] = file[i].side[1] = 0;
    }
    if (k < 0) return 0;
    if (!file[k].side[old]) {
        Db *d = malloc(sizeof(Db));
        for (int i = 0; i < SLOTS; i++) d->slot[i].st = 0;
        d->tick = 0;
        if (q_open(path, &d->db, 0x46, 0)) { free(d); return 0; }
        q_busy(d->db, 5000);
        file[k].side[old] = d;
    }
    return file[k].side[old];
}

LEAN_EXPORT lean_obj_res arest_db_close(b_lean_obj_arg path, lean_obj_arg w) {
    for (int i = 0; i < FILES; i++) if (file[i].path && !strcmp(file[i].path, lean_string_cstr(path))) {
        db_free(file[i].side[0]); db_free(file[i].side[1]);
        free(file[i].path); file[i].path = 0;
    }
    return ok(lean_box(0));
}

static uint64_t hash(const char *s, size_t n) {
    uint64_t h = 1469598103934665603ull;
    for (size_t i = 0; i < n; i++) { h ^= (unsigned char)s[i]; h *= 1099511628211ull; }
    return h;
}

static int prepared(Db *d, const char *sql, size_t n, sqlite3_stmt **out) {
    uint64_t h = hash(sql, n);
    Slot *old = 0;
    for (int i = 0; i < 8; i++) {
        Slot *s = &d->slot[(h + i) % SLOTS];
        if (!s->st) { old = s; break; }
        if (s->len == n && !memcmp(s->sql, sql, n)) { s->used = ++d->tick; *out = s->st; return 0; }
        if (!old || s->used < old->used) old = s;
    }
    sqlite3_stmt *st = 0;
    int rc = q_prepare(d->db, sql, -1, &st, 0);
    if (rc) return rc;
    if (old->st) { q_finalize(old->st); free(old->sql); }
    old->sql = malloc(n + 1);
    memcpy(old->sql, sql, n + 1);
    old->len = n; old->st = st; old->used = ++d->tick;
    *out = st;
    return 0;
}

/* A numeral that reads back as it was written is stored as the number it says, so that numbers order as numbers. */
static int whole(const char *s, size_t n, int64_t *v) {
    size_t i = 0;
    int neg = n > 0 && s[0] == '-';
    if (neg) i = 1;
    if (i >= n || n - i > 18) return 0;
    if (s[i] == '0' && (n - i > 1 || neg)) return 0;
    int64_t x = 0;
    for (; i < n; i++) { if (s[i] < '0' || s[i] > '9') return 0; x = x * 10 + (s[i] - '0'); }
    *v = neg ? -x : x;
    return 1;
}
static int decimal(const char *s, size_t n, double *v) {
    int dot = 0;
    if (n < 3 || n > 24) return 0;
    for (size_t i = 0; i < n; i++) {
        if (s[i] == '.') dot++;
        else if (!(s[i] >= '0' && s[i] <= '9') && !(i == 0 && s[i] == '-')) return 0;
    }
    if (dot != 1) return 0;
    char back[64];
    *v = strtod(s, 0);
    snprintf(back, sizeof back, "%.15g", *v);
    return !strcmp(back, s);
}

static void bind(sqlite3_stmt *st, int i, b_lean_obj_arg v) {
    const char *s = lean_string_cstr(v);
    size_t n = lean_string_size(v) - 1;
    int64_t x; double r;
    if (n == 1 && s[0] == 0) q_bind_null(st, i);
    else if (whole(s, n, &x)) q_bind_int64(st, i, x);
    else if (decimal(s, n, &r)) q_bind_double(st, i, r);
    else q_bind_text(st, i, s, (int)n, (void *)-1);
}

/* The rows a statement answers, every value a text; a NULL is the text of the one character 0. */
LEAN_EXPORT lean_obj_res arest_db_query(b_lean_obj_arg path, uint8_t side, b_lean_obj_arg sql, b_lean_obj_arg args, lean_obj_arg w) {
    Db *d = db_at(lean_string_cstr(path), side);
    if (!d) return fail("the store cannot be opened");
    sqlite3_stmt *st;
    if (prepared(d, lean_string_cstr(sql), lean_string_size(sql) - 1, &st)) {
        size_t n = strlen(q_errmsg(d->db)) + lean_string_size(sql) + 8;
        char *m = malloc(n);
        snprintf(m, n, "%s in %s", q_errmsg(d->db), lean_string_cstr(sql));
        lean_obj_res r = fail(m);
        free(m);
        return r;
    }
    int want = q_bind_count(st), have = (int)lean_array_size(args);
    for (int i = 0; i < want && i < have; i++) bind(st, i + 1, lean_array_get_core(args, i));
    int rc;
    lean_obj_res rows = lean_mk_empty_array();
    while ((rc = q_step(st)) == 100) {
        int cols = q_columns(st);   /* the first step may prepare the statement again, for a table that changed */
        lean_obj_res row = lean_alloc_array(cols, cols);
        for (int c = 0; c < cols; c++) {
            lean_obj_res v;
            int t = q_type(st, c);
            if (t == 5) v = lean_mk_string_from_bytes("", 1);
            else if (t == 2) {
                char b[64];
                snprintf(b, sizeof b, "%.15g", q_double(st, c));
                v = lean_mk_string(b);
            } else {
                const unsigned char *s = q_text(st, c);
                v = lean_mk_string_from_bytes((const char *)s, q_bytes(st, c));
            }
            lean_array_set_core(row, c, v);
        }
        rows = lean_array_push(rows, row);
    }
    if (rc != 101) {
        lean_dec(rows);
        lean_obj_res r = fail(q_errmsg(d->db));
        q_reset(st);
        return r;
    }
    q_reset(st);
    return ok(rows);
}

/* ---- the clock: microseconds since 1970 ---- */

LEAN_EXPORT lean_obj_res arest_clock(lean_obj_arg w) {
    uint64_t t;
#ifdef _WIN32
    GetSystemTimeAsFileTime(&t);
    t = t / 10 - 11644473600000000ull;
#else
    struct ts s;
    clock_gettime(0, &s);
    t = (uint64_t)s.s * 1000000ull + (uint64_t)s.ns / 1000;
#endif
    return ok(lean_box_uint64(t));
}
