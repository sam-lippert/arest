/*
 * What a platform registers: the database, the clock and the sockets. Nothing here knows a fact type, a rule or a link.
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

/* An open database and its prepared statements, each found by its cell and its text. */
typedef struct { char *sql; size_t len; char *cell; sqlite3_stmt *st; uint64_t used; } Slot;
enum { SLOTS = 1024 };
typedef struct { sqlite3 *db; Slot slot[SLOTS]; uint64_t tick; } Db;

static void db_free(void *p) {
    Db *d = p;
    if (!d) return;
    for (int i = 0; i < SLOTS; i++) if (d->slot[i].st) { q_finalize(d->slot[i].st); free(d->slot[i].sql); free(d->slot[i].cell); }
    q_close(d->db);
    free(d);
}
static void no_walk(void *p, lean_obj_arg f) { (void)p; (void)f; }
static lean_external_class *DB = 0;

LEAN_EXPORT lean_obj_res arest_db_open(b_lean_obj_arg path, lean_obj_arg w) {
    if (!sqlite_load()) return fail("no SQLite library on this system");
    if (!DB) DB = lean_register_external_class(db_free, no_walk);
    Db *d = malloc(sizeof(Db));
    for (int i = 0; i < SLOTS; i++) d->slot[i].st = 0;
    d->tick = 0;
    if (q_open(lean_string_cstr(path), &d->db, 0x46, 0)) {
        char m[600];
        snprintf(m, sizeof m, "cannot open %s", lean_string_cstr(path));
        return fail(m);
    }
    q_busy(d->db, 5000);
    return ok(lean_alloc_external(DB, d));
}

/* A statement with its cell put before each name that is relative to it, which the byte 1 marks. */
static char *placed(const char *cell, const char *sql, size_t n) {
    size_t c = strlen(cell), marks = 0, k = 0;
    for (size_t i = 0; i < n; i++) marks += sql[i] == 1;
    char *b = malloc(n + marks * c + 1);
    for (size_t i = 0; i < n; i++) {
        if (sql[i] == 1) { memcpy(b + k, cell, c); k += c; }
        else b[k++] = sql[i];
    }
    b[k] = 0;
    return b;
}

LEAN_EXPORT lean_obj_res arest_db_exec(b_lean_obj_arg o, b_lean_obj_arg cell, b_lean_obj_arg sql, lean_obj_arg w) {
    Db *d = lean_get_external_data(o);
    char *b = placed(lean_string_cstr(cell), lean_string_cstr(sql), lean_string_size(sql) - 1);
    int rc = q_exec(d->db, b, 0, 0, 0);
    free(b);
    if (rc) return fail(q_errmsg(d->db));
    return ok(lean_box(0));
}

static uint64_t hash(const char *s, size_t n) {
    uint64_t h = 1469598103934665603ull;
    for (size_t i = 0; i < n; i++) { h ^= (unsigned char)s[i]; h *= 1099511628211ull; }
    return h;
}

static int prepared(Db *d, const char *cell, const char *sql, size_t n, sqlite3_stmt **out) {
    uint64_t h = hash(sql, n) ^ hash(cell, strlen(cell));
    Slot *old = 0;
    for (int i = 0; i < 8; i++) {
        Slot *s = &d->slot[(h + i) % SLOTS];
        if (!s->st) { old = s; break; }
        if (s->len == n && !memcmp(s->sql, sql, n) && !strcmp(s->cell, cell)) { s->used = ++d->tick; *out = s->st; return 0; }
        if (!old || s->used < old->used) old = s;
    }
    sqlite3_stmt *st = 0;
    char *b = placed(cell, sql, n);
    int rc = q_prepare(d->db, b, -1, &st, 0);
    free(b);
    if (rc) return rc;
    if (old->st) { q_finalize(old->st); free(old->sql); free(old->cell); }
    old->sql = malloc(n + 1);
    memcpy(old->sql, sql, n + 1);
    old->cell = malloc(strlen(cell) + 1);
    memcpy(old->cell, cell, strlen(cell) + 1);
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
LEAN_EXPORT lean_obj_res arest_db_query(b_lean_obj_arg o, b_lean_obj_arg cell, b_lean_obj_arg sql, b_lean_obj_arg args, lean_obj_arg w) {
    Db *d = lean_get_external_data(o);
    sqlite3_stmt *st;
    if (prepared(d, lean_string_cstr(cell), lean_string_cstr(sql), lean_string_size(sql) - 1, &st)) {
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

/* ---- the sockets: one listener on loopback, whole requests in, bytes out ---- */

#ifdef _WIN32
typedef uint64_t Sock;
#define IMP __declspec(dllimport)
IMP int __stdcall WSAStartup(uint16_t, void *);
IMP Sock __stdcall socket(int, int, int);
IMP int __stdcall bind_(Sock, const void *, int) __asm__("bind");
IMP int __stdcall listen(Sock, int);
IMP Sock __stdcall accept(Sock, void *, int *);
IMP int __stdcall recv(Sock, char *, int, int);
IMP int __stdcall send(Sock, const char *, int, int);
IMP int __stdcall closesocket(Sock);
IMP int __stdcall setsockopt(Sock, int, int, const char *, int);
IMP int __stdcall ioctlsocket(Sock, long, unsigned long *);
struct pfd { Sock fd; short events; short revents; };
IMP int __stdcall WSAPoll(struct pfd *, unsigned long, int);
#define poll(p, n, t) WSAPoll(p, n, t)
#define shut closesocket
#define EV_IN 0x0100
#define EV_OUT 0x0010
#define EV_BAD 0x0007
#define REUSE_LEVEL 0xffff
#define REUSE (~4)
#define NOSOCK (~(Sock)0)
#else
typedef int Sock;
int socket(int, int, int);
int bind_(int, const void *, unsigned) __asm__(
#ifdef __APPLE__
"_"
#endif
"bind");
int listen(int, int);
int accept(int, void *, unsigned *);
long recv(int, void *, size_t, int);
long send(int, const void *, size_t, int);
int close(int);
int setsockopt(int, int, int, const void *, unsigned);
int fcntl(int, int, ...);
struct pfd { int fd; short events; short revents; };
int poll(struct pfd *, unsigned long, int);
#define shut close
#define EV_IN 1
#define EV_OUT 4
#define EV_BAD 0x38
#define REUSE_LEVEL 1
#define REUSE 2
#define NOSOCK (-1)
#endif

typedef struct { Sock fd; char *in; size_t len, cap; char *out; size_t olen, ocap; int keep, busy, open; } Conn;
enum { CONNS = 256 };
static Conn conn[CONNS];
static Sock listener = NOSOCK;

static void conn_close(Conn *c) {
    shut(c->fd);
    free(c->in); free(c->out);
    c->in = c->out = 0; c->len = c->cap = c->olen = c->ocap = 0; c->open = 0;
}
static void unblock(Sock s) {
#ifdef _WIN32
    unsigned long one = 1;
    ioctlsocket(s, (long)0x8004667e, &one);
#else
    fcntl(s, 4, fcntl(s, 3) | 2048);
#endif
}

LEAN_EXPORT lean_obj_res arest_listen(uint16_t port, lean_obj_arg w) {
#ifdef _WIN32
    static char wsa[1024];
    WSAStartup(0x0202, wsa);
#endif
    listener = socket(2, 1, 0);
    if (listener == NOSOCK) return fail("no socket");
    unsigned char a[16] = {2, 0, port >> 8, port & 255, 127, 0, 0, 1};
#ifdef __APPLE__
    a[0] = 16; a[1] = 2;
#endif
    int one = 1;
    setsockopt(listener, REUSE_LEVEL, REUSE, (const char *)&one, sizeof one);
    if (bind_(listener, a, 16) || listen(listener, 64)) { shut(listener); listener = NOSOCK; return fail("the port is taken"); }
    unblock(listener);
    return ok(lean_box(0));
}

static int lower(int c) { return c >= 'A' && c <= 'Z' ? c + 32 : c; }
/* where a whole request ends, or 0 while it has not arrived */
static size_t whole_request(Conn *c) {
    size_t h = 0;
    for (size_t i = 3; i < c->len; i++)
        if (c->in[i] == '\n' && c->in[i - 1] == '\r' && c->in[i - 2] == '\n' && c->in[i - 3] == '\r') { h = i + 1; break; }
    if (!h) return 0;
    const char *key = "\ncontent-length:";
    size_t k = strlen(key), body = 0;
    for (size_t i = 0; i + k < h; i++) {
        size_t j = 0;
        while (j < k && lower(c->in[i + j]) == key[j]) j++;
        if (j == k) {
            for (i += k; i < h && c->in[i] == ' '; i++) {}
            for (; i < h && c->in[i] >= '0' && c->in[i] <= '9'; i++) body = body * 10 + (c->in[i] - '0');
            break;
        }
    }
    return c->len >= h + body ? h + body : 0;
}

/* The next whole request, as its connection's number and its bytes; the number is CONNS where none arrived in time. */
LEAN_EXPORT lean_obj_res arest_next(uint32_t wait, lean_obj_arg w) {
    lean_obj_res none, pair = lean_alloc_ctor(0, 2, 0);
    for (int turn = 0; turn < 2; turn++) {
        for (int i = 0; i < CONNS; i++) {
            Conn *c = &conn[i];
            size_t n;
            if (c->open && !c->busy && (n = whole_request(c))) {
                lean_obj_res b = lean_alloc_sarray(1, n, n);
                memcpy(lean_sarray_cptr(b), c->in, n);
                for (size_t j = n; j < c->len; j++) c->in[j - n] = c->in[j];
                c->len -= n; c->busy = 1;
                lean_ctor_set(pair, 0, lean_box(i));
                lean_ctor_set(pair, 1, b);
                return ok(pair);
            }
        }
        if (turn) break;
        struct pfd p[CONNS + 1];
        int at[CONNS + 1], n = 0;
        p[n].fd = listener; p[n].events = EV_IN; at[n++] = -1;
        for (int i = 0; i < CONNS; i++) if (conn[i].open) {
            p[n].fd = conn[i].fd; p[n].events = EV_IN | (conn[i].olen ? EV_OUT : 0); at[n++] = i;
        }
        if (poll(p, n, (int)wait) <= 0) break;
        for (int j = 0; j < n; j++) {
            if (!p[j].revents) continue;
            if (at[j] < 0) {
                Sock s;
                while ((s = accept(listener, 0, 0)) != NOSOCK) {
                    int i = 0;
                    while (i < CONNS && conn[i].open) i++;
                    if (i == CONNS) { shut(s); break; }
                    int one = 1;
                    setsockopt(s, 6, 1, (const char *)&one, sizeof one);
                    unblock(s);
                    conn[i].fd = s; conn[i].open = 1; conn[i].busy = 0; conn[i].keep = 0;
                }
                continue;
            }
            Conn *c = &conn[at[j]];
            if (c->olen && (p[j].revents & EV_OUT)) {
                long k = send(c->fd, c->out, c->olen, 0);
                if (k <= 0) { conn_close(c); continue; }
                for (size_t q = k; q < c->olen; q++) c->out[q - k] = c->out[q];
                c->olen -= k;
                if (!c->olen && !c->keep && !c->busy) { conn_close(c); continue; }
            }
            if (p[j].revents & (EV_IN | EV_BAD)) {
                char b[65536];
                long k = recv(c->fd, b, sizeof b, 0);
                if (k <= 0) { conn_close(c); continue; }
                if (c->len + k > ((size_t)1 << 26)) { conn_close(c); continue; }
                if (c->len + k > c->cap) { c->cap = 2 * (c->len + k); c->in = realloc(c->in, c->cap); }
                memcpy(c->in + c->len, b, k);
                c->len += k;
            }
        }
    }
    none = lean_alloc_sarray(1, 0, 0);
    lean_ctor_set(pair, 0, lean_box(CONNS));
    lean_ctor_set(pair, 1, none);
    return ok(pair);
}

/* Bytes for a connection: 0 the last of an answer after which it closes, 1 an answer after which it asks again, 2 part
   of a stream. Answers whether the connection still stands. */
LEAN_EXPORT lean_obj_res arest_send(uint32_t i, b_lean_obj_arg bytes, uint8_t how, lean_obj_arg w) {
    if (i >= CONNS || !conn[i].open) return ok(lean_box(0));
    Conn *c = &conn[i];
    size_t n = lean_sarray_size(bytes), sent = 0;
    const char *b = (const char *)lean_sarray_cptr(bytes);
    while (!c->olen && sent < n) {
        long k = send(c->fd, b + sent, (int)(n - sent), 0);
        if (k <= 0) break;
        sent += k;
    }
    if (sent < n) {
        size_t r = n - sent;
        if (c->olen + r > ((size_t)1 << 27)) { conn_close(c); return ok(lean_box(0)); }
        if (c->olen + r > c->ocap) { c->ocap = 2 * (c->olen + r); c->out = realloc(c->out, c->ocap); }
        memcpy(c->out + c->olen, b + sent, r);
        c->olen += r;
    }
    c->keep = how != 0;
    if (how == 1) c->busy = 0;
    if (how == 0) { c->busy = 0; if (!c->olen) conn_close(c); }
    return ok(lean_box(1));
}
