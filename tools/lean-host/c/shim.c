/*
 * The Lean host's platform boundary in C: SQLite (the amalgamation the Rust host builds too) and the wall clock.
 * Every value a query answers is a text, as on every host: NULL as #, an integer in decimal, a real in the one
 * spelling the hosts share (JavaScript's toPrecision(15), then SQLite's %!.15g form), text and blobs as their bytes.
 */
#include <lean/lean.h>
#include "sqlite3.h"
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static lean_obj_res fail(const char *m) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(m)));
}

LEAN_EXPORT lean_obj_res lean_sqlite_open(b_lean_obj_arg path, uint8_t ro, lean_obj_arg w) {
    sqlite3 *db = NULL;
    int flags = (ro ? SQLITE_OPEN_READONLY : (SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE)) | SQLITE_OPEN_NOMUTEX | SQLITE_OPEN_URI;
    if (sqlite3_open_v2(lean_string_cstr(path), &db, flags, NULL) != SQLITE_OK) {
        char buf[1024];
        snprintf(buf, sizeof buf, "sqlite: cannot open %s: %s", lean_string_cstr(path), db ? sqlite3_errmsg(db) : "out of memory");
        if (db) sqlite3_close(db);
        return fail(buf);
    }
    return lean_io_result_mk_ok(lean_box_usize((size_t)db));
}

LEAN_EXPORT lean_obj_res lean_sqlite_close(size_t h, lean_obj_arg w) {
    sqlite3_close_v2((sqlite3 *)h);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_sqlite_exec(size_t h, b_lean_obj_arg sql, lean_obj_arg w) {
    char *e = NULL;
    if (sqlite3_exec((sqlite3 *)h, lean_string_cstr(sql), NULL, NULL, &e) != SQLITE_OK) {
        lean_obj_res r = fail(e ? e : sqlite3_errmsg((sqlite3 *)h));
        sqlite3_free(e);
        return r;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_sqlite_changes(size_t h, lean_obj_arg w) {
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)sqlite3_total_changes64((sqlite3 *)h)));
}

/* the one spelling of a real: the Rust host's real_text, line for line */
static void fix_mantissa(const char *m, char *out) {
    if (strchr(m, '.')) {
        size_t n = strlen(m);
        while (n > 0 && m[n - 1] == '0') n--;
        memcpy(out, m, n);
        out[n] = 0;
        if (n > 0 && out[n - 1] == '.') strcat(out, "0");
    } else {
        strcpy(out, m);
        strcat(out, ".0");
    }
}

static void real_text(double v, char *out) {
    if (isnan(v)) { strcpy(out, "NaN"); return; }
    if (isinf(v)) { strcpy(out, v > 0 ? "Inf" : "-Inf"); return; }
    char s[96];
    if (v == 0.0) strcpy(s, "0.00000000000000");
    else {
        char e[64];
        snprintf(e, sizeof e, "%.14e", v);
        char *ep = strchr(e, 'e');
        int exp = atoi(ep + 1);
        int neg = e[0] == '-';
        char d[32];
        int nd = 0;
        for (char *p = e; p < ep; p++) if (*p >= '0' && *p <= '9') d[nd++] = *p;
        d[nd] = 0;
        char body[80];
        if (exp < -6 || exp >= 15) snprintf(body, sizeof body, "%c.%se%c%d", d[0], d + 1, exp < 0 ? '-' : '+', abs(exp));
        else if (exp >= 0) {
            int k = exp + 1;
            if (k < 15) snprintf(body, sizeof body, "%.*s.%s", k, d, d + k);
            else snprintf(body, sizeof body, "%.*s", k, d);
        } else snprintf(body, sizeof body, "0.%.*s%s", -exp - 1, "000000", d);
        snprintf(s, sizeof s, "%s%s", neg ? "-" : "", body);
    }
    char *x = strchr(s, 'e');
    if (x) {
        char m[96];
        memcpy(m, s, (size_t)(x - s));
        m[x - s] = 0;
        char sign = x[1] == '-' ? '-' : '+';
        const char *digits = x + 1;
        while (*digits == '+' || *digits == '-') digits++;
        char fm[96];
        fix_mantissa(m, fm);
        sprintf(out, "%se%c%s%s", fm, sign, strlen(digits) < 2 ? "0" : "", digits);
        return;
    }
    fix_mantissa(s, out);
}

/* kinds: 0 NULL, 1 integer (its decimal text in vals), 2 text */
static int bind_all(sqlite3_stmt *st, b_lean_obj_arg kinds, b_lean_obj_arg vals) {
    size_t n = lean_sarray_size(kinds);
    uint8_t *k = lean_sarray_cptr(kinds);
    for (size_t i = 0; i < n; i++) {
        lean_object *v = lean_array_get_core(vals, i);
        int rc;
        if (k[i] == 0) rc = sqlite3_bind_null(st, (int)i + 1);
        else if (k[i] == 1) rc = sqlite3_bind_int64(st, (int)i + 1, strtoll(lean_string_cstr(v), NULL, 10));
        else rc = sqlite3_bind_text(st, (int)i + 1, lean_string_cstr(v), (int)(lean_string_size(v) - 1), SQLITE_TRANSIENT);
        if (rc != SQLITE_OK) return rc;
    }
    return SQLITE_OK;
}

/* one statement, bound, run to its end; its rows (each cell a text) when rows is 1, else none */
LEAN_EXPORT lean_obj_res lean_sqlite_query(size_t h, b_lean_obj_arg sql, b_lean_obj_arg kinds, b_lean_obj_arg vals, uint8_t rows, lean_obj_arg w) {
    sqlite3 *db = (sqlite3 *)h;
    sqlite3_stmt *st = NULL;
    if (sqlite3_prepare_v2(db, lean_string_cstr(sql), (int)(lean_string_size(sql) - 1), &st, NULL) != SQLITE_OK) return fail(sqlite3_errmsg(db));
    if (st == NULL) return lean_io_result_mk_ok(lean_mk_empty_array());
    if (bind_all(st, kinds, vals) != SQLITE_OK) {
        lean_obj_res r = fail(sqlite3_errmsg(db));
        sqlite3_finalize(st);
        return r;
    }
    lean_object *out = lean_mk_empty_array();
    int cols = sqlite3_column_count(st);
    int rc;
    char buf[96];
    while ((rc = sqlite3_step(st)) == SQLITE_ROW) {
        if (!rows) continue;
        lean_object *row = lean_mk_empty_array();
        for (int c = 0; c < cols; c++) {
            lean_object *cell;
            switch (sqlite3_column_type(st, c)) {
            case SQLITE_NULL: cell = lean_mk_string("#"); break;
            case SQLITE_INTEGER:
                snprintf(buf, sizeof buf, "%lld", (long long)sqlite3_column_int64(st, c));
                cell = lean_mk_string(buf);
                break;
            case SQLITE_FLOAT: real_text(sqlite3_column_double(st, c), buf); cell = lean_mk_string(buf); break;
            default: {
                const char *t = (const char *)sqlite3_column_text(st, c);
                cell = lean_mk_string_from_bytes(t ? t : "", (size_t)sqlite3_column_bytes(st, c));
            }
            }
            row = lean_array_push(row, cell);
        }
        out = lean_array_push(out, row);
    }
    if (rc != SQLITE_DONE) {
        lean_dec(out);
        lean_obj_res r = fail(sqlite3_errmsg(db));
        sqlite3_finalize(st);
        return r;
    }
    sqlite3_finalize(st);
    return lean_io_result_mk_ok(out);
}

/* milliseconds since the Unix epoch, by the wall clock */
LEAN_EXPORT lean_obj_res lean_clock_ms(lean_obj_arg w) {
    struct timespec ts;
    timespec_get(&ts, TIME_UTC);
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)ts.tv_sec * 1000u + (uint64_t)(ts.tv_nsec / 1000000)));
}

/* SHA-256 (FIPS 180-4): crypt:digest, a text's UTF-8 bytes to their digest in lowercase hex */
static const uint32_t K256[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

#define ROR(x, n) (((x) >> (n)) | ((x) << (32 - (n))))

static void sha256_block(uint32_t h[8], const unsigned char *p) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) w[i] = (uint32_t)p[4 * i] << 24 | (uint32_t)p[4 * i + 1] << 16 | (uint32_t)p[4 * i + 2] << 8 | p[4 * i + 3];
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = ROR(w[i - 15], 7) ^ ROR(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = ROR(w[i - 2], 17) ^ ROR(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4], f = h[5], g = h[6], k = h[7];
    for (int i = 0; i < 64; i++) {
        uint32_t t1 = k + (ROR(e, 6) ^ ROR(e, 11) ^ ROR(e, 25)) + ((e & f) ^ (~e & g)) + K256[i] + w[i];
        uint32_t t2 = (ROR(a, 2) ^ ROR(a, 13) ^ ROR(a, 22)) + ((a & b) ^ (a & c) ^ (b & c));
        k = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d; h[4] += e; h[5] += f; h[6] += g; h[7] += k;
}

LEAN_EXPORT lean_obj_res lean_sha256_hex(b_lean_obj_arg s) {
    const unsigned char *m = (const unsigned char *)lean_string_cstr(s);
    size_t n = lean_string_size(s) - 1;
    uint32_t h[8] = {0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19};
    size_t i = 0;
    for (; i + 64 <= n; i += 64) sha256_block(h, m + i);
    unsigned char last[128] = {0};
    size_t r = n - i;
    memcpy(last, m + i, r);
    last[r] = 0x80;
    size_t blocks = (r + 9 <= 64) ? 1 : 2;
    uint64_t bits = (uint64_t)n * 8;
    for (int j = 0; j < 8; j++) last[blocks * 64 - 1 - j] = (unsigned char)(bits >> (8 * j));
    for (size_t j = 0; j < blocks; j++) sha256_block(h, last + 64 * j);
    char hex[65];
    for (int j = 0; j < 8; j++) snprintf(hex + 8 * j, 9, "%08x", h[j]);
    return lean_mk_string(hex);
}
