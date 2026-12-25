import java.lang.foreign.*;
import java.lang.invoke.MethodHandle;
import java.math.*;
import java.nio.charset.StandardCharsets;
import java.util.*;

/** The database: SQLite's own library, called as it is. */
final class Sqlite {
    static final Linker linker = Linker.nativeLinker();
    static final Arena all = Arena.global();
    static final SymbolLookup library = lookup();
    static SymbolLookup lookup() {
        for (String n : System.getProperty("os.name").startsWith("Windows") ? new String[] { "winsqlite3.dll", "sqlite3.dll" }
                : new String[] { "libsqlite3.so.0", "libsqlite3.so", "libsqlite3.dylib" })
            try { return SymbolLookup.libraryLookup(n, all); } catch (IllegalArgumentException e) { }
        throw new IllegalStateException("SQLite is not there");
    }
    static final ValueLayout P = ValueLayout.ADDRESS, I = ValueLayout.JAVA_INT, L = ValueLayout.JAVA_LONG, D = ValueLayout.JAVA_DOUBLE;
    static MethodHandle f(String name, MemoryLayout r, MemoryLayout... a) {
        return linker.downcallHandle(library.find("sqlite3_" + name).get(), r == null ? FunctionDescriptor.ofVoid(a) : FunctionDescriptor.of(r, a));
    }
    static final MethodHandle open = f("open_v2", I, P, P, I, P), close = f("close_v2", I, P), busy = f("busy_timeout", I, P, I),
        prepare = f("prepare_v2", I, P, P, I, P, P), step = f("step", I, P), reset = f("reset", I, P), finish = f("finalize", I, P),
        want = f("bind_parameter_count", I, P), columns = f("column_count", I, P), type = f("column_type", I, P, I), text = f("column_text", P, P, I),
        bytes = f("column_bytes", I, P, I), real = f("column_double", D, P, I), message = f("errmsg", P, P),
        bindText = f("bind_text", I, P, I, P, I, P), bindLong = f("bind_int64", I, P, I, L), bindReal = f("bind_double", I, P, I, D), bindNull = f("bind_null", I, P, I);

    static MemorySegment string(Arena a, String s) {
        byte[] b = s.getBytes(StandardCharsets.UTF_8);
        MemorySegment m = a.allocate(b.length + 1L);
        MemorySegment.copy(b, 0, m, ValueLayout.JAVA_BYTE, 0, b.length);
        m.set(ValueLayout.JAVA_BYTE, b.length, (byte) 0);
        return m;
    }

    final MemorySegment db;
    final LinkedHashMap<String, MemorySegment> prepared = new LinkedHashMap<>(16, 0.75f, true);
    Sqlite(String path) throws Throwable {
        try (Arena a = Arena.ofConfined()) {
            MemorySegment p = a.allocate(8, 8);
            if ((int) open.invokeExact(string(a, path), p, 0x46, MemorySegment.NULL) != 0) throw new IllegalStateException("the store cannot be opened");
            db = p.get(ValueLayout.ADDRESS, 0);
            int rc = (int) busy.invokeExact(db, 5000);
        }
    }
    void end() throws Throwable {
        for (MemorySegment s : prepared.values()) { int rc = (int) finish.invokeExact(s); }
        prepared.clear();
        int rc = (int) close.invokeExact(db);
    }
    IllegalStateException error(String sql) throws Throwable {
        MemorySegment m = ((MemorySegment) message.invokeExact(db)).reinterpret(4096);
        int n = 0;
        while (n < 4095 && m.get(ValueLayout.JAVA_BYTE, n) != 0) n++;
        return new IllegalStateException(new String(m.asSlice(0, n).toArray(ValueLayout.JAVA_BYTE), StandardCharsets.UTF_8) + " in " + sql);
    }

    static final BigDecimal LEAST = new BigDecimal("0.0001"), MOST = new BigDecimal("1000000000000000");
    /** A number as C writes it with %.15g. */
    static String shown(double r) {
        if (r == 0) return "0";
        BigDecimal d = new BigDecimal(r).round(new MathContext(15, RoundingMode.HALF_EVEN)).stripTrailingZeros();
        if (d.abs().compareTo(LEAST) >= 0 && d.abs().compareTo(MOST) < 0) return d.toPlainString();
        int e = d.precision() - d.scale() - 1;
        return d.movePointLeft(e).stripTrailingZeros().toPlainString() + (e < 0 ? "e-" : "e+") + (Math.abs(e) < 10 ? "0" : "") + Math.abs(e);
    }

    /** The rows a statement answers, every value a text; a NULL is the text of the one character 0. A numeral that reads back
     *  as it was written is stored as the number it says, so that numbers order as numbers. */
    Object[] rows(String sql, Object[] args) throws Throwable {
        MemorySegment st = prepared.get(sql);
        int rc;
        try (Arena a = Arena.ofConfined()) {
            if (st == null) {
                MemorySegment p = a.allocate(8, 8);
                if ((int) prepare.invokeExact(db, string(a, sql), -1, p, MemorySegment.NULL) != 0) throw error(sql);
                st = p.get(ValueLayout.ADDRESS, 0);
                if (prepared.size() > 1000) { var it = prepared.values().iterator(); rc = (int) finish.invokeExact(it.next()); it.remove(); }
                prepared.put(sql, st);
            }
            int n = Math.min((int) want.invokeExact(st), args.length);
            for (int i = 0; i < n; i++) {
                String s = (String) args[i];
                char c = s.isEmpty() ? 'x' : s.charAt(0);
                if (s.equals("\0")) rc = (int) bindNull.invokeExact(st, i + 1);
                else if ((c == '-' || c >= '0' && c <= '9') && s.length() <= 19 && s.matches("0|-?[1-9][0-9]{0,17}")) rc = (int) bindLong.invokeExact(st, i + 1, Long.parseLong(s));
                else if ((c == '-' || c >= '0' && c <= '9') && s.length() <= 24 && s.matches("-?[0-9]+\\.[0-9]+") && shown(Double.parseDouble(s)).equals(s))
                    rc = (int) bindReal.invokeExact(st, i + 1, Double.parseDouble(s));
                else rc = (int) bindText.invokeExact(st, i + 1, string(a, s), -1, MemorySegment.ofAddress(-1));
            }
        }
        List<Object> out = new ArrayList<>();
        while ((rc = (int) step.invokeExact(st)) == 100) {
            Object[] row = new Object[(int) columns.invokeExact(st)];
            for (int c = 0; c < row.length; c++) {
                int t = (int) type.invokeExact(st, c);
                if (t == 5) row[c] = "\0";
                else if (t == 2) row[c] = shown((double) real.invokeExact(st, c));
                else {
                    MemorySegment m = (MemorySegment) text.invokeExact(st, c);
                    int n = (int) bytes.invokeExact(st, c);
                    row[c] = n == 0 ? "" : new String(m.reinterpret(n).toArray(ValueLayout.JAVA_BYTE), StandardCharsets.UTF_8);
                }
            }
            out.add(row);
        }
        IllegalStateException bad = rc == 101 ? null : error(sql);
        rc = (int) reset.invokeExact(st);
        if (bad != null) throw bad;
        return out.toArray();
    }
}
