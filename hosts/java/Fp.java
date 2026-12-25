import java.nio.ByteBuffer;
import java.nio.charset.*;
import java.util.*;

/**
 * AREST's evaluator in Java (Backus 1978, sections 11, 13 and 14). The shared file is calls of the functions A, N, K, S,
 * PHI and DEF below, so it runs here as it stands. An atom is a String or a Long, truth is the atoms "T" and "F", a
 * sequence is an Object[], or a Seq where it grows or is taken apart, and a store of cells is a Cells. Make.java builds it,
 * and Code makes a definition a method of the machine the first time it is applied.
 */
public class Fp {
    /* ---- the shared file ---- */

    static final Map<String, Object> defs = new HashMap<>();
    static final Object[] NIL = {};
    static Object A(String s) { return s; }
    static Object N(long n) { return n; }
    static Object S(Object... v) { return v; }
    static Object PHI() { return NIL; }
    static Object K(Object x) { return new Object[] { "CONST", x }; }
    static void DEF(String name, Object x) { defs.put(name, x); }

    /** The same calls, read from a text: what an app is compiled to is there only once the program runs. */
    static final class Reader {
        final String t; int i;
        Reader(String t) { this.t = t; }
        void statements() { for (space(); i < t.length(); space()) { word(); i++; String n = (String) text(); comma(); Object x = object(); close(); i++; DEF(n, x); } }
        void space() { while (i < t.length() && t.charAt(i) <= ' ') i++; }
        String word() { space(); int a = i; while (t.charAt(i) != '(') i++; return t.substring(a, i); }
        void comma() { space(); if (t.charAt(i) == ',') i++; space(); }
        void close() { space(); if (t.charAt(i++) != ')') throw new IllegalStateException("a call without its end at " + i); }
        Object text() {
            StringBuilder b = new StringBuilder();
            for (space(), i++; t.charAt(i) != '"'; i++) {
                char c = t.charAt(i);
                if (c == '\\') { c = t.charAt(++i); c = c == 'n' ? '\n' : c == 'r' ? '\r' : c == 't' ? '\t' : c; }
                b.append(c);
            }
            i++;
            return b.toString();
        }
        Object object() {
            String w = word();
            i++;
            Object r;
            switch (w) {
                case "A": r = text(); break;
                case "N": { space(); int a = i; while (Character.isDigit(t.charAt(i))) i++; r = Long.parseLong(t.substring(a, i)); break; }
                case "K": r = K(object()); break;
                default: {
                    List<Object> v = new ArrayList<>();
                    for (space(); t.charAt(i) != ')'; comma()) v.add(object());
                    r = v.isEmpty() ? NIL : v.toArray();
                }
            }
            close();
            return r;
        }
    }
    static void read(String text) { new Reader(text).statements(); }

    /* ---- sequences ---- */

    /** n members of b from o on, b being filled up to used[0]; or h before t. */
    public static final class Seq {
        Object[] b; int o, n; int[] used; Object h, t;
        Seq(Object[] b, int o, int n, int[] used) { this.b = b; this.o = o; this.n = n; this.used = used; }
        Seq(Object h, Object t, int n) { this.h = h; this.t = t; this.n = n; }
        Seq flat() {
            if (b == null) {
                Object[] c = new Object[n];
                int i = 0;
                Object x = this;
                while (x instanceof Seq s && s.b == null) { c[i++] = s.h; x = s.t; }
                for (int j = 0, m = len(x); j < m; j++) c[i++] = sel(x, j);
                b = c; used = new int[] { n }; h = t = null;
            }
            return this;
        }
    }
    static Object[] items(Object x) {
        if (x instanceof Object[] a) return a;
        Seq s = ((Seq) x).flat();
        return s.o == 0 && s.n == s.b.length ? s.b : Arrays.copyOfRange(s.b, s.o, s.o + s.n);
    }
    static boolean isSeq(Object x) { return x instanceof Object[] || x instanceof Seq; }
    public static Object sel(Object x, int i) {
        if (x instanceof Object[] a) return a[i];
        Seq s = (Seq) x;
        if (s.b == null) { if (i == 0) return s.h; s.flat(); }
        return s.b[s.o + i];
    }
    static int len(Object x) { return x instanceof Object[] a ? a.length : ((Seq) x).n; }
    public static long length(Object x) { return len(x); }
    public static boolean empty(Object x) { return len(x) == 0; }
    public static Object at(Object none, Object x, long i) { return i < len(x) ? sel(x, (int) i) : none; }
    public static Object tl(Object x) {
        if (x instanceof Object[] a) return a.length <= 8 ? Arrays.copyOfRange(a, 1, a.length) : new Seq(a, 1, a.length - 1, new int[] { a.length });
        Seq s = (Seq) x;
        return s.b == null ? s.t : new Seq(s.b, s.o + 1, s.n - 1, s.used);
    }
    public static Object apndl(Object y, Object x) {
        int n = len(x);
        if (n > 8) return new Seq(y, x, n + 1);
        Object[] r = new Object[n + 1];
        r[0] = y;
        for (int i = 0; i < n; i++) r[i + 1] = sel(x, i);
        return r;
    }
    public static Object apndr(Object x, Object y) { return cat(x, new Object[] { y }); }
    public static Object cat(Object x, Object y) {
        int n = len(x), m = len(y);
        if (m == 0) return x;
        if (n == 0) return y;
        if (n + m <= 8) {
            Object[] r = new Object[n + m];
            for (int i = 0; i < n; i++) r[i] = sel(x, i);
            for (int i = 0; i < m; i++) r[n + i] = sel(y, i);
            return r;
        }
        Seq s = x instanceof Seq q ? q.flat() : new Seq((Object[]) x, 0, n, new int[] { n });
        Object[] b = s.b;
        int o = s.o;
        int[] used = s.used;
        if (o + n != used[0] || used[0] + m > b.length) {
            b = Arrays.copyOfRange(s.b, o, o + Math.max(n + m, n * 2));
            Arrays.fill(b, n, b.length, null);
            o = 0; used = new int[] { n };
        }
        for (int i = 0; i < m; i++) b[o + n + i] = sel(y, i);
        used[0] = o + n + m;
        return new Seq(b, o, n + m, used);
    }
    public static Object extract(Object x, long i, long j) {
        int n = len(x), k = (int) Math.min(j, n);
        if (i >= k) return NIL;
        if (i == 0 && k == n) return x;
        if (x instanceof Object[] a) return Arrays.copyOfRange(a, (int) i, k);
        Seq s = ((Seq) x).flat();
        return new Seq(s.b, s.o + (int) i, k - (int) i, s.used);
    }
    public static Object set(Object x, long i, Object y) {
        if (i >= len(x)) return x;
        Object[] b = items(x).clone();
        b[(int) i] = y;
        return b;
    }
    public static Object reverse(Object x) {
        int n = len(x);
        Object[] r = new Object[n];
        Object[] a = items(x);
        for (int i = 0; i < n; i++) r[i] = a[n - 1 - i];
        return r;
    }
    public static boolean eq(Object x, Object y) {
        if (x == y) return true;
        if (!isSeq(x)) return x.equals(y);
        if (!isSeq(y) || len(x) != len(y)) return false;
        for (int i = 0; i < len(x); i++) if (!eq(sel(x, i), sel(y, i))) return false;
        return true;
    }
    public static boolean is(Object x) { return x == "T" || "T".equals(x); }
    public static Object truth(boolean b) { return b ? "T" : "F"; }

    /* ---- stores of cells: the newest has the map, and each before it says how it differs ---- */

    public static final class Cells {
        LinkedHashMap<Object, Object> m; Object k, x; Cells next;
        Cells(LinkedHashMap<Object, Object> m) { this.m = m; }
        LinkedHashMap<Object, Object> root() {
            if (m != null) return m;
            ArrayDeque<Cells> chain = new ArrayDeque<>();
            Cells s = this;
            for (; s.m == null; s = s.next) chain.push(s);
            LinkedHashMap<Object, Object> m = s.m;
            for (Cells p : chain) {
                Object now = p.x == null ? m.remove(p.k) : m.put(p.k, p.x);
                s.k = p.k; s.x = now; s.next = p; s.m = null;
                p.m = m; p.next = null; p.k = p.x = null; s = p;
            }
            return m;
        }
    }
    public static Object cells(Object none) { return new Cells(new LinkedHashMap<>()); }
    public static Object fetch(Object none, Object s, Object k) { Object x = ((Cells) s).root().get(k); return x == null ? none : x; }
    public static boolean has(Object s, Object k) { return ((Cells) s).root().containsKey(k); }
    public static Object store(Object o, Object k, Object x) {
        Cells s = (Cells) o;
        LinkedHashMap<Object, Object> m = s.root();
        if (m.isEmpty()) { m = new LinkedHashMap<>(); m.put(k, x); return new Cells(m); }
        Cells r = new Cells(m);
        s.k = k; s.x = m.put(k, x); s.next = r; s.m = null;
        return r;
    }
    public static Object remove(Object s, Object k) { LinkedHashMap<Object, Object> m = new LinkedHashMap<>(((Cells) s).root()); m.remove(k); return new Cells(m); }
    public static Object values(Object s) { return ((Cells) s).root().values().toArray(); }

    /* ---- texts: their characters are those of Unicode ---- */

    static boolean wide(String s) { for (int i = 0; i < s.length(); i++) if (Character.isSurrogate(s.charAt(i))) return true; return false; }
    public static long size(Object x) { String s = (String) x; return s.codePointCount(0, s.length()); }
    public static Object codes(Object x) {
        String s = (String) x;
        if (wide(s)) return s.codePoints().mapToObj(c -> (Object) (long) c).toArray();
        Object[] r = new Object[s.length()];
        for (int i = 0; i < r.length; i++) r[i] = (long) s.charAt(i);
        return r;
    }
    public static Object ofcodes(Object x) {
        StringBuilder b = new StringBuilder();
        for (int i = 0, n = len(x); i < n; i++) b.appendCodePoint(((Long) sel(x, i)).intValue());
        return b.toString();
    }
    public static Object sub(Object x, long i, long j) {
        String s = (String) x;
        if (wide(s)) { int n = s.codePointCount(0, s.length()); j = Math.min(j, n); return i >= j ? "" : s.substring(s.offsetByCodePoints(0, (int) i), s.offsetByCodePoints(0, (int) j)); }
        j = Math.min(j, s.length());
        return i >= j ? "" : s.substring((int) i, (int) j);
    }
    public static Object split(Object x, Object sep) {
        String s = (String) x, p = (String) sep;
        List<Object> r = new ArrayList<>();
        int a = 0;
        for (int b; (b = s.indexOf(p, a)) >= 0; a = b + p.length()) r.add(s.substring(a, b));
        r.add(s.substring(a));
        return r.toArray();
    }
    public static Object implode(Object sep, Object x) {
        StringBuilder b = new StringBuilder();
        for (int i = 0, n = len(x); i < n; i++) { if (i > 0) b.append((String) sep); b.append(sel(x, i)); }
        return b.toString();
    }
    public static Object bytes(Object x) {
        byte[] b = ((String) x).getBytes(StandardCharsets.UTF_8);
        Object[] r = new Object[b.length];
        for (int i = 0; i < r.length; i++) r[i] = (long) (b[i] & 255);
        return r;
    }
    public static Object ofbytes(Object x) {
        byte[] b = new byte[len(x)];
        for (int i = 0; i < b.length; i++) b[i] = ((Long) sel(x, i)).byteValue();
        try { return StandardCharsets.UTF_8.newDecoder().decode(ByteBuffer.wrap(b)).toString(); } catch (CharacterCodingException e) { return ""; }
    }
    /** The order of numbers, and of texts by their characters. */
    public static boolean less(Object x, Object y) {
        if (x instanceof Long a) return a < (Long) y;
        String a = (String) x, b = (String) y;
        for (int i = 0; i < a.length() && i < b.length(); i++) {
            char c = a.charAt(i), d = b.charAt(i);
            if (c != d) return Character.isSurrogate(c) == Character.isSurrogate(d) ? c < d : Character.isSurrogate(d);
        }
        return a.length() < b.length();
    }

    /* ---- numbers ---- */

    public static long num(Object x) { return (Long) x; }
    public static Object box(long n) { return n; }
    public static long add(long a, long b) { return a + b; }
    public static long times(long a, long b) { return a * b; }
    public static long monus(long a, long b) { return a > b ? a - b : 0; }
    public static long over(long a, long b) { return b == 0 ? 0 : a / b; }
    public static long mod(long a, long b) { return b == 0 ? a : a % b; }
    public static boolean lt(long a, long b) { return a < b; }
    public static boolean le(long a, long b) { return a <= b; }
    public static boolean same(long a, long b) { return a == b; }
    public static boolean atMost(Object x, Object y) { return !less(y, x); }

    /* ---- application ---- */

    /** What a host registers, or a definition: a function of a number of arguments. */
    public interface Fn { Object of(Object[] v) throws Exception; }
    static final Map<String, Fn> registered = new HashMap<>();
    static final Map<String, Integer> takes = new HashMap<>();
    static void register(String name, int n, Fn f) { registered.put(name, f); takes.put(name, n); }
    public static Object call(String name, Object[] v) {
        try { return registered.get(name).of(v); }
        catch (RuntimeException e) { throw e; }
        catch (Exception e) { throw new RuntimeException(e); }
    }

    /** f:x, for a function that is an object: a definition or a primitive by its name, a selector, or one that waits for
     *  the rest of its arguments. */
    public static Object apply(Object f, Object x) {
        try {
            if (f instanceof String s) { Object[] v = items(x); return Code.function(s, v.length).of(v); }
            if (f instanceof Long n) return sel(x, n.intValue() - 1);
            Object[] o = items(f), v = items(x), all = Arrays.copyOf(o, o.length + v.length);
            if (!"pap".equals(o[0])) throw new IllegalStateException("no function: " + show(f));
            System.arraycopy(v, 0, all, o.length, v.length);
            return Code.function((String) o[1], all.length - 2).of(Arrays.copyOfRange(all, 2, all.length));
        }
        catch (RuntimeException e) { throw e; }
        catch (Exception e) { throw new RuntimeException(e); }
    }

    static String show(Object x) {
        if (x instanceof Long) return "N(" + x + ")";
        if (!isSeq(x)) return "A(\"" + x + "\")";
        StringJoiner j = new StringJoiner(",", "S(", ")");
        for (Object y : items(x)) j.add(show(y));
        return j.toString();
    }
}
