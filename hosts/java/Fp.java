import java.util.*;
import java.util.function.*;

/**
 * AREST's evaluator in Java (Backus 1978, sections 11, 13 and 14). The shared file is calls of the functions A, N, K, S,
 * PHI and DEF below, so it runs here as it stands. An atom is a String, or a Long where it is a numeral; truth is the atoms
 * "T" and "F"; a sequence is an Object[], or a Seq where it grows or is taken apart; a store of cells is a Cells.
 */
class Fp {
    /* ---- the shared file ---- */

    static final Map<String, Object> defs = new HashMap<>();
    static final Object[] NIL = {};
    static Object A(String s) { return s; }
    static Object N(long n) { return n; }
    static Object S(Object... v) { return v; }
    static Object PHI() { return NIL; }
    static Object K(Object x) { return new Object[] { "CONST", x }; }
    static void DEF(String name, Object x) { defs.put(name, x); }

    /** The object that the same calls give in a text: what an app is compiled to is there only once the program runs. */
    static final class Reader {
        final String t; int i;
        Reader(String t) { this.t = t; }
        Object object() {
            char f = t.charAt(i++);
            if (f == 'P') { i += 4; return PHI(); }
            i++;
            Object r;
            switch (f) {
                case 'A' -> {
                    StringBuilder b = new StringBuilder();
                    for (i++; t.charAt(i) != '"'; i++) {
                        char c = t.charAt(i);
                        if (c == '\\') { c = t.charAt(++i); c = c == 'n' ? '\n' : c == 'r' ? '\r' : c == 't' ? '\t' : c; }
                        b.append(c);
                    }
                    i++;
                    r = A(b.toString());
                }
                case 'N' -> { int a = i; while (Character.isDigit(t.charAt(i))) i++; r = N(Long.parseLong(t.substring(a, i))); }
                case 'K' -> r = K(object());
                case 'S' -> { List<Object> v = new ArrayList<>(); while (t.charAt(i) != ')') { v.add(object()); if (t.charAt(i) == ',') i++; } r = S(v.toArray()); }
                default -> throw new IllegalStateException("no object");
            }
            i++;
            return r;
        }
    }

    /* ---- sequences ---- */

    /** n members of b from o on, b being filled up to used[0]; or h before t. */
    static final class Seq {
        Object[] b; int o, n; int[] used; Object h, t;
        Seq(Object[] b, int o, int n, int[] used) { this.b = b; this.o = o; this.n = n; this.used = used; }
        Seq(Object h, Object t, int n) { this.h = h; this.t = t; this.n = n; }
    }
    static Seq flat(Object x) {
        if (x instanceof Object[] a) return new Seq(a, 0, a.length, new int[] { a.length });
        if (x instanceof Cells c) return flat(c.root().entrySet().stream().map(e -> (Object) new Object[] { "CELL", e.getKey(), e.getValue() }).toArray());
        Seq s = (Seq) x;
        if (s.b == null) {
            Object[] c = new Object[s.n];
            int i = 0;
            for (; x instanceof Seq q && q.b == null; x = q.t) c[i++] = q.h;
            for (Object y : items(x)) c[i++] = y;
            s.b = c; s.used = new int[] { s.n }; s.h = s.t = null;
        }
        return s;
    }
    static Object[] items(Object x) {
        if (x instanceof Object[] a) return a;
        Seq s = flat(x);
        return s.o == 0 && s.n == s.b.length ? s.b : Arrays.copyOfRange(s.b, s.o, s.o + s.n);
    }
    static boolean isSeq(Object x) { return x instanceof Object[] || x instanceof Seq || x instanceof Cells; }
    static int len(Object x) { return x instanceof Object[] a ? a.length : x instanceof Seq s ? s.n : root(x).size(); }
    static Object at(Object none, Object x, long i) {
        if (x instanceof Object[] a) return i < a.length ? a[(int) i] : none;
        if (i == 0 && x instanceof Seq s && s.b == null) return s.h;
        Seq s = flat(x);
        return i < s.n ? s.b[s.o + (int) i] : none;
    }
    static Object part(Object x, int i) { return at(NIL, x, i); }
    static Object tl(Object x) {
        if (x instanceof Object[] a && a.length <= 8) return Arrays.copyOfRange(a, 1, a.length);
        if (x instanceof Seq s && s.b == null) return s.t;
        Seq s = flat(x);
        return new Seq(s.b, s.o + 1, s.n - 1, s.used);
    }
    static Object apndl(Object y, Object x) {
        int n = len(x);
        if (n > 8) return new Seq(y, x, n + 1);
        Object[] r = new Object[n + 1];
        r[0] = y;
        for (int i = 0; i < n; i++) r[i + 1] = part(x, i);
        return r;
    }
    static Object cat(Object x, Object y) {
        int n = len(x), m = len(y);
        if (m == 0) return x;
        if (n == 0) return y;
        if (n + m <= 8) {
            Object[] r = new Object[n + m];
            for (int i = 0; i < n; i++) r[i] = part(x, i);
            for (int i = 0; i < m; i++) r[n + i] = part(y, i);
            return r;
        }
        Seq s = flat(x);
        Object[] b = s.b;
        int o = s.o;
        int[] used = s.used;
        if (o + n != used[0] || used[0] + m > b.length) {
            b = Arrays.copyOfRange(s.b, o, o + Math.max(n + m, n * 2));
            Arrays.fill(b, n, b.length, null);
            o = 0; used = new int[] { n };
        }
        for (int i = 0; i < m; i++) b[o + n + i] = part(y, i);
        used[0] = o + n + m;
        return new Seq(b, o, n + m, used);
    }
    static Object extract(Object x, long i, long j) {
        int k = (int) Math.min(j, len(x));
        if (i >= k) return NIL;
        if (x instanceof Object[] a) return Arrays.copyOfRange(a, (int) i, k);
        Seq s = flat(x);
        return new Seq(s.b, s.o + (int) i, k - (int) i, s.used);
    }
    static Object set(Object x, long i, Object y) {
        if (i >= len(x)) return x;
        Object[] b = items(x).clone();
        b[(int) i] = y;
        return b;
    }
    static Object reverse(Object x) { Object[] r = items(x).clone(); Collections.reverse(Arrays.asList(r)); return r; }
    static boolean eq(Object x, Object y) {
        if (x == y) return true;
        if (!isSeq(x) || !isSeq(y)) return !isSeq(x) && !isSeq(y) && (x.getClass() == y.getClass() ? x.equals(y) : str(x).equals(str(y)));
        if (len(x) != len(y)) return false;
        for (int i = 0; i < len(x); i++) if (!eq(part(x, i), part(y, i))) return false;
        return true;
    }

    /* ---- stores of cells: the newest has the map, and each before it says how it differs, so a change costs the same
       however many cells there are ---- */

    static final class Cells {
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
    static LinkedHashMap<Object, Object> root(Object s) {
        if (s instanceof Cells c) return c.root();
        var m = new LinkedHashMap<Object, Object>();
        for (Object c : items(s)) m.putIfAbsent(key(part(c, 1)), part(c, 2));
        return m;
    }
    static Object key(Object k) { return k instanceof String s && !s.isEmpty() && s.length() < 16 && s.charAt(0) <= '9' && s.matches("0|[1-9][0-9]*") ? (Object) Long.parseLong(s) : k; }
    static Object fetch(Object none, Object s, Object k) { Object x = root(s).get(key(k)); return x == null ? none : x; }
    static Object store(Object o, Object k, Object x) {
        var m = root(o);
        k = key(k);
        Cells r = new Cells(m);
        Object was = m.put(k, x);
        if (o instanceof Cells s) { s.k = k; s.x = was; s.next = r; s.m = null; }
        return r;
    }

    /* ---- atoms: the characters of a text are those of Unicode ---- */

    static long num(Object x) { return x instanceof Long n ? n : Long.parseLong((String) x); }
    static String str(Object x) { return x instanceof String s ? s : x.toString(); }
    static String truth(boolean b) { return b ? "T" : "F"; }
    static boolean wide(String s) { for (int i = 0; i < s.length(); i++) if (Character.isSurrogate(s.charAt(i))) return true; return false; }
    static Object[] codes(Object x) { return str(x).codePoints().mapToObj(c -> (Object) (long) c).toArray(); }
    static Object text(Object sep, Object x) {
        StringBuilder b = new StringBuilder();
        for (int i = 0, n = len(x); i < n; i++) { if (i > 0) b.append(sep); b.append(part(x, i)); }
        return b.toString();
    }
    static Object ofcodes(Object x) { StringBuilder b = new StringBuilder(); for (Object c : items(x)) b.appendCodePoint((int) num(c)); return b.toString(); }
    static Object sub(Object x, long i, long j) {
        String s = str(x);
        if (wide(s)) { int[] c = s.codePoints().toArray(); j = Math.min(j, c.length); return i >= j ? "" : new String(c, (int) i, (int) (j - i)); }
        j = Math.min(j, s.length());
        return i >= j ? "" : s.substring((int) i, (int) j);
    }
    static Object split(Object x, Object sep) {
        String s = str(x), p = str(sep);
        List<Object> r = new ArrayList<>();
        int a = 0;
        for (int b; (b = s.indexOf(p, a)) >= 0; a = b + p.length()) r.add(s.substring(a, b));
        r.add(s.substring(a));
        return r.toArray();
    }
    static boolean less(Object x, Object y) {
        String a = str(x), b = str(y);
        for (int i = 0; i < a.length() && i < b.length(); i++) {
            char c = a.charAt(i), d = b.charAt(i);
            if (c != d) return Character.isSurrogate(c) == Character.isSurrogate(d) ? c < d : Character.isSurrogate(d);
        }
        return a.length() < b.length();
    }

    /* ---- the primitives: what is given, and the functions of its own that this host has for definitions of the file ---- */

    interface F { Object of(Object x); }
    interface F2 { Object of(Object x, Object y); }
    interface F3 { Object of(Object x, Object y, Object z); }
    static final Map<String, F> primitives = new HashMap<>();
    static void one(String n, F f) { primitives.put(n, f); }
    static void two(String n, F2 f) { one(n, x -> f.of(part(x, 0), part(x, 1))); }
    static void three(String n, F3 f) { one(n, x -> f.of(part(x, 0), part(x, 1), part(x, 2))); }
    static {
        one("id", x -> x); one("tl", Fp::tl); one("null", x -> truth(isSeq(x) && len(x) == 0)); one("atom", x -> truth(!isSeq(x) || len(x) == 0));
        two("apndl", Fp::apndl); two("eq", (x, y) -> truth(eq(x, y))); two("apply", Fp::apply);
        one("chars", x -> str(x).codePoints().mapToObj(c -> (Object) Character.toString(c)).toArray()); one("text", x -> text("", x));
        one("code", c -> (long) str(c).codePointAt(0)); one("char", n -> Character.toString((int) num(n)));

        one("length", x -> (long) len(x)); one("not", x -> "T".equals(x) ? "F" : "T"); one("reverse", Fp::reverse); two("apndr", (x, y) -> cat(x, new Object[] { y })); two("cat", Fp::cat);
        three("at", (none, x, i) -> at(none, x, num(i))); three("extract", (x, i, j) -> extract(x, num(i), num(j))); three("set", (x, i, y) -> set(x, num(i), y));
        two("+", (x, y) -> num(x) + num(y)); two("*", (x, y) -> num(x) * num(y)); two("monus", (x, y) -> Math.max(num(x) - num(y), 0));
        two("/", (x, y) -> num(y) == 0 ? 0 : num(x) / num(y)); two("mod", (x, y) -> num(y) == 0 ? num(x) : num(x) % num(y)); two("lt", (x, y) -> truth(num(x) < num(y)));
        one("size", x -> { String s = str(x); return (long) s.codePointCount(0, s.length()); }); one("codes", Fp::codes); one("ofcodes", Fp::ofcodes); two("implode", Fp::text);
        three("sub", (x, i, j) -> sub(x, num(i), num(j))); two("split", Fp::split); two("less", (x, y) -> truth(less(x, y)));
        three("fetch", Fp::fetch); two("has", (s, k) -> truth(root(s).containsKey(key(k)))); three("store", Fp::store); one("values", x -> root(x).values().toArray());
    }

    /* ---- the forms, as functions of functions ---- */

    // What a definition ends in is applied after it and not within it, so a loop of definitions needs no stack.
    static final Object LAST = new Object();
    static F next; static Object operand;
    static Object whole(Object r) { while (r == LAST) r = next.of(operand); return r; }
    interface Form { F of(Object[] o, boolean last); }
    static final Map<String, Form> forms = new HashMap<>();
    static F[] all(Object[] o, int from) { return Arrays.stream(o, from, o.length).map(f -> rho(f, false)).toArray(F[]::new); }
    static {
        forms.put("CONST", (o, last) -> { Object k = o[1]; return x -> k; });
        forms.put("COMP", (o, last) -> {
            F f = o.length > 1 ? rho(o[1], last) : x -> x;
            F[] gs = o.length > 2 ? all(o, 2) : new F[0];
            if (gs.length == 1) { F g = gs[0]; return x -> f.of(g.of(x)); }
            return x -> { for (int i = gs.length; i-- > 0; ) x = gs[i].of(x); return f.of(x); };
        });
        forms.put("CONS", (o, last) -> {
            F[] fs = all(o, 1);
            if (fs.length == 1) { F f = fs[0]; return x -> new Object[] { f.of(x) }; }
            if (fs.length == 2) { F f = fs[0], g = fs[1]; return x -> new Object[] { f.of(x), g.of(x) }; }
            return x -> { Object[] r = new Object[fs.length]; for (int i = 0; i < r.length; i++) r[i] = fs[i].of(x); return r; };
        });
        forms.put("COND", (o, last) -> { F p = rho(o[1], false), f = rho(o[2], last), g = rho(o[3], last); return x -> "T".equals(p.of(x)) ? f.of(x) : g.of(x); });
        // these two are defined in the file, as `= let` and `= pap`
        forms.put("let", (o, last) -> { F e = rho(o[1], false), f = rho(o[2], last); return x -> f.of(new Seq(e.of(x), x, len(x) + 1)); });
        forms.put("pap", (o, last) -> { F f = rho(o[1], false); Object[] v = Arrays.copyOfRange(o, 2, o.length); return x -> f.of(cat(v, x)); });
    }
    /** A definition, made when it is first applied: `of` as another ends in it, `whole` as it is applied. */
    static final class Def implements F {
        F f; final F start, whole;
        Def(Object o) { start = x -> { if (f == null) f = rho(o, true); return f.of(x); }; whole = x -> whole(start.of(x)); }
        public Object of(Object x) { next = start; operand = x; return LAST; }
    }
    static final Map<String, Def> functions = new HashMap<>();
    /** The function that an object stands for (13.3.2), and with `last` one that may leave what it ends in to be applied. */
    static F rho(Object o, boolean last) {
        if (o instanceof Long n) {
            int i = n.intValue() - 1;
            return x -> {
                int j = i;
                for (; x instanceof Seq s && s.b == null; x = s.t) if (j-- == 0) return s.h;
                return part(x, j);
            };
        }
        if (o instanceof String n) {
            F f = primitives.get(n);
            if (f != null) return f;
            Def d = functions.get(n);
            if (d == null) {
                Object b = defs.getOrDefault(n, defs.get("= " + n));
                if (b == null) throw new IllegalStateException("nothing is defined as " + n);
                functions.put(n, d = new Def(b));
            }
            return last ? d : d.whole;
        }
        Object[] v = items(o);
        Form form = v[0] instanceof String s ? forms.get(s) : null;
        if (form != null) return form.of(v, last);
        F f = rho(v[0], last);
        return x -> f.of(new Object[] { o, x });
    }
    static Object apply(Object f, Object x) { return rho(f, false).of(x); }
}
