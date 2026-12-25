import java.io.*;
import java.util.*;

/**
 * A definition made a method of the Java machine. Its forms are applied to where its arguments are, in place of what they
 * are, and what comes of that is the method: `COMP` puts one after the other, `CONS` keeps the parts apart, a selector takes
 * its part, and only what a primitive has to do is left to be done.
 */
public final class Code {
    /* ---- what stands for a value ---- */

    /** A variable that holds an object, a number or a truth; a constant; or a sequence of such. */
    record Val(char kind, int slot, Object k, Val[] s) { }
    static Val constant(Object k) {
        if (k instanceof Object[] a && a.length == 0) return seq(new Val[0]);
        return new Val('k', 0, k, null);
    }
    static Val seq(Val... s) { return new Val('s', 0, null, s); }
    static boolean number(Val v) { return v.kind == 'n' || v.kind == 'k' && v.k instanceof Long; }
    static boolean truth(Val v) { return v.kind == 'b' || v.kind == 'k' && ("T".equals(v.k) || "F".equals(v.k)); }

    /** The primitives: the method, what it takes and what it gives (o an object, n a number, b a truth). */
    static final Map<String, String[]> PRIM = new HashMap<>();
    static {
        String[] all = { "length length o n", "null empty o b", "atom atom o b", "tl tl o o", "reverse reverse o o", "size size o n", "codes codes o o", "ofcodes ofcodes o o",
            "bytes bytes o o", "ofbytes ofbytes o o", "cells cells o o", "values values o o", "+ add nn n", "* times nn n", "monus monus nn n", "/ over nn n",
            "mod mod nn n", "eq eq oo b", "lt less oo b", "le atMost oo b", "apndl apndl oo o", "apndr apndr oo o", "cat cat oo o", "at at oon o",
            "extract extract onn o", "set set ono o", "implode implode oo o", "sub sub onn o", "split split oo o", "fetch fetch ooo o", "has has oo b",
            "store store ooo o", "remove remove oo o", "apply apply oo o" };
        for (String s : all) { String[] p = s.split(" "); PRIM.put(p[0], new String[] { p[1], p[2], p[3] }); }
    }

    /* ---- the instructions ---- */

    static final class Buf {
        byte[] b = new byte[256]; int n;
        List<int[]> jumps = new ArrayList<>(); // where a jump stands, and the label it goes to
        void u1(int x) { if (n == b.length) b = Arrays.copyOf(b, n * 2); b[n++] = (byte) x; }
        void u2(int x) { u1(x >> 8); u1(x); }
        void add(Buf o) { for (int[] j : o.jumps) jumps.add(new int[] { j[0] + n, j[1] }); if (n + o.n > b.length) b = Arrays.copyOf(b, (n + o.n) * 2); System.arraycopy(o.b, 0, b, n, o.n); n += o.n; }
    }

    final String name; final int arity; final String self;
    final ByteArrayOutputStream pool = new ByteArrayOutputStream(); int pooled = 1;
    final Map<Object, Integer> entries = new HashMap<>();
    final List<Object> constants = new ArrayList<>();
    final Map<String, int[]> parts = new LinkedHashMap<>(); // the definition and its parts: label, then where the arguments are
    final List<Integer> labels = new ArrayList<>();
    int locals, stack, deepest;
    Buf out = new Buf();

    Code(String name, int arity, String self) { this.name = name; this.arity = arity; this.self = self; }

    int entry(String key, byte[] bytes) { return entries.computeIfAbsent(key, k -> { pool.writeBytes(bytes); return pooled++; }); }
    static byte[] bytes(int... v) { byte[] r = new byte[v.length]; for (int i = 0; i < r.length; i++) r[i] = (byte) v[i]; return r; }
    int utf(String s) {
        ByteArrayOutputStream o = new ByteArrayOutputStream();
        try { new DataOutputStream(o).writeUTF(s); } catch (IOException e) { throw new UncheckedIOException(e); }
        byte[] t = new byte[o.size() + 1];
        t[0] = 1;
        System.arraycopy(o.toByteArray(), 0, t, 1, o.size());
        return entry("u" + s, t);
    }
    int type(String s) { int u = utf(s); return entry("c" + s, bytes(7, u >> 8, u)); }
    int string(String s) { int u = utf(s); return entry("s" + s, bytes(8, u >> 8, u)); }
    int member(int tag, String c, String n, String d) {
        int k = type(c), a = utf(n), b = utf(d), nt = entry("t" + n + " " + d, bytes(12, a >> 8, a, b >> 8, b));
        return entry("m" + c + " " + n + " " + d, bytes(tag, k >> 8, k, nt >> 8, nt));
    }
    int longEntry(long v) {
        Integer at = entries.get(v);
        if (at != null) return at;
        ByteArrayOutputStream o = new ByteArrayOutputStream();
        try { new DataOutputStream(o).writeLong(v); } catch (IOException e) { throw new UncheckedIOException(e); }
        pool.write(5); pool.writeBytes(o.toByteArray());
        entries.put(v, pooled);
        pooled += 2;
        return pooled - 2;
    }

    void grow(int d) { stack += d; deepest = Math.max(deepest, stack); }
    void op(int x) { out.u1(x); }
    void op2(int x, int v) { out.u1(x); out.u2(v); }
    void slot(int x, int s) { if (s > 255) { out.u1(196); out.u1(x); out.u2(s); } else { out.u1(x); out.u1(s); } }
    void integer(int v) { if (v >= -1 && v <= 5) op(3 + v); else if (v < 128) { op(16); out.u1(v); } else op2(17, v); grow(1); }
    static String letter(char k) { return k == 'n' ? "J" : k == 'b' ? "Z" : "Ljava/lang/Object;"; }
    void invoke(String method, String takes, char gives) {
        StringBuilder d = new StringBuilder("(");
        int in = 0;
        for (char c : takes.toCharArray()) { d.append(letter(c)); in += c == 'n' ? 2 : 1; }
        op2(184, member(10, "Fp", method, d + ")" + letter(gives)));
        grow((gives == 'n' ? 2 : 1) - in);
    }
    void jump(int x, int label) { out.jumps.add(new int[] { out.n, label }); op2(x, 0); }
    int label() { labels.add(-1); return labels.size() - 1; }

    /** Puts a value on the stack as a kind. */
    void push(Val v, char kind) {
        switch (v.kind) {
            case 'o' -> { slot(25, v.slot); grow(1); if (kind == 'n') invoke("num", "o", 'n'); else if (kind == 'b') invoke("is", "o", 'b'); }
            case 'n' -> { slot(22, v.slot); grow(2); if (kind == 'o') invoke("box", "n", 'o'); }
            case 'b' -> { slot(21, v.slot); grow(1); if (kind == 'o') invoke("truth", "b", 'o'); }
            case 'k' -> {
                if (kind == 'n') { long n = (Long) v.k; if (n == 0 || n == 1) op((int) (9 + n)); else op2(20, longEntry(n)); grow(2); }
                else if (kind == 'b') integer("T".equals(v.k) ? 1 : 0);
                else if (v.k instanceof String s && s.length() < 20000) { int e = string(s); if (e < 256) { op(18); out.u1(e); } else op2(19, e); grow(1); }
                else { constants.add(v.k); op2(178, member(9, self, "k", "[Ljava/lang/Object;")); grow(1); integer(constants.size() - 1); op(50); grow(-1); }
            }
            default -> {
                integer(v.s.length); op2(189, type("java/lang/Object"));
                for (int i = 0; i < v.s.length; i++) { op(89); grow(1); integer(i); push(v.s[i], 'o'); op(83); grow(-3); }
            }
        }
    }
    /** Takes what is on the stack into a variable of its own. */
    Val hold(char kind) { int s = locals; locals += kind == 'n' ? 2 : 1; keep(kind, s); return new Val(kind, s, null, null); }
    void keep(char kind, int s) { slot(kind == 'n' ? 55 : kind == 'b' ? 54 : 58, s); grow(kind == 'n' ? -2 : -1); }

    /* ---- the forms ---- */

    Val part(Val v, int i) {
        if (v.kind == 's') return i < v.s.length ? v.s[i] : seq();
        if (v.kind == 'k' && v.k instanceof Object[] a) return i < a.length ? constant(a[i]) : seq();
        if (v.kind != 'o') return seq();
        push(v, 'o'); integer(i);
        op2(184, member(10, "Fp", "sel", "(Ljava/lang/Object;I)Ljava/lang/Object;")); grow(-1);
        return hold('o');
    }
    Val[] operands(Val x, int n) { if (x.kind == 's') return x.s; Val[] v = new Val[n]; for (int i = 0; i < n; i++) v[i] = part(x, i); return v; }
    static Val[] with(Val[] a, Val... b) { Val[] r = Arrays.copyOf(a, a.length + b.length); System.arraycopy(b, 0, r, a.length, b.length); return r; }

    Val prim(String o, Val[] v) {
        // what is known of a sequence is not left to be done
        switch (o) {
            case "length": if (v[0].kind == 's') return constant((long) v[0].s.length); break;
            case "null": if (v[0].kind == 's') return constant(v[0].s.length == 0 ? "T" : "F"); break;
            case "tl": if (v[0].kind == 's') return seq(Arrays.copyOfRange(v[0].s, 1, v[0].s.length)); break;
            case "apndl": if (v[1].kind == 's') return seq(with(new Val[] { v[0] }, v[1].s)); break;
            case "apndr": if (v[0].kind == 's') return seq(with(v[0].s, v[1])); break;
            case "cat": if (v[0].kind == 's' && v[1].kind == 's') return seq(with(v[0].s, v[1].s)); break;
            case "not": push(v[0], 'b'); op(4); grow(1); op(130); grow(-1); return hold('b');
        }
        String[] p = PRIM.get(o);
        String method = p[0], takes = p[1];
        boolean n = v.length == 2 && (number(v[0]) || number(v[1]));
        if (n && o.equals("eq")) { method = "same"; takes = "nn"; }
        if (n && (o.equals("lt") || o.equals("le"))) { method = o; takes = "nn"; }
        for (int i = 0; i < takes.length(); i++) push(v[i], takes.charAt(i));
        invoke(method, takes, p[2].charAt(0));
        return hold(p[2].charAt(0));
    }

    void call(String o, Val[] v) {
        StringBuilder d = new StringBuilder("(");
        for (Val a : v) { push(a, 'o'); d.append("Ljava/lang/Object;"); }
        op2(184, member(10, className(o, v.length), "f", d + ")Ljava/lang/Object;"));
        grow(1 - v.length);
    }

    Val gen(Object o, Val x) {
        if (o instanceof Long n) return part(x, n.intValue() - 1);
        if (o instanceof String s) {
            if (s.equals("id")) return x;
            if (s.equals("not")) return prim(s, new Val[] { x });
            String[] p = PRIM.get(s);
            if (p != null) return prim(s, p[1].length() == 1 ? new Val[] { x } : operands(x, p[1].length()));
            Integer n = Fp.takes.get(s);
            if (n != null) {
                push(constant(s), 'o');
                push(seq(n == 1 ? new Val[] { x } : operands(x, n)), 'o');
                op2(184, member(10, "Fp", "call", "(Ljava/lang/String;[Ljava/lang/Object;)Ljava/lang/Object;")); grow(-1);
                return hold('o');
            }
            if (!Fp.defs.containsKey(s)) throw new IllegalStateException("nothing is defined as " + s + ", in " + name);
            if (x.kind != 's') throw new IllegalStateException(s + " is applied to what is not known to be a sequence, in " + name);
            if (x.s.length == 0) return value(s);
            call(s, x.s);
            return hold('o');
        }
        Object[] f = (Object[]) o;
        switch ((String) f[0]) {
            case "CONST": return constant(f[1]);
            case "COMP": for (int i = f.length - 1; i > 0; i--) x = gen(f[i], x); return x;
            case "CONS": { Val[] v = new Val[f.length - 1]; for (int i = 0; i < v.length; i++) v[i] = gen(f[i + 1], x); return seq(v); }
            case "let": { Val v = gen(f[1], x); return gen(f[2], seq(with(new Val[] { v }, x.s))); }
            case "COND": {
                Val c = gen(f[1], x);
                if (c.kind == 'k') return gen("T".equals(c.k) ? f[2] : f[3], x);
                Buf whole = out, a = new Buf(), b = new Buf();
                int no = label(), end = label();
                out = a; Val y = gen(f[2], x);
                out = b; Val z = gen(f[3], x);
                Val r = joined(a, b, y, z);
                out = a; jump(167, end);
                out = whole; push(c, 'b'); jump(153, no); grow(-1);
                out.add(a); mark(no); out.add(b); mark(end);
                return r;
            }
        }
        throw new IllegalStateException("no form " + Fp.show(o));
    }
    // a label's place is one in the text it stands in, which may yet be put into another
    void mark(int label) { out.jumps.add(new int[] { out.n, -1 - label }); }

    /** One variable for what two ways give, or one for each part where both give as many. */
    Val joined(Buf a, Buf b, Val y, Val z) {
        if (y.kind == 's' && z.kind == 's' && y.s.length == z.s.length) {
            Val[] v = new Val[y.s.length];
            for (int i = 0; i < v.length; i++) v[i] = joined(a, b, y.s[i], z.s[i]);
            return seq(v);
        }
        char kind = truth(y) && truth(z) ? 'b' : number(y) && number(z) ? 'n' : 'o';
        out = a; push(y, kind); Val r = hold(kind);
        out = b; push(z, kind); keep(kind, r.slot);
        return r;
    }

    Val value(String s) {
        push(constant(s), 'o');
        op2(184, member(10, "Code", "once", "(Ljava/lang/String;)Ljava/lang/Object;"));
        return hold('o');
    }
    static final Map<String, Object> kept = new HashMap<>();
    /** What takes no arguments is a value, found once. */
    public static Object once(String s) throws Exception {
        Object v = kept.get(s);
        if (v == null) kept.put(s, v = function(s, 0).of(Fp.NIL));
        return v;
    }

    /** What comes last. A definition there that is this one or a part of it is gone on with in place, so a loop of
     *  definitions needs no stack. */
    void last(Object o, Val x) {
        if (o instanceof String s && x.kind == 's' && Fp.defs.containsKey(s) && (s.equals(name) && x.s.length == arity || s.startsWith(name + "/"))) {
            int[] at = parts.get(s);
            if (at == null) { at = new int[] { label(), locals, x.s.length }; locals += x.s.length; parts.put(s, at); }
            List<Integer> moved = new ArrayList<>();
            for (int i = 0; i < x.s.length; i++) {
                Val v = x.s[i];
                if (v.kind == 'o' && v.slot == at[1] + i) continue;
                push(v, 'o'); moved.add(at[1] + i);
            }
            for (int i = moved.size() - 1; i >= 0; i--) keep('o', moved.get(i));
            jump(167, at[0]);
            return;
        }
        if (o instanceof Object[] f) switch ((String) f[0]) {
            case "COMP": for (int i = f.length - 1; i > 1; i--) x = gen(f[i], x); last(f[1], x); return;
            case "let": { Val v = gen(f[1], x); last(f[2], seq(with(new Val[] { v }, x.s))); return; }
            case "COND": {
                Val c = gen(f[1], x);
                if (c.kind == 'k') { last("T".equals(c.k) ? f[2] : f[3], x); return; }
                int no = label();
                push(c, 'b'); jump(153, no); grow(-1);
                last(f[2], x);
                mark(no);
                last(f[3], x);
                return;
            }
        }
        push(gen(o, x), 'o'); op(176); grow(-1);
    }

    /* ---- the class ---- */

    byte[] made() {
        parts.put(name, new int[] { label(), 0, arity });
        locals = arity;
        List<String> todo = new ArrayList<>(List.of(name));
        for (int i = 0; i < todo.size(); i++) {
            int[] at = parts.get(todo.get(i));
            mark(at[0]);
            Val[] v = new Val[at[2]];
            for (int j = 0; j < v.length; j++) v[j] = new Val('o', at[1] + j, null, null);
            Object body = Fp.defs.get(todo.get(i));
            // a primitive's function is one that applies it
            last(body == null ? name : body, body == null && v.length == 1 ? v[0] : seq(v));
            for (String s : parts.keySet()) if (!todo.contains(s)) todo.add(s);
        }
        int[] places = new int[labels.size()];
        for (int[] j : out.jumps) if (j[1] < 0) places[-1 - j[1]] = j[0];
        for (int[] j : out.jumps) if (j[1] >= 0) {
            int d = places[j[1]] - j[0];
            if (d != (short) d) throw new IllegalStateException(name + " is too long");
            out.b[j[0] + 1] = (byte) (d >> 8); out.b[j[0] + 2] = (byte) d;
        }
        int me = type(self), object = type("java/lang/Object"), fn = type("Fp$Fn"), code = utf("Code"), init = utf("<init>"), nothing = utf("()V"),
            f = utf("f"), fd = utf("(" + "Ljava/lang/Object;".repeat(arity) + ")Ljava/lang/Object;"), of = utf("of"), od = utf("([Ljava/lang/Object;)Ljava/lang/Object;"),
            k = utf("k"), kd = utf("[Ljava/lang/Object;"), up = member(10, "java/lang/Object", "<init>", "()V");
        Buf method = out, all = new Buf();
        out = new Buf();
        for (int i = 0; i < arity; i++) { slot(25, 1); integer(i); op(50); }
        op2(184, member(10, self, "f", "(" + "Ljava/lang/Object;".repeat(arity) + ")Ljava/lang/Object;"));
        op(176);
        Buf spread = out;
        for (int x : new int[] { 0xCAFE, 0xBABE, 0, 49 }) all.u2(x);
        all.u2(pooled);
        for (byte b : pool.toByteArray()) all.u1(b);
        for (int x : new int[] { 0x21, me, object, 1, fn, 1, 9, k, kd, 0, 3 }) all.u2(x);
        Buf start = new Buf();
        start.u1(42); start.u1(183); start.u2(up); start.u1(177);
        method(all, 1, init, nothing, code, 1, 1, start);
        method(all, 9, f, fd, code, deepest + 2, locals, method);
        method(all, 1, of, od, code, arity + 2, 2, spread);
        all.u2(0);
        return Arrays.copyOf(all.b, all.n);
    }
    static void method(Buf all, int access, int name, int type, int code, int stack, int locals, Buf b) {
        for (int x : new int[] { access, name, type, 1, code, 0, b.n + 12, stack, locals, 0, b.n }) all.u2(x);
        for (int i = 0; i < b.n; i++) all.u1(b.b[i]);
        all.u2(0); all.u2(0);
    }

    /* ---- each made when it is first applied ---- */

    static final Map<String, String> names = new HashMap<>();
    static final Map<String, Object[]> wanted = new HashMap<>();
    static final Map<String, Fp.Fn> functions = new HashMap<>();
    static String className(String name, int arity) {
        return names.computeIfAbsent(name + " " + arity, k -> { String c = "D" + names.size(); wanted.put(c, new Object[] { name, arity }); return c; });
    }
    static final ClassLoader loader = new ClassLoader(Code.class.getClassLoader()) {
        @Override protected Class<?> findClass(String c) throws ClassNotFoundException {
            Object[] w = wanted.get(c);
            if (w == null) throw new ClassNotFoundException(c);
            Code code = new Code((String) w[0], (Integer) w[1], c);
            byte[] b = code.made();
            Class<?> r = defineClass(c, b, 0, b.length);
            try { r.getField("k").set(null, code.constants.toArray()); } catch (ReflectiveOperationException e) { throw new IllegalStateException(e); }
            return r;
        }
    };
    static Fp.Fn function(String name, int arity) throws Exception {
        String c = className(name, arity);
        Fp.Fn f = functions.get(c);
        if (f == null) functions.put(c, f = (Fp.Fn) loader.loadClass(c).getConstructor().newInstance());
        return f;
    }
}
