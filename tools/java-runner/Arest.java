import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.function.Function;

// The strict mu of the Java host: the primitives, the combining forms and the application of a definition, as every other
// host has them (tools/js-runner/arest.js, tools/cs-runner/Mu.cs, tools/rust-host/src/lib.rs) and as Lean states them
// (Algebra.Den). A selector on an atom fails, and so do a selection out of range, a comparison of atoms of two kinds and
// a second DEF of a name. Booleans are the atoms "T" and "F". What an app means is lambda: no rule and no name of one
// stands here. Reader reads the DEFs of lambda/base and of an app at runtime.
public class Arest {
    // A runtime registers its own functions among the primitives (AREST, Closure and the Enumerable Boundary), and the mu applies each by its
    // name. A DEF of the same name is applied before it (Backus 13.3.5), and a second registration of a name fails.
    public static void register(String name, java.util.function.Function<Object, Object> impl) {
        if (PRIMS.containsKey(name)) throw new RuntimeException("duplicate registration: " + name);
        PRIMS.put(name, impl);
    }

    public static final Map<String, Object> DEFS = new HashMap<String, Object>();
    public static final List<Object> CELLS = new ArrayList<Object>();

    static String pyStrip(String s, String cs) {
        int a = 0, b = s.length();
        while (a < b && cs.indexOf(s.charAt(a)) >= 0) a++;
        while (b > a && cs.indexOf(s.charAt(b - 1)) >= 0) b--;
        return s.substring(a, b);
    }
    static String pyRstrip(String s, String cs) {
        int b = s.length();
        while (b > 0 && cs.indexOf(s.charAt(b - 1)) >= 0) b--;
        return s.substring(0, b);
    }
    public static Object DEF(String name, Object body) {
        // a duplicate throws by collection semantics; test:one_name is the law
        if (DEFS.containsKey(name)) throw new RuntimeException("duplicate DEF: " + name);
        DEFS.put(name, body);
        CELLS.add(new Object[] { "CELL", name, body });
        return name;
    }

    public static Object A(String s) { return s; }
    // a number is a 64-bit integer
    public static Object N(long n) { return Long.valueOf(n); }
    public static Object K(Object x) { return new Object[] { "CONST", x }; }
    public static Object PHI() { return new Object[0]; }

    // Backus 13.2, rule 4: a sequence of any length
    public static Object S(Object... a) { return a; }

    public static Object[] LAMBDA(Object... xs) { return xs; }

    // ---- the mu ------------------------------------------------------------

    public static boolean deepEq(Object a, Object b) {
        if (a == b) return true;
        if (a instanceof String && b instanceof String) return a.equals(b);
        if (a instanceof Long && b instanceof Long) return a.equals(b);
        if (a instanceof Object[] && b instanceof Object[]) {
            Object[] xa = (Object[]) a, xb = (Object[]) b;
            if (xa.length != xb.length) return false;
            for (int i = 0; i < xa.length; i++) if (!deepEq(xa[i], xb[i])) return false;
            return true;
        }
        return false;
    }

    static String bool(boolean b) { return b ? "T" : "F"; }

    static Object at(Object x, int i) {
        Object[] a = seq(x);
        if (i < 0 || i >= a.length) throw new RuntimeException("index " + i + " out of " + a.length);
        return a[i];
    }

    static Object[] seq(Object x) {
        if (!(x instanceof Object[])) throw new RuntimeException("expected sequence, got atom: " + x);
        return (Object[]) x;
    }

    // two texts in the order of their characters, as the mu orders them and SQLite its rows. A UTF-16 unit of a
    // character past 16 bits is no character, and is below some that are
    static int order(String a, String b) {
        int n = Math.min(a.length(), b.length());
        for (int i = 0; i < n; i++) {
            char c = a.charAt(i), d = b.charAt(i);
            if (c == d) continue;
            boolean past = Character.isSurrogate(c);
            return past == Character.isSurrogate(d) ? c - d : past ? 1 : -1;
        }
        return a.length() - b.length();
    }

    // two numbers as numbers, two texts in the order of their characters, and nothing else: read as the number it spells, a
    // text would be no later than the number and no earlier, and still not equal to it, so there would be no order
    static int cmpAtoms(Object a, Object b) {
        if (a instanceof Long && b instanceof Long) return ((Long) a).compareTo((Long) b);
        if (a instanceof String && b instanceof String) return order((String) a, (String) b);
        throw new RuntimeException("compare across atom kinds: " + a + " vs " + b);
    }

    static final Map<String, Function<Object, Object>> PRIMS = new HashMap<String, Function<Object, Object>>();
    static {
        PRIMS.put("id", x -> x);
        PRIMS.put("tl", x -> { Object[] a = seq(x); Object[] r = new Object[a.length - 1];
            System.arraycopy(a, 1, r, 0, r.length); return r; });
        PRIMS.put("atom", x -> bool(!(x instanceof Object[])));
        PRIMS.put("apndl", x -> { Object[] p = seq(x); Object[] t = seq(p[1]);
            Object[] r = new Object[t.length + 1]; r[0] = p[0]; System.arraycopy(t, 0, r, 1, t.length); return r; });
        PRIMS.put("apndr", x -> { Object[] p = seq(x); Object[] h = seq(p[0]);
            Object[] r = new Object[h.length + 1]; System.arraycopy(h, 0, r, 0, h.length); r[h.length] = p[1]; return r; });
        PRIMS.put("distl", x -> { Object[] p = seq(x); Object[] t = seq(p[1]);
            Object[] r = new Object[t.length];
            for (int i = 0; i < t.length; i++) r[i] = new Object[] { p[0], t[i] }; return r; });
        PRIMS.put("distr", x -> { Object[] p = seq(x); Object[] h = seq(p[0]);
            Object[] r = new Object[h.length];
            for (int i = 0; i < h.length; i++) r[i] = new Object[] { h[i], p[1] }; return r; });
        PRIMS.put("cat", x -> { Object[] p = seq(x); Object[] a = seq(p[0]); Object[] b = seq(p[1]);
            Object[] r = new Object[a.length + b.length];
            System.arraycopy(a, 0, r, 0, a.length); System.arraycopy(b, 0, r, a.length, b.length); return r; });
        PRIMS.put("null", x -> bool(x instanceof Object[] && ((Object[]) x).length == 0));
        PRIMS.put("eq", x -> { Object[] p = seq(x); return bool(deepEq(p[0], p[1])); });
        PRIMS.put("not", x -> bool(!(x instanceof String && x.equals("T"))));
        // the second member is asked first, so what is no pair has no answer
        PRIMS.put("and", x -> { Object[] p = seq(x); return bool("T".equals(p[1]) && "T".equals(p[0])); });
        PRIMS.put("length", x -> Long.valueOf(seq(x).length));
        PRIMS.put("lt", x -> { Object[] p = seq(x); return bool(cmpAtoms(p[0], p[1]) < 0); });
        // reverse and trans: Backus 11.2.3
        PRIMS.put("reverse", x -> { Object[] a = seq(x); Object[] r = new Object[a.length];
            for (int i = 0; i < a.length; i++) r[i] = a[a.length - 1 - i]; return r; });
        PRIMS.put("trans", x -> { Object[] rows = seq(x);
            if (rows.length == 0) return new Object[0];
            int w = seq(rows[0]).length;
            Object[] out = new Object[w];
            for (int c = 0; c < w; c++) {
                Object[] col = new Object[rows.length];
                for (int r = 0; r < rows.length; r++) col[r] = seq(rows[r])[c];
                out[c] = col;
            }
            return out; });
        PRIMS.put("le", x -> { Object[] p = seq(x); return bool(cmpAtoms(p[0], p[1]) <= 0); });
        PRIMS.put("ge", x -> { Object[] p = seq(x); return bool(cmpAtoms(p[0], p[1]) >= 0); });
        PRIMS.put("gt", x -> { Object[] p = seq(x); return bool(cmpAtoms(p[0], p[1]) > 0); });
        // Backus 11.2.3: defined when both are numbers and the result is one, so
        // a result past 64 bits is bottom (it throws), never a wrapped number
        PRIMS.put("+", x -> { Object[] p = seq(x); return Long.valueOf(Math.addExact((Long) p[0], (Long) p[1])); });
        PRIMS.put("-", x -> { Object[] p = seq(x); return Long.valueOf(Math.subtractExact((Long) p[0], (Long) p[1])); });
        PRIMS.put("*", x -> { Object[] p = seq(x); return Long.valueOf(Math.multiplyExact((Long) p[0], (Long) p[1])); });
        PRIMS.put("/", x -> { Object[] p = seq(x); return Long.valueOf(Math.divideExact((Long) p[0], (Long) p[1])); });
        PRIMS.put("apply", x -> { Object[] p = seq(x); return Ev(p[0], p[1]); });
        // lex: the words of a text, each with ten fields as metamodel/resolution.md types them: the word, the word less
        // its punctuation, its base, its ordinal suffix, the word in small letters, the text its quotes hold, whether its
        // base starts with a capital, the hyphen template, whether it is quoted, and which quote it is in. A to Z are made
        // small and no other letter, whatever the host's culture.
        PRIMS.put("lex", x -> {
            String text = (String) x;
            List<int[]> spans = new ArrayList<int[]>();
            java.util.regex.Matcher qm =
                java.util.regex.Pattern.compile("'[^']*'").matcher(text);
            while (qm.find()) spans.add(new int[] { qm.start(), qm.end() });
            List<Object> rows = new ArrayList<Object>();
            java.util.regex.Matcher wm =
                java.util.regex.Pattern.compile("\\S+").matcher(text);
            while (wm.find()) {
                String tok = wm.group();
                int s = wm.start(), e = wm.end(), k = 0;
                for (int i = 0; i < spans.size(); i++)
                    if (s < spans.get(i)[1] && spans.get(i)[0] < e) { k = i + 1; break; }
                String qtext = "";
                if (k > 0) qtext = text.substring(Math.max(s, spans.get(k - 1)[0] + 1),
                                                  Math.min(e, spans.get(k - 1)[1] - 1));
                String nopunct = pyStrip(tok, ".;:,");
                String base = pyRstrip(nopunct, "0123456789");
                // field 8 is the NORMA hyphen template: a one-sided
                // touching hyphen is the bind marker and is consumed, a
                // doubled one escapes to a single literal hyphen.
                String tpl = tok;
                if (tpl.length() > 2 && tpl.endsWith("--")) tpl = tpl.substring(0, tpl.length() - 1);
                else if (tpl.length() > 2 && tpl.startsWith("--")) tpl = tpl.substring(1);
                else if (tpl.length() > 1 && tpl.endsWith("-")) tpl = tpl.substring(0, tpl.length() - 1);
                else if (tpl.length() > 1 && tpl.startsWith("-")) tpl = tpl.substring(1);
                String up = (base.length() > 0 && base.charAt(0) >= 'A'
                             && base.charAt(0) <= 'Z') ? "T" : "F";
                rows.add(new Object[] { tok, nopunct, base,
                    nopunct.substring(base.length()),
                    java.util.regex.Pattern.compile("[A-Z]+").matcher(tok).replaceAll(m -> m.group().toLowerCase(java.util.Locale.ROOT)),
                    qtext, up, tpl, k > 0 ? "T" : "F", Long.valueOf(k) });
            }
            return rows.toArray(); });
        // implode joins atoms, a number as its numeral, the separator as the parts; a sequence among them is bottom
        PRIMS.put("implode", x -> { Object[] p = seq(x); Object[] parts = seq(p[1]);
            if (p[0] instanceof Object[]) throw new RuntimeException("implode on sequence");
            String sep = String.valueOf(p[0]);
            StringBuilder sb = new StringBuilder();
            for (int i = 0; i < parts.length; i++) { if (parts[i] instanceof Object[]) throw new RuntimeException("implode on sequence");
                if (i > 0) sb.append(sep); sb.append(String.valueOf(parts[i])); }
            return sb.toString(); });
        // a text's characters, each an atom, one past 16 bits as the one character it is
        PRIMS.put("chars", x -> { String s = (String) x; Object[] out = new Object[s.codePointCount(0, s.length())];
            for (int i = 0, k = 0; k < out.length; k++) {
                int c = s.codePointAt(i); out[k] = Character.toString(c); i += Character.charCount(c);
            }
            return out; });
        // Backus 11.2.3: the last of <> is bottom
        PRIMS.put("1r", x -> { Object[] a = seq(x); if (a.length == 0) throw new RuntimeException("1r of <>"); return a[a.length - 1]; });
        PRIMS.put("tlr", x -> { Object[] a = seq(x); if (a.length == 0) throw new RuntimeException("tlr of <>");
            Object[] r = new Object[a.length - 1];
            System.arraycopy(a, 0, r, 0, r.length); return r; });
    }

    // an error names the definitions it arose in, innermost first, as it unwinds out of them; the
    // first error's own message and frames are kept as the cause
    static final class Traced extends RuntimeException {
        final RuntimeException first;
        final ArrayList<String> names = new ArrayList<String>();
        Traced(RuntimeException e) { super(null, e, false, false); first = e; }
        void add(String n) { if (names.size() < 24) names.add(n); }
        @Override public String getMessage() { return first.getMessage() + " -- in " + String.join(" < ", names); }
        @Override public String toString() { return first.getClass().getName() + ": " + getMessage(); }
    }

    public static Object Ev(Object f, Object x) {
        if (Profile.ON && f instanceof String) {
            Profile.enter((String) f);
            try { return Ev0(f, x); } finally { Profile.leave(); }
        }
        return Ev0(f, x);
    }

    // INSERT cat over n sequences: cat is associative, so they are joined in one pass (Core.Bridge: insL_cat). Folded, each
    // step copies what is joined already.
    static Object joined(Object[] xs) {
        int n = 0;
        for (Object e : xs) n = Math.addExact(n, seq(e).length);
        Object[] r = new Object[n];
        int at = 0;
        for (Object e : xs) { Object[] a = (Object[]) e; System.arraycopy(a, 0, r, at, a.length); at += a.length; }
        return r;
    }

    // An object of a kind, <MADE, m, o>, does what the function that m makes of o does (lambda/base; Core.Made: Den_made).
    // Neither changes, so the function is made when the object is first applied, and kept in its place.
    static Object ofKind(Object body) {
        Object[] kind = body instanceof Object[] ? (Object[]) body : null;
        return kind != null && kind.length == 3 && "MADE".equals(kind[0]) ? Ev(kind[1], kind[2]) : body;
    }

    static Object Ev0(Object f, Object x) {
        if (f instanceof Long) {
            long n = (Long) f;
            if (!(x instanceof Object[])) throw new RuntimeException("selector " + n + " on atom: " + x);
            Object[] xs = (Object[]) x;
            if (n < 1 || n > xs.length) throw new RuntimeException("selector " + n + " out of range " + xs.length);
            return xs[(int) n - 1];
        }
        if (f instanceof String) {
            String fn = (String) f;
            Object body = DEFS.get(fn);
            if (body instanceof Reader.Later) { body = ofKind(((Reader.Later) body).read()); DEFS.put(fn, body); }
            if (body != null) try {
                return body instanceof Overrides.Override ? ((Overrides.Override) body).apply(x) : Ev(body, x);
            } catch (Traced t) { t.add(fn); throw t; } catch (RuntimeException e) { Traced t = new Traced(e); t.add(fn); throw t; }
            Function<Object, Object> prim = PRIMS.get(f);
            if (prim != null) return prim.apply(x);
            throw new RuntimeException("unresolved atom: " + f);
        }
        Object[] form = seq(f);
        String head = form[0] instanceof String ? (String) form[0] : null;
        // Metacomposition (Backus 13.3.2): a sequence applies its first member to the whole sequence and the operand, so
        // lambda defines a form as it defines any function. The forms below are the ones it leaves to the mu. Construction
        // and the constant it defines, and they are applied here as what those definitions are proved to be (Algebra:
        // Den_cons, Den_const).
        if ("CONS".equals(head)) {
            Object[] out = new Object[form.length - 1];
            for (int i = 0; i < out.length; i++) out[i] = Ev(form[i + 1], x);
            return out;
        }
        if ("CONST".equals(head)) return form[1];
        if (head == null || DEFS.containsKey(head)) return Ev(form[0], new Object[]{ f, x });
        if ("COMP".equals(head)) {
            Object v = x;
            for (int i = form.length - 1; i >= 1; i--) v = Ev(form[i], v);
            return v;
        }
        if ("COND".equals(head)) return "T".equals(Ev(form[1], x)) ? Ev(form[2], x) : Ev(form[3], x);
        if ("ALPHA".equals(head)) {
            Object[] xs = seq(x);
            Object[] out = new Object[xs.length];
            for (int i = 0; i < xs.length; i++) out[i] = Ev(form[1], xs[i]);
            return out;
        }
        if ("INSERT".equals(head)) {
            Object[] xs = seq(x);
            if (xs.length > 2 && "cat".equals(form[1]) && !DEFS.containsKey("cat")) return joined(xs);
            Object acc = xs[xs.length - 1];
            for (int i = xs.length - 2; i >= 0; i--) acc = Ev(form[1], new Object[] { xs[i], acc });
            return acc;
        }
        if ("WHILE".equals(head)) {
            Object v = x;
            while ("T".equals(Ev(form[1], v))) v = Ev(form[2], v);
            return v;
        }
        throw new RuntimeException("unknown form: " + head);
    }
}
