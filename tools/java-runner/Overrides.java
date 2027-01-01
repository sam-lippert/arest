import java.util.ArrayList;
import java.util.Arrays;
import java.util.function.Function;

// The definitions of lambda/base that this host answers itself while it compiles or makes a store, each as its DEF answers
// it. That orders whole populations, and one read or write a few rows, so a host that only serves has none of these.
//
// A registered definition that shadows a compiled one adds no boundary where the two are proved equal (AREST, Closure and
// the Enumerable Boundary). What each DEF answers is proved: rmap:vtext a text no other value has (Core.DedupRuns:
// Den_vtext, DS.vt_inj), rmap:msort the stable sort by the firsts (Core.Dedup: Den_msort), rmap:runs what lies between one
// first and the next that differs from it (Core.RunsCost: k_runs), theta:keyed the condition that finds the rows of a key
// and theta:at_key those rows (Core.KeyedRuns: k_keyedBy, k_at_key), theta:member whether a sequence has a member
// (Core.Bridge: Den_member). The names are those the metamodel calls overridable (resolution.md, checked by
// thin-hosts.py), and AREST_NO_OVERRIDE leaves each to its DEF, so a compile with them is held against one without
// (tests/moves.py). An operand of another shape goes to the DEF, which fails where a primitive does.
final class Overrides {
    static final class Override {
        final String name;
        final Object def;
        final Function<Object, Object> answer;
        Override(String name, Object def, Function<Object, Object> answer) { this.name = name; this.def = def; this.answer = answer; }
        // null where the operand is not one the host answers
        Object apply(Object x) { Object r = answer.apply(x); return r != null ? r : Arest.Ev(def, x); }
    }

    private static void put(String name, Function<Object, Object> answer) {
        Object def = Arest.DEFS.get(name);
        if (def == null) throw new RuntimeException("no definition to override: " + name);
        Arest.DEFS.put(name, new Override(name, def, answer));
    }

    // after lambda/base is read, and before anything is applied
    static void put() {
        if (System.getenv("AREST_NO_OVERRIDE") != null) return;
        put("rmap:vtext", x -> plain(x) ? vtext(x) : null);
        put("rmap:msort", Overrides::sorted);
        put("rmap:runs", Overrides::runs);
        put("theta:keyed", Overrides::keyed);
        put("theta:at_key", Overrides::atKey);
        put("theta:member", Overrides::member);
    }

    // texts, numbers and sequences of them
    static boolean plain(Object o) {
        if (o instanceof String || o instanceof Long) return true;
        if (!(o instanceof Object[])) return false;
        for (Object e : (Object[]) o) if (!plain(e)) return false;
        return true;
    }

    static String vtext(Object o) {
        StringBuilder b = new StringBuilder();
        vtext(o, b);
        return b.toString();
    }
    private static void vtext(Object o, StringBuilder b) {
        if (o instanceof String) {
            String s = (String) o;
            b.append('s').append(s.codePointCount(0, s.length())).append(':').append(s);
        } else if (o instanceof Long) {
            b.append('n').append(o).append(';');
        } else {
            Object[] a = (Object[]) o;
            b.append('q').append(a.length).append(':');
            for (Object e : a) vtext(e, b);
        }
    }

    // members whose firsts are all numbers or all texts, by them; fewer than two as they are
    static Object sorted(Object x) {
        if (!(x instanceof Object[])) return null;
        Object[] l = (Object[]) x;
        if (l.length < 2) return x;
        boolean nums = true, texts = true;
        for (Object m : l) {
            Object f = m instanceof Object[] && ((Object[]) m).length > 0 ? ((Object[]) m)[0] : null;
            nums &= f instanceof Long;
            texts &= f instanceof String;
            if (!nums && !texts) return null;
        }
        Object[] out = l.clone();
        Arrays.sort(out, (a, b) -> Arest.cmpAtoms(((Object[]) a)[0], ((Object[]) b)[0]));
        return out;
    }

    // members that each have a first, cut where it changes
    static Object runs(Object x) {
        if (!(x instanceof Object[])) return null;
        Object[] l = (Object[]) x;
        if (l.length == 0) return x;
        if (l.length == 1) return new Object[] { l };
        for (Object m : l) if (!(m instanceof Object[]) || ((Object[]) m).length == 0) return null;
        ArrayList<Object> out = new ArrayList<Object>();
        int from = 0;
        for (int i = 1; i <= l.length; i++)
            if (i == l.length || !Arest.deepEq(((Object[]) l[i - 1])[0], ((Object[]) l[i])[0])) {
                out.add(Arrays.copyOfRange(l, from, i));
                from = i;
            }
        return out.toArray();
    }

    // <x, a sequence>: whether x is in it
    static Object member(Object x) {
        if (!(x instanceof Object[]) || ((Object[]) x).length != 2 || !(((Object[]) x)[1] instanceof Object[])) return null;
        Object v = ((Object[]) x)[0];
        for (Object e : (Object[]) ((Object[]) x)[1]) if (Arest.deepEq(v, e)) return "T";
        return "F";
    }

    // <a form, rows>: the condition on a text that theta:tree makes of the rows sorted by the text of what the form answers
    static Object keyed(Object x) {
        if (!(x instanceof Object[]) || ((Object[]) x).length != 2 || !(((Object[]) x)[1] instanceof Object[])) return null;
        Object form = ((Object[]) x)[0];
        Object[] rows = (Object[]) ((Object[]) x)[1];
        if (rows.length == 0) return new Object[] { "CONST", new Object[0] };
        Object[] texts = new Object[rows.length];
        for (int i = 0; i < rows.length; i++) {
            Object k = Arest.Ev(form, rows[i]);
            if (!plain(k)) return null;
            texts[i] = new Object[] { vtext(k), rows[i] };
        }
        Arrays.sort(texts, (a, b) -> Arest.order((String) ((Object[]) a)[0], (String) ((Object[]) b)[0]));
        ArrayList<Object> leaves = new ArrayList<Object>();
        for (int i = 0, from = 0; i < texts.length; i++) {
            Object t = ((Object[]) texts[i])[0];
            if (i + 1 < texts.length && t.equals(((Object[]) texts[i + 1])[0])) continue;
            Object[] of = new Object[i + 1 - from];
            for (int j = from; j <= i; j++) of[j - from] = ((Object[]) texts[j])[1];
            leaves.add(new Object[] { "theta:leaf", t, of });
            from = i + 1;
        }
        return tree(leaves, 0, leaves.size());
    }
    private static Object tree(ArrayList<Object> leaves, int from, int n) {
        if (n == 1) return leaves.get(from);
        int half = n / 2;
        return new Object[] { "COND", new Object[] { "theta:past", ((Object[]) leaves.get(from + half))[1] },
            tree(leaves, from + half, n - half), tree(leaves, from, half) };
    }

    // <key, the condition on a text that theta:tree makes>: its rows, the condition followed to its leaf
    static Object atKey(Object x) {
        if (!(x instanceof Object[]) || ((Object[]) x).length < 2 || !plain(((Object[]) x)[0])) return null;
        String t = vtext(((Object[]) x)[0]);
        Object f = ((Object[]) x)[1];
        while (f instanceof Object[]) {
            Object[] g = (Object[]) f;
            if (g.length == 4 && "COND".equals(g[0]) && g[1] instanceof Object[]) {
                Object[] p = (Object[]) g[1];
                if (p.length != 2 || !"theta:past".equals(p[0]) || !(p[1] instanceof String)) return null;
                f = Arest.order((String) p[1], t) <= 0 ? g[2] : g[3];
            } else if (g.length == 3 && "theta:leaf".equals(g[0]) && g[1] instanceof String) return t.equals(g[1]) ? g[2] : new Object[0];
            else return g.length == 2 && "CONST".equals(g[0]) ? g[1] : null;
        }
        return null;
    }
}
