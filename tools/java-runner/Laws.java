import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;

// The lambda laws over the booted base on the Java host, one by one, a peer of tools/js-runner/laws.js,
// tools/cs-runner/laws and tools/rust-host/src/laws.rs: boot the store once (main:boot over the cells),
// apply each named law to it, and print its name, its answer and its time.
//
//   java -Xss512m -cp "../lib/sqlite-jdbc.jar;../lib/slf4j-api.jar;." Laws <list-file | law...>
public class Laws {
    public static void main(String[] args) throws Exception {
        String lambda = Reader.path("AREST_LAMBDA", "../../arest");
        Reader.load(lambda);
        Reader.load(Reader.path("AREST_TESTS", "../../arest.tests"));
        Reader.load(Reader.path("AREST_SCENARIOS", "../../engine/shared/scenarios.canon"));
        Reader.loadBase(Reader.path("AREST_CARRIERS", "../base"), lambda);
        Registrations.register(lambda);
        // AREST_DUMP=<file>: every cell loaded, one "<name>\t<body>" a line in load order, in the one spelling every
        // host's law run writes; AREST_DUMP_TEXT=<file>: what module:text answers. Nothing is booted.
        String dump = Reader.path("AREST_DUMP", "");
        String dumpText = Reader.path("AREST_DUMP_TEXT", "");
        if (!dump.isEmpty() || !dumpText.isEmpty()) {
            if (!dump.isEmpty()) {
                StringBuilder sb = new StringBuilder();
                for (Object c : Arest.CELLS) { Object[] cell = (Object[]) c; sb.append(String.valueOf(cell[1])).append('\t'); spell(cell[2], sb); sb.append('\n'); }
                Files.write(Paths.get(dump), sb.toString().getBytes(java.nio.charset.StandardCharsets.UTF_8));
            }
            if (!dumpText.isEmpty())
                Files.write(Paths.get(dumpText), String.valueOf(Arest.Ev("module:text", new Object[0])).getBytes(java.nio.charset.StandardCharsets.UTF_8));
            System.exit(0);
        }
        List<String> names = new ArrayList<String>();
        if (args.length == 1 && isFile(args[0])) {
            for (String l : Files.readAllLines(Paths.get(args[0]))) if (!l.trim().isEmpty()) names.add(l.trim());
        } else for (String a : args) names.add(a);
        long t = System.nanoTime();
        Object store = Arest.Ev("main:boot", Arest.CELLS.toArray());
        System.out.println("boot " + (System.nanoTime() - t) / 1000000 + " ms");
        // AREST_CASES=<golden tsv> AREST_CASES_OUT=<file>: each case of the table answered over the store booted once,
        // as main answers the address <case, name> (main:on over the booted store), one "<name>\tA(...)" a line; a
        // bottom or an empty text is <refused>, as CasesTest records it.
        String cases = Reader.path("AREST_CASES", "");
        if (!cases.isEmpty()) {
            StringBuilder sb = new StringBuilder();
            int refused = 0, n = 0;
            t = System.nanoTime();
            for (String line : Files.readAllLines(Paths.get(cases), java.nio.charset.StandardCharsets.UTF_8)) {
                int tab = line.indexOf('\t');
                if (tab < 0) continue;
                String name = line.substring(0, tab);
                n++;
                String s;
                try {
                    Object[] o = (Object[]) Arest.Ev("main:on", new Object[] { store, new Object[] { "case", name } });
                    s = o.length > 0 ? show(o[0]).trim() : "";
                } catch (Throwable e) {
                    s = "";
                }
                if (s.isEmpty()) { s = "<refused>"; refused++; }
                sb.append(name).append('\t');
                spell(s, sb);
                sb.append('\n');
            }
            Files.write(Paths.get(Reader.path("AREST_CASES_OUT", "cases.out")), sb.toString().getBytes(java.nio.charset.StandardCharsets.UTF_8));
            System.out.println(n + " cases, " + refused + " refused, " + (System.nanoTime() - t) / 1000000 + " ms");
            System.exit(0);
        }
        int bad = 0;
        for (String l : names) {
            t = System.nanoTime();
            String r;
            try {
                Object o = Arest.Ev(l, store);
                r = o instanceof Object[] ? "SEQ " + ((Object[]) o).length : String.valueOf(o);
            } catch (Throwable e) {
                r = "ERROR " + String.valueOf(e.getMessage()).replace('\n', ' ');
                if (r.length() > 260) r = r.substring(0, 260);
            }
            if (!"T".equals(r)) bad++;
            System.out.println(l + " " + r + " " + (System.nanoTime() - t) / 1000000 + " ms");
        }
        System.out.println(names.size() + " laws, " + bad + " not T");
        System.exit(bad == 0 ? 0 : 1);
    }

    // A law's name has a colon, which Windows refuses in a path before any file is looked for; a name that is no
    // path is a law, not a list.
    // a value as every host shows it: a sequence <a, b>, an atom its text
    static String show(Object x) {
        if (!(x instanceof Object[])) return String.valueOf(x);
        StringBuilder o = new StringBuilder("<");
        Object[] a = (Object[]) x;
        for (int i = 0; i < a.length; i++) { if (i > 0) o.append(", "); o.append(show(a[i])); }
        return o.append('>').toString();
    }

    static void spell(Object x, StringBuilder o) {
        if (x instanceof Object[]) {
            Object[] a = (Object[]) x;
            o.append("S(");
            for (int i = 0; i < a.length; i++) { if (i > 0) o.append(','); spell(a[i], o); }
            o.append(')');
            return;
        }
        if (x instanceof Long) { o.append("N(").append(x).append(')'); return; }
        o.append("A(\"");
        for (char ch : String.valueOf(x).toCharArray())
            switch (ch) {
                case '\\': o.append("\\\\"); break;
                case '"': o.append("\\\""); break;
                case '\n': o.append("\\n"); break;
                case '\r': o.append("\\r"); break;
                case '\t': o.append("\\t"); break;
                default: o.append(ch);
            }
        o.append("\")");
    }

    static boolean isFile(String a) {
        try { return Files.isRegularFile(Paths.get(a)); }
        catch (java.nio.file.InvalidPathException e) { return false; }
    }
}
