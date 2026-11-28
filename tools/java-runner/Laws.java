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
        // AREST_DUMP=<file>: every cell loaded, one "<name>\t<body>" a line in load order, in the canonical spelling every
        // host's law run writes; AREST_DUMP_TEXT=<file>: what module:text answers. Nothing is booted.
        String dump = Reader.path("AREST_DUMP", "");
        String dumpText = Reader.path("AREST_DUMP_TEXT", "");
        if (!dump.isEmpty() || !dumpText.isEmpty()) {
            if (!dump.isEmpty()) {
                StringBuilder sb = new StringBuilder();
                for (Object c : Arest.CELLS) { Object[] cell = (Object[]) c; sb.append(String.valueOf(cell[1])).append('\t'); canon(cell[2], sb); sb.append('\n'); }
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
    static void canon(Object x, StringBuilder o) {
        if (x instanceof Object[]) {
            Object[] a = (Object[]) x;
            o.append("S(");
            for (int i = 0; i < a.length; i++) { if (i > 0) o.append(','); canon(a[i], o); }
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
