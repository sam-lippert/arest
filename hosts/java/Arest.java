import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;

/** AREST in Java: what a host registers beside the shared file, and the turning of requests into answers. */
class Arest {
    /** No answer: the state and every store stay as they were. */
    static final class Bottom extends RuntimeException { Bottom(String why) { super(why, null, false, false); } }
    static final Map<String, Sqlite> stores = new HashMap<>();
    static Sqlite side(String file, Object old) throws Throwable {
        Sqlite s = stores.get(old + file);
        if (s == null) stores.put(old + file, s = new Sqlite(file));
        return s;
    }
    static void register() {
        Fp.one("sql", x -> { Object[] v = Fp.items(x); try { return side(Fp.str(v[0]), v[1]).rows(Fp.str(v[2]), Fp.items(v[3])); } catch (Throwable e) { throw new Bottom(e.getMessage()); } });
        Fp.two("close", (path, gone) -> {
            String file = Fp.str(path);
            try {
                for (String old : new String[] { "F", "T" }) { Sqlite s = stores.remove(old + file); if (s != null) s.end(); }
                if (gone.equals("T")) for (String p : new String[] { file, file + "-wal", file + "-shm" }) Files.deleteIfExists(Path.of(p));
            } catch (Throwable e) { throw new Bottom(e.getMessage()); }
            return Fp.NIL;
        });
        Fp.one("fail", why -> { throw new Bottom(Fp.str(why)); });
        Fp.one("clock", x -> { var t = java.time.Instant.now(); return t.getEpochSecond() * 1000000 + t.getNano() / 1000; });
        Fp.one("file", path -> { try { return new Object[] { Files.readString(Path.of(Fp.str(path))) }; } catch (IOException e) { return Fp.NIL; } });
        Fp.one("folder", path -> {
            File[] fs = new File(Fp.str(path)).listFiles();
            return fs == null ? Fp.NIL : new Object[] { Arrays.stream(fs).map(f -> (Object) new Object[] { f.getName(), Fp.truth(f.isDirectory()) }).toArray() };
        });
        Fp.one("object", text -> new Fp.Reader(Fp.str(text)).object());
        Fp.one("setting", name -> Objects.requireNonNullElse(System.getenv(Fp.str(name)), ""));
        Fp.one("call", x -> {
            Object[] v = Fp.items(x);
            try {
                var b = java.net.http.HttpRequest.newBuilder(java.net.URI.create((String) v[1])).timeout(java.time.Duration.ofSeconds(30))
                    .method((String) v[0], java.net.http.HttpRequest.BodyPublishers.ofString((String) v[3]));
                for (Object h : Fp.items(v[2])) b.header((String) Fp.part(h, 0), Fp.str(Fp.part(h, 1)));
                var r = java.net.http.HttpClient.newHttpClient().send(b.build(), java.net.http.HttpResponse.BodyHandlers.ofString());
                return new Object[] { (long) r.statusCode(), r.body() };
            } catch (Exception e) { return new Object[] { 0L, String.valueOf(e.getMessage()) }; }
        });
    }

    static Object state;
    /** The transition: a request gives an answer, and the state goes on. */
    static Object[] ask(Object... x) {
        try {
            Object[] a = Fp.items(Fp.apply("system", new Object[] { x, state }));
            state = a[1];
            return Fp.items(a[0]);
        } catch (Bottom e) {
            for (Sqlite s : stores.values()) try { s.rows("ROLLBACK", new Object[0]); } catch (Throwable none) { } // where a step had begun
            return new Object[] { e.getMessage(), 1L, "" };
        }
    }

    public static void main(String[] args) throws Exception {
        PrintStream out = new PrintStream(new FileOutputStream(FileDescriptor.out), true, StandardCharsets.UTF_8);
        int[] code = { 0 };
        // definitions call one another as deep as sentences nest
        Thread t = new Thread(null, () -> {
            try {
                register();
                Definitions.run();
                state = Fp.apply("start", Fp.NIL);
                Object[] r = ask((Object[]) args);
                if (!r[0].equals("")) out.print(r[0] + "\n");
                code[0] = (int) Fp.num(r[1]);
                if (r[2].equals("lines")) {
                    BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
                    for (String l; (l = in.readLine()) != null; ) { Object[] a = ask("line", l); if (!a[0].equals("")) out.print(a[0] + "\n"); }
                }
                for (Sqlite s : stores.values()) s.end();
            } catch (Throwable e) { e.printStackTrace(); code[0] = 1; }
        }, "main", 1L << 29);
        t.start();
        t.join();
        System.exit(code[0]);
    }
}
