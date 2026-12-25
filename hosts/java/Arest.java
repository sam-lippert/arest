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
        Fp.register("sql", 4, v -> { try { return side((String) v[0], v[1]).rows((String) v[2], Fp.items(v[3])); } catch (Throwable e) { throw new Bottom(e.getMessage()); } });
        Fp.register("close", 2, v -> {
            String file = (String) v[0];
            try {
                for (String old : new String[] { "F", "T" }) { Sqlite s = stores.remove(old + file); if (s != null) s.end(); }
                if (Fp.is(v[1])) for (String p : new String[] { file, file + "-wal", file + "-shm" }) Files.deleteIfExists(Path.of(p));
            } catch (Throwable e) { throw new Bottom(e.getMessage()); }
            return Fp.NIL;
        });
        Fp.register("fail", 1, v -> { throw new Bottom((String) v[0]); });
        Fp.register("clock", 0, v -> { var t = java.time.Instant.now(); return t.getEpochSecond() * 1000000 + t.getNano() / 1000; });
        Fp.register("file", 1, v -> { try { return new Object[] { Files.readString(Path.of((String) v[0])) }; } catch (IOException e) { return Fp.NIL; } });
        Fp.register("folder", 1, v -> {
            File[] fs = new File((String) v[0]).listFiles();
            return fs == null ? Fp.NIL : new Object[] { Arrays.stream(fs).map(f -> (Object) new Object[] { f.getName(), Fp.truth(f.isDirectory()) }).toArray() };
        });
        Fp.register("object", 1, v -> new Fp.Reader((String) v[0]).object());
        Fp.register("setting", 1, v -> Objects.requireNonNullElse(System.getenv((String) v[0]), ""));
        Fp.register("call", 4, v -> {
            try {
                var b = java.net.http.HttpRequest.newBuilder(java.net.URI.create((String) v[1])).timeout(java.time.Duration.ofSeconds(30))
                    .method((String) v[0], java.net.http.HttpRequest.BodyPublishers.ofString((String) v[3]));
                for (Object h : Fp.items(v[2])) b.header((String) Fp.sel(h, 0), (String) Fp.sel(h, 1));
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
                code[0] = ((Long) r[1]).intValue();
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
