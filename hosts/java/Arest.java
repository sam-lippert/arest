import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;

/** AREST in Java: what a host registers beside the shared file, and the turning of requests into answers. */
class Arest {
    static Object ok(Object x) { return new Object[] { "ok", x }; }
    static Object error(Throwable e) { return new Object[] { "error", String.valueOf(e.getMessage()) }; }
    static final Map<String, Sqlite> stores = new HashMap<>();
    static Sqlite side(String file, Object old) throws Throwable {
        Sqlite s = stores.get(old + file);
        if (s == null) stores.put(old + file, s = new Sqlite(file));
        return s;
    }
    static void register() {
        Fp.register("sql", 4, v -> { try { return ok(side((String) v[0], v[1]).rows((String) v[2], Fp.items(v[3]))); } catch (Throwable e) { return error(e); } });
        Fp.register("close", 2, v -> {
            String file = (String) v[0];
            try {
                for (String old : new String[] { "F", "T" }) { Sqlite s = stores.remove(old + file); if (s != null) s.end(); }
                if (Fp.is(v[1])) for (String p : new String[] { file, file + "-wal", file + "-shm" }) Files.deleteIfExists(Path.of(p));
            } catch (Throwable e) { return error(e); }
            return ok(Fp.NIL);
        });
        Fp.register("clock", 0, v -> { var t = java.time.Instant.now(); return ok(t.getEpochSecond() * 1000000 + t.getNano() / 1000); });
        Fp.register("file", 1, v -> { try { return ok(new Object[] { Files.readString(Path.of((String) v[0])) }); } catch (IOException e) { return ok(Fp.NIL); } });
        Fp.register("folder", 1, v -> {
            File[] fs = new File((String) v[0]).listFiles();
            return ok(fs == null ? Fp.NIL : new Object[] { Arrays.stream(fs).map(f -> (Object) new Object[] { f.getName(), Fp.truth(f.isDirectory()) }).toArray() });
        });
        Fp.register("setting", 1, v -> ok(Objects.requireNonNullElse(System.getenv((String) v[0]), "")));
        Fp.register("call", 4, v -> {
            try {
                var b = java.net.http.HttpRequest.newBuilder(java.net.URI.create((String) v[1])).timeout(java.time.Duration.ofSeconds(30))
                    .method((String) v[0], java.net.http.HttpRequest.BodyPublishers.ofString((String) v[3]));
                for (Object h : Fp.items(v[2])) b.header((String) Fp.sel(h, 0), (String) Fp.sel(h, 1));
                var r = java.net.http.HttpClient.newHttpClient().send(b.build(), java.net.http.HttpResponse.BodyHandlers.ofString());
                return ok(new Object[] { (long) r.statusCode(), r.body() });
            } catch (Exception e) { return error(e); }
        });
    }

    static Object state;
    /** The transition: a request gives an answer, and the state goes on. */
    static Object[] ask(Object... x) {
        Object[] r = Fp.items(Fp.apply("system", new Object[] { x, state })), a = Fp.items(r[1]);
        state = a[1];
        return Fp.items(a[0]);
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
