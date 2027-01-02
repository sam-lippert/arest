import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.nio.file.StandardCopyOption;
import java.util.ArrayList;
import java.util.List;

// AN APP COMPILED FROM ITS PACKAGE. The census (tools/lean-host, readings-census) reads the package's readings, those of
// each package its package.json's dependencies reach, and the metamodel, and writes the core's DEFs for the app
// (app.lam). Where a store of the compile before holds facts, the census reads what that compile said (app.lam.said) and
// writes the change from it (app.lam.install), and a copy of the store is changed so (app:install); where nothing that is
// read has changed since, it writes nothing and what is served stays, and where only facts have that no definition is
// made from (LambdaHost/Core/Loose.lean), it forms none of the DEFs again. Where there is no such compile,
// or the change is no extension of what was said, the store is built from the DEFs (app:init), and the facts written to
// the store it replaces since that one was built (the verb facts, which a host answers over the DEFs that store was
// built from) are asserted into it as one write the readings judge. Where the census fails or the readings refuse those
// facts, nothing is replaced: the app's DEFs and store stay as they were. Nor is it where the readings' own facts break
// a constraint the readings state (app:broken); an obligation the store does not meet is told (app:unmet), or those that
// a change of facts alone does not meet. Nor is it where another process has written to the store since, and where one
// holds it open nothing is built (claim). What was served is kept beside what replaces it (app.lam.prev, store.db.prev), and there is a store at every
// moment, so a compile cut short loses none; a store with no DEFs beside it was not built by the core, and is kept as
// store.db.lambda with none of its facts carried.
//
// A DESIGN THE STORE HOLDS AS APPLIED IS READ WITH THE PACKAGE. A Schema Design is walked through the design procedure
// in the store, as facts (metamodel/csdp.md), and its Design Note says its sentences. Where the store served holds
// designs in the status applied, their notes are written to designs.md beside it, and the census reads that file with
// the package: what a design says is read, checked and mapped as what the package says is. A design that has not
// reached applied adds nothing, and a store with none has no such file. The compile names the designs it reads.
//
// A CELL OF THE STORE HOLDS A WHOLE STORE of its own (Host.program). Each that this program serves is changed as the
// store is, by the same change, and all of them are replaced or none. One that is given readings of its own is compiled
// into its own directory, from the program it had till then, and is no longer changed with the store it is in.
//
//   java Compile <package directory> <store directory>
//
// AREST_BASE names lambda/base, AREST_DRIVER the driver of the store (the file sqlite beside lambda/base) and
// AREST_CENSUS the census, each by default where it stands beside these classes. The census says what it read, and
// Compile what it carried, on stdout: the router keeps both as the compile's log.
public class Compile {
    // with CENSUS_TIME, how long after the start each step ended, as the census says of its own
    static final long T0 = System.currentTimeMillis();
    static void mark(String step) {
        if (System.getenv("CENSUS_TIME") != null) System.err.println(step + " at " + (System.currentTimeMillis() - T0) + " ms");
    }

    public static void main(String[] args) throws Exception {
        System.setOut(System.err);
        if (args[0].equals("--withdraw")) System.exit(withdrawn(args[1], args[2], args[3]) ? 0 : 1);
        String pkg = full(args[0]), dir = full(args[1]);
        new File(dir).mkdirs();
        String lam = dir + "/app.lam", db = dir + "/store.db", blam = lam + ".build", bdb = db + ".build";
        claim(dir);
        free(db);
        replaceOwed(lam, db);
        for (String x : BESIDE) Files.deleteIfExists(Paths.get(blam + x));
        discard(bdb);
        // the program that serves the store: its own, or for a cell that has none that of the store it is in
        String was = Host.program(dir);
        boolean served = new File(db).isFile(), ours = served && new File(was).isFile();
        List<Part> parts = new ArrayList<Part>();
        parts.add(new Part(dir, ""));
        if (ours) cells(dir, "", parts);
        for (Part p : parts) free(p.db);
        Router.loginRaw = Reader.path("AREST_LOGIN", "");
        Router.loginUrl = Reader.path("AREST_LOGIN_URL", "");
        // the census writes the DEFs beside those served; it is started on the designs applied at the compile before,
        // and again where the store holds others now
        java.nio.file.Path file = Paths.get(dir + "/designs.md");
        String before = ours && Files.exists(file) ? Files.readString(file) : null;
        Process reads = census(pkg, before == null ? null : full(file.toString()), blam, ours ? was : null, null);
        // each store served is copied beside it, to be changed as the census says
        if (ours) for (Part p : parts) p.copied();
        // one that this compile stops waiting for ends with it
        Runtime.getRuntime().addShutdownHook(new Thread(reads::destroyForcibly));
        String base = core();
        Overrides.put();
        Registrations.register(base);
        String noted = ours ? designs(dir) : null;
        mark("compile: designs");
        if (!java.util.Objects.equals(before, noted == null ? null : Files.readString(file))) {
            reads.destroyForcibly().waitFor();
            for (String x : BESIDE) Files.deleteIfExists(Paths.get(blam + x));
            reads = census(pkg, noted, blam, was, null);
        }
        int code = reads.waitFor();
        mark("compile: census");
        if (ours) for (Part p : parts) p.copied.get();
        if (ours && (code != 0 || !new File(blam).isFile())) for (Part p : parts) discard(p.bdb);
        // nothing that is read changed: what is served is what this compile would write
        if (code == 3 && ours) return;
        if (code != 0 || !new File(blam).isFile()) System.exit(code == 0 ? 1 : code);
        // what the program served says, up to where this one differs from it, is read already
        Reader.loadDefs(blam, was);
        if (new File(blam + ".install").isFile()) Reader.loadDefs(blam + ".install");
        boolean change = Arest.DEFS.containsKey("app:install");
        mark("compile: definitions loaded");
        for (Part p : parts) p.built(ours, change, was, blam);
        // what was served is kept beside what replaces it
        if (served && !ours) {
            String kept = db + ".lambda";
            for (int i = 1; new File(kept).exists(); i++) kept = db + ".lambda." + i;
            moveAll(db, kept);
            Host.OUT.println(Router.say("route:not_carried", db, kept));
        } else if (ours) for (Part p : parts) p.unchanged();
        replace(lam, db, parts);
        mark("compile: replaced");
        for (Part p : parts) p.say();
    }

    // The cells of a store that its program serves: each with a store, and none with a program of its own, which its own
    // readings are compiled into.
    static void cells(String dir, String in, List<Part> parts) {
        File[] all = new File(dir, "cells").listFiles(f -> f.isDirectory() && !new File(f, "app.lam").isFile());
        if (all == null) return;
        java.util.Arrays.sort(all);
        for (File f : all) {
            String at = dir + "/cells/" + f.getName(), name = in + java.net.URLDecoder.decode(f.getName(), StandardCharsets.UTF_8);
            if (new File(f, "store.db").isFile()) parts.add(new Part(at, name));
            cells(at, name + "/", parts);
        }
    }

    // A STORE THAT A COMPILE CHANGES: the app's, and each cell of it that the same program serves. One that the new
    // program refuses what it holds ends the compile, so that either all of them are replaced or none.
    static final class Part {
        final String dir, cell, db, bdb;
        java.sql.Connection since;
        long version;
        java.util.concurrent.FutureTask<Object> copied;
        Object said = "", answer = "", unmet;
        int carried;
        boolean installed, told;

        Part(String dir, String cell) { this.dir = dir; this.cell = cell; db = dir + "/store.db"; bdb = db + ".build"; }

        void copied() throws Exception {
            discard(bdb);
            since = Registrations.open(db, false);
            version = Registrations.dataVersion(since);
            copied = new java.util.concurrent.FutureTask<>(() -> { copy(db, bdb); return null; });
            new Thread(copied).start();
        }

        // what is said of it, after the name of the cell it is
        void out(String line) { Host.OUT.println(cell.isEmpty() ? line : cell + ": " + line); }

        void built(boolean ours, boolean change, String was, String blam) throws Exception {
            // the store served, changed as the census says: copied again where it was written to since
            if (ours && !change) discard(bdb);
            if (change) {
                for (long now; (now = Registrations.dataVersion(since)) != version; version = now) { discard(bdb); copy(db, bdb); }
                mark("compile: store copied");
                if (Arest.DEFS.containsKey("app:install_first")) withdraw(was, blam + ".install", bdb).waitFor();
                said = Arest.Ev("app:install", bdb);
                Registrations.unwatch(bdb);
                mark("compile: change installed");
                installed = "T".equals(Arest.Ev("route:is_installed", said));
                if (!installed) {
                    out(Router.say("route:installed", said));
                    discard(bdb);
                }
            }
            // the facts written to the store served since it was built, answered over the DEFs it was built from
            Object facts = new Object[0];
            if (ours && !installed) {
                ProcessBuilder pb = host(dir, "--call", "facts", "{}");
                pb.redirectError(ProcessBuilder.Redirect.INHERIT);
                Process h = pb.start();
                String told = new String(h.getInputStream().readAllBytes(), StandardCharsets.UTF_8).trim();
                if (h.waitFor() != 0) { out(told); System.exit(1); }
                facts = Host.core(Gui.Json.parse(told));
            }
            // the store the DEFs build, the facts carried judged into it as one write
            // the readings' facts are its first write, answered with the constraints they violate
            Object violated = new Object[0];
            if (!installed) violated = ((Object[]) Arest.Ev("app:init", bdb))[1];
            carried = ((Object[]) facts).length;
            if (carried > 0) {
                answer = Arest.Ev("app:carry", new Object[] { bdb, Router.login(), new Object[] { facts } });
                if (!"T".equals(Arest.Ev("route:committed", new Object[] { answer }))) {
                    Registrations.unwatch(bdb);
                    out(Router.say("route:carry_refused", answer));
                    System.exit(1);
                }
                answer = ((Object[]) answer)[0];
            }
            Object broken = Arest.Ev("app:broken", new Object[] { bdb, violated });
            if (!"T".equals(Arest.Ev("route:none", broken))) {
                Registrations.unwatch(bdb);
                out(Router.say("route:broken", broken));
                System.exit(1);
            }
            mark("compile: broken asked");
            // a change of facts alone says which obligations it does not meet, as every write does; after any other change
            // they are asked of the store
            told = installed && ((Object[]) said).length > 1;
            unmet = told ? ((Object[]) said)[1] : Arest.Ev("app:unmet", new Object[] { bdb });
            mark("compile: unmet asked");
            Registrations.unwatch(bdb);
        }

        void unchanged() throws Exception {
            boolean written = Registrations.dataVersion(since) != version;
            since.close();
            if (written) refuse(db + " was written to during the compile, so nothing is replaced");
        }

        void say() {
            if (!"T".equals(Arest.Ev("route:none", unmet))) out(Router.say(told ? "route:unmet_since" : "route:unmet", unmet));
            out(installed ? Router.say("route:installed", said) : Router.say("route:carried", String.valueOf(carried), answer));
        }
    }

    // what the census writes: the DEFs, the places and statements of the store, what the readings say, and the change
    static final String[] BESIDE = { ".places", ".ddl", ".said", ".kept", ".state", ".install", "" };

    static void refuse(String why) { Host.OUT.println(why); System.exit(1); }

    // each file a compile writes, the place it is served in and where the one before it is kept, the store first
    static String[][] files(String lam, String db) {
        String[][] all = new String[BESIDE.length + 1][];
        all[0] = new String[] { db + ".build", db, db + ".prev" };
        for (int i = 0; i < BESIDE.length; i++)
            all[i + 1] = new String[] { lam + ".build" + BESIDE[i], lam + BESIDE[i], lam + ".prev" + BESIDE[i] };
        return all;
    }

    // What was served is kept under a second name, and stays in its place until the file built replaces it in one step.
    // store.db.owed names the files built, each by its place from the store directory, and stands from the first replaced
    // to the last. The stores go first, the cells' before the app's own, so that a process which holds one open keeps
    // every file as it was.
    static void replace(String lam, String db, List<Part> parts) throws Exception {
        String dir = db.substring(0, db.length() - "store.db".length());
        List<String[]> all = new ArrayList<String[]>();
        for (Part p : parts.subList(1, parts.size())) all.add(new String[] { p.bdb, p.db, p.db + ".prev" });
        all.addAll(java.util.Arrays.asList(files(lam, db)));
        StringBuilder built = new StringBuilder();
        for (String[] f : all) {
            java.nio.file.Path served = Paths.get(f[1]), prev = Paths.get(f[2]);
            if (f[1].endsWith("store.db")) discard(f[2]);
            Files.deleteIfExists(prev);
            if (Files.exists(served))
                try { Files.createLink(prev, served); }
                catch (UnsupportedOperationException | java.nio.file.FileSystemException e) { Files.copy(served, prev); }
            if (new File(f[0]).exists()) built.append(f[0].substring(dir.length())).append('\n');
        }
        java.nio.file.Path owed = Paths.get(db + ".owed"), said = Paths.get(db + ".owed.build");
        Files.writeString(said, built);
        Files.move(said, owed, StandardCopyOption.ATOMIC_MOVE);
        try { replaceOwed(lam, db); }
        catch (java.nio.file.FileSystemException e) {
            if (!new File(db + ".build").exists()) throw e;
            // no file of the app's own is replaced yet: each cell that is takes back what it was
            for (Part p : parts.subList(1, parts.size()))
                if (!new File(p.bdb).exists()) move(p.db + ".prev", p.db);
            Files.delete(owed);
            refuse(e.getMessage() + " is held open by another process, so nothing is replaced");
        }
    }

    // A STORE IS ITS COMPILE'S WHILE THAT RUNS. The file compile.lock beside it stays locked until the compile ends,
    // however it ends. So no two compiles of one store run at once, and each router that serves the store stops its
    // server of it, and starts none until the compile has ended (Router's App.letGo).
    static final long CLAIM_MS = 2000, FREE_MS = 30000;
    static void claim(String dir) throws Exception {
        java.nio.channels.FileChannel c = java.nio.channels.FileChannel.open(Paths.get(dir + "/compile.lock"),
            java.nio.file.StandardOpenOption.CREATE, java.nio.file.StandardOpenOption.WRITE);
        // one who asks (claimed) holds it for a moment
        for (long end = System.currentTimeMillis() + CLAIM_MS; c.tryLock() == null; Thread.sleep(50))
            if (System.currentTimeMillis() > end) refuse("another compile of " + dir + " is running, so nothing is built");
        Runtime.getRuntime().addShutdownHook(new Thread(() -> { try { c.close(); } catch (java.io.IOException e) { } }));
    }
    static synchronized boolean claimed(String dir) {
        File f = new File(dir, "compile.lock");
        if (!f.isFile()) return false;
        try (java.nio.channels.FileChannel c = java.nio.channels.FileChannel.open(f.toPath(), java.nio.file.StandardOpenOption.READ);
                java.nio.channels.FileLock l = c.tryLock(0, Long.MAX_VALUE, true)) { return l == null; }
        catch (java.io.IOException e) { return false; }
    }

    // A file that another process holds open is not replaced on Windows. So what holds the store is waited for before
    // anything is built: a router lets go of it once the calls in hand are answered.
    static void free(String db) throws Exception {
        for (long end = System.currentTimeMillis() + FREE_MS; held(db); Thread.sleep(200))
            if (System.currentTimeMillis() > end)
                refuse(db + " is held open by another process, so nothing is built. Java programs that run: " + running());
    }
    static boolean held(String file) {
        try {
            java.nio.channels.FileChannel.open(Paths.get(file), java.nio.file.StandardOpenOption.READ,
                com.sun.nio.file.ExtendedOpenOption.NOSHARE_READ, com.sun.nio.file.ExtendedOpenOption.NOSHARE_WRITE,
                com.sun.nio.file.ExtendedOpenOption.NOSHARE_DELETE).close();
            return false;
        }
        catch (java.nio.file.NoSuchFileException | UnsupportedOperationException e) { return false; }
        catch (java.io.IOException e) { return true; }
    }
    // the other Java programs, each by its process number, when it started and what started it
    static String running() {
        long me = ProcessHandle.current().pid();
        return ProcessHandle.allProcesses().filter(p -> p.pid() != me && p.info().command().orElse("").matches(".*[/\\\\]javaw?(\\.exe)?"))
            .map(p -> p.pid() + p.info().startInstant().map(t -> " since " + t.truncatedTo(java.time.temporal.ChronoUnit.SECONDS)).orElse("")
                + p.parent().map(q -> ", started by " + q.pid()).orElse(""))
            .collect(java.util.stream.Collectors.joining("; "));
    }

    // the rest of a replacement begun, where one is owed
    static void replaceOwed(String lam, String db) throws Exception {
        java.nio.file.Path owed = Paths.get(db + ".owed");
        if (!Files.exists(owed)) return;
        List<String> built = Files.readAllLines(owed);
        String dir = db.substring(0, db.length() - "store.db".length());
        for (String b : built)
            if (b.indexOf('/') >= 0 && new File(dir + b).exists())
                Files.move(Paths.get(dir + b), Paths.get(dir + b.substring(0, b.length() - ".build".length())), StandardCopyOption.ATOMIC_MOVE);
        for (String[] f : files(lam, db)) {
            if (new File(f[0]).exists()) Files.move(Paths.get(f[0]), Paths.get(f[1]), StandardCopyOption.ATOMIC_MOVE);
            else if (!built.contains(new File(f[0]).getName())) Files.deleteIfExists(Paths.get(f[1]));
        }
        Files.delete(owed);
    }

    static void discard(String db) throws Exception {
        for (String x : new String[] { "", "-journal", "-wal", "-shm" }) Files.deleteIfExists(Paths.get(db + x));
    }
    // A database as it stands committed, in a file of its own: page by page, or written anew where more than an eighth
    // of its pages are free, which takes several times as long.
    static void copy(String from, String to) throws Exception {
        try (java.sql.Connection c = java.sql.DriverManager.getConnection("jdbc:sqlite:" + from);
                java.sql.Statement s = c.createStatement()) {
            long free, all;
            try (java.sql.ResultSet r = s.executeQuery("PRAGMA freelist_count")) { r.next(); free = r.getLong(1); }
            try (java.sql.ResultSet r = s.executeQuery("PRAGMA page_count")) { r.next(); all = r.getLong(1); }
            if (free * 8 > all) s.executeUpdate("VACUUM INTO '" + to.replace("'", "''") + "'");
            else s.executeUpdate("backup to \"" + to + "\"");
        }
    }

    // a database with the journal files beside it
    static void moveAll(String from, String to) throws Exception {
        for (String x : new String[] { "-journal", "-wal", "-shm", "" }) move(from + x, to + x);
    }
    static void move(String from, String to) throws Exception {
        if (new File(from).exists()) Files.move(Paths.get(from), Paths.get(to), StandardCopyOption.REPLACE_EXISTING);
    }

    // The sentences of each Schema Design the store served holds in the status applied, in designs.md beside the store,
    // the designs in the order of their names; with no such design there is no file. The store is asked as a caller
    // asks it, so where a design's facts are kept is the store's own matter.
    static String designs(String dir) throws Exception {
        java.nio.file.Path file = Paths.get(dir + "/designs.md");
        java.util.TreeMap<String, String> noted = new java.util.TreeMap<String, String>();
        java.util.List<Object[]> rows = asked(dir, "[\"SchemaDesignHasDesignNote\"]",
            "[[\"sel\",\"ObjectTypeInstanceIsCurrentlyInStatus\",2,\"applied\"]]");
        java.util.Set<String> applied = new java.util.HashSet<String>();
        for (Object r : rows.get(1)) if (pair(r)) applied.add(String.valueOf(((Object[]) r)[0]));
        for (Object r : rows.get(0)) {
            if (!pair(r)) continue;
            String design = String.valueOf(((Object[]) r)[0]);
            if (applied.contains(design)) noted.put(design, String.valueOf(((Object[]) r)[1]));
        }
        if (noted.isEmpty()) { Files.deleteIfExists(file); return null; }
        StringBuilder text = new StringBuilder();
        for (String note : noted.values()) text.append(note.trim()).append("\n\n");
        // a file that says the same already is left as it is
        if (!Files.exists(file) || !Files.readString(file).contentEquals(text)) Files.writeString(file, text);
        Host.OUT.println("designs: " + noted.size() + " applied in the store, read with the package from " + file + ": "
            + String.join(", ", noted.keySet()));
        return full(file.toString());
    }

    static boolean pair(Object row) { return row instanceof Object[] && ((Object[]) row).length >= 2; }

    // What a store answers each query with, put to its program as a caller's messages are: its rows, and none where the
    // store's readings do not declare what is asked. The program stays read, for the one that takes its place.
    static java.util.List<Object[]> asked(String dir, String... queries) throws Exception {
        Reader.loadDefs(Host.program(dir));
        Host.db = dir + "/store.db";
        String call = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":\"query\",";
        java.util.List<Object[]> out = new java.util.ArrayList<Object[]>();
        for (String q : queries) {
            Object msg = Gui.Json.parse(call + "\"arguments\":{\"args\":" + q + "}}}");
            Object reply = Turn.take(() -> Host.handle((java.util.Map<?, ?>) msg));
            Object result = ((java.util.Map<?, ?>) reply).get("result");
            if (!(result instanceof java.util.Map)) refuse(Gui.Json.write(reply));
            java.util.Map<?, ?> answer = (java.util.Map<?, ?>) result;
            String text = String.valueOf(((java.util.Map<?, ?>) ((Object[]) answer.get("content"))[0]).get("text"));
            boolean failed = Boolean.TRUE.equals(answer.get("isError"));
            if (failed && !text.contains("does not answer these arguments")) refuse(text);
            Object rows = failed ? null : Gui.Json.parse(text);
            out.add(rows instanceof Object[] ? (Object[]) rows : new Object[0]);
        }
        // the store is replaced after this, which an open connection would stand in the way of
        Registrations.unwatch(Host.db);
        return out;
    }

    // the census over a package, and over the file of the store's applied designs where there is one: with emit, it
    // writes the DEFs there, and the change from the compile before, where one is named; without, it reads and writes
    // nothing. What it says goes to the log, or with none to this process's own output.
    static Process census(String pkg, String emit, String before, File log) throws Exception {
        return census(pkg, null, emit, before, log);
    }
    static Process census(String pkg, String noted, String emit, String before, File log) throws Exception {
        java.util.List<String> cmd = new java.util.ArrayList<String>(java.util.Arrays.asList(censusPath(), pkg));
        if (noted != null) cmd.add(noted);
        ProcessBuilder pb = new ProcessBuilder(cmd);
        pb.environment().put("AREST_BASE", basePath());
        if (emit != null) pb.environment().put("CENSUS_EMIT", emit);
        if (before != null) pb.environment().put("CENSUS_BEFORE", before);
        pb.redirectErrorStream(true);
        pb.redirectOutput(log == null ? ProcessBuilder.Redirect.INHERIT : ProcessBuilder.Redirect.to(log));
        return pb.start();
    }

    // What the readings said and say no more of a fact type that goes, and what was entered about a constraint they declare
    // no longer, withdrawn from a copy of the store by the program that has them, in a process of its own (app:install_withdraw). Where that program has no such step or it
    // withdraws nothing, the facts are there still, and the change (app:install) says so.
    static Process withdraw(String lam, String change, String db) throws Exception {
        ProcessBuilder pb = new ProcessBuilder(jvm(), "-Xmx" + heap(), "-Xss512m", "-cp", System.getProperty("java.class.path"),
            "Compile", "--withdraw", lam, change, db);
        pb.environment().put("AREST_BASE", basePath());
        pb.redirectErrorStream(true);
        pb.redirectOutput(ProcessBuilder.Redirect.INHERIT);
        return pb.start();
    }
    static boolean withdrawn(String lam, String change, String db) throws Exception {
        String base = core();
        Overrides.put();
        Reader.loadDefs(lam);
        Reader.loadDefs(change);
        if (!Arest.DEFS.containsKey("app:install_withdraw")) return false;
        Registrations.register(base);
        Object said = Arest.Ev("app:install_withdraw", db);
        Registrations.unwatch(db);
        mark("compile: withdrawn first");
        return said instanceof Object[] && "committed".equals(((Object[]) said)[0]);
    }

    // a compile in a process of its own, what it says kept in the log
    static Process child(String pkg, String dir, File log) throws Exception {
        ProcessBuilder pb = new ProcessBuilder(jvm(), "-Xmx" + heap(), "-Xss512m", "-cp", System.getProperty("java.class.path"),
            "Compile", pkg, dir);
        pb.environment().put("AREST_BASE", basePath());
        pb.redirectErrorStream(true);
        pb.redirectOutput(ProcessBuilder.Redirect.to(log));
        return pb.start();
    }

    // a host over a store directory, in a process of its own
    static ProcessBuilder host(String dir, String... rest) {
        java.util.List<String> cmd = new java.util.ArrayList<String>(java.util.Arrays.asList(jvm(), "-Xmx" + heap(), "-Xss512m",
            "-cp", System.getProperty("java.class.path"), "Host", dir));
        cmd.addAll(java.util.Arrays.asList(rest));
        ProcessBuilder pb = new ProcessBuilder(cmd);
        pb.environment().put("AREST_BASE", basePath());
        return pb;
    }

    static String jvm() { return System.getProperty("java.home") + File.separator + "bin" + File.separator + "java"; }
    static String heap() { return Reader.path("AREST_APP_HEAP", "4g"); }

    // where these classes are, and lambda/base and the census beside them
    static String here() {
        try { return new File(Compile.class.getProtectionDomain().getCodeSource().getLocation().toURI()).getPath(); }
        catch (Exception e) { return new File("").getAbsolutePath(); }
    }
    static String basePath() { return full(Reader.path("AREST_BASE", here() + "/../../lambda/base")); }
    // The driver of the store: the lambda that says how a fact type's place is read and written, the file sqlite beside
    // lambda/base where AREST_DRIVER names no other.
    static String driverPath() { return full(Reader.path("AREST_DRIVER", new File(basePath()).getParent() + "/sqlite")); }
    // what every program runs over: lambda/base and the driver of the store
    static String core() {
        String base = basePath();
        Reader.load(base);
        Reader.load(driverPath());
        return base;
    }
    static String censusPath() {
        String built = here() + "/../lean-host/.lake/build/bin/readings-census";
        if (new File(built + ".exe").isFile()) built += ".exe";
        return full(Reader.path("AREST_CENSUS", built));
    }
    static String full(String p) {
        try { return new File(p).getCanonicalPath().replace('\\', '/'); } catch (Exception e) { return p.replace('\\', '/'); }
    }
}
