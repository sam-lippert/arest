import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.nio.file.StandardCopyOption;
import java.security.AlgorithmParameters;
import java.security.GeneralSecurityException;
import java.security.KeyFactory;
import java.security.MessageDigest;
import java.security.SecureRandom;
import java.security.Signature;
import java.security.spec.ECGenParameterSpec;
import java.security.spec.ECParameterSpec;
import java.security.spec.ECPoint;
import java.security.spec.ECPublicKeySpec;
import java.security.spec.KeySpec;
import java.security.spec.RSAPublicKeySpec;
import java.sql.Connection;
import java.sql.DriverManager;
import java.sql.PreparedStatement;
import java.sql.ResultSet;
import java.sql.SQLException;
import java.sql.Statement;
import java.time.Instant;
import java.time.ZoneOffset;
import java.time.format.DateTimeFormatter;
import java.util.ArrayList;
import java.util.Base64;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Properties;
import java.util.regex.Pattern;
import javax.crypto.Cipher;
import javax.crypto.spec.GCMParameterSpec;
import javax.crypto.spec.SecretKeySpec;

// The platform's registrations: one body for each Function that
// metamodel/resolution.md declares with Definition Origin 'registered' and
// lambda applies, written from its row there -- what it accepts, what it
// yields, and the note beside the row. That declaration is the specification:
// each of these is outside D (a clock, a file, entropy, a database engine),
// which is why it is registered and not defined (AREST.tex Def. 9), and a body
// that decides more than its row says is meaning in the host. The render:
// controls are the Swing container's (Gui.java).
//
// A write call is one transaction: it commits whole or leaves the database as
// it was, as a transition does (Backus 14.3.1).
public final class Registrations {
    private Registrations() { }

    static final String KEY = "AREST_MASTER_KEY";
    static final DateTimeFormatter ISO =
        DateTimeFormatter.ofPattern("yyyy-MM-dd'T'HH:mm:ss.SSS'Z'").withZone(ZoneOffset.UTC);
    static final SecureRandom ENTROPY = new SecureRandom();
    // the directory the composition's lambda was read from, where the dev key's .env is
    static String root;

    // The master key: the AREST_MASTER_KEY line of the .env in the app's own package (app:package), else the
    // environment's, else that line of the .env beside the lambda or in the directory above it (the repository's, beside
    // lambda/), a dev key kept on disk in plaintext. Never printed. An agent that holds the key (as git asks a
    // credential helper, or a key in pageant) goes before the files.
    static String masterKey() {
        String own = Arest.DEFS.containsKey("app:package") ? keyIn(Paths.get(text(Arest.Ev("app:package", "")), ".env")) : null;
        if (own != null) return own;
        String k = System.getenv(KEY);
        if (present(k)) return k;
        if (root == null) return null;
        Path here = Paths.get(root);
        for (Path dir : new Path[] { here, here.getParent() }) {
            if (dir == null) continue;
            String v = keyIn(dir.resolve(".env"));
            if (v != null) return v;
        }
        return null;
    }

    // the AREST_MASTER_KEY line of one .env, its value unquoted, or null where the file or the line is not there
    static String keyIn(Path p) {
        if (!Files.exists(p)) return null;
        for (String line : new String(io(() -> Files.readAllBytes(p)), StandardCharsets.UTF_8).split("\r?\n")) {
            String t = line.trim();
            if (t.startsWith("export ")) t = t.substring(7).trim();
            if (!t.startsWith(KEY)) continue;
            String r = t.substring(KEY.length()).trim();
            if (!r.startsWith("=")) continue;
            String v = r.substring(1).trim();
            if (v.length() > 1 && ((v.startsWith("\"") && v.endsWith("\"")) || (v.startsWith("'") && v.endsWith("'"))))
                v = v.substring(1, v.length() - 1);
            return present(v) ? v : null;
        }
        return null;
    }

    public static void register(String lambdaPath) {
        root = Paths.get(lambdaPath).toAbsolutePath().normalize().getParent().toString().replace('\\', '/');

        // sequence -> text: now, ISO 8601 in UTC
        Arest.register("clock", x -> ISO.format(Instant.now()));
        // number-pair -> number: <x, s> to x at scale s, half away from zero.
        // This host's numbers are integers, so a scale of 0 or more is x itself.
        Arest.register("round", Registrations::round);

        // path -> name-list; path -> text; path-and-text -> path, written
        // beside itself and moved in, so a reader never meets half of it
        Arest.register("fs:dir", x -> {
            String[] names = Paths.get(text(x)).toFile().list();
            if (names == null) throw new RuntimeException("fs:dir: not a directory: " + text(x));
            return java.util.Arrays.copyOf(names, names.length, Object[].class);
        });
        Arest.register("fs:read", x -> new String(io(() -> Files.readAllBytes(Paths.get(text(x)))), StandardCharsets.UTF_8));
        // path -> path: the directory and its parents, made where they are not (the copy compile:csdp_check1 checks a draft over)
        Arest.register("fs:mkdir", x -> { String p = text(x); io(() -> Files.createDirectories(Paths.get(p))); return p; });
        Arest.register("fs:write", x -> {
            String path = text(Arest.at(x, 0));
            unwatch(path);
            Path build = Paths.get(path + ".build");
            io(() -> Files.write(build, text(Arest.at(x, 1)).getBytes(StandardCharsets.UTF_8)));
            io(() -> Files.move(build, Paths.get(path), StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE));
            return path;
        });
        // text -> cell-list: a carrier read as cells, registering nothing
        Arest.register("carrier:cells", x -> Reader.cells(text(x)));
        // object -> path: the directory the composition's lambda was read from
        Arest.register("module:root", x -> root);
        // object -> text: the lambda file's text as this host read it when it loaded its definitions
        Arest.register("module:text", x -> {
            String t = Reader.LOADED.get(lambdaPath);
            if (t == null) throw new RuntimeException("module:text: no lambda was loaded from " + lambdaPath);
            return t;
        });
        // object -> identifier: the storage engine this host provides
        Arest.register("storage:engine", x -> "sqlite");

        // text -> digest: SHA-256, hex
        Arest.register("crypt:digest", x -> hex(sha256(text(x).getBytes(StandardCharsets.UTF_8))));
        // text -> text: the base64 of its UTF-8 bytes
        Arest.register("text:base64", x -> java.util.Base64.getEncoder().encodeToString(text(x).getBytes(StandardCharsets.UTF_8)));
        // key-and-text -> ciphertext; key-and-ciphertext -> text. AES-256-GCM
        // under the SHA-256 of the key's text, as one text atom: base64 of
        // iv (12) || tag (16) || ciphertext, the iv drawn from the key and the
        // text, so one text is one ciphertext
        Arest.register("crypt:encrypt", Registrations::encrypt);
        Arest.register("crypt:decrypt", Registrations::decrypt);
        // <path, offset, length> -> ciphertext: the value a package's .env holds at that place, sealed under this host's
        // key, as `Object Type 'Secret Reference' is stored through Function 'crypt:encrypt'` asks of a value the store
        // takes. The census names the place and never the value, which is read here and goes no further than the cipher.
        // A store built again holds what it held. Only a value between quotes in a file named .env is read, and two
        // quotes in it are one.
        Arest.register("env:seal", Registrations::envSeal);
        // env-path -> key-fingerprint: a new key appended to the file, never
        // answered; refused where a key is set or already in the file
        Arest.register("crypt:genkey", Registrations::genkey);
        // <algorithm, key, text, signature> -> boolean: whether the signature is the text's under the public key, by
        // RS256 or ES256. The key is a JSON Web Key's text and the signature is in base64url, as a signed token and its
        // issuer write them (RFC 7515, 7517, 7518). A malformed signature is none, and so is any under a key the
        // algorithm does not take.
        Arest.register("crypt:verify", Registrations::verify);
        // object -> boolean: whether the platform holds a key
        Arest.register("crypt:keyed", x -> present(masterKey()) ? "T" : "F");
        // <request, credential, wait> -> <status, text, address>: a request as lambda writes it, a JSON object of its
        // method, address, query parameters and headers as [name, value] pairs, and body, sent once with no redirect
        // followed, after so many milliseconds where a wait is given; the
        // credential <header, encoding, the connection's Secret Reference as the store holds it>, or none. The reference
        // is opened under this host's key here and nowhere else, written in its encoding (base64, or as it was issued),
        // and carried after the value of the declared header of that name, its case aside, or in a header of its own.
        // Where no answer came the status is 0 and the text says why: "not sent: " where this host cannot send the
        // request, "not reached: " where no connection was made, else it may have arrived. Nothing answered quotes the
        // credential.
        Arest.register("fetch", Registrations::fetch);
        // <request, credential, wait> -> <status, text, address>, as fetch: the mail in a folder of a mail store on this
        // machine, as the JSON that mbox_read.py prints of it. The reference, opened here alone, names the store's INBOX
        // file; the path of the address names a folder beside it, /INBOX that file; and the parameters from, to and id
        // choose the mail. The folder is only read, and nothing answered says the file.
        Arest.register("mbox", Registrations::mbox);
        // type-and-value-and-store -> text: lambda's hook:write under the key
        Arest.register("hook:seal", x -> {
            String key = masterKey();
            if (!present(key)) throw new RuntimeException("hook:seal: there is no " + KEY + " to store a value through a Function with");
            return Arest.Ev("hook:write", new Object[] { key, Arest.at(x, 0), Arest.at(x, 1), Arest.at(x, 2) });
        });

        Arest.register("sqlite:exec", x -> {
            String path = text(Arest.at(x, 0));
            write(path, c -> { try (Statement st = c.createStatement()) { st.executeUpdate(text(Arest.at(x, 1))); } return null; });
            return path;
        });
        Arest.register("sqlite:run", Registrations::run);
        // a failed read names its statement, as sqlite:program's error names its step's
        Arest.register("sqlite:query", x -> {
            String q = text(Arest.at(x, 1));
            try { return sql(() -> read(text(Arest.at(x, 0)), q, Arest.seq(Arest.at(x, 2)))); }
            catch (RuntimeException e) {
                throw new RuntimeException("sqlite:query: " + e.getMessage() + " -- " + q.substring(0, Math.min(300, q.length())).replace('\n', ' '), e);
            }
        });
        Arest.register("sqlite:scratch", x -> sql(() -> {
            try (Connection c = open(":memory:", false)) {
                try (Statement st = c.createStatement()) { st.executeUpdate(text(Arest.at(x, 0))); }
                return query(c, text(Arest.at(x, 1)), Arest.seq(Arest.at(x, 2)), false);
            }
        }));
        Arest.register("sqlite:program", Registrations::program);
        Arest.register("sqlite:data_version", x -> sql(() -> {
            synchronized (Registrations.class) {
                return dataVersion(watched(text(x)));
            }
        }));
        Arest.register("sqlite:fresh", x -> {
            String path = text(x);
            unwatch(path);
            for (String p : new String[] { path, path + "-wal", path + "-shm", path + "-journal", path + ".commits" })
                io(() -> Files.deleteIfExists(Paths.get(p)));
            return path;
        });
        Arest.register("sqlite:install", x -> {
            String build = text(Arest.at(x, 0)), path = text(Arest.at(x, 1));
            if (Files.exists(Paths.get(path)))
                throw new RuntimeException("sqlite:install refuses: " + path + " exists; a store that exists is changed in place, never overwritten by a fresh build");
            unwatch(build); unwatch(path);
            io(() -> Files.move(Paths.get(build), Paths.get(path)));
            return path;
        });
        Arest.register("sqlite:copy", x -> {
            String from = text(Arest.at(x, 0)), to = text(Arest.at(x, 1));
            if (from.equals(to) || !Files.exists(Paths.get(from))) throw new RuntimeException("sqlite:copy refuses: nothing to copy from " + from + " to " + to);
            unwatch(to);
            for (String p : new String[] { to, to + "-wal", to + "-shm", to + "-journal" })
                io(() -> Files.deleteIfExists(Paths.get(p)));
            sql(() -> {
                try (Connection c = open(from, true); PreparedStatement st = c.prepareStatement("vacuum into ?")) {
                    st.setString(1, to);
                    st.execute();
                }
                return null;
            });
            return to;
        });
        // path -> text: the store's identity, its header's file change counter (bytes 24 to 27), which every commit
        // of a rollback-journal store moves, whoever commits; -1 where there is no file yet; in WAL mode, where no
        // commit moves it, a value that never repeats (compile:mark_commits, sqlite:scratch_if)
        Arest.register("sqlite:commits", x -> commits(text(x)));
        // <script ending in begin immediate, path, identity, script, sql, parameters> -> rows, or #moved: the rest run
        // only where the store's identity, read while the lock is held, is the one given (a check's put, compile:pt_run).
        // The header is read through a handle opened before the lock and closed after the connection: closing a file on
        // a POSIX system releases every lock the process holds on it, SQLite's among them.
        Arest.register("sqlite:scratch_if", x -> sql(() -> {
            try (Header h = Header.open(text(Arest.at(x, 1))); Connection c = open(":memory:", false)) {
                try (Statement st = c.createStatement()) { st.executeUpdate(text(Arest.at(x, 0))); }
                if (!h.identity().equals(text(Arest.at(x, 2)))) {
                    try (Statement st = c.createStatement()) { st.executeUpdate("rollback"); }
                    return "#moved";
                }
                try (Statement st = c.createStatement()) { st.executeUpdate(text(Arest.at(x, 3))); }
                return query(c, text(Arest.at(x, 4)), Arest.seq(Arest.at(x, 5)), false);
            }
        }));
        Arest.register("sqlite:replace", x -> {
            String build = text(Arest.at(x, 0)), path = text(Arest.at(x, 1));
            unwatch(build); unwatch(path); unwatch(path + ".prior");
            if (Files.exists(Paths.get(path))) {
                io(() -> Files.deleteIfExists(Paths.get(path + ".prior")));
                io(() -> Files.move(Paths.get(path), Paths.get(path + ".prior")));
            }
            io(() -> Files.move(Paths.get(build), Paths.get(path)));
            return path;
        });
    }

    static final java.util.concurrent.atomic.AtomicLong UNIQUE = new java.util.concurrent.atomic.AtomicLong();
    // a store's header, read through one handle (sqlite:commits, sqlite:scratch_if); no file, no handle
    static final class Header implements AutoCloseable {
        final java.io.RandomAccessFile r;
        Header(java.io.RandomAccessFile r) { this.r = r; }
        static Header open(String path) {
            java.io.File f = new java.io.File(path);
            if (!f.isFile()) return new Header(null);
            try { return new Header(new java.io.RandomAccessFile(f, "r")); }
            catch (java.io.FileNotFoundException e) { return new Header(null); }
        }
        String identity() {
            if (r == null) return "-1";
            byte[] h = new byte[100];
            int n = 0;
            try {
                r.seek(0);
                for (int k; n < 100 && (k = r.read(h, n, 100 - n)) > 0; ) n += k;
            } catch (java.io.IOException e) { throw new RuntimeException(e); }
            if (n < 100) return "-1";
            if (h[18] == 2 || h[19] == 2) return "wal:" + System.nanoTime() + ":" + UNIQUE.incrementAndGet();
            return Long.toString(((h[24] & 0xffL) << 24) | ((h[25] & 0xffL) << 16) | ((h[26] & 0xffL) << 8) | (h[27] & 0xffL));
        }
        public void close() {
            if (r != null) try { r.close(); } catch (java.io.IOException e) { throw new RuntimeException(e); }
        }
    }
    static String commits(String path) { try (Header h = Header.open(path)) { return h.identity(); } }

    // ---- the number ---------------------------------------------------------

    static Object round(Object x) {
        Object v = Arest.at(x, 0), s = Arest.at(x, 1);
        if (!(v instanceof Long)) throw new RuntimeException("round on non-number");
        if (!(s instanceof Long)) throw new RuntimeException("round to a non-integer scale");
        long n = (Long) v, scale = (Long) s;
        if (scale >= 0) return v;
        // a 64-bit number is under half of 10^20, so it rounds to 0 there and beyond
        if (scale <= -20) return Long.valueOf(0);
        java.math.BigInteger pow = java.math.BigInteger.TEN.pow((int) -scale);
        java.math.BigInteger[] qr = java.math.BigInteger.valueOf(n).divideAndRemainder(pow);
        java.math.BigInteger q = qr[0];
        if (qr[1].abs().shiftLeft(1).compareTo(pow) >= 0) q = q.add(java.math.BigInteger.valueOf(n < 0 ? -1 : 1));
        return Long.valueOf(q.multiply(pow).longValueExact());
    }

    // ---- crypt --------------------------------------------------------------

    // A function answers one value for one argument, so the iv is drawn from the key and the text.
    static Object encrypt(Object x) {
        Object key = Arest.at(x, 0);
        byte[] plain = text(Arest.at(x, 1)).getBytes(StandardCharsets.UTF_8);
        try {
            javax.crypto.Mac mac = javax.crypto.Mac.getInstance("HmacSHA256");
            mac.init(new SecretKeySpec(sha256(("iv " + text(key)).getBytes(StandardCharsets.UTF_8)), "HmacSHA256"));
            byte[] iv = java.util.Arrays.copyOf(mac.doFinal(plain), 12);
            Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
            c.init(Cipher.ENCRYPT_MODE, aesKey(key), new GCMParameterSpec(128, iv));
            byte[] sealed = c.doFinal(plain);
            // the platform answers ciphertext || tag; the atom carries iv || tag || ciphertext
            int body = sealed.length - 16;
            byte[] out = new byte[12 + sealed.length];
            System.arraycopy(iv, 0, out, 0, 12);
            System.arraycopy(sealed, body, out, 12, 16);
            System.arraycopy(sealed, 0, out, 28, body);
            return Base64.getEncoder().encodeToString(out);
        } catch (java.security.GeneralSecurityException e) {
            throw new RuntimeException("crypt:encrypt: " + e.getMessage());
        }
    }

    static Object decrypt(Object x) {
        byte[] all = Base64.getDecoder().decode(text(Arest.at(x, 1)));
        if (all.length < 28) throw new RuntimeException("crypt:decrypt on a ciphertext shorter than its iv and tag");
        byte[] sealed = new byte[all.length - 12];
        System.arraycopy(all, 28, sealed, 0, all.length - 28);
        System.arraycopy(all, 12, sealed, all.length - 28, 16);
        try {
            Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
            c.init(Cipher.DECRYPT_MODE, aesKey(Arest.at(x, 0)), new GCMParameterSpec(128, all, 0, 12));
            return new String(c.doFinal(sealed), StandardCharsets.UTF_8);
        } catch (java.security.GeneralSecurityException e) {
            throw new RuntimeException("crypt:decrypt: " + e.getMessage());
        }
    }

    static Object genkey(Object x) {
        String path = text(x);
        if (present(System.getenv(KEY))) throw new RuntimeException("crypt:genkey refuses: " + KEY + " is already set in the environment");
        Path p = Paths.get(path);
        String had = Files.exists(p) ? new String(io(() -> Files.readAllBytes(p)), StandardCharsets.UTF_8) : "";
        if (Pattern.compile("^\\s*" + KEY + "\\s*=", Pattern.MULTILINE).matcher(had).find())
            throw new RuntimeException("crypt:genkey refuses: " + KEY + " is already in " + path);
        byte[] raw = new byte[32];
        ENTROPY.nextBytes(raw);
        String key = Base64.getEncoder().encodeToString(raw);
        String line = (had.isEmpty() || had.endsWith("\n") ? "" : "\n") + KEY + "=" + key + "\n";
        io(() -> Files.write(p, line.getBytes(StandardCharsets.UTF_8),
            java.nio.file.StandardOpenOption.CREATE, java.nio.file.StandardOpenOption.APPEND));
        return hex(sha256(key.getBytes(StandardCharsets.UTF_8))).substring(0, 12);
    }

    static SecretKeySpec aesKey(Object key) {
        return new SecretKeySpec(sha256(text(key).getBytes(StandardCharsets.UTF_8)), "AES");
    }

    // what base64url says without padding, and no other writing of it
    static byte[] octets(Object s) {
        byte[] b = Base64.getUrlDecoder().decode((String) s);
        if (!Base64.getUrlEncoder().withoutPadding().encodeToString(b).equals(s))
            throw new IllegalArgumentException("not base64url");
        return b;
    }

    // a number, its octets as few as it takes
    static BigInteger whole(Object s) {
        byte[] b = octets(s);
        if (b[0] == 0) throw new IllegalArgumentException("a number with a leading zero");
        return new BigInteger(1, b);
    }

    static Object verify(Object x) {
        String algorithm = text(Arest.at(x, 0)), key = text(Arest.at(x, 1));
        String signed = text(Arest.at(x, 2)), signature = text(Arest.at(x, 3));
        boolean rsa = "RS256".equals(algorithm);
        if (!rsa && !"ES256".equals(algorithm))
            throw new RuntimeException("crypt:verify: this host knows no algorithm " + algorithm);
        try {
            Map<?, ?> k = (Map<?, ?>) Gui.Json.parse(key);
            KeySpec given;
            if (rsa) {
                BigInteger n = whole(k.get("n"));
                if (!"RSA".equals(k.get("kty")) || n.bitLength() < 2048 || n.bitLength() > 8192) return "F";
                given = new RSAPublicKeySpec(n, whole(k.get("e")));
            } else {
                byte[] px = octets(k.get("x")), py = octets(k.get("y"));
                if (!"EC".equals(k.get("kty")) || !"P-256".equals(k.get("crv"))) return "F";
                if (px.length != 32 || py.length != 32) return "F";
                AlgorithmParameters curve = AlgorithmParameters.getInstance("EC");
                curve.init(new ECGenParameterSpec("secp256r1"));
                ECPoint point = new ECPoint(new BigInteger(1, px), new BigInteger(1, py));
                given = new ECPublicKeySpec(point, curve.getParameterSpec(ECParameterSpec.class));
            }
            Signature check = Signature.getInstance(rsa ? "SHA256withRSA" : "SHA256withECDSAinP1363Format");
            check.initVerify(KeyFactory.getInstance(rsa ? "RSA" : "EC").generatePublic(given));
            check.update(signed.getBytes(StandardCharsets.UTF_8));
            return check.verify(octets(signature)) ? "T" : "F";
        } catch (GeneralSecurityException | RuntimeException e) { return "F"; }
    }

    static byte[] sha256(byte[] b) {
        try {
            return MessageDigest.getInstance("SHA-256").digest(b);
        } catch (java.security.NoSuchAlgorithmException e) {
            throw new RuntimeException(e);
        }
    }

    static String hex(byte[] d) {
        StringBuilder s = new StringBuilder();
        for (byte x : d) s.append(String.format("%02x", x));
        return s.toString();
    }

    // ---- sqlite -------------------------------------------------------------

    // path-and-sql-and-rows -> number: one prepared statement per row, # bound
    // as NULL, the count of rows run
    static Object run(Object x) {
        String path = text(Arest.at(x, 0)), statement = text(Arest.at(x, 1));
        Object[] rows = Arest.seq(Arest.at(x, 2));
        return write(path, c -> {
            int n = 0;
            try (PreparedStatement st = c.prepareStatement(statement)) {
                for (Object r : rows) {
                    bind(st, Arest.seq(r), true);
                    try { st.executeUpdate(); }
                    catch (SQLException e) { throw new SQLException(e.getMessage() + " -- row " + (n + 1) + " of " + rows.length); }
                    n++;
                }
            }
            return Long.valueOf(n);
        });
    }

    // A generated submit examines its offer and judges the write before it
    // calls sqlite:program. Reserve the store's writer before those reads so
    // an independent host cannot change the facts in the meantime. An idle
    // JDBC writer has an empty deferred transaction. Replace only this one
    // transaction, leaving the driver's mode for subsequent writes unchanged.
    private record Reservation(String path, Connection connection) {}
    private static final ThreadLocal<Reservation> RESERVED = new ThreadLocal<>();

    static <T> T submit(String path, Sql<T> evaluate) {
        return sql(() -> {
            Connection c;
            synchronized (Registrations.class) {
                c = kept(path) ? WRITERS.remove(key(path)) : null;
            }
            if (c == null || c.isClosed()) c = open(path, false);
            boolean reusable = false;
            try {
                if (c.getAutoCommit()) c.setAutoCommit(false);
                try (Statement st = c.createStatement()) {
                    st.execute("ROLLBACK");
                    st.execute("BEGIN IMMEDIATE");
                }
                RESERVED.set(new Reservation(path, c));
                try { return evaluate.get(); }
                finally {
                    // A stale or refused offer may never invoke a program.
                    boolean unused = RESERVED.get() != null;
                    RESERVED.remove();
                    if (unused) c.rollback();
                    reusable = kept(path);
                }
            } finally {
                synchronized (Registrations.class) {
                    if (!reusable || WRITERS.putIfAbsent(key(path), c) != null) c.close();
                }
            }
        });
    }

    // path-and-steps -> program-answer: the steps in order between one begin and
    // one commit. A step is <kind, sql, parameters, guard>, the last two
    // optional, each parameter bound and # bound as NULL. exec answers the rows
    // its statement changed (its statements, with no parameter); rows answers
    // its rows; fix runs its statement again until it changes nothing and
    // answers the rows it changed in all; refuse answers no row or stops the
    // program, which answers <refused, its step, its rows>; deny answers its
    // rows, and a row any deny step answers makes the program's answer
    // <denied, each <step, rows>>. A guard is a select, and the step it guards
    // is asked only when the guard answers a row. A refused or denied program
    // is rolled back; otherwise it answers <committed, each step's answer>.
    static Object program(Object x) {
        String path = text(Arest.at(x, 0));
        Object[] steps = Arest.seq(Arest.at(x, 1));
        synchronized (Registrations.class) {
            release();
            return sql(() -> {
                Reservation held = RESERVED.get();
                if (held != null && held.path.equals(path)) {
                    if (kept(path)) KEPT_WRITES++;
                    // programOn commits or rolls back before any post-commit call.
                    Object answer = programOn(held.connection, steps);
                    RESERVED.remove();
                    return answer;
                }
                if (kept(path)) { KEPT_WRITES++; return programOn(writer(path), steps); }
                try (Connection c = open(path, false)) {
                    c.setAutoCommit(false);
                    return programOn(c, steps);
                }
            });
        }
    }

    static Object[] programOn(Connection c, Object[] steps) throws SQLException {
        Object[] out;
        try {
            out = steps(c, steps);
            if ("committed".equals(out[0])) c.commit(); else c.rollback();
        } catch (SQLException | RuntimeException e) {
            try { c.rollback(); } catch (SQLException ignored) { }
            throw e;
        }
        if ("committed".equals(out[0])) published(c, steps, (Object[]) out[1]);
        return out;
    }

    // how much of a slow statement the profiler's line shows (AREST_PROFILE_STEP_CHARS, 220 where unset)
    // the least time a statement of a program takes for the profiler to show it (AREST_PROFILE_STEP_MS, 100 where unset)
    static final long STEP_NS = (System.getenv("AREST_PROFILE_STEP_MS") == null ? 100L : Long.parseLong(System.getenv("AREST_PROFILE_STEP_MS"))) * 1000000L;
    static final int STEP_CHARS = System.getenv("AREST_PROFILE_STEP_CHARS") == null ? 220 : Integer.parseInt(System.getenv("AREST_PROFILE_STEP_CHARS"));
    static Object[] steps(Connection c, Object[] steps) throws SQLException {
        List<Object> answers = new ArrayList<>(), denied = new ArrayList<>();
        int n = 0;
        for (Object step : steps) {
            n++;
            Object[] s = Arest.seq(step);
            String kind = text(s[0]), statement = text(s[1]);
            Object[] ps = s.length > 2 ? Arest.seq(s[2]) : new Object[0];
            String guard = s.length > 3 && !"fix".equals(kind) ? text(s[3]) : "";
            long began = Arest.PROFILE ? System.nanoTime() : 0;
            try {
                if (!guard.isEmpty() && query(c, guard, new Object[0], true).length == 0) { answers.add(new Object[0]); continue; }
                if ("exec".equals(kind) || "put".equals(kind)) {
                    long was = changes(c);
                    if (ps.length > 0) {
                        try (PreparedStatement st = c.prepareStatement(statement)) { bind(st, ps, "exec".equals(kind)); st.executeUpdate(); }
                    }
                    else { try (Statement st = c.createStatement()) { st.executeUpdate(statement); } }
                    answers.add(Long.valueOf(changes(c) - was));
                } else if ("rows".equals(kind)) {
                    answers.add(query(c, statement, ps, true));
                } else if ("fix".equals(kind)) {
                    long was = changes(c);
                    try (PreparedStatement st = c.prepareStatement(statement)) {
                        for (long before = -1; before != changes(c); ) { before = changes(c); bind(st, ps, true); st.executeUpdate(); }
                    }
                    answers.add(Long.valueOf(changes(c) - was));
                } else if ("refuse".equals(kind)) {
                    Object[] rows = query(c, statement, ps, true);
                    if (rows.length > 0) return new Object[] { "refused", Long.valueOf(n), rows };
                    answers.add(rows);
                } else if ("deny".equals(kind)) {
                    Object[] rows = query(c, statement, ps, true);
                    answers.add(rows);
                    if (rows.length > 0) denied.add(new Object[] { Long.valueOf(n), rows });
                } else {
                    throw new RuntimeException("no step of kind " + kind);
                }
                // under the profiler, each statement of a program that took a tenth of a second or more: measurement, no meaning
                if (Arest.PROFILE && System.nanoTime() - began >= STEP_NS)
                    System.err.println("program step " + n + " of " + steps.length + " (" + kind + ") " + (System.nanoTime() - began) / 1000000 + " ms, " + ps.length + " params: "
                        + statement.substring(0, Math.min(STEP_CHARS, statement.length())).replace('\n', ' '));
            } catch (SQLException | RuntimeException e) {
                throw new RuntimeException("sqlite:program, step " + n + " (" + kind + "): " + e.getMessage()
                    + " -- " + statement.substring(0, Math.min(300, statement.length())));
            }
        }
        if (!denied.isEmpty()) return new Object[] { "denied", denied.toArray() };
        return new Object[] { "committed", answers.toArray() };
    }

    static long changes(Connection c) throws SQLException {
        try (Statement st = c.createStatement(); ResultSet rs = st.executeQuery("select total_changes()")) {
            rs.next();
            return rs.getLong(1);
        }
    }

    // a statement's rows, each value the text SQLite gives it and NULL as #
    static Object[] query(Connection c, String statement, Object[] ps, boolean hashIsNull) throws SQLException {
        try (PreparedStatement st = c.prepareStatement(statement)) {
            bind(st, ps, hashIsNull);
            try (ResultSet rs = st.executeQuery()) {
                int w = rs.getMetaData().getColumnCount();
                List<Object> out = new ArrayList<>();
                while (rs.next()) {
                    Object[] r = new Object[w];
                    for (int i = 0; i < w; i++) { String v = rs.getString(i + 1); r[i] = v == null ? "#" : v; }
                    out.add(r);
                }
                return out.toArray();
            }
        }
    }

    static void bind(PreparedStatement st, Object[] ps, boolean hashIsNull) throws SQLException {
        for (int i = 0; i < ps.length; i++) {
            Object v = ps[i];
            if (v instanceof Object[]) throw new RuntimeException("a sequence where a value belongs");
            if (hashIsNull && "#".equals(v)) st.setNull(i + 1, java.sql.Types.NULL);
            else if (v instanceof Long) st.setLong(i + 1, (Long) v);
            else st.setString(i + 1, (String) v);
        }
    }

    interface Work<T> { T on(Connection c) throws SQLException; }

    // one write call, one transaction
    static <T> T write(String path, Work<T> work) {
        synchronized (Registrations.class) {
            release();
            return sql(() -> {
                if (kept(path)) { KEPT_WRITES++; return writeOn(writer(path), work); }
                try (Connection c = open(path, false)) {
                    c.setAutoCommit(false);
                    return writeOn(c, work);
                }
            });
        }
    }

    static <T> T writeOn(Connection c, Work<T> work) throws SQLException {
        T out;
        try {
            out = work.on(c);
            c.commit();
        } catch (SQLException | RuntimeException e) {
            try { c.rollback(); } catch (SQLException ignored) { }
            throw e;
        }
        published(c, null, null);
        return out;
    }

    // Optional transport observation. No change record is created without
    // a listener. A failed observer cannot change a committed verdict.
    interface CommitObserver { void committed(Connection c, Object[] steps, Object[] results); }
    static volatile CommitObserver observer;

    private static void published(Connection c, Object[] steps, Object[] results) {
        CommitObserver sink = observer;
        if (sink != null) sink.committed(c, steps, results);
    }

    static long dataVersion(Connection c) throws SQLException {
        try (Statement st = c.createStatement(); ResultSet rs = st.executeQuery("pragma data_version")) {
            rs.next();
            return rs.getLong(1);
        }
    }

    // The idle writer observes changes by *other* connections. Its own
    // commits are observed above. End any read transaction immediately.
    // An unretained or read-only host uses the ordinary shared watcher.
    record Stamp(Connection connection, long version) {}
    static synchronized Stamp sample(String path, boolean writing) {
        return sql(() -> {
            if (writing && kept(path) && Files.isRegularFile(Paths.get(path))) {
                Connection c = writer(path);
                try { return new Stamp(c, dataVersion(c)); }
                finally { c.rollback(); }
            }
            Connection c = watched(path);
            return new Stamp(c, dataVersion(c));
        });
    }

    static Connection open(String path, boolean readOnly) throws SQLException {
        Properties p = new Properties();
        // SQLITE_OPEN_READONLY, or SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE
        p.setProperty("open_mode", readOnly ? "1" : "6");
        // another process can be writing to the same store: a statement waits that long for it, on every host alike
        p.setProperty("busy_timeout", "30000");
        return DriverManager.getConnection("jdbc:sqlite:" + path, p);
    }

    // PRAGMA data_version moves when ANOTHER connection commits, so it is asked
    // on a connection kept for that alone, one per path, closed before its file
    // is removed or renamed. Its map is read and changed under the class's monitor, as READERS and WRITERS are: a
    // router answers its messages on several threads, and two that asked at once each found no connection, each
    // opened one, and the second put replaced the first, which nothing then closed. MEASURED: after a tool listing
    // and a prompt listing sent together, as a client sends them when it connects, the registry's store could not
    // be renamed for as long as the router lived (2026-11-13).
    static final Map<String, Connection> WATCHED = new HashMap<>();

    static synchronized Connection watched(String path) throws SQLException {
        Connection c = WATCHED.get(path);
        if (c == null) { c = open(path, true); WATCHED.put(path, c); }
        return c;
    }

    static synchronized void unwatch(String path) {
        Connection c = WATCHED.remove(path);
        if (c != null) try { c.close(); } catch (SQLException ignored) { }
        unread(path);
    }

    // A read is a statement on the store's one read-only connection, kept open: a connection opened for each statement
    // parses the store's whole schema again (17-18 ms on an app's store, against 0.5 ms for a statement that reads no
    // table). Autocommit gives every statement its own read transaction, so it sees what any connection committed, and
    // SQLite parses the schema again itself when another connection changes it. On Windows an open connection keeps its
    // file from being replaced or removed, so whatever replaces, moves or removes a store closes it first (unwatch).
    static final Map<String, Connection> READERS = new HashMap<>();

    // The reads of one call share a read transaction: outside one, SQLite locks and unlocks the file and reads its header
    // for every statement, which is most of what a read by key costs. A transaction ends with its call, before any write,
    // since a commit waits for its readers, and after SHARED ms, so a long call keeps no writer waiting for long.
    static final long SHARED = 100;
    private static final Map<Connection, Long> BEGUN = new HashMap<>();
    private static int calls = 0;

    static <T> T during(java.util.function.Supplier<T> work) {
        synchronized (Registrations.class) { calls++; }
        try { return work.get(); }
        finally { synchronized (Registrations.class) { if (--calls == 0) release(); } }
    }

    // The time that a call waits for an outside service belongs to the other calls (Turn). It holds no read transaction,
    // which would keep every writer waiting.
    static <T> T outside(java.util.concurrent.Callable<T> wait) throws Exception {
        boolean inside;
        synchronized (Registrations.class) {
            inside = calls > 0;
            if (inside) calls--;
            release();
        }
        try { return Turn.aside(wait); }
        finally { if (inside) synchronized (Registrations.class) { calls++; } }
    }

    private static Connection shared(Connection c) throws SQLException {
        if (calls == 0) return c;
        Long since = BEGUN.get(c);
        long now = System.nanoTime() / 1000000;
        if (since != null && now - since <= SHARED) return c;
        try (Statement st = c.createStatement()) {
            if (since != null) { BEGUN.remove(c); st.execute("COMMIT"); }
            st.execute("BEGIN");
        }
        BEGUN.put(c, now);
        return c;
    }

    static synchronized void release() {
        for (Connection c : BEGUN.keySet())
            try (Statement st = c.createStatement()) { st.execute("COMMIT"); } catch (SQLException ignored) { }
        BEGUN.clear();
    }

    // the least time a read takes for the profiler to show it (AREST_PROFILE_READ_MS, 20 where unset)
    static final long READ_MS = System.getenv("AREST_PROFILE_READ_MS") == null ? 20L : Long.parseLong(System.getenv("AREST_PROFILE_READ_MS"));
    // under the profiler, each read that took 20 ms or more, its time and the head of its statement: measurement, no meaning
    static synchronized Object[] read(String path, String statement, Object[] ps) throws SQLException {
        if (!Arest.PROFILE) return read0(path, statement, ps);
        long began = System.nanoTime();
        Object[] rows = read0(path, statement, ps);
        long ms = (System.nanoTime() - began) / 1000000;
        if (ms >= READ_MS) System.err.println("read " + ms + " ms, " + rows.length + " rows: "
            + statement.substring(0, Math.min(STEP_CHARS, statement.length())).replace('\n', ' '));
        return rows;
    }

    static Object[] read0(String path, String statement, Object[] ps) throws SQLException {
        if (!kept(path)) {
            try (Connection c = open(path, true)) { return query(c, statement, ps, false); }
        }
        String key = key(path);
        Connection c = READERS.get(key);
        if (c == null) { c = open(path, true); READERS.put(key, c); }
        KEPT_READS++;
        try {
            return query(shared(c), statement, ps, false);
        } catch (SQLException e) {
            // SQLite reads the schema again when a statement steps, not when it is prepared, so on a kept connection
            // a statement over what another connection created, dropped or altered since fails to compile (no such
            // table, a column count). It is asked once more on a connection opened for it, which reads the schema as
            // it stands; a statement that is wrong fails there the same way.
            READERS.remove(key);
            BEGUN.remove(c);
            try { c.close(); } catch (SQLException ignored) { }
            c = open(path, true);
            READERS.put(key, c);
            return query(c, statement, ps, false);
        }
    }

    static synchronized void unread(String path) {
        if (!kept(path)) return;
        String key = key(path);
        Connection c = READERS.remove(key);
        if (c != null) { BEGUN.remove(c); try { c.close(); } catch (SQLException ignored) { } }
        Connection w = WRITERS.remove(key);
        if (w != null) {
            try { w.rollback(); } catch (SQLException ignored) { }
            try { w.close(); } catch (SQLException ignored) { }
        }
    }

    // Only a store that is a file keeps its connections: `:memory:` (or a URI) is a new database for every connection.
    // A kept connection is this host's optimization, not lambda's: under AREST_NO_OVERRIDE, the one switch for them
    // all, every statement opens its own. KEPT_READS and KEPT_WRITES count what the kept ones ran, for the profile.
    static long KEPT_READS = 0, KEPT_WRITES = 0;
    static boolean kept(String path) {
        return !Arest.NO_OVERRIDE && !path.isEmpty() && !path.startsWith(":") && !path.startsWith("file:");
    }

    static String key(String path) { return Paths.get(path).toAbsolutePath().normalize().toString(); }

    // A write is one transaction on the store's one read-write connection, kept open like a read's: it begins when the
    // write's first statement runs and ends at its commit or rollback, so between writes it holds no lock.
    static final Map<String, Connection> WRITERS = new HashMap<>();

    static synchronized Connection writer(String path) throws SQLException {
        String key = key(path);
        Connection c = WRITERS.get(key);
        if (c == null || c.isClosed()) {
            c = open(path, false);
            c.setAutoCommit(false);
            WRITERS.put(key, c);
        }
        return c;
    }

    // ---- env:seal -----------------------------------------------------------

    static Object envSeal(Object x) {
        Path p = Paths.get(text(Arest.at(x, 0)));
        int off = Integer.parseInt(text(Arest.at(x, 1))), len = Integer.parseInt(text(Arest.at(x, 2)));
        if (!".env".equals(String.valueOf(p.getFileName())))
            throw new RuntimeException("env:seal reads a file named .env and no other: " + p);
        byte[] all = io(() -> Files.readAllBytes(p));
        if (off < 1 || len < 0 || off + len >= all.length || all[off - 1] != '\'' || all[off + len] != '\'')
            throw new RuntimeException("env:seal: " + p + " is not as it was compiled from; compile the app again");
        String key = masterKey();
        if (!present(key))
            throw new RuntimeException("env:seal: there is no " + KEY + " to store a value of " + p + " through crypt:encrypt");
        return encrypt(new Object[] { key, new String(all, off, len, StandardCharsets.UTF_8).replace("''", "'") });
    }

    // ---- fetch --------------------------------------------------------------

    // The registered function takes the method verbatim, including PATCH. Nothing it answers quotes the credential: where
    // a reply does, it says the reference the store holds.
    private static final class Transport {
        static final java.net.http.HttpClient HTTP = java.net.http.HttpClient.newBuilder()
            .connectTimeout(java.time.Duration.ofSeconds(15))
            .followRedirects(java.net.http.HttpClient.Redirect.NEVER)
            .version(java.net.http.HttpClient.Version.HTTP_1_1).build();
    }

    static Object fetch(Object x) {
        String url = "", held = "";
        String[] opened = {};
        try {
            Object parsed = Gui.Json.parse(text(Arest.at(x, 0)));
            if (!(parsed instanceof Map)) return new Object[] { "0", "not sent: the request is not a JSON object", url };
            Map<?, ?> req = (Map<?, ?>) parsed;
            String method = req.get("method") == null ? "GET" : String.valueOf(req.get("method"));
            url = addressed(req);
            List<String[]> headers = new ArrayList<String[]>();
            for (Object[] hv : rowsOf(req.get("headers")))
                headers.add(new String[] { String.valueOf(hv[0]), hv.length > 1 && hv[1] != null ? String.valueOf(hv[1]) : "" });
            Object[] cred = Arest.seq(Arest.at(x, 1));
            if (cred.length >= 3 && present(text(cred[2])) && !"#".equals(text(cred[2]))) {
                String plain = opened(text(cred[2])), encoding = text(cred[1]), secret = plain;
                if ("base64".equals(encoding)) plain = Base64.getEncoder().encodeToString(plain.getBytes(StandardCharsets.UTF_8));
                else if (present(encoding) && !"#".equals(encoding))
                    return new Object[] { "0", "not sent: the credential encoding the connection declares, " + encoding + ", is not one written", url };
                String name = text(cred[0]);
                boolean put = false;
                for (String[] h : headers)
                    if (h[0].equalsIgnoreCase(name)) { h[1] = h[1].isEmpty() ? plain : h[1] + " " + plain; put = true; }
                if (!put) headers.add(new String[] { name, plain });
                held = text(cred[2]);
                opened = new String[] { plain, secret };
            }
            java.net.http.HttpRequest.Builder request = java.net.http.HttpRequest.newBuilder(java.net.URI.create(url))
                // as long as the services' own clients wait: an answer that is written as it is thought out takes minutes
                .timeout(java.time.Duration.ofMinutes(10));
            boolean typed = false;
            for (String[] h : headers) {
                request.setHeader(h[0], h[1]);
                if ("content-type".equalsIgnoreCase(h[0])) typed = true;
            }
            Object body = req.get("body");
            java.net.http.HttpRequest.BodyPublisher bytes = java.net.http.HttpRequest.BodyPublishers.noBody();
            if (body != null && !String.valueOf(body).isEmpty()) {
                if (!typed) request.setHeader("Content-Type", "text/plain;charset=UTF-8");
                bytes = java.net.http.HttpRequest.BodyPublishers.ofString(String.valueOf(body), StandardCharsets.UTF_8);
            }
            Object[] given = Arest.seq(x);
            java.net.http.HttpRequest ready = request.method(method, bytes).build();
            java.net.http.HttpResponse<String> reply = outside(() -> {
                if (given.length > 2) Thread.sleep(Long.parseLong(String.valueOf(given[2])));
                return Transport.HTTP.send(ready, java.net.http.HttpResponse.BodyHandlers.ofString(StandardCharsets.UTF_8));
            });
            String said = reply.body();
            for (String o : opened) if (present(o)) said = said.replace(o, held);
            // A REFUSED CALL SAYS WHY IN THE HOST'S LOG. The store keeps a Response's status and never its body
            // (federation.md: a body can carry what the read never declared to take), so what a provider says of a
            // request it refused, which only its text says, would be lost. A status from 400 up is written here: the
            // method, the address without its query, and the start of the reply on one line, the credential said by
            // its reference as everywhere.
            if (reply.statusCode() >= 400) {
                String where = url.indexOf('?') < 0 ? url : url.substring(0, url.indexOf('?'));
                for (String o : opened) if (present(o)) where = where.replace(o, held);
                String line = said.replaceAll("\\s+", " ").trim();
                System.err.println("fetch: " + method + " " + where + " answered " + reply.statusCode() + ": "
                    + (line.length() > 800 ? line.substring(0, 800) + " ..." : line));
            }
            return new Object[] { String.valueOf(reply.statusCode()), said, url };
        } catch (Unsent e) {
            return new Object[] { "0", "not sent: " + e.getMessage(), url };
        } catch (IllegalArgumentException e) {
            // Header validation exceptions can contain a credential.
            return new Object[] { "0", "not sent: invalid HTTP request", url };
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            return new Object[] { "0", "interrupted", url };
        } catch (java.net.ConnectException | java.net.http.HttpConnectTimeoutException | javax.net.ssl.SSLHandshakeException e) {
            return new Object[] { "0", "not reached: " + e.getClass().getSimpleName() + (e.getMessage() == null ? "" : ": " + e.getMessage()), url };
        } catch (Exception e) {
            return new Object[] { "0", e.getClass().getSimpleName() + (e.getMessage() == null ? "" : ": " + e.getMessage()), url };
        }
    }

    // why this host cannot send a request as things stand
    private static final class Unsent extends RuntimeException {
        Unsent(String why) { super(why, null, false, false); }
    }

    // a request's address with each query parameter that has a value
    static String addressed(Map<?, ?> req) {
        String address = String.valueOf(req.get("address"));
        StringBuilder qs = new StringBuilder();
        for (Object[] nv : rowsOf(req.get("params"))) {
            if (nv.length < 2 || nv[1] == null) continue;
            if (qs.length() > 0) qs.append('&');
            qs.append(java.net.URLEncoder.encode(String.valueOf(nv[0]), StandardCharsets.UTF_8)).append('=')
              .append(java.net.URLEncoder.encode(String.valueOf(nv[1]), StandardCharsets.UTF_8));
        }
        return address + (qs.length() == 0 ? "" : (address.indexOf('?') >= 0 ? "&" : "?") + qs);
    }

    // what a connection's Secret Reference holds, opened under this host's key
    static String opened(String sealed) {
        String key = masterKey();
        if (!present(key)) throw new Unsent("this host holds no " + KEY + " to open the connection's Secret Reference");
        try { return String.valueOf(decrypt(new Object[] { key, sealed })); }
        catch (RuntimeException e) { throw new Unsent("the connection's Secret Reference does not open under this host's " + KEY); }
    }

    // ---- mbox ---------------------------------------------------------------

    static Object mbox(Object x) {
        String url = "";
        try {
            Object parsed = Gui.Json.parse(text(Arest.at(x, 0)));
            if (!(parsed instanceof Map)) throw new Unsent("the request is not a JSON object");
            Map<?, ?> req = (Map<?, ?>) parsed;
            url = addressed(req);
            if (!"GET".equals(String.valueOf(req.get("method")))) throw new Unsent("a mailbox is only read");
            Object[] cred = Arest.seq(Arest.at(x, 1));
            if (cred.length < 3 || !present(text(cred[2])) || "#".equals(text(cred[2])))
                throw new Unsent("the connection carries no Secret Reference that names a mailbox");
            java.io.File folder = folder(new java.io.File(opened(text(cred[2]))), String.valueOf(req.get("address")));
            String python = System.getenv("AREST_PYTHON");
            ProcessBuilder pb = new ProcessBuilder(present(python) ? python : "python", "-I", Compile.here() + "/mbox_read.py");
            Map<String, String> env = pb.environment();
            env.put("ARE_MBOX", folder.getPath());
            for (String k : new String[] { "from", "to", "id" }) {
                env.remove("ARE_" + k.toUpperCase());
                for (Object[] nv : rowsOf(req.get("params")))
                    if (nv.length > 1 && nv[1] != null && k.equals(nv[0])) env.put("ARE_" + k.toUpperCase(), String.valueOf(nv[1]));
            }
            Process p;
            try { p = pb.start(); }
            catch (java.io.IOException e) { throw new Unsent("this host has no Python to read a mailbox with"); }
            p.getOutputStream().close();
            java.util.concurrent.Future<String> mail = said(p.getInputStream()), why = said(p.getErrorStream());
            if (!outside(() -> p.waitFor(500, java.util.concurrent.TimeUnit.SECONDS))) {
                p.destroyForcibly();
                throw new Unsent("the mailbox was not read in 500 seconds");
            }
            if (p.exitValue() == 0) return new Object[] { "200", mail.get(), url };
            // What Python raised may quote a mail, so only its name is said.
            java.util.regex.Matcher name = Pattern.compile("(?m)^([A-Za-z_][A-Za-z0-9_.]*)(?::.*)?\\s*\\z").matcher(why.get());
            throw new Unsent("the mailbox was not read" + (name.find() ? ": " + name.group(1) : ""));
        } catch (Unsent e) {
            return new Object[] { "0", "not sent: " + e.getMessage(), url };
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            return new Object[] { "0", "interrupted", url };
        } catch (Exception e) {
            return new Object[] { "0", "not sent: " + e.getClass().getSimpleName(), url };
        }
    }

    // the folder that the path of an address names in the mail store of an INBOX file
    static java.io.File folder(java.io.File inbox, String address) throws java.io.IOException {
        if (!inbox.isFile()) throw new Unsent("the mailbox that the connection's Secret Reference names is not on this machine");
        int host = address.indexOf("://"), path = address.indexOf('/', host < 0 ? 0 : host + 3);
        String name = path < 0 ? "" : address.substring(path + 1).split("[?#]", 2)[0];
        name = java.net.URLDecoder.decode(name.replace("+", "%2B"), StandardCharsets.UTF_8);
        if (name.isEmpty() || "INBOX".equals(name)) return inbox;
        java.io.File store = inbox.getCanonicalFile().getParentFile(), folder = new java.io.File(store, name).getCanonicalFile();
        if (!folder.toPath().startsWith(store.toPath()) || !folder.isFile()) throw new Unsent("the mail store has no folder " + name);
        return folder;
    }

    // what a stream says to its end, read beside what goes on
    static java.util.concurrent.Future<String> said(java.io.InputStream in) {
        java.util.concurrent.FutureTask<String> all =
            new java.util.concurrent.FutureTask<String>(() -> new String(in.readAllBytes(), StandardCharsets.UTF_8));
        Thread t = new Thread(all);
        t.setDaemon(true);
        t.start();
        return all;
    }

    // a JSON array of arrays as its rows; anything else as none
    static List<Object[]> rowsOf(Object v) {
        List<Object[]> out = new ArrayList<Object[]>();
        if (v instanceof Object[]) for (Object r : (Object[]) v) if (r instanceof Object[]) out.add((Object[]) r);
        return out;
    }

    // ---- the atoms ----------------------------------------------------------

    static String text(Object x) {
        if (x instanceof Object[]) throw new RuntimeException("a sequence where a text belongs");
        return String.valueOf(x);
    }

    static boolean present(String s) { return s != null && !s.isEmpty(); }

    interface Io<T> { T get() throws java.io.IOException; }
    interface Sql<T> { T get() throws SQLException; }

    static <T> T io(Io<T> f) {
        try { return f.get(); } catch (java.io.IOException e) { throw new RuntimeException(e.toString()); }
    }

    static <T> T sql(Sql<T> f) {
        try { return f.get(); } catch (SQLException e) { throw new RuntimeException(e.getMessage()); }
    }
}
