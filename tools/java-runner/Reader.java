import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;

// ============================ the lambda READER ================================
// The lambda, the case table and the carriers READ AT RUNTIME, replacing
// compose.py's generated Composed.g.java.
//
// That generator exists because the JVM caps a method at 64 KB and the lambda is
// one 1.1 MB tuple literal, so it split the tuple at top-level commas into
// slice methods and hoisted oversized subexpressions into helpers. It is
// syntax-only and every lambda byte appears verbatim -- an honest program, and
// 2.16 MB of generated source that javac had to compile on every lambda edit.
//
// A parser has no method-size problem. This is the same reader engine/rust and
// rust-station now carry, in this platform's terms: A is a String, N an
// Long, PHI an empty Object[], K an Object[]{"CONST", x}, and SN an
// Object[]. Same grammar, same four names, same order.
//
//     file := '(' item,* ')'  |  stmt*
//     item := STRING | DEF(STRING, expr)
//     stmt := DEF(STRING, expr); | DOC(STRING); | PART(STRING);
//     expr := A(STRING) | N(INT) | K(expr) | PHI() | S(expr,*)
//
// A sequence is S of any length: its parentheses are the one statement of how
// many elements it has.
public final class Reader {
    private final byte[] b;
    private int i;
    private String def = "";
    private final List<String> arity = new ArrayList<>();

    private Reader(byte[] src) {
        this.b = src;
        this.i = 0;
    }

    private void ws() {
        while (i < b.length && Character.isWhitespace((char) b[i])) i++;
    }

    private boolean eat(String s) {
        ws();
        byte[] t = s.getBytes(StandardCharsets.UTF_8);
        if (i + t.length > b.length) return false;
        for (int k = 0; k < t.length; k++) if (b[i + k] != t[k]) return false;
        i += t.length;
        return true;
    }

    private String string() {
        ws();
        if (i >= b.length || b[i] != '"') return null;
        i++;
        StringBuilder out = new StringBuilder();
        while (i < b.length) {
            byte c = b[i];
            // a line break in a text is written \n or \r, never raw, as every host's reader takes it
            if (c == '\n' || c == '\r') throw new RuntimeException("lambda reader: a raw line break inside a text in " + def + " at byte " + i);
            if (c == '\\' && i + 1 < b.length) {
                // the escapes the base uses: quotes, newlines, backslashes, CRs
                // and one \x1f (derive:txn_surrogate's unit separator)
                byte e = b[i + 1];
                i += 2;
                switch (e) {
                    case 'n': out.append('\n'); break;
                    case 'r': out.append('\r'); break;
                    case 't': out.append('\t'); break;
                    case '0': out.append('\0'); break;
                    // a UTF-16 unit in four hex digits, as every host's string literal reads it
                    // (quote_str:ctls names the control characters so)
                    case 'u':
                        if (i + 3 < b.length) {
                            try {
                                out.append((char) Integer.parseInt(new String(b, i, 4, StandardCharsets.UTF_8), 16));
                                i += 4;
                                break;
                            } catch (NumberFormatException ignored) { }
                        }
                        out.append('u');
                        break;
                    case 'x':
                        if (i + 1 < b.length) {
                            String h = new String(b, i, 2, StandardCharsets.UTF_8);
                            try {
                                out.append((char) Integer.parseInt(h, 16));
                                i += 2;
                            } catch (NumberFormatException ignored) { }
                        }
                        break;
                    default: out.append((char) e);
                }
                continue;
            }
            if (c == '"') {
                i++;
                return out.toString();
            }
            int len = 1;
            if ((c & 0x80) != 0) {
                if ((c & 0xE0) == 0xC0) len = 2;
                else if ((c & 0xF0) == 0xE0) len = 3;
                else if ((c & 0xF8) == 0xF0) len = 4;
            }
            out.append(new String(b, i, Math.min(len, b.length - i), StandardCharsets.UTF_8));
            i += len;
        }
        return null;
    }

    // what the grammar wanted where the text does not give it: fatal, since a form read as null is a
    // different program in this host from the one every other host reads
    private RuntimeException malformed(String wanted) {
        return new RuntimeException("lambda reader: " + wanted + " in " + def + " at byte " + i + ": "
            + new String(b, i, Math.min(60, b.length - i), StandardCharsets.UTF_8));
    }

    private void close() { if (!eat(")")) throw malformed("a closing paren"); }

    private Object expr() {
        ws();
        if (eat("PHI(")) { close(); return Arest.PHI(); }
        if (eat("A(")) { String s = string(); if (s == null) throw malformed("a string"); close(); return Arest.A(s); }
        if (eat("N(")) {
            ws();
            int st = i;
            if (i < b.length && b[i] == '-') i++;
            while (i < b.length && b[i] >= '0' && b[i] <= '9') i++;
            long n = Long.parseLong(new String(b, st, i - st, StandardCharsets.UTF_8));
            close();
            return Arest.N(n);
        }
        if (eat("K(")) {
            int at = i - 2;
            Object x = expr();
            if (!eat(")")) {
                int n = 1;
                while (eat(",")) { expr(); n++; }
                eat(")");
                arity.add("K with " + n + " elements in " + def + " at byte " + at);
            }
            return Arest.K(x);
        }
        ws();
        if (eat("S(")) {
            List<Object> parts = new ArrayList<>();
            while (true) {
                ws();
                if (i < b.length && b[i] == ')') { i++; break; }
                if (!parts.isEmpty() && !eat(",")) throw malformed("a comma or a closing paren");
                parts.add(expr());
            }
            return parts.toArray();
        }
        throw malformed("A, N, K, PHI or S");
    }

    // Read one file and register it, in file order. A file that is missing or
    // does not parse is FATAL, never skipped: a station that quietly registers
    // nothing answers <refused> to every case, which reads as silence rather
    // than as an error.
    //
    // An entry file may name its PARTS: `PART("lambda/read");` loads that file, relative to the entry's directory, at
    // that point, then goes on. A part names no parts. What was read as the entry (module:text) is its text and then
    // each part's text in the order named, joined with nothing.
    public static void load(String path) {
        byte[] src = read(path);
        StringBuilder text = new StringBuilder(new String(src, StandardCharsets.UTF_8));
        java.nio.file.Path dir = Paths.get(path).toAbsolutePath().getParent();
        each(src, path, Arest::DEF, part -> {
            String pp = dir.resolve(part).toString();
            byte[] ps = read(pp);
            text.append(new String(ps, StandardCharsets.UTF_8));
            each(ps, pp, Arest::DEF, null);
        });
        LOADED.put(path, text.toString());
    }

    static byte[] read(String path) {
        try {
            return Files.readAllBytes(Paths.get(path));
        } catch (Exception e) {
            throw new RuntimeException("lambda reader: cannot read " + path + ": " + e);
        }
    }

    // The text of each file read, as it was read, by the path it was read from (module:text answers lambda's).
    public static final java.util.Map<String, String> LOADED = new java.util.HashMap<String, String>();

    // A carrier's text to the <CELL, name, body> list DEF would have made of it,
    // registering nothing (carrier:cells).
    public static Object[] cells(String text) {
        List<Object> out = new ArrayList<>();
        each(text.getBytes(StandardCharsets.UTF_8), "carrier text",
             (name, body) -> out.add(new Object[] { "CELL", name, body }), null);
        return out.toArray();
    }

    private static void each(byte[] src, String what, java.util.function.BiConsumer<String, Object> def,
                             java.util.function.Consumer<String> part) {
        Reader p = new Reader(src);
        // TWO FORMS. One parenthesized literal of elements, comma-separated; or one statement each, `DEF("name",
        // body);` defining and `DOC("text");` defining nothing. A file is the second where it does not open with
        // a paren.
        p.ws();
        if (p.i < p.b.length && p.b[p.i] != '(') {
            while (true) {
                p.ws();
                if (p.i >= p.b.length) break;
                if (p.eat("DEF(")) {
                    String name = p.string();
                    if (!p.eat(",")) throw new RuntimeException("lambda reader: " + what + " bad DEF");
                    p.def = name;
                    Object body = p.expr();
                    p.close();
                    if (!p.eat(";")) throw new RuntimeException("lambda reader: " + what + ": DEF " + name + " is not ended by ';'");
                    def.accept(name, body);
                    continue;
                }
                if (p.eat("DOC(")) {
                    p.string();
                    p.close();
                    if (!p.eat(";")) throw new RuntimeException("lambda reader: " + what + ": a DOC is not ended by ';' at byte " + p.i);
                    continue;
                }
                if (p.eat("PART(")) {
                    String name = p.string();
                    p.close();
                    if (!p.eat(";")) throw new RuntimeException("lambda reader: " + what + ": PART(\"" + name + "\") is not ended by ';'");
                    if (part == null) throw new RuntimeException("lambda reader: " + what + ": PART(\"" + name + "\") in a part: a part names no parts");
                    part.accept(name);
                    continue;
                }
                throw new RuntimeException("lambda reader: " + what + " is not the DEF grammar at byte " + p.i + ": "
                    + new String(p.b, p.i, Math.min(80, p.b.length - p.i), StandardCharsets.UTF_8));
            }
            if (!p.arity.isEmpty())
                throw new RuntimeException("lambda reader: " + what + ": " + p.arity.size() + " K constructors not of one element:\n  "
                    + String.join("\n  ", p.arity));
            return;
        }
        if (!p.eat("(")) throw new RuntimeException("lambda reader: " + what + " does not open with a paren");
        while (true) {
            p.ws();
            if (p.i >= p.b.length) throw new RuntimeException("lambda reader: " + what + " never closes its opening paren");
            // the file's one tuple closes once, at its end
            if (p.b[p.i] == ')') {
                p.i++;
                p.ws();
                if (p.i < p.b.length) throw new RuntimeException("lambda reader: " + what + " has text after its closing paren, at byte " + p.i);
                break;
            }
            if (p.b[p.i] == '"') { p.string(); p.eat(","); continue; }
            if (p.eat("DEF(")) {
                String name = p.string();
                if (!p.eat(",")) throw new RuntimeException("lambda reader: " + what + " bad DEF");
                p.def = name;
                Object body = p.expr();
                p.close();
                p.eat(",");
                def.accept(name, body);
                continue;
            }
            throw new RuntimeException("lambda reader: " + what + " is not the DEF grammar at byte " + p.i + ": "
                + new String(p.b, p.i, Math.min(80, p.b.length - p.i), StandardCharsets.UTF_8));
        }
        if (!p.arity.isEmpty())
            throw new RuntimeException("lambda reader: " + what + ": " + p.arity.size() + " K constructors not of one element:\n  "
                + String.join("\n  ", p.arity));
    }

    public static String path(String var, String dflt) {
        String v = System.getenv(var);
        return (v == null || v.isEmpty()) ? dflt : v;
    }

    // THE BASE A MODULE COMPOSES IS NAMED, NOT READ. The base is the store a compile-store of
    // the metamodel writes (tools/base, built, never tracked); where dir holds it, the cells name it in
    // state:base_db and lambda reads it whole at boot (main:boot: store:base_boot), its schema from _defs
    // and its facts from _readings. A directory with no store composes no base, which is how the base is
    // built: compile-store of the metamodel into an empty tools/base composes nothing and writes it.
    public static void loadBase(String dir, String lambda) {
        // AREST_STORE_DB, set, names the database a read is answered over (state:store_db, as a served store's cells name it); unset, the store is the one held in memory, as the unit tests and the case table need it
        String storeDb = path("AREST_STORE_DB", "");
        if (!storeDb.isEmpty()) {
            java.nio.file.Path s = Paths.get(storeDb);
            if (!Files.isRegularFile(s)) throw new RuntimeException("AREST_STORE_DB names no database: " + storeDb);
            Arest.CELLS.add(new Object[] { "CELL", "state:store_db", s.toAbsolutePath().toString().replace('\\', '/') });
        }
        java.nio.file.Path db = Paths.get(dir, "store.db");
        if (Files.isRegularFile(db)) {
            Arest.CELLS.add(new Object[] { "CELL", "state:base_db", db.toAbsolutePath().toString().replace('\\', '/') });
            return;
        }
        System.err.println("no base at " + dir + ": nothing composed under the readings");
    }

}
