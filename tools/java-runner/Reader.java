import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;

// ============================ the lambda READER ================================
// lambda/base and an app's DEFs, read at runtime. A generated Java source would
// meet the JVM's cap of 64 KB on a method, and a parser does not. The other
// hosts carry the same reader. In this platform's terms, A is a String, N an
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

    // the texts read before, so that one said often is held once; null where each is held by itself
    private final java.util.Map<String, String> texts;

    private Reader(byte[] src, java.util.Map<String, String> texts) {
        this.b = src;
        this.i = 0;
        this.texts = texts;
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
        if (eat("A(")) { String s = string(); if (s == null) throw malformed("a string"); close();
            if (texts != null) { String held = texts.putIfAbsent(s, s); if (held != null) s = held; }
            return Arest.A(s); }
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
    // An entry file may name its PARTS: `PART("base");` loads that file, relative to the entry's directory, at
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

    // A program holds more than its calls apply, so a start reads where each DEF stands and a body is read when it is
    // first applied. A DEF starts its line, and a text holds no line's end, so one is found without reading what is
    // before it. The bytes are held, since the file may be written anew while its program runs.
    static final class Later {
        private final byte[] src;
        private final int from, to;
        private final String name, path;
        private final java.util.Map<String, String> texts;
        Later(byte[] src, int from, int to, String name, String path, java.util.Map<String, String> texts) {
            this.src = src; this.from = from; this.to = to; this.name = name; this.path = path; this.texts = texts;
        }
        Object read() {
            Object[] held = new Object[2];
            Reader.each(java.util.Arrays.copyOfRange(src, from, to), path + ", DEF " + name,
                (n, b) -> { held[0] = n; held[1] = b; }, null, texts);
            if (!name.equals(held[0]))
                throw new RuntimeException("lambda reader: " + path + ": the name of DEF " + name + " is not plain text");
            return held[1];
        }
    }

    private static final byte[] DEF_AT = "DEF(\"".getBytes(StandardCharsets.UTF_8);
    // a program read: its bytes, the names it defines, where each DEF starts, and the texts that its DEFs share
    private static final class Program {
        final byte[] src;
        final List<String> names;
        final List<Integer> starts;
        final java.util.Map<String, String> texts;
        Program(byte[] src, List<String> names, List<Integer> starts, java.util.Map<String, String> texts) {
            this.src = src; this.names = names; this.starts = starts; this.texts = texts;
        }
    }
    // each by the path it was read from, given back when it is read again
    private static final java.util.Map<String, Program> PROGRAMS = new java.util.HashMap<String, Program>();

    private static boolean defAt(byte[] b, int i) {
        if (i + DEF_AT.length > b.length) return false;
        for (int k = 0; k < DEF_AT.length; k++) if (b[i + k] != DEF_AT[k]) return false;
        return true;
    }

    // where the first DEF on a line after this place starts, or the end
    private static int nextDef(byte[] b, int i) {
        for (; i < b.length; i++) if (b[i] == '\n' && defAt(b, i + 1)) return i + 1;
        return b.length;
    }

    // An app's DEFs, each read when it is first applied. A program read before from the same file gives way to it.
    public static void loadDefs(String path) { loadDefs(path, path, false); }

    // The same in the place of the program read from another file, whose DEFs stay up to the first one that is not the
    // same in both: a compile that changes the words of a fact type, or what is said of it, changes a program's end.
    public static void loadDefs(String path, String before) { loadDefs(path, before, true); }

    private static void loadDefs(String path, String old, boolean keep) {
        byte[] src = read(path);
        Program before = PROGRAMS.remove(old);
        List<String> names = new ArrayList<String>();
        List<Integer> starts = new ArrayList<Integer>();
        java.util.Map<String, String> texts = new java.util.HashMap<String, String>();
        int from = 0, stay = 0;
        if (before != null && keep) {
            int same = java.util.Arrays.mismatch(before.src, src);
            // a DEF stays where the next one starts at the same place in both, and so do the texts before the first
            while (stay + 1 < before.names.size() && (same < 0 || before.starts.get(stay + 1) + DEF_AT.length <= same)) stay++;
            if (stay > 0) {
                from = before.starts.get(stay);
                names.addAll(before.names.subList(0, stay));
                starts.addAll(before.starts.subList(0, stay));
                texts = before.texts;
            }
        }
        if (before != null) for (String n : before.names.subList(stay, before.names.size())) Arest.DEFS.remove(n);
        PROGRAMS.put(path, new Program(src, names, starts, texts));
        if (from == 0 && !defAt(src, 0)) {
            from = nextDef(src, 0);
            each(java.util.Arrays.copyOf(src, from), path, (n, b) -> { }, null, texts);
        }
        while (from < src.length) {
            int quote = from + DEF_AT.length;
            while (quote < src.length && src[quote] != '"') quote++;
            int to = nextDef(src, quote);
            String name = new String(src, from + DEF_AT.length, quote - from - DEF_AT.length, StandardCharsets.UTF_8);
            if (Arest.DEFS.containsKey(name)) throw new RuntimeException("duplicate DEF: " + name);
            Later body = new Later(src, from, to, name, path, texts);
            // a file cut short ends inside its last DEF, so that one is read now
            Arest.DEFS.put(name, to == src.length ? body.read() : body);
            names.add(name);
            starts.add(from);
            from = to;
        }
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
                             java.util.function.Consumer<String> part) { each(src, what, def, part, null); }

    private static void each(byte[] src, String what, java.util.function.BiConsumer<String, Object> def,
                             java.util.function.Consumer<String> part, java.util.Map<String, String> texts) {
        Reader p = new Reader(src, texts);
        // TWO FORMS. One parenthesized literal of elements, comma-separated; or one statement each, `DEF("name",
        // body);` defining and `DOC("text");` defining nothing. A file is the second where it does not open with
        // a paren.
        p.ws();
        if (p.i >= p.b.length || p.b[p.i] != '(') {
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
}
