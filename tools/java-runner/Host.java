import java.io.BufferedReader;
import java.io.File;
import java.io.FileDescriptor;
import java.io.FileOutputStream;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.math.BigDecimal;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;

// ONE APP SERVED BY THE CORE. JSON-RPC on stdio, one message to a line, and every answer is a DEF the census wrote for
// the app (tools/lean-host, Core.Serve): app:tools for the tools listed, verb:<name> for a call, over <database,
// caller, arguments>. The store directory holds those DEFs (app.lam) and the database (store.db), which app:init
// creates where there is none. The core reads lambda/base and the app's DEFs, and no other lambda.
//
// This file reads JSON into the core's objects and writes them back, and nothing else: an array or an object's members
// in order are a sequence, an object's member being <key, value>; a string is an atom; a number is its numeral as
// text, as the store holds every value; true and false are T and F; null is the empty sequence. An answer is written
// as JSON, a sequence as an array and an atom as a string, and a call the verb does not answer is answered as an error.
//
//   java Host <store directory>                        serve MCP on stdio
//   java Host <store directory> --call <tool> <json>   one call, answered on stdout
//   java Host <store directory> --http <port>          generated HTTP on loopback, 0 for a free port
//
// AREST_BASE names lambda/base, by default where it stands beside these classes. The caller is this process's login
// (Router.login), except on the stdio of a server its router started (--from-router), whose router names each caller.
// What it says of a call it cannot answer is the core's (route:*). A call (--call) the verb does not answer exits 1.
public class Host {
    static String db;
    static boolean fromRouter;
    // the protocol's stream, kept before stdout is given to whatever a registration prints
    static final PrintStream OUT = new PrintStream(new FileOutputStream(FileDescriptor.out), true, StandardCharsets.UTF_8);

    // A CELL OF A STORE MAY HOLD A WHOLE STORE, and that one cells of its own. The cell of a name is the directory
    // cells/<name> of the store directory. Its store is served by a program of its own, where one was compiled into it,
    // and else by the program of the store it is in: so the same readings serve each of them over its own facts, and no
    // call over one of them names what another holds.
    static String program(String dir) {
        File own = new File(dir, "app.lam");
        for (File d = new File(dir); !new File(d, "app.lam").isFile(); ) {
            File cells = d.getParentFile();
            d = cells == null || !"cells".equals(cells.getName()) ? null : cells.getParentFile();
            if (d == null) return own.getPath().replace('\\', '/');
            own = new File(d, "app.lam");
        }
        return own.getPath().replace('\\', '/');
    }
    // a cell's directory in the store directory: of its name, each byte but a small letter, a digit, "-" and "_" as its
    // number, since a file system may take two names for one that differ in their capitals alone
    static String cell(String dir, String name) { return dir + "/cells/" + segment(name); }
    static String segment(String name) {
        StringBuilder at = new StringBuilder();
        for (byte b : name.getBytes(StandardCharsets.UTF_8))
            if (b >= 'a' && b <= 'z' || b >= '0' && b <= '9' || b == '-' || b == '_') at.append((char) b);
            else at.append(String.format("%%%02X", b & 255));
        return at.toString();
    }

    // the app a store directory holds, asked as this process's login: lambda/base, its DEFs, the registrations and
    // its database
    static void open(String dir) {
        Router.loginRaw = Reader.path("AREST_LOGIN", "");
        Router.loginUrl = Reader.path("AREST_LOGIN_URL", "");
        String base = Compile.basePath();
        Reader.load(base);
        db = dir + "/store.db";
        boolean made = Files.exists(Paths.get(db));
        // a process that makes the store orders whole populations, as a compile does
        if (!made) Overrides.put();
        Reader.loadDefs(program(dir));
        Registrations.register(base);
        if (!made) {
            new File(dir).mkdirs();
            Arest.Ev("app:init", db);
            System.err.println("host: " + db + " created from the app's facts");
        }
    }

    public static void main(String[] args) throws Exception {
        System.setOut(System.err);
        long t0 = System.nanoTime();
        String dir = args[0].replace('\\', '/');
        fromRouter = args.length > 1 && "--from-router".equals(args[1]);
        open(dir);
        System.err.println("host: " + dir + " loaded in " + (System.nanoTime() - t0) / 1000000 + " ms");
        if (args.length > 1 && "--http".equals(args[1])) {
            // HttpTransport.request also takes turns for background stream reads (Turn).
            HttpTransport.listen("host", Integer.parseInt(args[2]), null, p -> Turn.take(() -> {
                introduce(String.valueOf(p.get("caller")));
                return HttpTransport.request(p);
            }));
            return;
        }
        if (args.length > 2 && "--call".equals(args[1])) {
            Object given = args.length > 3 ? Gui.Json.parse(args[3]) : new Object[0];
            long t1 = System.nanoTime();
            String caller = Router.login();
            introduce(caller);
            Object[] out = call(args[2], given, caller);
            System.err.println("host: " + args[2] + " answered in " + (System.nanoTime() - t1) / 1000000 + " ms");
            OUT.println(out[0]);
            if ((Boolean) out[1]) System.exit(1);
            return;
        }
        BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
        // Each request has a thread of its own, since one that waits for an outside service lets the others go on (Turn).
        // The process ends once its input is closed and every request in hand is answered.
        ExecutorService requests = Executors.newCachedThreadPool();
        for (String line; (line = in.readLine()) != null; ) {
            if (line.trim().isEmpty()) continue;
            final String asked = line;
            final Object place = Turn.place();
            requests.execute(() -> Turn.take(place, () -> {
                Object reply;
                try { reply = handle((Map<?, ?>) Gui.Json.parse(asked)); }
                catch (Throwable e) { reply = fail(null, String.valueOf(e.getMessage())); }
                // said within the turn, so the answers stand in the order of the requests
                if (reply != null) OUT.println(Gui.Json.write(reply));
                if (fromRouter) ChangeFeed.flush();
            }));
        }
        requests.shutdown();
    }

    // a JSON value as the core's object
    static Object core(Object j) {
        if (j == null) return new Object[0];
        if (j instanceof Map) {
            List<Object> out = new ArrayList<Object>();
            for (Map.Entry<?, ?> e : ((Map<?, ?>) j).entrySet()) out.add(new Object[] { String.valueOf(e.getKey()), core(e.getValue()) });
            return out.toArray();
        }
        if (j instanceof List) return core(((List<?>) j).toArray());
        if (j instanceof Object[]) {
            Object[] a = (Object[]) j, out = new Object[a.length];
            for (int i = 0; i < a.length; i++) out[i] = core(a[i]);
            return out;
        }
        if (j instanceof Boolean) return ((Boolean) j) ? "T" : "F";
        if (j instanceof Double) return new BigDecimal(String.valueOf(j)).stripTrailingZeros().toPlainString();
        return String.valueOf(j);
    }

    // What reads the store to say what it writes holds the store's writer from before it reads: submit for its
    // permission, guard and witness checks, create for the next number, replay for the triggers that wait.
    static final java.util.Set<String> HOLDS = java.util.Set.of("verb:submit", "verb:create", "verb:replay");
    static Object invoke(String verb, String caller, Object argv) {
        Object[] arguments = { db, caller, argv };
        return Registrations.during(() -> HOLDS.contains(verb) && Arest.DEFS.containsKey(verb)
            ? Registrations.submit(db, () -> Arest.Ev(verb, arguments)) : Arest.Ev(verb, arguments));
    }

    // A server of one app hands its app the document that the provider answered for a caller, as a router does for each of
    // its apps (Router.introduce); one that a router started is handed them by the router.
    static String introduce(String who) {
        return fromRouter ? "" : Router.introduce("", who, a -> reply(null, obj("content",
            new Object[] { obj("type", "text", "text", call("sync", a, who)[0]) })));
    }

    // a call of a verb: <the JSON text of its answer, or what went wrong; whether it went wrong>
    static Object[] call(String name, Object given, String caller) {
        Object argv = core(given instanceof Map ? ((Map<?, ?>) given).get("args") : given);
        if (!(argv instanceof Object[])) argv = new Object[] { argv };
        Object out;
        try { out = invoke("verb:" + name, caller, argv); }
        catch (Throwable e) { return new Object[] { Router.say("route:unanswered", name, String.valueOf(e.getMessage())), Boolean.TRUE }; }
        return new Object[] { Gui.Json.write(out), Boolean.FALSE };
    }

    static Map<String, Object> obj(Object... kv) {
        Map<String, Object> m = new LinkedHashMap<String, Object>();
        for (int i = 0; i + 1 < kv.length; i += 2) m.put(String.valueOf(kv[i]), kv[i + 1]);
        return m;
    }
    static Map<String, Object> reply(Object id, Object result) { return obj("jsonrpc", "2.0", "id", id, "result", result); }
    static Map<String, Object> fail(Object id, String message) {
        return obj("jsonrpc", "2.0", "id", id, "error", obj("code", -32603L, "message", message));
    }

    static Object handle(Map<?, ?> msg) {
        Object id = msg.get("id");
        String method = String.valueOf(msg.get("method"));
        Map<?, ?> p = msg.get("params") instanceof Map ? (Map<?, ?>) msg.get("params") : new LinkedHashMap<String, Object>();
        if ("initialize".equals(method))
            return reply(id, obj("protocolVersion", "2024-11-05", "capabilities", obj("tools", obj()),
                "serverInfo", obj("name", "arest", "version", "1.0.0")));
        if (fromRouter && "http/request".equals(method))
            return reply(id, HttpTransport.request(p));
        if ("tools/list".equals(method)) {
            List<Object> tools = new ArrayList<Object>();
            for (Object row : (Object[]) Arest.Ev("app:tools", db)) {
                Object[] r = (Object[]) row;
                tools.add(obj("name", String.valueOf(r[0]), "description", String.valueOf(r[1]),
                    "inputSchema", obj("type", "object", "properties", obj("args", obj("type", "array")))));
            }
            return reply(id, obj("tools", tools));
        }
        if ("tools/call".equals(method)) {
            Map<?, ?> a = p.get("arguments") instanceof Map ? (Map<?, ?>) p.get("arguments") : new LinkedHashMap<String, Object>();
            String caller = fromRouter && a.get("caller") != null ? String.valueOf(a.get("caller")) : Router.login();
            String unkept = introduce(caller);
            Object[] out = call(String.valueOf(p.get("name")), a, caller);
            Object[] content = Router.beside(new Object[] { obj("type", "text", "text", out[0]) }, "this app", caller, unkept);
            return reply(id, obj("content", Router.told(content, db), "isError", out[1]));
        }
        if (id == null) return null;
        return fail(id, Router.say("route:unknown_method", method));
    }
}
