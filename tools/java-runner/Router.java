import java.io.BufferedReader;
import java.io.File;
import java.io.InputStreamReader;
import java.io.OutputStreamWriter;
import java.io.PrintStream;
import java.io.Writer;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.CompletableFuture;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicLong;

// EVERY APP OVER ONE MCP CONNECTION. The app is a per-call argument; each app is its own process
// over its own store (Serve), started at its first call and stopped after ten minutes without one,
// so two apps answer at once and one app answers in its order.
//
// The router's own store is the registry's (the package tools/js-runner/registry): its App table says
// which apps there are, where each package is and where each store is, and lambda reads it, as it reads
// any served store. No store is inside a package; each is the App's Store Directory. The verbs
// are lambda's, read off the registry's store, and every one takes `app`; `apps` lists the apps. Every
// sentence it answers is lambda's too (router:*); this file starts, stops and speaks to the app servers.
//
//   java -cp <classes;sqlite-jdbc;slf4j-api> Router
//
// AREST_LAMBDA names the lambda file, AREST_REGISTRY the registry package, AREST_REGISTRY_STORE its store
// directory (by default ~/.arest/registry), AREST_LOGIN the caller of every MCP call, whatever a call names (a
// credential where AREST_LOGIN_URL names who vouches for it: login, loginOf). AREST_HTTP_PORT, when set, serves HTTP on
// 127.0.0.1 too: /<app>/<resource> is passed to that app's server as it came (Serve's HTTP), and the caller is the
// request's x-arest-caller header, trusted from this machine only until the generated interface signs a person in.
public class Router {
    static final PrintStream OUT = Serve.OUT;
    static final long IDLE_MS = 600000L;
    static final long STOP_WAIT_S = 180L;
    static final int MAX_ANSWER = 2000000;
    static Object[] store;
    // the apps served, as the registry last read says: swapped whole when the registry changes, never edited in place
    static volatile LinkedHashMap<String, App> APPS = new LinkedHashMap<String, App>();
    static final ExecutorService POOL = Executors.newCachedThreadPool();
    static String lambda, kernel, registryDb;
    static volatile boolean closing;

    // A LOGIN MAY BE A CREDENTIAL. AREST_LOGIN names the caller; where AREST_LOGIN_URL names an identity provider's
    // endpoint that answers who holds a credential, AREST_LOGIN is that credential, sent as the Authorization header,
    // and the login is the id of the user the answer names ($.user.id, else $.id). So a person signs in by their own
    // key, and the key is neither stored nor printed. A credential the provider does not vouch for is no login: every
    // call is then anonymous, and the router says so without the credential. The provider is asked over https only,
    // or over http to this machine, so the credential is never sent in the clear. A login that is a name (no scheme
    // before it, no space in it) is not sent at all: it is the caller as it stands, whatever AREST_LOGIN_URL names.
    static String loginOf(String raw, String url) {
        // a credential has its scheme before it ("<scheme> <key>"); a login with no space in it is a name, and is itself
        if (raw.isEmpty() || url.isEmpty() || raw.trim().indexOf(' ') < 0) return raw;
        int code = 0;
        String lower = url.toLowerCase();
        if (!lower.startsWith("https://") && !lower.startsWith("http://127.0.0.1") && !lower.startsWith("http://localhost")) {
            System.err.println("router: AREST_LOGIN_URL is not https, so AREST_LOGIN is not sent to it; calls are anonymous");
            return "";
        }
        try {
            java.net.HttpURLConnection c = (java.net.HttpURLConnection) new java.net.URL(url).openConnection();
            c.setInstanceFollowRedirects(false);
            c.setConnectTimeout(15000);
            c.setReadTimeout(30000);
            c.setRequestProperty("Authorization", raw);
            c.setRequestProperty("Accept", "application/json");
            code = c.getResponseCode();
            if (code >= 200 && code < 300) {
                String text;
                try (java.io.InputStream in = c.getInputStream()) { text = new String(in.readAllBytes(), StandardCharsets.UTF_8); }
                Object j = Gui.Json.parse(text);
                Object u = j instanceof Map ? ((Map<?, ?>) j).get("user") : null;
                Object id = u instanceof Map ? ((Map<?, ?>) u).get("id") : null;
                if ((id == null || String.valueOf(id).isEmpty()) && j instanceof Map) id = ((Map<?, ?>) j).get("id");
                if (id != null && !String.valueOf(id).isEmpty()) return String.valueOf(id);
            }
        } catch (Exception e) { }
        System.err.println("router: " + url + " did not vouch for AREST_LOGIN (" + code + "); calls are anonymous");
        return "";
    }

    // THE LOGIN IS ASKED AGAIN. A credential's user is taken for ten minutes, then asked of the provider again, so a key
    // revoked there stops acting within that time; a provider that did not answer is asked again at the next call
    // instead of leaving the caller anonymous for the life of the process. A plain login is itself.
    static String loginRaw = "", loginUrl = "", loginId = "";
    static long loginAt;
    static synchronized String login() {
        if (loginUrl.isEmpty()) return loginRaw;
        if (!loginId.isEmpty() && System.currentTimeMillis() - loginAt < 600000L) return loginId;
        loginId = loginOf(loginRaw, loginUrl);
        loginAt = System.currentTimeMillis();
        return loginId;
    }

    // A FACT ONLY A PERSON MAY ADD IS ASKED OF THE PERSON (request_fact). The router asks the person at its client by
    // MCP elicitation, showing the fact and why, and asserts it as the user AREST_APPROVER names (a credential the
    // provider at AREST_LOGIN_URL vouches for, as a login is) only when they accept. The credential is the router's: the
    // session that asks never holds it, and an answer is the client's, which a person gives. A client that cannot ask,
    // or a router with no one to ask for, writes nothing and says so.
    static final java.util.concurrent.ConcurrentHashMap<String, java.util.concurrent.CompletableFuture<Map<?, ?>>> ASKED =
        new java.util.concurrent.ConcurrentHashMap<String, java.util.concurrent.CompletableFuture<Map<?, ?>>>();
    static final AtomicLong ASK_SEQ = new AtomicLong();
    static volatile boolean canElicit;
    static volatile String approverId = "";
    static volatile long approverAt;
    static final Object APPROVER = new Object();
    static String approver() {
        String raw = Reader.path("AREST_APPROVER", "");
        if (raw.isEmpty() || loginUrl.isEmpty()) return "";
        if (!approverId.isEmpty() && System.currentTimeMillis() - approverAt < 600000L) return approverId;
        // asked of the provider outside the router's own lock, so no other message waits on it
        synchronized (APPROVER) {
            if (!approverId.isEmpty() && System.currentTimeMillis() - approverAt < 600000L) return approverId;
            String id = loginOf(raw, loginUrl);
            approverAt = System.currentTimeMillis();
            approverId = id;
            return id;
        }
    }
    static Object[] askFact(App x, Map<String, Object> a) throws Exception {
        String who = approver();
        if (who.isEmpty()) return new Object[] { "no person is set to be asked here (AREST_APPROVER, vouched for at AREST_LOGIN_URL), so nothing was asked or written", true };
        if (!canElicit) return new Object[] { "this client cannot ask a person a question (MCP elicitation), so nothing was asked or written", true };
        Object fact = a.get("fact");
        if (!(fact instanceof Object[]) || ((Object[]) fact).length < 2) return new Object[] { "the fact is its fact type and a value for each of its roles", true };
        // the app the fact is written to starts while the person reads the question, so a yes is written at once rather
        // than after the app's boot (tens of seconds on a large store)
        POOL.submit(() -> { try { x.last = System.currentTimeMillis(); x.start(); } catch (Exception e) { } });
        // why it is asked, one short line of it: a long message is cut by the client where it matters
        String why0 = a.get("why") == null ? "" : String.valueOf(a.get("why")).replace('\n', ' ').trim();
        String why = why0.length() > 200 ? why0.substring(0, 199) + "…" : why0;
        String rid = "arest-ask-" + ASK_SEQ.incrementAndGet();
        java.util.concurrent.CompletableFuture<Map<?, ?>> f = new java.util.concurrent.CompletableFuture<Map<?, ?>>();
        ASKED.put(rid, f);
        // the question is a line naming the fact and a line of why, and the one field is the yes: a form with further
        // fields was not shown by the client at all and came back cancelled, and the caller shows what the fact rests on
        Object ask = Serve.obj("jsonrpc", "2.0", "id", rid, "method", "elicitation/create", "params", Serve.obj(
            "message", "Add one fact to " + x.name + " as yourself: " + Gui.Json.write(fact) + (why.isEmpty() ? "" : "\n" + why),
            "requestedSchema", Serve.obj("type", "object",
                "properties", Serve.obj("approve", Serve.obj("type", "boolean", "title", "Add it", "description", "add only this fact, as you")),
                "required", new Object[] { "approve" })));
        synchronized (OUT) { OUT.println(Gui.Json.write(ask)); }
        Map<?, ?> answer;
        try { answer = f.get(30, TimeUnit.MINUTES); }
        catch (java.util.concurrent.TimeoutException e) { return new Object[] { "no answer came within 30 minutes; nothing was written", true }; }
        catch (Exception e) { return new Object[] { "the question ended without an answer (" + e.getClass().getSimpleName() + "); nothing was written", true }; }
        finally { ASKED.remove(rid); }
        Map<?, ?> res = answer.get("result") instanceof Map ? (Map<?, ?>) answer.get("result") : null;
        String action = res == null ? "error" : String.valueOf(res.get("action"));
        Object content = res == null ? null : res.get("content");
        boolean yes = "accept".equals(action) && content instanceof Map && "true".equals(String.valueOf(((Map<?, ?>) content).get("approve")));
        if (!yes) return new Object[] { "the person did not add it (" + action + "); nothing was written", false };
        Map<String, Object> args = new LinkedHashMap<String, Object>();
        args.put("args", new Object[] { new Object[] { fact } });
        args.put("caller", who);
        Map<?, ?> r = x.request("tools/call", Serve.obj("name", "assert", "arguments", args));
        if (r.get("error") != null) return new Object[] { String.valueOf(((Map<?, ?>) r.get("error")).get("message")), true };
        Map<?, ?> result = (Map<?, ?>) r.get("result");
        StringBuilder said = new StringBuilder("the person added it; ");
        if (result.get("content") instanceof Object[]) for (Object c : (Object[]) result.get("content")) said.append(String.valueOf(((Map<?, ?>) c).get("text")));
        return new Object[] { said.toString(), Boolean.TRUE.equals(result.get("isError")) };
    }

    public static void main(String[] args) throws Exception {
        System.setOut(System.err);
        String here = "";
        lambda = new File(Reader.path("AREST_LAMBDA", "../../arest")).getCanonicalPath().replace('\\', '/');
        String registry = Reader.path("AREST_REGISTRY", new File(lambda).getParent() + "/tools/js-runner/registry").replace('\\', '/');
        loginRaw = Reader.path("AREST_LOGIN", "");
        loginUrl = Reader.path("AREST_LOGIN_URL", "");
        login();
        // the person request_fact asks for is vouched for now, beside the boot, and not while they wait on a question
        POOL.submit(Router::approver);
        // The registry's own store, outside the package like every App's.
        String dir = Reader.path("AREST_REGISTRY_STORE", System.getProperty("user.home").replace('\\', '/') + "/.arest/registry").replace('\\', '/');
        Reader.load(lambda);
        // SYSTEM's own cells, beside lambda: a request goes through them (k:serve_boot, k:api, k:mcp_call, k:as)
        kernel = new File(Reader.path("AREST_KERNEL", new File(lambda).getParent() + "/kernel")).getCanonicalPath().replace('\\', '/');
        Reader.load(kernel);
        Registrations.register(lambda);
        Arest.CELLS.add(new Object[] { "CELL", "state:store_db", dir + "/store.db" });
        Arest.memoClear();
        store = (Object[]) Arest.Ev("k:serve_boot", Arest.CELLS.toArray());
        Serve.store = store;
        registryDb = dir + "/store.db";
        refresh(false);
        System.err.println("router: " + APPS.size() + " apps from " + dir + ": " + String.join(", ", APPS.keySet()));
        // The registry is read above, and again whenever its store has changed (refresh) and by a message that lists
        // the tools or the prompts (handle). Its connections are closed here and after each such message, because on
        // Windows an open connection keeps its file from being replaced, and a check of the registry replaces its
        // store while routers run.
        Registrations.unwatch(registryDb);
        Thread idle = new Thread(() -> {
            while (true) {
                try { Thread.sleep(60000); } catch (InterruptedException e) { return; }
                for (App a : APPS.values()) a.restIfIdle();
            }
        });
        idle.setDaemon(true);
        idle.start();
        String port = Reader.path("AREST_HTTP_PORT", "");
        if (!port.isEmpty()) http(Integer.parseInt(port));
        BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
        for (String line; (line = in.readLine()) != null; ) {
            if (line.trim().isEmpty()) continue;
            final String l = line;
            POOL.submit(() -> {
                Object reply, id = null;
                // the client's answer to a question this router asked (request_fact) completes the call waiting on it
                try {
                    Map<?, ?> m0 = (Map<?, ?>) Gui.Json.parse(l);
                    if (m0.get("method") == null && m0.get("id") != null) {
                        // a response answers nothing back: it completes the question it answers, or comes too late and is dropped
                        java.util.concurrent.CompletableFuture<Map<?, ?>> f = ASKED.remove(String.valueOf(m0.get("id")));
                        if (f != null) f.complete(m0);
                        return;
                    }
                } catch (Throwable e) { }
                // a call that throws (an app busy with its check, a store missing) is answered under its own id, or the
                // client, which matches an answer to its call by id, waits on it until its own timeout
                try { Map<?, ?> m = (Map<?, ?>) Gui.Json.parse(l); id = m.get("id"); reply = handle(m); }
                catch (Throwable e) { reply = id == null ? null : Serve.fail(id, String.valueOf(e.getMessage())); }
                if (reply != null) synchronized (OUT) { OUT.println(Gui.Json.write(reply)); }
            });
        }
        // the client has gone: no one is left to answer a question, so each open one ends with nothing written
        for (java.util.concurrent.CompletableFuture<Map<?, ?>> f : ASKED.values()) f.completeExceptionally(new java.io.EOFException("the client has gone"));
        ASKED.clear();
        // the calls it already made are answered, then every app stops; a check runs on
        closing = true;
        POOL.shutdown();
        POOL.awaitTermination(10, TimeUnit.MINUTES);
        for (App a : APPS.values()) a.stop();
        System.exit(0);
    }

    // THE APP LIST IS THE REGISTRY'S AS IT STANDS (c-2026-11-26-the-app-list-is-live). The router read the App table
    // once, when it started, and routed from that copy, so an app registered after it started was served only once
    // the client reconnected: a store read once is not a live store. Now, whenever the registry's file has changed
    // since it was last read, its App table is read again: an app it adds is served, one it drops or suspends is
    // stopped, one whose directories moved is started over them, and the client is told the tools changed, so the
    // apps each tool offers are the registry's own.
    static long registryStamp = Long.MIN_VALUE;
    static void refresh(boolean tell) {
        long stamp = new File(registryDb).lastModified();
        if (stamp == registryStamp) return;
        List<App> gone = new ArrayList<App>();
        boolean changed = false;
        synchronized (Router.class) {
            if (stamp == registryStamp) return;
            registryStamp = stamp;
            Object read = Arest.Ev("store:for_read", store);
            Map<String, String> status = new LinkedHashMap<String, String>();
            for (Object r : rows("AppHasServingStatus", read)) status.put(String.valueOf(((Object[]) r)[0]), String.valueOf(((Object[]) r)[1]));
            Map<String, String> stores = new LinkedHashMap<String, String>();
            for (Object r : rows("AppHasStoreDirectory", read)) stores.put(String.valueOf(((Object[]) r)[0]), String.valueOf(((Object[]) r)[1]).replace('\\', '/'));
            LinkedHashMap<String, App> next = new LinkedHashMap<String, App>();
            for (Object r : rows("AppHasPackageDirectory", read)) {
                Object[] row = (Object[]) r;
                String name = String.valueOf(row[0]);
                if ("suspended".equals(status.get(name))) continue;
                String at = stores.get(name);
                if (at == null) { System.err.println("router: " + name + " has no Store Directory in the registry, so it is not served"); continue; }
                String pkg = String.valueOf(row[1]).replace('\\', '/');
                App had = APPS.get(name);
                next.put(name, had != null && had.pkg.equals(pkg) && had.dir.equals(at) ? had : new App(name, pkg, at, ""));
            }
            for (Map.Entry<String, App> e : APPS.entrySet()) if (next.get(e.getKey()) != e.getValue()) gone.add(e.getValue());
            changed = !gone.isEmpty() || !next.keySet().equals(APPS.keySet());
            APPS = next;
        }
        for (App a : gone) a.stop();
        if (changed && tell) {
            System.err.println("router: the registry changed; " + APPS.size() + " apps: " + String.join(", ", APPS.keySet()));
            synchronized (OUT) { OUT.println(Gui.Json.write(Serve.obj("jsonrpc", "2.0", "method", "notifications/tools/list_changed"))); }
        }
    }

    static Object[] rows(String factType, Object read) {
        Object r = Arest.Ev("system:pop_rows", new Object[] { factType, read });
        return r instanceof Object[] ? (Object[]) r : new Object[0];
    }

    // A message that lists the tools or the prompts reads the registry's store, which opens its connections again.
    // They are closed when the last message in hand is answered: closing only after boot left the store held from
    // the first tool listing on, and a check of the registry was refused its store (2026-11-13).
    static int reading = 0;
    static Object handle(Map<?, ?> msg) throws Exception {
        synchronized (Router.class) { reading++; }
        try { return handle1(msg); }
        finally { synchronized (Router.class) { if (--reading == 0 && registryDb != null) Registrations.unwatch(registryDb); } }
    }

    static Object handle1(Map<?, ?> msg) throws Exception {
        refresh(true);
        Object id = msg.get("id");
        String method = String.valueOf(msg.get("method"));
        Map<?, ?> p = msg.get("params") instanceof Map ? (Map<?, ?>) msg.get("params") : new LinkedHashMap<String, Object>();
        if ("initialize".equals(method)) {
            // the protocol is the client's version where this router speaks it, else the oldest it speaks; a person is
            // asked a question (elicitation) only from 2025-06-18 on, and only by a client that says it can ask
            String asked = String.valueOf(p.get("protocolVersion"));
            String version = java.util.Arrays.asList("2024-11-05", "2025-03-26", "2025-06-18", "2025-11-25").contains(asked) ? asked : "2024-11-05";
            Object caps = p.get("capabilities");
            canElicit = version.compareTo("2025-06-18") >= 0 && caps instanceof Map && ((Map<?, ?>) caps).containsKey("elicitation");
            List<Object> lines = new ArrayList<Object>();
            for (App a : APPS.values()) if (a.instructions != null) lines.add(new Object[] { a.name, a.instructions });
            return Serve.reply(id, Serve.obj("protocolVersion", version,
                "capabilities", Serve.obj("tools", Serve.obj("listChanged", true), "prompts", Serve.obj(), "resources", Serve.obj()),
                "serverInfo", Serve.obj("name", "arest", "version", "1.0.0"),
                "instructions", say("router:instructions", names(), lines.toArray())));
        }
        if ("tools/list".equals(method))
            return Serve.reply(id, Serve.obj("tools", Gui.Json.parse(say("router:tools_json", names(), Serve.read()))));
        if ("prompts/list".equals(method) || "prompts/get".equals(method) || "resources/list".equals(method) || "resources/read".equals(method)) {
            Object r = Serve.handle(msg);
            return r;
        }
        if ("tools/call".equals(method)) {
            String name = String.valueOf(p.get("name"));
            Map<String, Object> a = new LinkedHashMap<String, Object>();
            if (p.get("arguments") instanceof Map) for (Map.Entry<?, ?> e : ((Map<?, ?>) p.get("arguments")).entrySet()) a.put(String.valueOf(e.getKey()), e.getValue());
            if ("apps".equals(name)) {
                List<Object> out = new ArrayList<Object>();
                for (App x : APPS.values()) out.add(new Object[] { x.name, x.status(), x.dir });
                return text(id, Gui.Json.write(out.toArray()), false);
            }
            String app = a.get("app") == null ? "" : String.valueOf(a.remove("app"));
            App x = APPS.get(app);
            if (x == null) return text(id, say("router:no_app", app, names()), true);
            if ("request_fact".equals(name)) {
                Object[] r = askFact(x, a);
                return text(id, (String) r[0], (Boolean) r[1]);
            }
            if ("apps_check".equals(name) || "apps_compile".equals(name)) {
                Object meta = p.get("_meta");
                Object token = meta instanceof Map ? ((Map<?, ?>) meta).get("progressToken") : null;
                Object[] r = "apps_check".equals(name) ? x.check(token) : x.compile(token);
                return text(id, (String) r[0], (Boolean) r[1]);
            }
            // the caller is this router's login and no client's word: a call that names another caller is asked as this one
            a.put("caller", login());
            Map<?, ?> r = x.request("tools/call", Serve.obj("name", name, "arguments", a));
            if (r.get("error") != null) return text(id, String.valueOf(((Map<?, ?>) r.get("error")).get("message")), true);
            Map<?, ?> result = (Map<?, ?>) r.get("result");
            int size = 0;
            if (result.get("content") instanceof Object[]) for (Object c : (Object[]) result.get("content")) size += String.valueOf(((Map<?, ?>) c).get("text")).length();
            if (size > MAX_ANSWER)
                return text(id, say("router:too_large", name, app, (long) size, (long) MAX_ANSWER), true);
            return Serve.reply(id, result);
        }
        if (id == null) return null;
        return Serve.fail(id, "unknown method: " + method);
    }

    // /<app>/<resource> to that app's server; an app the registry does not name is lambda's unknown resource
    static void http(int port) throws Exception {
        com.sun.net.httpserver.HttpServer s = com.sun.net.httpserver.HttpServer.create(new java.net.InetSocketAddress("127.0.0.1", port), 0);
        s.setExecutor(POOL);
        s.createContext("/", ex -> {
            String path = ex.getRequestURI().getPath();
            String rest = path.startsWith("/") ? path.substring(1) : path;
            int i = rest.indexOf('/');
            String name = i < 0 ? rest : rest.substring(0, i);
            try { refresh(true); } finally { synchronized (Router.class) { if (reading == 0) Registrations.unwatch(registryDb); } }
            App x = APPS.get(name);
            if (x == null) {
                Serve.respond(ex, Serve.status(Arest.Ev("http:status_of", "unknown_resource")), say("router:no_app", name, names()));
                return;
            }
            Object[] out;
            try {
                Map<?, ?> r = x.request("http/request", Serve.obj("method", ex.getRequestMethod(), "resource", i < 0 ? "" : rest.substring(i + 1),
                    "caller", Serve.caller(ex), "body", Serve.body(ex)));
                if (r.get("error") != null) out = new Object[] { String.valueOf(((Map<?, ?>) r.get("error")).get("message")), 500L };
                else {
                    Map<?, ?> result = (Map<?, ?>) r.get("result");
                    out = new Object[] { String.valueOf(result.get("body")), Serve.status(result.get("status")) };
                }
            } catch (Throwable e) { out = new Object[] { String.valueOf(e.getMessage()), 500L }; }
            Serve.respond(ex, (Long) out[1], String.valueOf(out[0]));
        });
        s.start();
        System.err.println("router: HTTP on 127.0.0.1:" + port);
    }

    static Map<String, Object> text(Object id, String s, boolean err) {
        return Serve.reply(id, Serve.obj("content", new Object[] { Serve.obj("type", "text", "text", s) }, "isError", err));
    }

    // a sentence lambda says over the parts this host knows; one part is passed as itself
    static String say(String def, Object... parts) { return String.valueOf(Arest.Ev(def, parts.length == 1 ? parts[0] : parts)); }
    static Object[] names() { return APPS.keySet().toArray(); }

    // ONE APP'S SERVER: a Serve process over the app's store directory, spoken to in JSON-RPC lines
    static final class App {
        final String name, pkg, dir, classes;
        Process proc;
        // set once the reader of the current process has read its output to the end, every answer in it delivered
        java.util.concurrent.CountDownLatch drained = new java.util.concurrent.CountDownLatch(1);
        Writer to;
        String instructions, error, busy, note = "";
        volatile boolean failed;
        volatile long last = System.currentTimeMillis();
        final AtomicLong seq = new AtomicLong();
        final ConcurrentHashMap<Long, CompletableFuture<Map<?, ?>>> pending = new ConcurrentHashMap<Long, CompletableFuture<Map<?, ?>>>();

        App(String name, String pkg, String dir, String classes) { this.name = name; this.pkg = pkg; this.dir = dir; this.classes = classes; }

        // apps_check: the command line runs lambda's `apps_check <package directory> <store directory>` in the package,
        // which reads the readings and writes nothing, so the app's server goes on serving. What it says is lambda's;
        // this starts the process and answers how it ended. The call is held open until then, so the client shows it
        // running, and what it has come to is sent for the token the call carries.
        // Each answers <what it said, whether it failed>, its own, so a call that ends beside another does not take its verdict.
        Object[] check(Object token) throws Exception { return run(token, "apps_check", false); }

        // apps_compile: lambda's `apps_install`, which writes the store, so the app's server is stopped while it runs and
        // started over the store it leaves; a refused install leaves the store as it was and the server stopped, and an
        // install still running when the router closes is left to finish, the server not started under it.
        Object[] compile(Object token) throws Exception {
            Object[] said = run(token, "apps_install", true);
            if ((Boolean) said[1] || said.length > 2) return new Object[] { said[0], said[1] };
            synchronized (this) { start(); }
            return new Object[] { said[0] + " | " + say("router:compiled", name, dir), false };
        }

        // <what it said, whether it failed>, and a third element where the process still runs as the router closes
        Object[] run(Object token, String verb, boolean writes) throws Exception {
            final Process p;
            final Thread w;
            synchronized (this) {
                if (busy != null) { failed = true; return new Object[] { say("router:busy", name, busy), true }; }
                Object[] started = startCheck(verb, writes);
                p = (Process) started[0];
                w = (Thread) started[1];
            }
            long from = System.currentTimeMillis(), most = 0;
            File built = new File(dir, "store.db.build");
            while (!closing && !p.waitFor(5, TimeUnit.SECONDS)) {
                if (token == null) continue;
                long s = (System.currentTimeMillis() - from) / 1000;
                if (writes) most = Math.max(most, built.length() >> 20);  // the build is renamed to the store at the end
                Object line = Serve.obj("jsonrpc", "2.0", "method", "notifications/progress", "params",
                    Serve.obj("progressToken", token, "progress", s, "message", say("router:progress", name, s, most)));
                synchronized (OUT) { OUT.println(Gui.Json.write(line)); }
            }
            if (p.isAlive()) { failed = false; return new Object[] { say("router:checking", name, pkg, dir, verb), false, "running" }; }
            w.join();
            boolean bad = p.exitValue() != 0;
            failed = bad;
            synchronized (this) { return new Object[] { note, bad }; }
        }

        synchronized Object[] startCheck(String verb, boolean writes) throws Exception {
            if (writes) stop();
            busy = writes ? "installing" : "checking";
            note = "";
            new File(dir).mkdirs();
            String root = new File(lambda).getParent().replace('\\', '/');
            String jvm = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";
            ProcessBuilder pb = new ProcessBuilder(jvm, "-Xmx" + Reader.path("AREST_APP_HEAP", "2g"), "-Xss512m",
                "-cp", System.getProperty("java.class.path"), "Program", verb, pkg, dir);
            pb.directory(new File(pkg));
            pb.environment().put("AREST_LAMBDA", lambda);
            pb.environment().put("AREST_TESTS", root + "/arest.tests");
            pb.environment().put("AREST_SCENARIOS", root + "/engine/shared/scenarios.canon");
            pb.environment().put("AREST_CARRIERS", root + "/tools/base");
            pb.environment().put("AREST_KERNEL", kernel);
            final File log = new File(dir, verb.equals("apps_check") ? "check.log" : "install.log");
            pb.redirectErrorStream(true);
            pb.redirectOutput(log);
            final Process p = pb.start();
            Thread w = new Thread(() -> {
                int code;
                try { code = p.waitFor(); } catch (InterruptedException e) { code = -1; }
                String tail = "";
                try {
                    List<String> lines = java.nio.file.Files.readAllLines(log.toPath(), StandardCharsets.UTF_8);
                    // the note is what the verb said, less the logger's lines and stack frames, so an exception's own line,
                    // which a trace puts above its frames, is in it: every line of a check, whose answer is its lines and
                    // which fails by what it says, and of an install that ends; the last six of an install that fails;
                    // each cut to 600 characters
                    lines = lines.stream().filter(l -> !l.startsWith("SLF4J") && !l.matches("\\s+at .*") && !l.matches("\\s*\\.\\.\\. \\d+ more"))
                        .map(l -> l.length() > 600 ? l.substring(0, 600) : l).collect(java.util.stream.Collectors.toList());
                    tail = String.join(" | ", lines.subList(Math.max(0, lines.size() - (code == 0 || !writes ? 40 : 6)), lines.size()));
                } catch (Exception e) { }
                synchronized (App.this) {
                    busy = null;
                    note = say("router:check_note", (long) code, tail, verb);
                }
            });
            w.setDaemon(true);
            w.start();
            return new Object[] { p, w };
        }


        synchronized String status() {
            if (busy != null) return busy;
            String s = statusOf();
            return say("router:with_note", s, note);
        }

        synchronized String statusOf() {
            if (error != null) return say("router:failed", error);
            if (proc != null && proc.isAlive()) return "serving";
            return new File(dir, "store.db").isFile() ? "idle" : say("router:no_store_at", dir);
        }

        // THE CODE AN APP SERVES IS THE CODE AS IT STANDS, as its list is the registry's: a server reads lambda and the kernel
        // once, when it starts, so after either changes it is started over them before its next call, once no call is
        // waiting on it. It served what it started with until it rested or the client reconnected.
        // lambda is its file and the parts it reads where it stands (PART(path), relative to it): an edit of a part is a
        // change of lambda, which the file's own time never showed, so a server served its parts as they stood at start.
        long code;
        static long codeStamp() {
            long s = Math.max(new File(lambda).lastModified(), new File(kernel).lastModified());
            try {
                File dir = new File(lambda).getParentFile();
                java.util.regex.Matcher m = java.util.regex.Pattern.compile("PART\\(\"([^\"]+)\"\\)")
                    .matcher(new String(java.nio.file.Files.readAllBytes(new File(lambda).toPath()), java.nio.charset.StandardCharsets.UTF_8));
                while (m.find()) s = Math.max(s, new File(dir, m.group(1)).lastModified());
            } catch (java.io.IOException e) { }
            return s;
        }

        synchronized void start() throws Exception {
            if (proc != null && proc.isAlive() && (code == codeStamp() || !pending.isEmpty())) return;
            // only an install holds the store; a check reads the readings and the app goes on being served beside it
            if ("installing".equals(busy)) throw new RuntimeException(say("router:start_busy", name, busy));
            if (proc != null && proc.isAlive()) { System.err.println("router: lambda changed; " + name + " starts over it"); stop(); }
            error = null;
            if (!new File(dir, "store.db").isFile()) throw new RuntimeException(say("router:no_store", name, dir));
            String java = System.getProperty("java.home") + File.separator + "bin" + File.separator + "java";
            ProcessBuilder pb = new ProcessBuilder(java, "-Xmx" + Reader.path("AREST_APP_HEAP", "2g"), "-Xss512m",
                "-cp", System.getProperty("java.class.path"), "Serve", dir, "--from-router");
            pb.environment().put("AREST_LAMBDA", lambda);
            pb.environment().put("AREST_KERNEL", kernel);
            // appended, so an app started over another keeps the log of what the one before it did
            pb.redirectError(ProcessBuilder.Redirect.appendTo(new File(dir, "serve.log")));
            code = codeStamp();
            proc = pb.start();
            to = new OutputStreamWriter(proc.getOutputStream(), StandardCharsets.UTF_8);
            final Process me = proc;
            final java.util.concurrent.CountDownLatch read = new java.util.concurrent.CountDownLatch(1);
            drained = read;
            Thread rd = new Thread(() -> {
                try (BufferedReader from = new BufferedReader(new InputStreamReader(me.getInputStream(), StandardCharsets.UTF_8))) {
                    for (String line; (line = from.readLine()) != null; ) {
                        Map<?, ?> m;
                        try { m = (Map<?, ?>) Gui.Json.parse(line); } catch (Throwable e) { continue; }
                        Object rid = m.get("id");
                        CompletableFuture<Map<?, ?>> f = rid instanceof Number ? pending.remove(((Number) rid).longValue()) : null;
                        if (f != null) f.complete(m);
                    }
                } catch (Exception e) { }
                read.countDown();
                // the calls this process leaves unanswered fail with it; once another process has started in its place, the
                // calls waiting are that one's, and are left to it
                synchronized (App.this) {
                    if (proc == me) error = say("router:exited", exitOf(me), dir);
                    if (proc != me && proc != null) return;
                }
                for (CompletableFuture<Map<?, ?>> f : pending.values()) f.complete(Serve.fail(null, say("router:exited_call", name, dir)));
                pending.clear();
            });
            rd.setDaemon(true);
            rd.start();
            Map<?, ?> init = send("initialize", Serve.obj());
            Object r = init.get("result");
            if (r instanceof Map && ((Map<?, ?>) r).get("instructions") != null) instructions = String.valueOf(((Map<?, ?>) r).get("instructions"));
        }

        static Object exitOf(Process p) { try { return Long.valueOf(p.exitValue()); } catch (Exception e) { return "running"; } }

        Map<?, ?> request(String method, Object params) throws Exception {
            last = System.currentTimeMillis();
            start();
            Map<?, ?> r = send(method, params);
            last = System.currentTimeMillis();
            return r;
        }

        // A CALL TO AN APP THAT HAS EXITED FAILS: the reader fails the calls waiting when the app's output closes, but a call
        // made after that, or one the app died before answering while its output stayed open, was waited on forever, the
        // App's lock held, and every later call queued behind it. The wait asks the process it was sent to whether it is
        // still running; it puts no limit on how long a running app may take.
        Map<?, ?> send(String method, Object params) throws Exception {
            long id = seq.incrementAndGet();
            CompletableFuture<Map<?, ?>> f = new CompletableFuture<Map<?, ?>>();
            pending.put(id, f);
            Process me;
            java.util.concurrent.CountDownLatch read;
            synchronized (this) {
                me = proc;
                read = drained;
                try {
                    to.write(Gui.Json.write(Serve.obj("jsonrpc", "2.0", "id", id, "method", method, "params", params)) + "\n");
                    to.flush();
                } catch (java.io.IOException e) { pending.remove(id); return Serve.fail(null, say("router:exited_call", name, dir)); }
            }
            while (true) {
                try { return f.get(1, java.util.concurrent.TimeUnit.SECONDS); }
                catch (java.util.concurrent.TimeoutException e) {
                    if (me == null || !me.isAlive()) {
                        // an answer the app wrote before it exited is still delivered: the reader is let reach the end of
                        // its output first, which it does before it takes the App's lock
                        read.await(5, java.util.concurrent.TimeUnit.SECONDS);
                        if (f.isDone()) { pending.remove(id); return f.get(); }
                        pending.remove(id);
                        synchronized (this) { if (proc == me) error = say("router:exited", exitOf(me), dir); }
                        return f.isDone() ? f.get() : Serve.fail(null, say("router:exited_call", name, dir));
                    }
                }
            }
        }

        synchronized void restIfIdle() {
            if (proc != null && proc.isAlive() && pending.isEmpty() && System.currentTimeMillis() - last > IDLE_MS) stop();
        }

        synchronized void stop() {
            if (proc == null) return;
            Process p = proc;
            proc = null;
            try { to.close(); } catch (Exception e) { }
            // a closed input lets the app finish what its last write performs (Perform.drain runs after the answer, a send
            // and what it writes back) and exit; five seconds cut a send off mid-call and left its reply in Sending
            try { if (!p.waitFor(STOP_WAIT_S, TimeUnit.SECONDS)) p.destroyForcibly(); } catch (InterruptedException e) { p.destroyForcibly(); }
        }
    }
}
