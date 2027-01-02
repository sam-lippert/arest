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

// EVERY APP OVER ONE MCP CONNECTION. The app is a per-call argument; each app is its own process over its own store
// (Host: the core's DEFs the census wrote for the app, over its database), started at its first call and stopped after
// ten minutes without one, so two apps answer at once and one app answers in its order.
//
// The router's own store is the registry's: the registry package (AREST_REGISTRY, by default ~/.arest/residents)
// compiled into its store directory (AREST_REGISTRY_STORE, by default ~/.arest/stores/registry) as an app's package is
// (Compile), where it has not been. Its App facts say which apps there are, where each package is and where each store
// is, and the core reads them (route:apps), as it reads any store. The tools listed are the router's own four
// (route:tools) and the verbs an app can serve (route:verbs), every one but apps taking `app`. Every sentence the router
// answers is the core's (route:*), written as its text where it is an atom and as its JSON otherwise; this file
// starts, stops and speaks to the app servers, and runs the census and the compiles. An app the registry says another
// server serves (route:remotes) is asked there (Remote).
//
//   java -cp <classes;sqlite-jdbc;slf4j-api> Router
//
// AREST_BASE names lambda/base and AREST_CENSUS the census (readings-census, built in tools/lean-host), each by default
// where it stands beside these classes. AREST_LOGIN names the caller of every MCP call, whatever a call names (a
// credential where AREST_LOGIN_URL names who vouches for it: login, loginOf). AREST_HTTP_PORT, when set, serves HTTP on
// 127.0.0.1 too: /<app>/<resource> is passed to that app's server with the same login as MCP.
public class Router {
    static final PrintStream OUT = Host.OUT;
    static final long IDLE_MS = 600000L;
    static final long STOP_WAIT_S = 180L;
    static final int MAX_ANSWER = 2000000;
    // the apps served, as the registry last read says: swapped whole when the registry changes, never edited in place
    static volatile LinkedHashMap<String, App> APPS = new LinkedHashMap<String, App>();
    static final ExecutorService POOL = Executors.newCachedThreadPool();
    static String base, registryPkg, registryDir, registryDb;
    static volatile boolean closing;
    // the core's evaluator is one, its indexes shared, so it evaluates one form at a time
    static final Object CORE = new Object();

    // A LOGIN MAY BE A CREDENTIAL. AREST_LOGIN names the caller; where AREST_LOGIN_URL names an identity provider's
    // endpoint that answers who holds a credential, AREST_LOGIN is that credential, sent as the Authorization header,
    // and the login is the id of the user the answer names ($.user.id, else $.id). So a person signs in by their own
    // key, and the key is neither stored nor printed. A credential the provider does not vouch for is no login: every
    // call is then anonymous, and the router says so without the credential. The provider is asked over https only,
    // or over http to this machine, so the credential is never sent in the clear. A login that is a name (no scheme
    // before it, no space in it) is not sent at all: it is the caller as it stands, whatever AREST_LOGIN_URL names.
    // Answers <the login, what the provider answered where it vouches for no one>.
    static String[] loginOf(String raw, String url) {
        // a credential has its scheme before it ("<scheme> <key>"); a login with no space in it is a name, and is itself
        if (raw.isEmpty() || url.isEmpty() || raw.trim().indexOf(' ') < 0) return new String[] { raw, "" };
        String[] named = vouched("Authorization", raw, url);
        if (named[0].isEmpty()) System.err.println("router: " + url + " did not vouch for the server's login or approver (" + named[1] + ")");
        return named;
    }
    // the user the provider at `url` names for a credential sent to it as the header `header`
    static String[] vouched(String header, String raw, String url) {
        int code = 0;
        String said = "";
        if (!Remote.confidential(url)) return new String[] { "", "not https" };
        try {
            java.net.HttpURLConnection c = (java.net.HttpURLConnection) new java.net.URL(url).openConnection();
            c.setInstanceFollowRedirects(false);
            c.setConnectTimeout(15000);
            c.setReadTimeout(30000);
            c.setRequestProperty(header, raw);
            c.setRequestProperty("Accept", "application/json");
            code = c.getResponseCode();
            if (code >= 200 && code < 300) {
                String text;
                try (java.io.InputStream in = c.getInputStream()) { text = new String(in.readAllBytes(), StandardCharsets.UTF_8); }
                Object j = Gui.Json.parse(text);
                Object u = j instanceof Map ? ((Map<?, ?>) j).get("user") : null;
                Object id = u instanceof Map ? ((Map<?, ?>) u).get("id") : null;
                if ((id == null || String.valueOf(id).isEmpty()) && j instanceof Map) id = ((Map<?, ?>) j).get("id");
                if (id != null && !String.valueOf(id).isEmpty()) {
                    DOCS.put(String.valueOf(id), Gui.Json.write(u instanceof Map ? u : j));
                    return new String[] { String.valueOf(id), "" };
                }
            }
        } catch (Exception e) { said = e.getClass().getSimpleName(); } // its message may quote the credential
        if (code > 0) said = String.valueOf(code);
        return new String[] { "", said };
    }

    // WHAT THE PROVIDER SAYS OF A USER IT VOUCHES FOR IS THAT USER'S DOCUMENT. An app whose readings make User a federated
    // view reads a user's facts, its role among them, from the provider's documents. The one the provider answered at
    // sign-in is handed to the app as a page of that view (sync, with the page a driver would pass), before the first
    // call asked as that user and again when the provider answers another, so who signs in is known to the app by
    // their own document and no list of users is read for it. An app with no such view does not answer the page, and
    // nothing more is asked of it.
    //
    // A DOCUMENT THE APP REFUSES IS SAID. A page is kept whole or not at all, so a document one of whose facts breaks a
    // constraint of the app leaves the app holding nothing of that user, their role included, and no grant holds for
    // them. That was passed over in silence, and the first sign of it was a person's approval refused after they had
    // given it. So what the app refused the page for is kept, said beside each answer asked as that user, and asked
    // of the app again after a minute, since a mended reading or store may take the same document.
    static final ConcurrentHashMap<String, String> DOCS = new ConcurrentHashMap<String, String>();
    static final ConcurrentHashMap<String, String> TOLD = new ConcurrentHashMap<String, String>();
    static final ConcurrentHashMap<String, Object[]> REFUSED = new ConcurrentHashMap<String, Object[]>();
    static Object[] page(String doc) { return new Object[] { "User", new Object[0], new Object[0], "{\"docs\":[" + doc + "]}" }; }
    /** Hands `who`'s document to the app, once while it stays the same, and answers what the app refused it for: ""
     *  where the app kept it, where it has no such view, and where there is no document to hand over. */
    static String introduce(App x, String who) {
        // an app of another server is told of the user by that server, whose provider answers it for the same credential
        return x instanceof Remote ? "" : introduce(x.name, who, a -> x.request("tools/call", Host.obj("name", "sync", "arguments", a)));
    }
    /** How an app is asked a `sync`: an app's process by the router, and the store of a server of one app by itself. */
    interface Sync { Map<?, ?> answer(Map<String, Object> arguments) throws Exception; }
    static String introduce(String app, String who, Sync sync) {
        String doc = who.isEmpty() ? null : DOCS.get(who), key = app + "\n" + who;
        if (doc == null || doc.equals(TOLD.get(key))) return "";
        Object[] held = REFUSED.get(key);
        if (held != null && doc.equals(held[0]) && System.currentTimeMillis() - (Long) held[2] < 60000L) return (String) held[1];
        Map<String, Object> a = new LinkedHashMap<String, Object>();
        a.put("args", page(doc));
        a.put("caller", who);
        try {
            String why = refusal(sync.answer(a));
            if (why.isEmpty()) { TOLD.put(key, doc); REFUSED.remove(key); return ""; }
            if (REFUSED.size() > 1024) REFUSED.clear();
            REFUSED.put(key, new Object[] { doc, why, System.currentTimeMillis() });
            return why;
        } catch (Exception e) { return ""; }
    }
    /** Why the app refused a page: a sync answers <its rows, its effects>, a row is <"page", cursor, outcome, ...>, and a
     *  refused row's outcome is <"refused", the reasons>. The reasons as the app words them, "" where it refused none. */
    static String refusal(Map<?, ?> r) {
        try {
            Map<?, ?> result = (Map<?, ?>) r.get("result");
            Object all = Gui.Json.parse(String.valueOf(((Map<?, ?>) ((Object[]) result.get("content"))[0]).get("text")));
            List<Object> why = new ArrayList<Object>();
            if (all instanceof Object[] && ((Object[]) all).length > 0 && ((Object[]) all)[0] instanceof Object[])
                for (Object row : (Object[]) ((Object[]) all)[0]) {
                    if (!(row instanceof Object[]) || ((Object[]) row).length < 3 || !(((Object[]) row)[2] instanceof Object[])) continue;
                    Object[] outcome = (Object[]) ((Object[]) row)[2];
                    if (outcome.length > 1 && "refused".equals(outcome[0])) why.add(outcome[1]);
                }
            return why.isEmpty() ? "" : Gui.Json.write(why.size() == 1 ? why.get(0) : why.toArray());
        } catch (Exception e) { return ""; }
    }
    /** What a caller reads where an app refused the document their provider answers for them. */
    static Object notKept(String app, String who, String why) {
        Object reasons;
        try { reasons = Gui.Json.parse(why); } catch (Exception e) { reasons = why; }
        return new Object[] { app + " refused the document the identity provider answers for", who,
            "so it holds nothing that document says of them, their role included", reasons };
    }

    /** An answer's texts, with that one after them where the app refused the caller's document. */
    static Object[] beside(Object[] content, String app, String who, String why) {
        return why.isEmpty() ? content : and(content, text(notKept(app, who, why)));
    }
    static Object[] and(Object[] content, String text) {
        Object[] out = java.util.Arrays.copyOf(content, content.length + 1);
        out[content.length] = Host.obj("type", "text", "text", text);
        return out;
    }

    // A BROWSER SIGNS IN BY ITS OWN SESSION. Where AREST_LOGIN_COOKIE names the cookie the identity provider keeps a
    // browser's session in, a request to the HTTP listener that carries it is asked as the user the provider names for
    // it: the cookie of that name (and its numbered parts, "<name>.0", ...) is sent to AREST_LOGIN_URL as the request's
    // Cookie header and nothing else of the request is, and the answer is taken for ten minutes, as a login's is. So a
    // person at the browser acts as themselves beside an agent whose calls are the server's login. Where people can sign
    // in (AREST_LOGIN_URL), a request that signs nobody in is nobody's, so a page shows nothing of what the agent may
    // see until a person signs in. Where they can't, a request on this machine is the server's login's.
    static final ConcurrentHashMap<String, Object[]> SESSIONS = new ConcurrentHashMap<String, Object[]>();
    //
    // AND A CLIENT SIGNS IN BY ITS OWN CREDENTIAL. A request that carries an Authorization header is asked as the user
    // the provider names for it, and as no one where it names none: a credential shown and not vouched for never
    // becomes the server's login. On a shared server (AREST_HTTP_HOST) no request is the server's login at all.
    //
    // AND A PERSON SIGNS IN ON THE PAGE. The provider's cookie reaches only the hosts it is set for, which this machine's
    // listener is not. So a person gives the page their own credential once (POST /session): the provider is asked whom
    // it is for, and the browser is given a random token in a cookie that no script reads and no other site's request
    // carries. The credential is held in this process with the token, for an app that another server serves is asked
    // with it, and is written nowhere. Both last eight hours at most, and end when they sign out or the server stops.
    // It is never the server's login: an agent's calls beside it stay the server's.
    // Answers <the caller, "1" where the request signed in by itself>.
    static final long SIGNED_MS = 8 * 3600000L;
    static final ConcurrentHashMap<String, Object[]> SIGNED = new ConcurrentHashMap<String, Object[]>();
    static boolean shared() { return !Reader.path("AREST_HTTP_HOST", "").isEmpty(); }
    // Cookies of one host are shared by its ports, so the name says the port; a published host has the name to itself.
    static String cookie() { return shared() ? "__Host-arest-session" : "arest-session-" + HttpTransport.port; }
    // A value may stand in quotes (RFC 6265, 4.1.1), as the windows' own Java client sends it.
    static String token(String cookies) {
        String name = cookie() + "=";
        if (cookies != null) for (String part : cookies.split(";")) if (part.trim().startsWith(name))
            return part.trim().substring(name.length()).replaceAll("^\"(.*)\"$", "$1");
        return "";
    }
    // AND THE PERSON THE SERVER ASKS FOR GIVES NO KEY. The server holds AREST_APPROVER's word already, but a request on
    // this machine may be an agent's as well as a person's, so none is signed in as them for asking. What asks (POST
    // /session with the page to open) has the server open a link in the browser of whoever sits at this machine, the
    // desktop's own or the program AREST_BROWSER names. The link signs that browser in as them, once and within a
    // minute, and goes nowhere else: what asked is told only that it was opened. A shared server has no one sitting at it.
    static final long LINK_MS = 60000L, LINK_WAIT_MS = 3000L;
    static final Object LINK = new Object();
    static String linkToken = "", linkUser = "", linkPage = "";
    static long linkAt;
    static boolean opens() {
        if (shared() || loginUrl.isEmpty() || Reader.path("AREST_APPROVER", "").trim().indexOf(' ') < 0 ||
            !"127.0.0.1".equals(Reader.path("AREST_HTTP_BIND", "127.0.0.1"))) return false;
        if (!Reader.path("AREST_BROWSER", "").isEmpty()) return true;
        try { return java.awt.Desktop.isDesktopSupported() && java.awt.Desktop.getDesktop().isSupported(java.awt.Desktop.Action.BROWSE); }
        catch (Exception | LinkageError e) { return false; }
    }
    static Map<String, Object> open(String page, String host) {
        if (!opens()) return HttpTransport.error(404);
        // a path of this listener as an address bar writes it, so the link leads nowhere else
        if (page.length() > 2048 || !page.matches("/(?!/)[!-~&&[^\\\\]]*")) return HttpTransport.error(400);
        String who = approver(), token = random();
        if (who.isEmpty()) return HttpTransport.error(401);
        synchronized (LINK) {
            long now = System.currentTimeMillis();
            if (now - linkAt < LINK_WAIT_MS) return HttpTransport.error(429);
            linkAt = now;
            linkToken = token;
            linkUser = who;
            linkPage = page;
        }
        String link = "http://" + host + "/session/" + token, program = Reader.path("AREST_BROWSER", "");
        try {
            if (program.isEmpty()) java.awt.Desktop.getDesktop().browse(java.net.URI.create(link));
            else new ProcessBuilder(program, link).redirectOutput(ProcessBuilder.Redirect.DISCARD)
                .redirectError(ProcessBuilder.Redirect.DISCARD).start();
        } catch (Exception | LinkageError e) {
            synchronized (LINK) { if (linkToken.equals(token)) linkToken = ""; }
            return HttpTransport.error(404);
        }
        return HttpTransport.json(200, Host.obj("opened", true));
    }
    /** GET /session/<token>: the browser the link was opened in is signed in, and led to the page asked for. */
    static Map<String, Object> enter(String token, Map<String, Object> p) {
        if (!"GET".equals(p.get("method"))) return HttpTransport.error(405);
        String who, page;
        synchronized (LINK) {
            if (linkToken.isEmpty() || !java.security.MessageDigest.isEqual(token.getBytes(StandardCharsets.UTF_8), linkToken.getBytes(StandardCharsets.UTF_8)) ||
                System.currentTimeMillis() - linkAt >= LINK_MS) return HttpTransport.error(404);
            who = linkUser;
            page = linkPage;
            linkToken = "";
        }
        return Host.obj("status", 303L, "contentType", HttpTransport.JSON, "body", "", "location", page,
            "cookie", signs(who, "", (String) p.get("cookies")));
    }
    static String random() {
        byte[] random = new byte[32];
        new java.security.SecureRandom().nextBytes(random);
        return java.util.HexFormat.of().formatHex(random);
    }
    /** The cookie that signs a browser in as `who`, or out where `who` is "", in the place of the one it sent. */
    static String signs(String who, String credential, String cookies) {
        String old = token(cookies), token = "";
        if (!old.isEmpty()) SIGNED.remove(old);
        if (!who.isEmpty()) {
            long now = System.currentTimeMillis();
            SIGNED.values().removeIf(s -> now >= (Long) s[1]);
            if (SIGNED.size() > 256) SIGNED.clear();
            token = random();
            SIGNED.put(token, new Object[] { who, now + SIGNED_MS, credential });
        }
        return cookie() + "=" + token + "; Path=/; HttpOnly; SameSite=Strict; Max-Age=" +
            (token.isEmpty() ? 0 : SIGNED_MS / 1000) + (shared() ? "; Secure" : "");
    }
    static String signedIn(String cookies) {
        String token = token(cookies);
        Object[] held = token.isEmpty() ? null : SIGNED.get(token);
        if (held == null) return "";
        if (System.currentTimeMillis() < (Long) held[1]) return (String) held[0];
        SIGNED.remove(token);
        return "";
    }
    /** GET /session says who this browser is signed in as; POST with a key signs in, with an empty one signs out, and with
     *  a page to open has it opened where the person at this machine is signed in. */
    static Map<String, Object> session(Map<String, Object> p) {
        String who = "1".equals(p.get("signed")) ? String.valueOf(p.get("caller")) : "";
        if ("GET".equals(p.get("method"))) return HttpTransport.json(200, signedAs(who));
        if (!"application/json".equalsIgnoreCase(String.valueOf(p.get("contentType")))) return HttpTransport.error(415);
        if (!(p.get("body") instanceof Map)) return HttpTransport.error(400);
        Object page = ((Map<?, ?>) p.get("body")).get("open");
        if (page instanceof String) return open((String) page, String.valueOf(p.get("host")));
        if (!(((Map<?, ?>) p.get("body")).get("key") instanceof String)) return HttpTransport.error(400);
        String key = ((String) ((Map<?, ?>) p.get("body")).get("key")).trim();
        if (key.length() > 4096 || key.chars().anyMatch(c -> c < 32 || c > 126)) return HttpTransport.error(400);
        if (!key.isEmpty()) {
            if (loginUrl.isEmpty()) return HttpTransport.error(404);
            // A key alone is written as the server's own login writes its key: in the scheme before the last space.
            int scheme = loginRaw.trim().lastIndexOf(' ');
            if (key.indexOf(' ') < 0 && scheme > 0) key = loginRaw.trim().substring(0, scheme + 1) + key;
            who = vouched("Authorization", key, loginUrl)[0];
            if (who.isEmpty()) return HttpTransport.error(401);
        }
        if (key.isEmpty()) who = "";
        Map<String, Object> answer = HttpTransport.json(200, signedAs(who));
        answer.put("cookie", signs(who, key, (String) p.get("cookies")));
        return answer;
    }
    static Map<String, Object> signedAs(String who) {
        String provider = "", name = who;
        try { provider = String.valueOf(java.net.URI.create(loginUrl).getHost()); } catch (RuntimeException e) { }
        try {
            Object doc = who.isEmpty() || !DOCS.containsKey(who) ? null : Gui.Json.parse(DOCS.get(who));
            Object email = doc instanceof Map ? ((Map<?, ?>) doc).get("email") : null;
            if (email instanceof String && !((String) email).isEmpty()) name = (String) email;
        } catch (RuntimeException e) { }
        return Host.obj("signIn", !loginUrl.isEmpty(), "provider", loginUrl.isEmpty() ? "" : provider, "user", who, "name", name,
            "open", who.isEmpty() && opens());
    }
    static String[] caller(String cookies, String authorization) {
        boolean shared = shared();
        String name = Reader.path("AREST_LOGIN_COOKIE", "");
        if (!loginUrl.isEmpty() && authorization != null && !authorization.trim().isEmpty())
            return new String[] { session("Authorization", authorization.trim()), "1" };
        String person = signedIn(cookies);
        if (!person.isEmpty()) return new String[] { person, "1" };
        StringBuilder mine = new StringBuilder();
        if (!name.isEmpty() && !loginUrl.isEmpty() && cookies != null) for (String part : cookies.split(";")) {
            String c = part.trim();
            int eq = c.indexOf('=');
            String k = eq < 0 ? "" : c.substring(0, eq);
            if (k.equals(name) || k.startsWith(name + ".")) mine.append(mine.length() == 0 ? "" : "; ").append(c);
        }
        String id = mine.length() == 0 ? "" : session("Cookie", mine.toString());
        if (!id.isEmpty()) return new String[] { id, "1" };
        return shared ? new String[] { "", "1" } : new String[] { loginUrl.isEmpty() ? login() : "", "" };
    }
    /** A credential this server was given that its provider vouches for `who` by, "" where it holds none: the login's, the
     *  person's it asks for, one given on the page, or one a request signed in by itself with. A name is none, so a
     *  caller that is only a name is no one to another server. */
    static String credential(String who) {
        if (who.isEmpty() || loginUrl.isEmpty()) return "";
        if (who.equals(loginId) && loginRaw.trim().indexOf(' ') > 0) return loginRaw.trim();
        if (who.equals(approverId)) return Reader.path("AREST_APPROVER", "").trim();
        for (Object[] s : SIGNED.values())
            if (who.equals(s[0]) && System.currentTimeMillis() < (Long) s[1] && !((String) s[2]).isEmpty()) return (String) s[2];
        for (Map.Entry<String, Object[]> s : SESSIONS.entrySet())
            if (who.equals(s.getValue()[0]) && s.getKey().startsWith("Authorization\n")) return s.getKey().substring("Authorization\n".length());
        return "";
    }
    static String session(String header, String raw) {
        String key = header + "\n" + raw;
        Object[] held = SESSIONS.get(key);
        if (held != null && System.currentTimeMillis() - (Long) held[1] < 600000L) return (String) held[0];
        String id = vouched(header, raw, loginUrl)[0];
        if (id.isEmpty()) { SESSIONS.remove(key); return ""; }
        if (SESSIONS.size() > 256) SESSIONS.clear();
        SESSIONS.put(key, new Object[] { id, System.currentTimeMillis() });
        return id;
    }

    // WHO CALLS A VERB OVER HTTP MUST BE AUTHENTICATED BY THE APP'S OWN READINGS. A verb reads and writes facts directly,
    // and the provider vouches for every account it has, a customer's too. So a call that signed in by itself is passed
    // on only where the app's facts hold that User as authenticated (the fact type the core's grants ask first), asked
    // again each minute; an app that has no such fact type answers no such caller.
    static final ConcurrentHashMap<String, Long> KNOWN = new ConcurrentHashMap<String, Long>();
    static boolean authenticated(App x, String who) {
        String key = x.name + "\n" + who;
        Long at = KNOWN.get(key);
        if (at != null && System.currentTimeMillis() - at < 60000L) return true;
        try {
            Map<String, Object> a = new LinkedHashMap<String, Object>();
            a.put("args", new Object[] { "UserIsAuthenticated" });
            a.put("caller", who);
            Map<?, ?> r = x.request("tools/call", Host.obj("name", "query", "arguments", a));
            Map<?, ?> result = (Map<?, ?>) r.get("result");
            if (result == null || Boolean.TRUE.equals(result.get("isError"))) return false;
            Object rows = Gui.Json.parse(String.valueOf(((Map<?, ?>) ((Object[]) result.get("content"))[0]).get("text")));
            for (Object row : (Object[]) rows) if (((Object[]) row).length == 1 && who.equals(String.valueOf(((Object[]) row)[0]))) {
                if (KNOWN.size() > 1024) KNOWN.clear();
                KNOWN.put(key, System.currentTimeMillis());
                return true;
            }
        } catch (Exception e) { }
        return false;
    }

    /** What words of an app's readings come to, read by what its compile left. A question (readings-census --ask) is a
     *  query and whether it asks if there is anything, the values that a type may have, or why it is no question.
     *  Sentences that say facts (--say) are those facts, each with who it says its players are, or why one of them says
     *  none. */
    static Map<?, ?> read(String how, String lam, String text) throws Exception {
        ProcessBuilder pb = new ProcessBuilder(Compile.censusPath(), how, lam);
        pb.redirectError(ProcessBuilder.Redirect.INHERIT);
        Process p = pb.start();
        try (java.io.OutputStream to = p.getOutputStream()) { to.write(text.getBytes(StandardCharsets.UTF_8)); }
        java.io.ByteArrayOutputStream said = new java.io.ByteArrayOutputStream();
        byte[] b = new byte[8192];
        try (java.io.InputStream from = p.getInputStream()) { for (int n; (n = from.read(b)) > 0; ) said.write(b, 0, n); }
        if (p.waitFor() != 0) return Host.obj("none", "the words could not be read");
        return (Map<?, ?>) Gui.Json.parse(new String(said.toByteArray(), StandardCharsets.UTF_8));
    }

    // the sentences among the facts of one argument: a string for a list of them, or each string in the place of a fact,
    // where a list opens with a fact or a sentence. The name of a fact type has no space in it, and a sentence has.
    static List<Object> sentences(Object facts) {
        List<Object> out = new ArrayList<Object>();
        if (facts instanceof String) out.add(facts);
        else if (facts instanceof Object[] && ((Object[]) facts).length > 0) {
            Object first = ((Object[]) facts)[0];
            if (first instanceof Object[] || first instanceof String && ((String) first).trim().indexOf(' ') > 0)
                for (Object f : (Object[]) facts) if (f instanceof String) out.add(f);
        }
        return out;
    }
    /** The arguments of a write with each sentence as the fact it says, or null where there is no sentence; `why` takes
     *  what is wrong with one. What is taken back in words is the second argument of an assert. A sentence that comes and
     *  names a player by a type below that of its role, `Cat 'Tom' is tame`, says too that it is one of them. */
    static Object[] stated(String name, Object[] args, String lam, String[] why) throws Exception {
        boolean back = "retract".equals(name);
        List<Object> said = new ArrayList<Object>();
        if (back) { for (Object a : args) if (a instanceof String) said.add(a); else return null; }
        else for (Object a : args) said.addAll(sentences(a));
        if (said.isEmpty()) return null;
        Map<?, ?> read = read("--say", lam, Gui.Json.write(said.toArray()));
        if (!(read.get("facts") instanceof Object[])) { why[0] = String.valueOf(read.get("none")); return null; }
        java.util.Iterator<Object> facts = java.util.Arrays.asList((Object[]) read.get("facts")).iterator();
        java.util.Iterator<Object> who = java.util.Arrays.asList((Object[]) read.get("who")).iterator();
        if (back) return new Object[] { new Object[0], read.get("facts") };
        Object[] out = new Object[args.length];
        for (int i = 0; i < args.length; i++) {
            if (sentences(args[i]).isEmpty()) { out[i] = args[i]; continue; }
            List<Object> a = new ArrayList<Object>();
            for (Object f : args[i] instanceof String ? new Object[] { args[i] } : (Object[]) args[i])
                if (f instanceof String) {
                    a.add(facts.next());
                    Object[] also = (Object[]) who.next();
                    if (i == 0) a.addAll(java.util.Arrays.asList(also));
                } else a.add(f);
            out[i] = a.toArray();
        }
        return out;
    }

    /** The rows of one fact type as the app answers them to `who`: none where it has no such fact type or answers an error. */
    static Object[] held(App x, String who, String factType) {
        try {
            Map<String, Object> a = new LinkedHashMap<String, Object>();
            a.put("args", new Object[] { factType });
            a.put("caller", who);
            Map<?, ?> r = x.request("tools/call", Host.obj("name", "query", "arguments", a));
            Map<?, ?> result = (Map<?, ?>) r.get("result");
            if (result == null || Boolean.TRUE.equals(result.get("isError"))) return new Object[0];
            Object rows = Gui.Json.parse(String.valueOf(((Map<?, ?>) ((Object[]) result.get("content"))[0]).get("text")));
            List<Object> out = new ArrayList<Object>();
            if (rows instanceof Object[]) for (Object row : (Object[]) rows) if (row instanceof Object[]) out.add(row);
            return out.toArray();
        } catch (Exception e) { return new Object[0]; }
    }
    /** The links the app offers `who` on one entity (actions): none where it offers none or answers an error. */
    static Object[] offered(App x, String who, String entity) {
        try {
            Map<String, Object> a = new LinkedHashMap<String, Object>();
            a.put("args", new Object[] { entity });
            a.put("caller", who);
            Map<?, ?> r = x.request("tools/call", Host.obj("name", "actions", "arguments", a));
            Map<?, ?> result = (Map<?, ?>) r.get("result");
            if (result == null || Boolean.TRUE.equals(result.get("isError"))) return new Object[0];
            Object links = Gui.Json.parse(String.valueOf(((Map<?, ?>) ((Object[]) result.get("content"))[0]).get("text")));
            return links instanceof Object[] ? (Object[]) links : new Object[0];
        } catch (Exception e) { return new Object[0]; }
    }
    /** The value a link's pair of this name has: null where it has no such pair. */
    static Object part(Object link, String name) {
        if (link instanceof Object[]) for (Object pair : (Object[]) link)
            if (pair instanceof Object[] && ((Object[]) pair).length == 2 && name.equals(((Object[]) pair)[0])) return ((Object[]) pair)[1];
        return null;
    }
    static boolean has(Object[] rows, String who) {
        for (Object row : rows) if (((Object[]) row).length == 1 && who.equals(String.valueOf(((Object[]) row)[0]))) return true;
        return false;
    }

    // THE LOGIN IS ASKED AGAIN. A credential's user is taken for ten minutes, then asked of the provider again, so a key
    // revoked there stops acting within that time; a provider that did not answer is asked again at the next call
    // instead of leaving the caller anonymous for the life of the process. A plain login is itself.
    static String loginRaw = "", loginUrl = "", loginId = "";
    static volatile String loginSaid = "";
    static long loginAt;
    static synchronized String login() {
        if (loginUrl.isEmpty()) return loginRaw;
        if (!loginId.isEmpty() && System.currentTimeMillis() - loginAt < 600000L) return loginId;
        String[] named = loginOf(loginRaw, loginUrl);
        loginAt = System.currentTimeMillis();
        loginSaid = named[1];
        return loginId = named[0];
    }

    // THE CALLER IS TOLD. While no one vouches for the login, each answer of a verb has a second text beside it: what the
    // facts of `db` say of the login, with the provider's address and what it answered (route:anonymous). Its words are
    // the readings'; DEFs compiled before they had them add nothing.
    static Object[] told(Object[] answer, String db) {
        String said = loginSaid;
        if (said.isEmpty()) return answer;
        String why;
        try { why = say("route:anonymous", db, loginUrl, said); }
        catch (RuntimeException e) { return answer; }
        Object[] out = java.util.Arrays.copyOf(answer, answer.length + 1);
        out[answer.length] = Host.obj("type", "text", "text", why);
        return out;
    }

    // A FACT ONLY A PERSON MAY ADD IS ASKED OF THE PERSON (request_fact). The router asks the person at its client by
    // MCP elicitation, showing the fact and why, and asserts it as the user AREST_APPROVER names (a credential the
    // provider at AREST_LOGIN_URL vouches for, as a login is) only when they accept. The credential is the router's: the
    // session that asks never holds it, and an answer is the client's, which a person gives. A client that cannot ask,
    // or a router with no one to ask for, writes nothing and says so.
    static final ConcurrentHashMap<String, CompletableFuture<Map<?, ?>>> ASKED = new ConcurrentHashMap<String, CompletableFuture<Map<?, ?>>>();
    static final AtomicLong ASK_SEQ = new AtomicLong();
    static volatile boolean canElicit;
    static volatile String approverId = "";
    static volatile long approverAt;
    static final Object APPROVER = new Object();
    static String approver() {
        String raw = Reader.path("AREST_APPROVER", "");
        // a person is asked for only where the provider vouches for them: a setting with no scheme before it is a bare
        // name, which is no one's word, and it is never passed on as a caller, since it may be a key set without one
        if (raw.isEmpty() || loginUrl.isEmpty() || raw.trim().indexOf(' ') < 0) return "";
        if (!approverId.isEmpty() && System.currentTimeMillis() - approverAt < 600000L) return approverId;
        // asked of the provider outside the router's own lock, so no other message waits on it
        synchronized (APPROVER) {
            if (!approverId.isEmpty() && System.currentTimeMillis() - approverAt < 600000L) return approverId;
            String id = loginOf(raw, loginUrl)[0];
            approverAt = System.currentTimeMillis();
            approverId = id;
            return id;
        }
    }
    static Object[] askFact(App x, Map<String, Object> a) throws Exception {
        String who = approver();
        if (who.isEmpty()) return new Object[] { say("route:no_approver"), true };
        if (!canElicit) return new Object[] { say("route:cannot_ask"), true };
        Object fact = a.get("fact");
        if (!(fact instanceof Object[]) || ((Object[]) fact).length < 2) return new Object[] { say("route:fact_shape"), true };
        // THE PERSON IS ASKED ONLY FOR WHAT THE APP WOULD TAKE FROM THEM. Their yes is written as them, so before they
        // are asked the app is handed their document and is asked whether it holds them: as an authenticated User, where
        // it holds any, and with the grant to create the fact's Function, where it grants that Function to anyone (User
        // is authorized for Permission on Function, security.md). Where it does not, nothing is asked, and the answer
        // says who the person asked is and what the app said. The app is started by these calls, so a yes is written
        // at once.
        String unkept = introduce(x, who);
        if (!unkept.isEmpty()) return new Object[] { text(new Object[] { "nothing was asked", notKept(x.name, who, unkept) }), true };
        String function = String.valueOf(((Object[]) fact)[0]);
        Object[] known = held(x, who, "UserIsAuthenticated");
        // (another server passes on no verb of a caller its app does not hold as authenticated, whatever the app says)
        if ((known.length > 0 || x instanceof Remote) && !has(known, who))
            return new Object[] { text(new Object[] { "nothing was asked", x.name + " holds no authenticated User for the person asked", who }), true };
        List<Object> grants = new ArrayList<Object>();
        for (Object row : held(x, who, "UserIsAuthorizedForPermissionOnFunction"))
            if (((Object[]) row).length == 3 && function.equals(String.valueOf(((Object[]) row)[2]))) grants.add(row);
        boolean granted = grants.isEmpty();
        for (Object row : grants) if (who.equals(String.valueOf(((Object[]) row)[0])) && "create".equals(String.valueOf(((Object[]) row)[1]))) granted = true;
        if (!granted)
            return new Object[] { text(new Object[] { "nothing was asked", x.name + " grants the person asked no create on " + function, who }), true };
        // AND WHERE THE FACT IS A LINK THE APP OFFERS THEM, IT IS THAT LINK. A fact that fires a transition is offered to a
        // caller as a link of the entity it is about, with the role its actor plays filled in as the caller (actions; the
        // links of an entity are its status's transitions, less those the caller is not authorized for). So the links
        // the app offers the person asked on each thing the fact names are read, and where one is of this fact type and
        // names them in a role, the fact must name them there: a fact that names another User in the actor's place is
        // one the app refuses from them, so nothing is asked, and the answer says who the person asked is.
        Object[] named = (Object[]) fact;
        for (int i = 1; i < named.length; i++) {
            for (Object link : offered(x, who, String.valueOf(named[i]))) {
                Object type = part(link, "fact type"), fields = part(link, "fields");
                if (!function.equals(String.valueOf(type)) || !(fields instanceof Object[])) continue;
                for (Object field : (Object[]) fields) {
                    if (!(field instanceof Object[]) || ((Object[]) field).length < 3) continue;
                    int at;
                    try { at = Integer.parseInt(String.valueOf(((Object[]) field)[0])); } catch (NumberFormatException e) { continue; }
                    if (!who.equals(String.valueOf(((Object[]) field)[2])) || at < 1 || at >= named.length) continue;
                    if (!who.equals(String.valueOf(named[at])))
                        return new Object[] { text(new Object[] { "nothing was asked", "the fact names " + String.valueOf(named[at]) + " where " + x.name
                            + " takes it only from the person asked, who is", who }), true };
                }
            }
        }
        // why it is asked, one short line of it: a long message is cut by the client where it matters
        String why0 = a.get("why") == null ? "" : String.valueOf(a.get("why")).replace('\n', ' ').trim();
        String why = why0.length() > 200 ? why0.substring(0, 199) + "…" : why0;
        String rid = "arest-ask-" + ASK_SEQ.incrementAndGet();
        CompletableFuture<Map<?, ?>> f = new CompletableFuture<Map<?, ?>>();
        ASKED.put(rid, f);
        // the question is the fact and why, and the one field is the yes: a form with further fields was not shown by
        // the client at all and came back cancelled, and the caller shows what the fact rests on
        Object ask = Host.obj("jsonrpc", "2.0", "id", rid, "method", "elicitation/create", "params", Host.obj(
            "message", say("route:ask", x.name, Host.core(fact), why),
            "requestedSchema", Host.obj("type", "object",
                "properties", Host.obj("approve", Host.obj("type", "boolean", "title", say("route:approve_title"),
                    "description", say("route:approve_note"))),
                "required", new Object[] { "approve" })));
        synchronized (OUT) { OUT.println(Gui.Json.write(ask)); }
        Map<?, ?> answer;
        try { answer = f.get(30, TimeUnit.MINUTES); }
        catch (java.util.concurrent.TimeoutException e) { return new Object[] { say("route:no_answer", "30"), true }; }
        catch (Exception e) { return new Object[] { say("route:ask_ended", e.getClass().getSimpleName()), true }; }
        finally { ASKED.remove(rid); }
        Map<?, ?> res = answer.get("result") instanceof Map ? (Map<?, ?>) answer.get("result") : null;
        String action = res == null ? "error" : String.valueOf(res.get("action"));
        Object content = res == null ? null : res.get("content");
        boolean yes = "accept".equals(action) && content instanceof Map && "true".equals(String.valueOf(((Map<?, ?>) content).get("approve")));
        if (!yes) return new Object[] { say("route:not_added", action), false };
        Map<String, Object> args = new LinkedHashMap<String, Object>();
        args.put("args", new Object[] { new Object[] { fact } });
        args.put("caller", who);
        Map<?, ?> r = x.request("tools/call", Host.obj("name", "assert", "arguments", args));
        if (r.get("error") != null) return new Object[] { String.valueOf(((Map<?, ?>) r.get("error")).get("message")), true };
        Map<?, ?> result = (Map<?, ?>) r.get("result");
        StringBuilder said = new StringBuilder();
        if (result.get("content") instanceof Object[]) for (Object c : (Object[]) result.get("content")) said.append(String.valueOf(((Map<?, ?>) c).get("text")));
        Object answered;
        try { answered = Host.core(Gui.Json.parse(said.toString())); } catch (Exception e) { answered = said.toString(); }
        // a yes the app refuses is no fact added: the answer says so, and who it was added as, since a fact that names
        // another User than the person asked is refused by the app's own rules
        if (answered instanceof Object[] && ((Object[]) answered).length > 0 && "refused".equals(((Object[]) answered)[0]))
            return new Object[] { text(new Object[] { "the person agreed and " + x.name + " refused the fact, so nothing was written", "it was added as", who, answered }), true };
        return new Object[] { say("route:added", answered), Boolean.TRUE.equals(result.get("isError")) };
    }

    public static void main(String[] args) throws Exception {
        System.setOut(System.err);
        String home = System.getProperty("user.home").replace('\\', '/');
        base = Compile.basePath();
        registryPkg = Compile.full(Reader.path("AREST_REGISTRY", home + "/.arest/residents"));
        registryDir = Compile.full(Reader.path("AREST_REGISTRY_STORE", home + "/.arest/stores/registry"));
        registryDb = registryDir + "/store.db";
        loginRaw = Reader.path("AREST_LOGIN", "");
        loginUrl = Reader.path("AREST_LOGIN_URL", "");
        login();
        // the person request_fact asks for is vouched for now, beside the boot, and not while they wait on a question
        POOL.submit(Router::approver);
        // the registry is compiled as an app's package is, where it has not been
        if (!new File(registryDir, "app.lam").isFile()) {
            new File(registryDir).mkdirs();
            File log = new File(registryDir, "install.log");
            int code = Compile.child(registryPkg, registryDir, log).waitFor();
            if (code != 0) {
                System.err.println("router: the registry package " + registryPkg + " did not compile (exit " + code + "); see " + log);
                System.exit(1);
            }
        }
        Compile.core();
        Registrations.register(base);
        refresh(false);
        System.err.println("router: " + APPS.size() + " apps from " + registryDir + ": " + String.join(", ", APPS.keySet()));
        Thread idle = new Thread(() -> {
            while (true) {
                try { Thread.sleep(60000); } catch (InterruptedException e) { return; }
                for (App a : APPS.values()) a.restIfIdle();
                for (App a : CELLS.values()) a.restIfIdle();
            }
        });
        idle.setDaemon(true);
        idle.start();
        Thread claims = new Thread(() -> {
            while (true) {
                try { Thread.sleep(500); } catch (InterruptedException e) { return; }
                for (App a : APPS.values()) a.letGo();
                for (App a : CELLS.values()) a.letGo();
            }
        });
        claims.setDaemon(true);
        claims.start();
        String port = Reader.path("AREST_HTTP_PORT", "");
        if (!port.isEmpty()) listen(Integer.parseInt(port));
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
                        CompletableFuture<Map<?, ?>> f = ASKED.remove(String.valueOf(m0.get("id")));
                        if (f != null) f.complete(m0);
                        return;
                    }
                } catch (Throwable e) { }
                // a call that throws (an app busy with its compile, an app not compiled) is answered under its own id, or
                // the client, which matches an answer to its call by id, waits on it until its own timeout
                try { Map<?, ?> m = (Map<?, ?>) Gui.Json.parse(l); id = m.get("id"); reply = handle(m, null, false); }
                catch (Throwable e) { reply = id == null ? null : Host.fail(id, String.valueOf(e.getMessage())); }
                if (reply != null) synchronized (OUT) { OUT.println(Gui.Json.write(reply)); }
            });
        }
        // a shared server has no client of its own: it serves its listener until it is stopped
        if (!port.isEmpty() && !Reader.path("AREST_HTTP_HOST", "").isEmpty()) new java.util.concurrent.CountDownLatch(1).await();
        // the client has gone: no one is left to answer a question, so each open one ends with nothing written
        for (CompletableFuture<Map<?, ?>> f : ASKED.values()) f.completeExceptionally(new java.io.EOFException("the client has gone"));
        ASKED.clear();
        // the calls it has made are answered, then every app stops; a compile runs on
        closing = true;
        POOL.shutdown();
        POOL.awaitTermination(10, TimeUnit.MINUTES);
        for (App a : CELLS.values()) a.stop();
        for (App a : APPS.values()) a.stop();
        System.exit(0);
    }

    // THE APP LIST IS THE REGISTRY'S AS IT STANDS. Whenever the registry's DEFs or store have changed since they were
    // last read (a compile of the registry writes both), the DEFs are read again and the apps the core says it serves
    // (route:apps) are taken: an app it adds is served, one it drops or suspends is stopped, one whose directories moved
    // is started over them, and the client is told the tools changed. The store's connections are closed after each
    // read, because on Windows an open connection keeps its file from being replaced, and a compile replaces it.
    static long lamStamp = Long.MIN_VALUE, dbStamp = Long.MIN_VALUE;
    static void refresh(boolean tell) {
        File lam = new File(registryDir, "app.lam");
        long l = lam.lastModified(), d = new File(registryDb).lastModified();
        if (l == lamStamp && d == dbStamp) return;
        List<App> gone = new ArrayList<App>();
        boolean changed;
        synchronized (Router.class) {
            if (l == lamStamp && d == dbStamp) return;
            Object[] rows, remotes;
            synchronized (CORE) {
                if (l != lamStamp) Reader.loadDefs(registryDir + "/app.lam");
                lamStamp = l;
                dbStamp = d;
                // (a registry compiled before there were such apps says none)
                try {
                    rows = (Object[]) Arest.Ev("route:apps", new Object[] { registryDb });
                    remotes = Arest.DEFS.containsKey("route:remotes") ? (Object[]) Arest.Ev("route:remotes", new Object[] { registryDb }) : new Object[0];
                } finally { Registrations.unwatch(registryDb); }
            }
            LinkedHashMap<String, App> next = new LinkedHashMap<String, App>();
            for (Object r : rows) {
                Object[] row = (Object[]) r;
                String name = String.valueOf(row[0]), pkg = String.valueOf(row[1]).replace('\\', '/'), at = String.valueOf(row[2]).replace('\\', '/');
                App had = APPS.get(name);
                next.put(name, had != null && had.pkg.equals(pkg) && had.dir.equals(at) ? had : new App(name, pkg, at));
            }
            for (Object r : remotes) {
                String name = String.valueOf(((Object[]) r)[0]), at = String.valueOf(((Object[]) r)[1]);
                App had = APPS.get(name);
                next.put(name, had instanceof Remote && had.dir.equals(at) ? had : new Remote(name, at));
            }
            for (Map.Entry<String, App> e : APPS.entrySet()) if (next.get(e.getKey()) != e.getValue()) gone.add(e.getValue());
            changed = !gone.isEmpty() || !next.keySet().equals(APPS.keySet());
            APPS = next;
        }
        for (App a : gone) {
            for (App c : CELLS.values()) if (c.name.startsWith(a.name + "/")) { CELLS.remove(c.name); c.stop(); }
            a.stop();
        }
        if (changed && tell) {
            System.err.println("router: the registry changed; " + APPS.size() + " apps: " + String.join(", ", APPS.keySet()));
            synchronized (OUT) { OUT.println(Gui.Json.write(Host.obj("jsonrpc", "2.0", "method", "notifications/tools/list_changed"))); }
        }
    }

    // A CELL IS NAMED FROM ITS APP: app/north is the cell north of app's store, and app/north/lyon a cell of that one. A
    // store says which cells it has (Domain is contained in Domain), and says so to those who may read it, so a place
    // is one inside the store that is asked, and a name it does not have is the name of nothing.
    static final ConcurrentHashMap<String, App> CELLS = new ConcurrentHashMap<String, App>();
    static App find(String name, String who) throws Exception {
        App x = APPS.get(name);
        int i = name.lastIndexOf('/');
        if (x != null || i < 0) return x;
        App in = find(name.substring(0, i), who);
        if (in == null) return null;
        String cell = name.substring(i + 1);
        // whether an app of another server has the cell is that server's to say
        if (in instanceof Remote) return ((Remote) in).there.isEmpty() ? null :
            CELLS.compute(name, (n, had) -> had != null && had.in == in ? had : new Remote(n, in.dir.replaceAll("/+$", "") + "%2F" + Host.segment(cell), in));
        introduce(in, who);
        Object[] held = held(in, who, "DomainIsContainedInDomain");
        for (Object row : held)
            // one that is in a cell is that cell's to say
            if (cell.equals(String.valueOf(((Object[]) row)[0]))
                    && java.util.Arrays.stream(held).noneMatch(h -> ((Object[]) h)[0].equals(((Object[]) row)[1])))
                return CELLS.compute(name, (n, had) -> had != null && had.in == in ? had : new App(n, null, Host.cell(in.dir, cell), in));
        return null;
    }

    // `who` is the caller of a message that came over HTTP (null on the client's own connection, whose caller is the
    // login), and `signed` whether that request signed in by itself.
    static Object handle(Map<?, ?> msg, String who, boolean signed) throws Exception {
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
            if (who == null) canElicit = version.compareTo("2025-06-18") >= 0 && caps instanceof Map && ((Map<?, ?>) caps).containsKey("elicitation");
            return Host.reply(id, Host.obj("protocolVersion", version,
                "capabilities", Host.obj("tools", Host.obj("listChanged", true), "prompts", Host.obj(), "resources", Host.obj()),
                "serverInfo", Host.obj("name", "arest", "version", "1.0.0"),
                "instructions", say("route:instructions", (Object) names())));
        }
        // the verbalization patterns, each a prompt <name, description, text>, and the skill they make, each resource
        // <uri, name, description, MIME type, text>: constants the census composed from the registry's readings
        if ("prompts/list".equals(method) || "prompts/get".equals(method)) {
            String want = String.valueOf(p.get("name"));
            List<Object> out = new ArrayList<Object>();
            for (Object row : rows("app:prompts")) {
                Object[] r = (Object[]) row;
                if ("prompts/list".equals(method)) out.add(Host.obj("name", text(r[0]), "description", text(r[1])));
                else if (want.equals(text(r[0]))) return Host.reply(id, Host.obj("description", text(r[1]),
                    "messages", new Object[] { Host.obj("role", "user", "content", Host.obj("type", "text", "text", text(r[2]))) }));
            }
            if ("prompts/get".equals(method)) return Host.fail(id, say("route:no_prompt", want));
            return Host.reply(id, Host.obj("prompts", out.toArray()));
        }
        if ("resources/list".equals(method) || "resources/read".equals(method)) {
            String want = String.valueOf(p.get("uri"));
            List<Object> out = new ArrayList<Object>();
            for (Object row : rows("app:skills")) {
                Object[] r = (Object[]) row;
                if ("resources/list".equals(method))
                    out.add(Host.obj("uri", text(r[0]), "name", text(r[1]), "description", text(r[2]), "mimeType", text(r[3])));
                else if (want.equals(text(r[0]))) return Host.reply(id, Host.obj("contents", new Object[] {
                    Host.obj("uri", want, "mimeType", text(r[3]), "text", text(r[4])) }));
            }
            if ("resources/read".equals(method)) return Host.fail(id, say("route:no_resource", want));
            return Host.reply(id, Host.obj("resources", out.toArray()));
        }
        if ("tools/list".equals(method)) {
            Object[] apps = names(), own, verbs;
            synchronized (CORE) {
                try {
                    own = (Object[]) Arest.Ev("route:tools", new Object[] { registryDb });
                    verbs = (Object[]) Arest.Ev("route:verbs", registryDb);
                } finally { Registrations.unwatch(registryDb); }
            }
            List<Object> tools = new ArrayList<Object>();
            for (Object row : own) tools.add(tool((Object[]) row, apps, true));
            for (Object row : verbs) tools.add(tool((Object[]) row, apps, false));
            return Host.reply(id, Host.obj("tools", tools.toArray()));
        }
        if ("tools/call".equals(method)) {
            String name = String.valueOf(p.get("name"));
            Map<String, Object> a = new LinkedHashMap<String, Object>();
            if (p.get("arguments") instanceof Map) for (Map.Entry<?, ?> e : ((Map<?, ?>) p.get("arguments")).entrySet()) a.put(String.valueOf(e.getKey()), e.getValue());
            if ("apps".equals(name)) {
                List<Object> out = new ArrayList<Object>();
                for (App x : APPS.values()) out.add(who == null ? new Object[] { x.name, x.status(), x.dir } : new Object[] { x.name, x.status() });
                return text(id, Gui.Json.write(out.toArray()), false);
            }
            String app = a.get("app") == null ? "" : String.valueOf(a.remove("app"));
            String cell = a.get("cell") == null ? "" : String.valueOf(a.remove("cell"));
            if (!cell.isEmpty()) app = app + "/" + cell;
            App x = find(app, who == null ? login() : who);
            if (x == null) return text(id, cell.isEmpty() ? say("route:no_app", app, names()) : say("route:no_cell", app), true);
            // a person is asked, and an app is compiled, only at the server's own connection
            if (who != null && java.util.Arrays.asList("request_fact", "apps_check", "apps_compile").contains(name))
                return text(id, name + " is answered only at the server's own connection", true);
            if ("request_fact".equals(name)) {
                Object[] r = askFact(x, a);
                return text(id, (String) r[0], (Boolean) r[1]);
            }
            if ("apps_check".equals(name) || "apps_compile".equals(name)) {
                Object meta = p.get("_meta");
                Object token = meta instanceof Map ? ((Map<?, ?>) meta).get("progressToken") : null;
                if (x.in != null) return text(id, say("route:cell_compile", app), true);
                Object[] r = x.run(token, name);
                return text(id, (String) r[0], (Boolean) r[1]);
            }
            // the caller is this router's login and no client's word: a call that names another caller is asked as this one
            String caller = who == null ? login() : who;
            a.put("caller", caller);
            String unkept = introduce(x, caller);
            if (signed && !authenticated(x, caller))
                return text(id, "the facts of " + app + " hold no authenticated User for this caller, so it answers none of its verbs", true);
            // a question in the words of the readings is asked as the query that they make of it, where the app is served
            boolean whether = false, known = false, here = !(x instanceof Remote);
            if (here && "query".equals(name) && a.get("args") instanceof Object[] && ((Object[]) a.get("args")).length == 1
                    && String.valueOf(((Object[]) a.get("args"))[0]).trim().endsWith("?")) {
                Map<?, ?> read = read("--ask", Host.program(x.dir), String.valueOf(((Object[]) a.get("args"))[0]));
                // what the readings have beside it is told at the server's own connection alone
                if (read.get("query") == null) return read.get("values") != null && who == null
                    ? text(id, Gui.Json.write(read.get("values")), false)
                    : text(id, who == null ? String.valueOf(read.get("none")) : "no fact type reads this question", true);
                a.put("args", new Object[] { read.get("query") });
                whether = Boolean.TRUE.equals(read.get("whether"));
                known = Boolean.TRUE.equals(read.get("known"));
            }
            // and a sentence that says a fact stands for the fact
            if (here && ("assert".equals(name) || "retract".equals(name)) && a.get("args") instanceof Object[]) {
                String[] why = new String[1];
                Object[] args = stated(name, (Object[]) a.get("args"), Host.program(x.dir), why);
                if (why[0] != null) return text(id, who == null ? why[0] : "no fact type reads this sentence", true);
                if (args != null) { a.put("args", args); name = "assert"; }
            }
            Map<?, ?> r = x.request("tools/call", Host.obj("name", name, "arguments", a));
            if (r.get("error") != null) return text(id, String.valueOf(((Map<?, ?>) r.get("error")).get("message")), true);
            Map<?, ?> result = (Map<?, ?>) r.get("result");
            if (whether && !Boolean.TRUE.equals(result.get("isError"))) {
                Object rows = Gui.Json.parse(String.valueOf(((Map<?, ?>) ((Object[]) result.get("content"))[0]).get("text")));
                if (rows instanceof Object[] && (((Object[]) rows).length == 0 || ((Object[]) rows)[0] instanceof Object[]))
                    return text(id, ((Object[]) rows).length == 0 ? "\"no\"" : "\"yes\"", false);
            }
            int size = 0;
            if (result.get("content") instanceof Object[]) for (Object c : (Object[]) result.get("content")) size += String.valueOf(((Map<?, ?>) c).get("text")).length();
            if (size > MAX_ANSWER) {
                String said = String.valueOf(((Map<?, ?>) ((Object[]) result.get("content"))[0]).get("text")), most = String.valueOf(MAX_ANSWER);
                // a write is told by its outcome: it stands however long its answer is
                if ((said.startsWith("[\"committed\"") || said.startsWith("[\"refused\"")) && Arest.DEFS.containsKey("route:too_large_write"))
                    return text(id, say("route:too_large_write", name, app, String.valueOf(size), most, Host.core(Gui.Json.parse(said))), Boolean.TRUE.equals(result.get("isError")));
                return text(id, say("route:too_large", name, app, String.valueOf(size), most), true);
            }
            // a count of facts of which the store may lack some says how many are known, and the answer says that it does
            if (known && !Boolean.TRUE.equals(result.get("isError")) && result.get("content") instanceof Object[] && Arest.DEFS.containsKey("route:known"))
                result = Host.obj("content", and((Object[]) result.get("content"), say("route:known")), "isError", result.get("isError"));
            if (!unkept.isEmpty() && result.get("content") instanceof Object[])
                result = Host.obj("content", beside((Object[]) result.get("content"), app, caller, unkept), "isError", result.get("isError"));
            if (who != null || loginSaid.isEmpty() || !(result.get("content") instanceof Object[])) return Host.reply(id, result);
            synchronized (CORE) {
                try { return Host.reply(id, Host.obj("content", told((Object[]) result.get("content"), registryDb), "isError", result.get("isError"))); }
                finally { Registrations.unwatch(registryDb); }
            }
        }
        if (id == null) return null;
        return Host.fail(id, say("route:unknown_method", method));
    }

    // a tool as a client lists it: its name and Description, and the arguments it takes, `app` first where it takes one
    static Map<String, Object> tool(Object[] row, Object[] apps, boolean own) {
        String name = String.valueOf(row[0]);
        Map<String, Object> props = new LinkedHashMap<String, Object>();
        List<Object> required = new ArrayList<Object>();
        if (!(own && "apps".equals(name))) {
            props.put("app", Host.obj("type", "string", "enum", apps, "description", say("route:app_param")));
            required.add("app");
        }
        if (!own) props.put("cell", Host.obj("type", "string", "description", say("route:cell_param")));
        if (!own) props.put("args", Host.obj("type", "array", "description", say("route:args_param")));
        if (own && "request_fact".equals(name)) {
            props.put("fact", Host.obj("type", "array", "description", say("route:fact_param")));
            props.put("why", Host.obj("type", "string", "description", say("route:why_param")));
            required.add("fact");
        }
        return Host.obj("name", name, "description", String.valueOf(row[1]),
            "inputSchema", Host.obj("type", "object", "properties", props, "required", required.toArray()));
    }

    // ONE ROUTER OF SEVERAL HAS THE PORT. Each client on this machine starts a router of its own with the same settings.
    // One that finds the port taken serves its client without it, and asks for it again every few seconds, so when the
    // router that had it stops, another has it. A shared server is there for its port alone, and does not start without.
    static final long PORT_MS = 5000L;
    static void listen(int port) throws Exception {
        try { http(port); }
        catch (java.net.BindException e) {
            if (!Reader.path("AREST_HTTP_HOST", "").isEmpty()) throw e;
            System.err.println("router: port " + port + " is taken, so another router serves the pages; this one takes the port once it is free");
            Thread waiting = new Thread(() -> {
                while (true) {
                    try { Thread.sleep(PORT_MS); http(port); return; }
                    catch (java.net.BindException again) { }
                    catch (InterruptedException stop) { return; }
                    catch (Exception other) { System.err.println("router: port " + port + ": " + other.getMessage()); return; }
                }
            });
            waiting.setDaemon(true);
            waiting.start();
        }
    }

    // Opt-in only (AREST_HTTP_PORT above). Split off the app before decoding it so an encoded
    // slash in a name or identifier stays within one segment. The app reads the resource path.
    static void http(int port) throws Exception {
        HttpTransport.listen("router", port, POOL, params -> {
            String rest = (String) params.get("resource");
            if ("session".equals(rest)) return session(params);
            if (rest.matches("session/[0-9a-f]{64}")) return enter(rest.substring(8), params);
            // WHERE SOMEONE CAN SIGN IN, ONLY WHO HAS SIGNED IN WRITES. A request that did not is asked as nobody and
            // reads what the app shows to anyone: the server's login is an agent's or a service's, and what a browser or
            // another program on this machine sends is not its word. With no provider to sign in at, the listener is
            // the trusted local session of that login.
            boolean readOnly = !loginUrl.isEmpty() && !"1".equals(params.get("signed"));
            params.remove("cookies");
            params.put("readOnly", readOnly);
            // MCP OVER HTTP: one JSON-RPC message a POST to /mcp, answered in the response. The caller is the request's.
            if ("mcp".equals(rest)) {
                boolean signed = "1".equals(params.get("signed"));
                if (!"POST".equals(params.get("method"))) return HttpTransport.error(405);
                if (readOnly || signed && String.valueOf(params.get("caller")).isEmpty()) return HttpTransport.error(401);
                if (!(params.get("body") instanceof Map)) return HttpTransport.error(400);
                Object reply = handle((Map<?, ?>) params.get("body"), String.valueOf(params.get("caller")), signed);
                return reply == null ? Host.obj("status", 202L, "contentType", HttpTransport.JSON, "body", "") : HttpTransport.json(200, reply);
            }
            int i = rest.indexOf('/');
            String name = rest.isEmpty() ? "" : HttpTransport.segment(i < 0 ? rest : rest.substring(0, i));
            refresh(true);
            App x = find(name, String.valueOf(params.get("caller")));
            if (x == null) return HttpTransport.json(HttpTransport.status(word("route:not_found")), word("route:no_app", name, names()));
            params.put("app", name);
            params.put("resource", i < 0 ? "" : rest.substring(i + 1));
            introduce(x, String.valueOf(params.get("caller")));
            Map<?, ?> r = x.request("http/request", params);
            return r.get("result") instanceof Map ? (Map<?, ?>) r.get("result") : HttpTransport.error(500);
        });
    }

    static Map<String, Object> text(Object id, String s, boolean err) {
        return Host.reply(id, Host.obj("content", new Object[] { Host.obj("type", "text", "text", s) }, "isError", err));
    }

    // what a word of the core answers over the parts this host knows, passed as one sequence
    static Object word(String def, Object... parts) { synchronized (CORE) { return Arest.Ev(def, parts); } }
    // an answer as text: an atom is itself, and any other answer its JSON
    static String text(Object o) { return o instanceof String ? (String) o : Gui.Json.write(o); }
    static String say(String def, Object... parts) { return text(word(def, parts)); }
    static Object[] names() { return APPS.keySet().toArray(); }
    /** The rows a constant DEF of the registry's app.lam answers: none where it answers no sequence, or where the
     *  registry was compiled by a census that did not emit it. */
    static Object[] rows(String def) {
        Object v;
        synchronized (CORE) {
            try { v = Arest.Ev(def, registryDb); }
            catch (RuntimeException e) { v = null; }
        }
        return v instanceof Object[] ? (Object[]) v : new Object[0];
    }

    // ONE APP'S SERVER: a Host process over the app's store directory, spoken to in JSON-RPC lines
    static class App {
        final String name, pkg, dir;
        // the app or the cell whose store holds this one's, where this is a cell
        final App in;
        Process proc;
        // set once the reader of the current process has read its output to the end, every answer in it delivered
        java.util.concurrent.CountDownLatch drained = new java.util.concurrent.CountDownLatch(1);
        Writer to;
        String error, busy;
        Object note = "";
        volatile long last = System.currentTimeMillis();
        final AtomicLong seq = new AtomicLong();
        final ConcurrentHashMap<Long, CompletableFuture<Map<?, ?>>> pending = new ConcurrentHashMap<Long, CompletableFuture<Map<?, ?>>>();
        long code;

        App(String name, String pkg, String dir) { this(name, pkg, dir, null); }
        App(String name, String pkg, String dir, App in) { this.name = name; this.pkg = pkg; this.dir = dir; this.in = in; }

        // apps_check runs the census over the app's package, which reads its readings and writes nothing, so the app goes
        // on serving; apps_compile runs Compile, which writes the app's DEFs and store, so the app's server is stopped
        // while it runs and started over what it leaves (a refused compile leaves them as they were). The call is held
        // open until it ends, so the client shows it running, and how long it has run is sent for the token the call
        // carries. Each answers <what it said, whether it failed>, its own, so a call that ends beside another does not
        // take its verdict; one still running as the router closes is left to finish, and no server starts under it.
        Object[] run(Object token, String verb) throws Exception {
            boolean writes = "apps_compile".equals(verb);
            final Process p;
            final Thread w;
            synchronized (this) {
                if (busy != null) return new Object[] { say("route:busy", name, busy), true };
                busy = verb;
                if (writes) {
                    stop();
                    for (App c : CELLS.values()) if (c.name.startsWith(name + "/")) c.stop();
                }
                note = "";
                new File(dir).mkdirs();
                File log = new File(dir, writes ? "install.log" : "check.log");
                try { p = writes ? Compile.child(pkg, dir, log) : Compile.census(pkg, null, null, log); }
                catch (Exception e) { busy = null; throw e; }
                w = watch(p, log, verb, writes);
            }
            long from = System.currentTimeMillis();
            File built = new File(dir, "store.db.build");
            while (!closing && !p.waitFor(5, TimeUnit.SECONDS)) {
                if (token == null) continue;
                long s = (System.currentTimeMillis() - from) / 1000;
                Object line = Host.obj("jsonrpc", "2.0", "method", "notifications/progress", "params", Host.obj("progressToken", token,
                    "progress", s, "message", say("route:progress", name, String.valueOf(s), String.valueOf(built.length() >> 20))));
                synchronized (OUT) { OUT.println(Gui.Json.write(line)); }
            }
            if (p.isAlive()) return new Object[] { say("route:running", name, pkg, dir, verb), false };
            w.join();
            boolean bad = p.exitValue() != 0;
            Object said;
            synchronized (this) { said = note; }
            if (writes && !bad) {
                synchronized (this) { start(); }
                said = new Object[] { said, word("route:compiled", name, dir) };
            }
            return new Object[] { text(said), bad };
        }

        // what the process said once it ends, as the note the app's status carries: its lines less the logger's and the
        // stack frames, so an exception's own line is in it, each cut to 600 characters, the last 40 of a check or of a
        // compile that ends and the last 6 of a compile that fails
        Thread watch(Process p, File log, String verb, boolean writes) {
            Thread w = new Thread(() -> {
                int code;
                try { code = p.waitFor(); } catch (InterruptedException e) { code = -1; }
                List<Object> kept = new ArrayList<Object>();
                try {
                    String all = new String(java.nio.file.Files.readAllBytes(log.toPath()), StandardCharsets.UTF_8);
                    for (String l : all.split("\\r?\\n"))
                        if (!l.isEmpty() && !l.startsWith("SLF4J") && !l.matches("\\s+at .*") && !l.matches("\\s*\\.\\.\\. \\d+ more"))
                            kept.add(l.length() > 600 ? l.substring(0, 600) : l);
                } catch (Exception e) { }
                List<Object> tail = kept.subList(Math.max(0, kept.size() - (code == 0 || !writes ? 40 : 6)), kept.size());
                Object said = word("route:check_note", String.valueOf(code), tail.toArray(), verb);
                synchronized (App.this) { busy = null; note = said; }
            });
            w.setDaemon(true);
            w.start();
            return w;
        }

        synchronized Object status() {
            return word("route:status", busy == null ? "" : busy, error == null ? "" : error, proc != null && proc.isAlive() ? "T" : "F",
                new File(Host.program(dir)).isFile() ? "T" : "F", dir, note);
        }

        // THE CODE AN APP SERVES IS THE CODE AS IT STANDS: a server reads lambda/base, the driver of the store and the
        // app's DEFs once, when it starts, so after one of them changes (a compile writes the DEFs) it is started over them before its next call, once
        // no call is waiting on it.
        long codeStamp() {
            return Math.max(Math.max(new File(base).lastModified(), new File(Compile.driverPath()).lastModified()), new File(Host.program(dir)).lastModified());
        }

        synchronized void start() throws Exception {
            if (proc != null && proc.isAlive() && !claimed && (code == codeStamp() || !pending.isEmpty())) return;
            // only a compile holds the store; a check reads the readings and the app goes on being served beside it
            for (App a = this; a != null; a = a.in)
                if ("apps_compile".equals(a.busy) || Compile.claimed(a.dir))
                    throw new RuntimeException(say("route:start_busy", a.name, "apps_compile"));
            claimed = false;
            if (in != null) new File(dir).mkdirs();
            if (proc != null && proc.isAlive()) { System.err.println("router: " + name + "'s code changed; it starts over it"); stop(); }
            error = null;
            TOLD.keySet().removeIf(k -> k.startsWith(name + "\n"));
            REFUSED.keySet().removeIf(k -> k.startsWith(name + "\n"));
            if (!new File(Host.program(dir)).isFile()) throw new RuntimeException(say("route:no_store", name, dir));
            ProcessBuilder pb = new ProcessBuilder(Compile.jvm(), "-Xmx" + Compile.heap(), "-Xss512m",
                "-cp", System.getProperty("java.class.path"), "Host", dir, "--from-router");
            pb.environment().put("AREST_BASE", base);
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
                        if (rid == null && "http/changed".equals(m.get("method")) && m.get("params") instanceof Object[] ids) {
                            for (Object token : ids) if (token instanceof String id) ChangeFeed.wake(id);
                            continue;
                        }
                        CompletableFuture<Map<?, ?>> f = rid instanceof Number ? pending.remove(((Number) rid).longValue()) : null;
                        if (f != null) f.complete(m);
                    }
                } catch (Exception e) { }
                read.countDown();
                // the calls this process leaves unanswered fail with it; once another process has started in its place, the
                // calls waiting are that one's, and are left to it
                synchronized (App.this) {
                    if (proc == me) error = say("route:exited", exitOf(me), dir + "/serve.log");
                    if (proc != me && proc != null) return;
                }
                for (CompletableFuture<Map<?, ?>> f : pending.values()) f.complete(Host.fail(null, say("route:exited_call", name, dir + "/serve.log")));
                pending.clear();
            });
            rd.setDaemon(true);
            rd.start();
            send("initialize", Host.obj());
        }

        static String exitOf(Process p) { try { return String.valueOf(p.exitValue()); } catch (Exception e) { return "running"; } }

        Map<?, ?> request(String method, Object params) throws Exception {
            last = System.currentTimeMillis();
            start();
            Map<?, ?> r = send(method, params);
            last = System.currentTimeMillis();
            return r;
        }

        // A CALL TO AN APP THAT HAS EXITED FAILS: the reader fails the calls waiting when the app's output closes, but a call
        // made after that, or one the app died before answering while its output stayed open, would be waited on forever,
        // the App's lock held, and every later call queued behind it. The wait asks the process it was sent to whether it
        // is still running; it puts no limit on how long a running app may take.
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
                    to.write(Gui.Json.write(Host.obj("jsonrpc", "2.0", "id", id, "method", method, "params", params)) + "\n");
                    to.flush();
                } catch (java.io.IOException e) { pending.remove(id); return Host.fail(null, say("route:exited_call", name, dir + "/serve.log")); }
            }
            while (true) {
                try { return f.get(1, TimeUnit.SECONDS); }
                catch (java.util.concurrent.TimeoutException e) {
                    if (me == null || !me.isAlive()) {
                        // an answer the app wrote before it exited is still delivered: the reader is let reach the end of
                        // its output first, which it does before it takes the App's lock
                        read.await(5, TimeUnit.SECONDS);
                        if (f.isDone()) { pending.remove(id); return f.get(); }
                        pending.remove(id);
                        synchronized (this) { if (proc == me) error = say("route:exited", exitOf(me), dir + "/serve.log"); }
                        return f.isDone() ? f.get() : Host.fail(null, say("route:exited_call", name, dir + "/serve.log"));
                    }
                }
            }
        }

        synchronized void restIfIdle() {
            if (proc != null && proc.isAlive() && pending.isEmpty() && System.currentTimeMillis() - last > IDLE_MS) stop();
        }

        // A COMPILE THAT ANOTHER PROCESS RUNS TAKES THE STORE (Compile.claim): this router's server of it takes no more
        // calls, and stops once those in hand are answered. The next call after the compile starts it again.
        volatile boolean claimed;
        void letGo() {
            if (proc == null) return;
            boolean now = false;
            for (App a = this; a != null && !now; a = a.in) now = !"apps_compile".equals(a.busy) && Compile.claimed(a.dir);
            claimed = now;
            if (!now || !pending.isEmpty()) return;
            synchronized (this) { if (claimed && pending.isEmpty()) stop(); }
        }

        // a closed input ends the server's loop, and it exits once the call in hand is answered
        synchronized void stop() {
            if (proc == null) return;
            Process p = proc;
            proc = null;
            try { to.close(); } catch (Exception e) { }
            try { if (!p.waitFor(STOP_WAIT_S, TimeUnit.SECONDS)) p.destroyForcibly(); } catch (InterruptedException e) { p.destroyForcibly(); }
        }
    }
}
