import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.net.URI;
import java.net.http.HttpClient;
import java.net.http.HttpRequest;
import java.net.http.HttpResponse;
import java.nio.charset.StandardCharsets;
import java.time.Duration;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.concurrent.ConcurrentHashMap;

// AN APP ANOTHER SERVER SERVES. The registry says where (App is served at URL), and what is asked of the app here is
// asked of it there: a verb over that server's MCP endpoint, and a page, a form and an event stream at the app's own
// address. So a client names the app as it names any other, and a browser on this machine shows its screens by this
// router's page. Nothing of the app is kept here.
//
// The address is the app's root on its server: the last segment of its path is the app's name there, and what is before
// it is the server. An address with no path is a server that serves that one app, whose verbs take no app.
//
// EACH CALL IS ITS CALLER'S. It carries the credential this router was given for that person (Router.credential), and
// none where there is none, so the server there judges who asks by its own provider and its own facts. A credential goes
// over https or to this machine, to the address the registry names and no further: a redirect is not followed.
final class Remote extends Router.App {
    static final int MAX_BODY = 16 << 20;
    // a stream says it is alive every two seconds, so one silent for this long is cut off
    static final long SILENT_NS = 30_000_000_000L;
    static final HttpClient HTTP = HttpClient.newBuilder().connectTimeout(Duration.ofSeconds(15))
        .followRedirects(HttpClient.Redirect.NEVER).version(HttpClient.Version.HTTP_1_1).build();

    final String root, server, there;
    final boolean sound;

    Remote(String name, String address) { this(name, address, null); }
    Remote(String name, String address, Router.App in) {
        super(name, "", address, in);
        root = address.replaceAll("/+$", "");
        int path = root.indexOf('/', root.indexOf("://") + 3), last = root.lastIndexOf('/');
        server = path < 0 ? root : root.substring(0, last);
        there = path < 0 ? "" : root.substring(last + 1);
        sound = confidential(address) && address.indexOf('?') < 0 && address.indexOf('#') < 0;
    }

    /** Whether what is sent to this address is read by its server alone: over https, or on this machine. */
    static boolean confidential(String url) {
        try {
            URI u = URI.create(url);
            String host = u.getHost();
            return host != null && u.getRawUserInfo() == null && ("https".equalsIgnoreCase(u.getScheme()) ||
                "http".equalsIgnoreCase(u.getScheme()) && java.util.List.of("127.0.0.1", "localhost", "[::1]").contains(host.toLowerCase()));
        } catch (IllegalArgumentException e) { return false; }
    }

    @Override Object status() { return Router.word("route:remote"); }
    @Override Object[] run(Object token, String verb) { return new Object[] { Router.say("route:remote_build", name, dir), true }; }
    @Override void restIfIdle() { }
    @Override void stop() {
        for (Feed f : feeds.values()) f.close();
        feeds.clear();
    }

    @Override Map<?, ?> request(String method, Object params) throws Exception {
        Map<?, ?> p = (Map<?, ?>) params;
        return "http/request".equals(method) ? Host.reply(null, page(p)) : verb(p);
    }

    // What fails here is said by its kind alone: an exception's own message may quote the header it failed on.
    private Object failed(Object why) { return Router.word("route:remote_failed", name, dir, String.valueOf(why)); }

    private HttpResponse<InputStream> send(String method, String at, String who, String accept, String type, Object body)
            throws IOException, InterruptedException {
        HttpRequest.Builder b = HttpRequest.newBuilder(URI.create(at)).timeout(Duration.ofMinutes(10)).header("Accept", accept);
        String credential = Router.credential(who);
        if (!credential.isEmpty()) b.header("Authorization", credential);
        if (!type.isEmpty()) b.header("Content-Type", type);
        b.method(method, body == null ? HttpRequest.BodyPublishers.noBody() : HttpRequest.BodyPublishers.ofString(Gui.Json.write(body)));
        return HTTP.send(b.build(), HttpResponse.BodyHandlers.ofInputStream());
    }

    /** The answer's JSON text, null where it is no JSON or is longer than an answer may be. */
    private static String json(HttpResponse<InputStream> r) throws IOException {
        try (InputStream in = r.body()) {
            if (!r.headers().firstValue("Content-Type").orElse("").toLowerCase().startsWith("application/json")) return null;
            byte[] bytes = in.readNBytes(MAX_BODY + 1);
            return bytes.length > MAX_BODY ? null : new String(bytes, StandardCharsets.UTF_8);
        }
    }

    /** One verb, asked as the caller the call names: the answer that server gives, or why there is none. */
    private Map<?, ?> verb(Map<?, ?> p) throws InterruptedException {
        if (!sound) return Host.fail(null, Router.say("route:remote_address", name, dir));
        Map<String, Object> a = new LinkedHashMap<String, Object>();
        if (p.get("arguments") instanceof Map) for (Map.Entry<?, ?> e : ((Map<?, ?>) p.get("arguments")).entrySet()) a.put(String.valueOf(e.getKey()), e.getValue());
        String who = String.valueOf(a.remove("caller"));
        Object why;
        try {
            if (!there.isEmpty()) a.put("app", HttpTransport.segment(there));
            HttpResponse<InputStream> r = send("POST", server + "/mcp", who, "application/json", "application/json",
                Host.obj("jsonrpc", "2.0", "id", seq.incrementAndGet(), "method", "tools/call",
                    "params", Host.obj("name", p.get("name"), "arguments", a)));
            String text = json(r);
            if (r.statusCode() == 401) return Host.fail(null, Router.say("route:remote_login", name, dir));
            Object m = r.statusCode() != 200 || text == null ? null : Gui.Json.parse(text);
            if (m instanceof Map && (((Map<?, ?>) m).get("result") instanceof Map || ((Map<?, ?>) m).get("error") instanceof Map)) return (Map<?, ?>) m;
            why = r.statusCode();
        } catch (IOException | RuntimeException e) { why = e.getClass().getSimpleName(); }
        return Host.fail(null, Router.text(failed(why)));
    }

    /** One request of a browser or a window for the app: this router's own page, over what that server answers. */
    private Map<String, Object> page(Map<?, ?> p) throws InterruptedException {
        if (!sound) return HttpTransport.json(502, Router.word("route:remote_address", name, dir));
        String raw = String.valueOf(p.get("resource")), who = String.valueOf(p.get("caller"));
        if (p.get("watch") instanceof String && Boolean.TRUE.equals(p.get("release"))) {
            Feed f = feeds.remove((String) p.get("watch"));
            if (f != null) f.close();
            return Host.obj("status", 204L);
        }
        try {
            // a path stays within the app: what stands before that server may read a dotted segment as a way out of it
            if (!raw.isEmpty()) for (String s : raw.split("/", -1))
                if (HttpTransport.segment(s).matches("\\.\\.?")) return HttpTransport.error(400);
            String at = raw.isEmpty() ? root + (there.isEmpty() ? "/" : "") : root + "/" + raw;
            if (p.get("watch") instanceof String) return watch((String) p.get("watch"), at, who);
            boolean get = "GET".equals(p.get("method"));
            HttpResponse<InputStream> r = send(get ? "GET" : "POST", at, who, "application/json", get ? "" : String.valueOf(p.get("contentType")),
                get ? null : p.get("body"));
            long status = r.statusCode();
            String text = json(r);
            if (get && java.util.List.of(200L, 401L, 403L, 404L).contains(status) && HttpTransport.wantsHtml(String.valueOf(p.get("accept")))) {
                Map<String, Object> page = HttpTransport.browser(name);
                if (HttpTransport.status(page.get("status")) == 200) page.put("status", status);
                return page;
            }
            return text == null ? HttpTransport.error(status >= 400 ? status : 502)
                : Host.obj("status", status, "contentType", HttpTransport.JSON, "body", text);
        } catch (IllegalArgumentException e) { return HttpTransport.error(400); }
        catch (IOException e) { return HttpTransport.json(502, failed(e.getClass().getSimpleName())); }
    }

    // A SCREEN WATCHED HERE IS WATCHED THERE. The listener opens a stream for a browser and asks again whenever it is
    // woken (HttpTransport.stream). For an app of another server that is one stream of that server's: each change it
    // tells of wakes the listener here, and its end ends the browser's, which opens another.
    private static final class Feed {
        final InputStream in;
        volatile long changes, heard = System.nanoTime();
        long told;
        volatile boolean ended;

        Feed(String id, InputStream in) {
            this.in = in;
            Thread t = new Thread(() -> {
                try (BufferedReader from = new BufferedReader(new InputStreamReader(in, StandardCharsets.UTF_8))) {
                    for (String line; (line = from.readLine()) != null; ) {
                        heard = System.nanoTime();
                        if ("event: invalidate".equals(line)) { changes++; ChangeFeed.wake(id); }
                    }
                } catch (IOException | RuntimeException e) { }
                ended = true;
                ChangeFeed.wake(id);
            }, "arest-remote-events");
            t.setDaemon(true);
            t.start();
        }
        void close() { try { in.close(); } catch (IOException e) { } }
    }
    private final ConcurrentHashMap<String, Feed> feeds = new ConcurrentHashMap<String, Feed>();

    private Map<String, Object> watch(String id, String at, String who) throws IOException, InterruptedException {
        Feed f = feeds.get(id);
        if (f == null) {
            HttpResponse<InputStream> r = send("GET", at, who, HttpTransport.EVENTS, "", null);
            boolean streams = r.headers().firstValue("Content-Type").orElse("").toLowerCase().startsWith(HttpTransport.EVENTS);
            if (r.statusCode() != 200 || !streams) {
                r.body().close();
                return HttpTransport.error(r.statusCode() >= 400 ? r.statusCode() : 502);
            }
            feeds.put(id, new Feed(id, r.body()));
            return Host.obj("status", 200L, "watch", id, "projection", "0");
        }
        // a change told before the stream ended is passed on before its end is
        boolean over = f.ended || System.nanoTime() - f.heard > SILENT_NS;
        long now = f.changes;
        if (now != f.told) {
            f.told = now;
            return Host.obj("status", 200L, "watch", id, "projection", String.valueOf(now));
        }
        return over ? HttpTransport.error(503) : Host.obj("status", 304L);
    }
}
