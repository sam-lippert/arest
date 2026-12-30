import com.sun.net.httpserver.Headers;
import com.sun.net.httpserver.HttpExchange;
import com.sun.net.httpserver.HttpServer;
import java.io.IOException;
import java.io.InputStream;
import java.net.InetSocketAddress;
import java.net.URLEncoder;
import java.nio.ByteBuffer;
import java.nio.charset.CharacterCodingException;
import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.security.NoSuchAlgorithmException;
import java.util.HexFormat;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.concurrent.Executor;
import java.util.concurrent.Semaphore;

// Local transport for the generated resource, submit and native frame verbs.
// The app owns the command address, role bindings and write decision.
final class HttpTransport {
    static final String JSON = "application/json; charset=utf-8";
    static final String HTML = "text/html; charset=utf-8";
    static final String EVENTS = "text/event-stream";
    static final int MAX_FRAME = 1024 * 1024;
    static final int MAX_STREAMS = 32;

    // an answer's status as a number: the core's is a numeral's text
    static long status(Object s) {
        if (s instanceof Number) return ((Number) s).longValue();
        try { return Long.parseLong(String.valueOf(s)); } catch (NumberFormatException e) { return 500L; }
    }

    interface Endpoint {
        Map<?, ?> answer(Map<String, Object> params) throws Exception;
    }

    /** The port this process listens on, 0 while it does not. */
    static volatile int port;

    static void listen(String name, int port, Executor executor, Endpoint endpoint) throws IOException {
        // AREST_HTTP_BIND names the address listened on where a proxy on another machine brings the requests (below)
        HttpServer server = HttpServer.create(new InetSocketAddress(Reader.path("AREST_HTTP_BIND", "127.0.0.1"), port), 0);
        HttpTransport.port = server.getAddress().getPort();
        Semaphore streams = new Semaphore(MAX_STREAMS);
        if (executor != null) server.setExecutor(executor);
        server.createContext("/", ex -> {
            boolean transferred = false;
            try {
                Headers h = ex.getResponseHeaders();
                h.set("Vary", "Accept");
                h.set("Cache-Control", "no-store");
                h.set("X-Content-Type-Options", "nosniff");
                h.set("Cross-Origin-Resource-Policy", "same-origin");
                h.set("Content-Security-Policy", "default-src 'none'; connect-src 'self'; style-src 'unsafe-inline'; " +
                    "script-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'");
                Map<?, ?> result;
                try { result = dispatch(ex, endpoint, streams); }
                catch (IllegalArgumentException e) { result = error(400); }
                catch (Exception e) { result = error(500); }
                if (result == null) { transferred = true; return; }
                int status = (int) status(result.get("status"));
                byte[] bytes = String.valueOf(result.get("body")).getBytes(StandardCharsets.UTF_8);
                h.set("Content-Type", HTML.equals(result.get("contentType")) ? HTML : JSON);
                if (result.get("cookie") instanceof String) h.set("Set-Cookie", (String) result.get("cookie"));
                if (result.get("location") instanceof String) h.set("Location", (String) result.get("location"));
                if (status == 405) h.set("Allow", ex.getRequestURI().getRawPath().matches(".*/(navigate|submit|panes)") ? "GET, POST" : "GET");
                ex.sendResponseHeaders(status, bytes.length == 0 || "HEAD".equals(ex.getRequestMethod()) ? -1 : bytes.length);
                if (!"HEAD".equals(ex.getRequestMethod())) ex.getResponseBody().write(bytes);
            } finally { if (!transferred) ex.close(); }
        });
        server.start();
        System.err.println(name + ": HTTP on " + server.getAddress().getHostString() + ":" + server.getAddress().getPort());
    }

    // A loopback binding alone allows a browser to send requests on behalf of an unrelated site.
    // A SHARED SERVER IS REACHED BY ITS NAME. Where AREST_HTTP_HOST names the host this listener is published under (a
    // proxy ends TLS before it), a request is answered for that host and for no other, and no request is asked as the
    // server's login: each signs in by itself (Router.caller).
    static boolean local(HttpExchange ex) {
        Headers h = ex.getRequestHeaders();
        String host = h.getFirst("Host"), shared = Reader.path("AREST_HTTP_HOST", "");
        if (host == null || h.get("Host").size() != 1) return false;
        if (shared.isEmpty() ? !host.matches("(?i)(localhost|127\\.0\\.0\\.1|\\[::1\\])(:" + ex.getLocalAddress().getPort() + ")?")
                             : !host.equalsIgnoreCase(shared)) return false;
        String site = h.getFirst("Sec-Fetch-Site");
        if (site != null && !site.equals("same-origin") && !site.equals("none")) return false;
        String origin = h.getFirst("Origin"), ref = h.getFirst("Referer");
        String here = (shared.isEmpty() ? "http://" : "https://") + host;
        return (origin == null || (h.get("Origin").size() == 1 && here.equalsIgnoreCase(origin))) &&
            (ref == null || ref.regionMatches(true, 0, here + "/", 0, here.length() + 1));
    }

    static Map<?, ?> dispatch(HttpExchange ex, Endpoint endpoint, Semaphore streams) throws Exception {
        if (!local(ex)) return error(403);
        String path = ex.getRequestURI().getRawPath(), method = ex.getRequestMethod();
        if (ex.getRequestURI().getRawAuthority() != null || !path.startsWith("/") || path.startsWith("//")) return error(400);
        Object body = null;
        if ("POST".equals(method)) {
            byte[] bytes = ex.getRequestBody().readNBytes(MAX_FRAME + 1);
            if (bytes.length > MAX_FRAME) return error(413);
            try { body = Gui.Json.parse(text(bytes, bytes.length)); }
            catch (RuntimeException | StackOverflowError e) { body = null; }
        } else if (!"GET".equals(method)) return error(405);
        String type = ex.getRequestHeaders().getFirst("Content-Type");
        // A local session has the same principal as the host's MCP calls.
        // A header chosen by a client cannot establish a different identity.
        // but for a request that signs in by itself, by a cookie or a credential the provider vouches for (Router.caller)
        String[] who = Router.caller(ex.getRequestHeaders().getFirst("Cookie"), ex.getRequestHeaders().getFirst("Authorization"));
        Map<String, Object> params = Host.obj("method", method, "resource", path.substring(1),
            "caller", who[0], "signed", who[1],
            "contentType", type == null ? "" : type.split(";", 2)[0].trim(),
            "accept", ex.getRequestHeaders().getFirst("Accept"), "body", body);
        // what signing in and out reads (Router.session); no other request carries its cookies further
        if ("/session".equals(path) || path.startsWith("/session/")) {
            params.put("cookies", ex.getRequestHeaders().getFirst("Cookie"));
            params.put("host", ex.getRequestHeaders().getFirst("Host"));
        }
        if ("GET".equals(method) && EVENTS.equalsIgnoreCase(String.valueOf(params.get("accept"))))
            return subscribe(ex, endpoint, streams, params);
        return endpoint.answer(params);
    }

    // A subscriber owns just one exchange. Neither the evaluator nor the router's
    // worker pool waits for its network writes. No event backlog or replay log.
    static Map<?, ?> subscribe(HttpExchange ex, Endpoint endpoint, Semaphore streams,
                               Map<String, Object> params) throws Exception {
        if (!streams.tryAcquire()) return error(429);
        boolean opened = false;
        String id = ChangeFeed.open();
        try {
            params.put("watch", id);
            // The router splits the app prefix in place. Retain the original path for every probe.
            Map<?, ?> first = endpoint.answer(new LinkedHashMap<>(params));
            long status = status(first.get("status"));
            if (status != 200) return error(status);
            if (!(first.get("watch") instanceof String) || !(first.get("projection") instanceof String))
                return error(500);
            Thread writer = new Thread(() -> {
                try { stream(ex, endpoint, params, first); }
                catch (InterruptedException e) { Thread.currentThread().interrupt(); }
                catch (Exception e) { /* Disconnected or unavailable. EventSource can reopen. */ }
                finally {
                    ChangeFeed.close(id);
                    streams.release();
                    ex.close();
                    params.put("release", true);
                    try { if (!Router.closing) endpoint.answer(params); }
                    catch (Exception ignored) { /* the app may have stopped */ }
                }
            }, "arest-events");
            writer.setDaemon(true);
            writer.start();
            opened = true;
            return null;
        } finally { if (!opened) { ChangeFeed.close(id); streams.release(); } }
    }

    static void event(HttpExchange ex, String name) throws IOException {
        String wire = name.isEmpty() ? ": keepalive\n\n" : "event: " + name + "\ndata: {}\n\n";
        ex.getResponseBody().write(wire.getBytes(StandardCharsets.UTF_8));
        ex.getResponseBody().flush();
    }

    static void stream(HttpExchange ex, Endpoint endpoint, Map<String, Object> params, Map<?, ?> prior) throws Exception {
        ex.getResponseHeaders().set("Content-Type", EVENTS + "; charset=utf-8");
        ex.sendResponseHeaders(200, 0);
        event(ex, "ready"); // Refetch on open and reconnect, closing the subscription gap.
        long heartbeat = System.nanoTime() + 2_000_000_000L;
        for (;;) {
            ChangeFeed.await((String) params.get("watch"), heartbeat - System.nanoTime());
            if (!Router.caller(ex.getRequestHeaders().getFirst("Cookie"), ex.getRequestHeaders().getFirst("Authorization"))[0]
                    .equals(params.get("caller"))) {
                event(ex, "invalidate");
                return;
            }
            Map<?, ?> next = endpoint.answer(new LinkedHashMap<>(params));
            long status = status(next.get("status"));
            if (status != 304) {
                if (status != 200) {
                    if (status == 403 || status == 404) event(ex, "invalidate");
                    return;
                }
                if (!prior.get("projection").equals(next.get("projection"))) event(ex, "invalidate");
                prior = next;
            }
            if (System.nanoTime() - heartbeat >= 0) {
                event(ex, "");
                heartbeat = System.nanoTime() + 2_000_000_000L;
            }
        }
    }

    static String text(byte[] bytes, int n) {
        try { return StandardCharsets.UTF_8.newDecoder().decode(ByteBuffer.wrap(bytes, 0, n)).toString(); }
        catch (CharacterCodingException e) { throw new IllegalArgumentException("Invalid UTF-8"); }
    }

    // A path segment is not a form field. A literal '+' remains '+', and %2F stays part of the identifier.
    static String segment(String raw) {
        if (raw.isEmpty()) throw new IllegalArgumentException("Empty segment");
        byte[] b = raw.getBytes(StandardCharsets.UTF_8);
        int n = 0;
        for (int i = 0; i < b.length; i++) {
            int x = b[i] & 255;
            if (x == '%') {
                if (i + 2 >= b.length) throw new IllegalArgumentException("Incomplete escape");
                int a = Character.digit(b[++i], 16), c = Character.digit(b[++i], 16);
                if (a < 0 || c < 0) throw new IllegalArgumentException("Invalid escape");
                x = 16 * a + c;
            }
            if (x < 32 || x == 127) throw new IllegalArgumentException("Control in path");
            b[n++] = (byte) x;
        }
        return text(b, n);
    }

    static Map<String, Object> json(long status, Object body) {
        return Host.obj("status", status, "contentType", JSON, "body", Gui.Json.write(body));
    }

    static Map<String, Object> error(long status) {
        return json(status, Host.obj("status", String.valueOf(status)));
    }

    static boolean wantsHtml(String accept) {
        for (String type : accept.split(",")) {
            String[] fields = type.trim().split(";", -1);
            if (!fields[0].trim().equalsIgnoreCase("text/html")) continue;
            for (String f : fields) if (f.trim().matches("(?i)q=0(\\.0*)?")) return false;
            return true;
        }
        return false;
    }

    static Map<String, Object> browser(String app) throws IOException {
        try (InputStream file = HttpTransport.class.getResourceAsStream("/browser.html")) {
            if (file == null) return error(404);
            String page = new String(file.readAllBytes(), StandardCharsets.UTF_8);
            String marker = "/* AREST_RESOURCE_CLIENT */";
            if (page.contains(marker)) {
                try (InputStream client = HttpTransport.class.getResourceAsStream("/resource-client.mjs")) {
                    if (client == null) return error(500);
                    page = page.replace(marker, new String(client.readAllBytes(), StandardCharsets.UTF_8));
                }
            }
            String base = app.isEmpty() ? "/" : "/" + URLEncoder.encode(app, StandardCharsets.UTF_8).replace("+", "%20") + "/";
            String meta = "<meta name=\"arest-base\" content=\"";
            return Host.obj("status", 200L, "contentType", HTML, "body", page.replace(meta + "/\">", meta + base + "\">"));
        }
    }

    // A pane width can arrive as a native JSON number or as its numeral through the router.
    static boolean width(Object value) {
        if (value instanceof Number) {
            double n = ((Number) value).doubleValue();
            return n >= 1 && n <= 65535 && n == Math.rint(n);
        }
        return value instanceof String && ((String) value).matches("[1-9][0-9]{0,4}") &&
            Integer.parseInt((String) value) <= 65535;
    }

    // WPF sends <stacks, address, widths, registered, defaults, from>. Swing adds the app.
    static boolean frame(Object body) {
        if (!(body instanceof Object[])) return false;
        Object[] parts = (Object[]) body;
        if (parts.length != 6 && parts.length != 7) return false;
        for (int i = 0; i < 5; i++) if (!(parts[i] instanceof Object[])) return false;
        for (int i = 5; i < parts.length; i++)
            if (!(parts[i] instanceof String) && !(parts[i] instanceof Object[] && ((Object[]) parts[i]).length == 0)) return false;
        Object[] widths = (Object[]) parts[2];
        if (widths.length < 1 || widths.length > 2) return false;
        for (Object row : widths) {
            if (!(row instanceof Object[])) return false;
            Object[] pair = (Object[]) row;
            if (pair.length != 2 || !(pair[0] instanceof String) || ((String) pair[0]).isEmpty() || !width(pair[1])) return false;
        }
        for (Object name : (Object[]) parts[3]) if (!(name instanceof String)) return false;
        Object[] path = (Object[]) parts[1];
        // A BackLink to the root carries the empty address inside the link.
        if (path.length == 1 && path[0] instanceof Object[] && ((Object[]) path[0]).length == 0) return true;
        for (Object s : path) if (!(s instanceof String) || ((String) s).isEmpty()) return false;
        return true;
    }

    static boolean nonempty(Object v) {
        return v instanceof String && !((String) v).isBlank();
    }

    static boolean pairs(Object value, boolean allowEmpty) {
        if (!(value instanceof Object[] fields)) return false;
        for (Object field : fields)
            if (!(field instanceof Object[] f) || f.length != 2 || !nonempty(f[0]) ||
                !(f[1] instanceof String) || (!allowEmpty && !nonempty(f[1]))) return false;
        return true;
    }

    // Only the shape of the wire values is checked here. The generated
    // command matches the entire address and the required roles afresh.
    static boolean submission(Object body) {
        if (!(body instanceof Object[] a) || a.length != 4 || !nonempty(a[1])) return false;
        if (a[0] instanceof Object[] path) {
            if (path.length == 0) return false;
            for (Object segment : path) if (!nonempty(segment)) return false;
            return pairs(a[2], true) && pairs(a[3], true);
        }
        return nonempty(a[0]) && nonempty(a[2]) && pairs(a[3], false);
    }

    static Map<String, Object> resource(String verb, String caller, Object[] args) {
        Object[] rows = (Object[]) Host.invoke(verb, caller, args);
        Map<String, Object> result = new LinkedHashMap<>();
        for (Object row : rows) {
            Object[] pair = (Object[]) row;
            if (pair.length != 2 || !(pair[0] instanceof String) || result.containsKey(pair[0]))
                throw new IllegalStateException("Invalid resource");
            result.put((String) pair[0], pair[1]);
        }
        return result;
    }

    static Map<String, Object> submit(Map<?, ?> p, String caller, Object args, Object[] nativeFrame) {
        if (!Arest.DEFS.containsKey("verb:submit")) return error(405);
        // the router says which request may only read: one that did not sign in where it could (Router.http)
        if (Boolean.TRUE.equals(p.get("readOnly"))) return error(401);
        if (!"application/json".equalsIgnoreCase(String.valueOf(p.get("contentType")))) return error(415);
        if (!submission(args)) return error(400);
        Map<String, Object> result = resource("verb:submit", caller, (Object[]) args);
        long status = status(result.get("status"));
        if (status != 200 && status != 409 && status != 422) return error(500);
        if (nativeFrame == null) return json(status, result);
        // Supply the verdict on a separate operand. Only a completed server
        // submission can supply it. The frame pairs its own feedback controls.
        Object[] address = (Object[]) args;
        boolean edit = address[0] instanceof Object[];
        if (edit) nativeFrame[1] = result.get("path");
        Object[] receipt = edit
            ? new Object[] { result.get("outcome"), address[1], result.get("details"), "crud", address[2] }
            : new Object[] { result.get("outcome"), address[2], result.get("details") };
        Object[] screen = (Object[]) Arest.Ev("verb:navigate",
            new Object[] { Host.db, caller, Host.core(nativeFrame), Host.core(receipt), Host.core(result) });
        return json(status, screen);
    }

    // A native submit has a tagged link followed by the field pairs.
    // An ordinary path, even one starting with "submit", is always a read.
    static Map<String, Object> navigate(Map<?, ?> p, String caller) {
        if (!Arest.DEFS.containsKey("verb:navigate")) return error(404);
        if (!(p.get("body") instanceof Object[] parts) || parts.length < 2 || !(parts[1] instanceof Object[] path))
            return error(400);
        if (path.length > 0 && path[0] instanceof Object[] link && link.length == 4 && "submit".equals(link[0])) {
            Object[] request = parts.clone();
            request[1] = link[1] instanceof Object[] ? link[1] : new Object[] { link[1], link[2] };
            if (!frame(request)) return error(400);
            Object[] fields = java.util.Arrays.copyOfRange(path, 1, path.length);
            return submit(p, caller, new Object[] { link[1], link[2], link[3], fields }, request);
        }
        if (!frame(parts)) return error(400);
        return json(200, Arest.Ev("verb:navigate", new Object[] { Host.db, caller, Host.core(parts) }));
    }

    static boolean paneKey(Object value) {
        return value instanceof Object[] key && key.length == 2 && nonempty(key[0]) &&
            key[1] instanceof String && ("master".equals(key[0]) ||
            (("detail".equals(key[0]) || "popover".equals(key[0])) && "".equals(key[1])));
    }

    static boolean flag(Object value) {
        return value instanceof Boolean || "T".equals(value) || "F".equals(value);
    }

    static boolean entry(Object value) {
        if (!(value instanceof Object[] e) || e.length != 3 || !nonempty(e[0]) ||
            !(e[1] instanceof Object[] path) || !flag(e[2])) return false;
        for (Object part : path) if (!nonempty(part)) return false;
        return true;
    }

    // Histories are client values. This operation never dereferences a path.
    static Map<String, Object> panes(Map<?, ?> p, String caller) {
        if (!Arest.DEFS.containsKey("verb:panes")) return error(404);
        if (!(p.get("body") instanceof Object[] a) || a.length != 8 || !(a[0] instanceof String) ||
            !(a[1] instanceof Object[] slots) || !nonempty(a[2]) || !(a[3] instanceof String) ||
            !(a[4] instanceof String) || !(a[5] instanceof Object[] e) ||
            (("show".equals(a[2]) || e.length != 0) && !entry(e)) ||
            !flag(a[6]) || !(a[7] instanceof Object[] vetoes)) return error(400);
        var seen = new java.util.HashSet<java.util.List<?>>();
        for (Object slot : slots) {
            if (!(slot instanceof Object[] s) || s.length != 2 || !paneKey(s[0]) ||
                !seen.add(java.util.Arrays.asList((Object[]) s[0])) || !(s[1] instanceof Object[] entries)) return error(400);
            for (Object item : entries) if (!entry(item)) return error(400);
        }
        for (Object veto : vetoes)
            if (!(veto instanceof Object[] v) || v.length != 2 || !paneKey(v[0]) || !entry(v[1])) return error(400);
        return json(200, Arest.Ev("verb:panes", new Object[] { Host.db, caller, Host.core(a) }));
    }

    // Only the authorized projection is compared. Neither its contents nor
    // a revision, identifier or digest goes on the event stream.
    static String projection(Map<String, Object> resource) {
        try {
            byte[] body = Gui.Json.write(resource).getBytes(StandardCharsets.UTF_8);
            return HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256").digest(body));
        } catch (NoSuchAlgorithmException e) { throw new IllegalStateException(e); }
    }

    // The same request is received directly or as http/request on the router's stdio.
    // The whole operation has one turn with stream probes, including offer recheck,
    // submission and pairing.
    static Map<String, Object> request(Map<?, ?> p) {
        try { return Turn.take(() -> answer(p)); }
        catch (Exception e) { return error(500); }
    }

    private static Map<String, Object> answer(Map<?, ?> p) {
        if (!(p.get("resource") instanceof String)) return error(400);
        String raw = (String) p.get("resource");
        boolean watching = p.get("watch") instanceof String && "GET".equals(p.get("method"));
        if (watching) {
            if ("events".equals(raw)) raw = "";
            else if (raw.startsWith("events/")) raw = raw.substring("events/".length());
            else return error(404);
        }
        String[] path = raw.isEmpty() ? new String[0] : raw.split("/", -1);
        try { for (int i = 0; i < path.length; i++) path[i] = segment(path[i]); }
        catch (IllegalArgumentException e) { return error(400); }
        String caller = p.get("caller") instanceof String ? (String) p.get("caller") : "";
        try {
            if ("POST".equals(p.get("method"))) {
                if (path.length != 1) return error(405);
                if ("submit".equals(path[0])) return submit(p, caller, p.get("body"), null);
                if ("navigate".equals(path[0])) return navigate(p, caller);
                if ("panes".equals(path[0])) return panes(p, caller);
                return error(405);
            }
            if (!"GET".equals(p.get("method"))) return error(405);
            if (!Arest.DEFS.containsKey("verb:resource")) return error(404);
            String id = watching ? (String) p.get("watch") : "";
            if (watching && Boolean.TRUE.equals(p.get("release"))) {
                ChangeFeed.release(id);
                return Host.obj("status", 204L);
            }
            // Sample first so a racing external commit is observed by the next probe.
            Registrations.Stamp stamp = watching ? ChangeFeed.sample() : null;
            if (watching && ChangeFeed.current(id, stamp)) return Host.obj("status", 304L);
            Map<String, Object> resource = resource("verb:resource", caller, new Object[] { path });
            long status = status(resource.get("status"));
            if (status < 200 || status > 599) return error(500);
            if (watching) {
                if (status != 200) return error(status);
                if (path.length == 0 && (!(resource.get("links") instanceof Object[] links) || links.length == 0))
                    return error(403);
                ChangeFeed.observe(id, path, stamp);
                return Host.obj("status", 200L, "watch", id, "projection", projection(resource));
            }
            // What may not be read, or is not there, is a page too: it says so, and a person can sign in on it.
            if (java.util.List.of(200L, 401L, 403L, 404L).contains(status) && wantsHtml(String.valueOf(p.get("accept")))) {
                Map<String, Object> page = browser(p.get("app") instanceof String ? (String) p.get("app") : "");
                if (status(page.get("status")) == 200) page.put("status", status);
                return page;
            }
            return json(status, resource);
        } catch (IOException | RuntimeException e) { return error(500); }
    }
}
