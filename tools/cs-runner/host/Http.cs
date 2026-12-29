using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Net;
using System.Net.Sockets;
using System.Text;
using System.Text.Json;

// The generated HTTP of one app, a peer of tools/js-runner/http.js and tools/rust-host/src/http.rs: a path is a
// resource (verb:resource), POST submit, navigate and panes are their verbs. The app owns the addresses, the offers and
// every write's verdict. Only the shape of a body is checked here. One request is answered at a time, one to a
// connection. There are no event streams: events/<path> is refused, and the viewer reads a resource again when it is
// asked to.
public static class Http
{
    const string JSON = "application/json; charset=utf-8", HTML = "text/html; charset=utf-8";
    const int HEAD_CAP = 16384, BODY_CAP = 1 << 20;
    const string HEADERS = "Vary: Accept\r\nCache-Control: no-store\r\nX-Content-Type-Options: nosniff\r\n" +
        "Cross-Origin-Resource-Policy: same-origin\r\nContent-Security-Policy: default-src 'none'; connect-src 'self'; " +
        "style-src 'unsafe-inline'; script-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'\r\n";

    static readonly UTF8Encoding UTF8 = new UTF8Encoding(false, true);

    static (int, string, string) Json(int status, string body) { return (status, JSON, body); }
    static (int, string, string) Error(int status) { return Json(status, "{\"status\":\"" + status + "\"}"); }

    // ---- the shapes of a body, each value as Wire reads it ---------------------------------------------------------

    static bool List(object v, Func<object[], bool> f) { return v is object[] a && f(a); }
    static bool All(object v, Func<object, bool> f) { return v is object[] a && a.All(f); }
    static bool Pair(object v, Func<object, object, bool> f) { return v is object[] a && a.Length == 2 && f(a[0], a[1]); }
    static bool Empty(object v) { return v is object[] a && a.Length == 0; }
    static bool Word(object v) { return v is string s && s.Trim() != ""; }
    static bool Flag(object v) { return v is string s && (s == "T" || s == "F"); }
    static bool Pairs(object v, bool blank) { return All(v, f => Pair(f, (k, x) => Word(k) && x is string && (blank || Word(x)))); }

    // <collection, id, transition, fields> or <path, operation, witness, fields>
    static bool Submission(object v)
    {
        return List(v, a => a.Length == 4 && Word(a[1]) && (a[0] is object[]
            ? !Empty(a[0]) && All(a[0], Word) && Pairs(a[2], true) && Pairs(a[3], true)
            : Word(a[0]) && Word(a[2]) && Pairs(a[3], false)));
    }

    static bool Width(object v)
    {
        return v is string s && s.Length >= 1 && s.Length <= 5 && s[0] != '0' && s.All(char.IsAsciiDigit) &&
            int.Parse(s, CultureInfo.InvariantCulture) <= 65535;
    }

    // <stacks, address, widths, registered, defaults, from>, and the app where the frame names one
    static bool Frame(object[] p)
    {
        return (p.Length == 6 || p.Length == 7) && p.Take(5).All(v => v is object[]) && p.Skip(5).All(v => v is string || Empty(v)) &&
            List(p[2], w => w.Length == 1 || w.Length == 2) && All(p[2], w => Pair(w, (n, x) => n is string s && s != "" && Width(x))) &&
            All(p[3], n => n is string) &&
            // a link back to the root carries the empty address inside the link
            (List(p[1], a => a.Length == 1 && Empty(a[0])) || All(p[1], s => s is string t && t != ""));
    }

    static bool PaneKey(object v)
    {
        return Pair(v, (k, x) => x is string s && ("master".Equals(k) || (("detail".Equals(k) || "popover".Equals(k)) && s == "")));
    }
    static bool Entry(object v) { return List(v, e => e.Length == 3 && Word(e[0]) && All(e[1], Word) && Flag(e[2])); }
    static bool Panes(object v)
    {
        return List(v, a => a.Length == 8 && a[0] is string && Word(a[2]) && a[3] is string && a[4] is string &&
            (Entry(a[5]) || (Empty(a[5]) && !"show".Equals(a[2]))) && Flag(a[6]) &&
            All(a[1], s => Pair(s, (k, es) => PaneKey(k) && All(es, Entry))) &&
            List(a[1], s => s.Select(x => Wire.Write(Arest.At(x, 0))).Distinct().Count() == s.Length) &&
            All(a[7], x => Pair(x, (k, e) => PaneKey(k) && Entry(e))));
    }

    // ---- an answer -------------------------------------------------------------------------------------------------

    static object Said(object rows, string name)
    {
        foreach (var r in Arest.Seq(rows)) if (name.Equals(Arest.At(r, 0))) return Arest.At(r, 1);
        return null;
    }

    static int Status(object rows)
    {
        return int.TryParse(Arest.Show(Said(rows, "status") ?? ""), NumberStyles.None, CultureInfo.InvariantCulture, out var n) ? n : 500;
    }

    // a resource's rows <name, value>, each name once
    static object Rows(string verb, string caller, params object[] args)
    {
        var o = Host.Invoke(verb, caller, args);
        var names = new HashSet<string>();
        if (!All(o, r => Pair(r, (k, _) => k is string s && names.Add(s)))) throw new Exception("not a resource");
        return o;
    }

    // the same as JSON's object of them
    static string Fields(object rows)
    {
        return "{" + string.Join(",", Arest.Seq(rows).Select(r => Wire.Text((string)Arest.At(r, 0)) + ":" + Wire.Write(Arest.At(r, 1)))) + "}";
    }

    // A path segment is not a form field: a literal + remains +, and %2F stays part of the identifier.
    static string Segment(string raw)
    {
        var b = new List<byte>();
        for (int i = 0; i < raw.Length; i++)
        {
            int c = raw[i];
            if (c == '%')
            {
                if (i + 2 >= raw.Length || !char.IsAsciiHexDigit(raw[i + 1]) || !char.IsAsciiHexDigit(raw[i + 2])) throw new FormatException("not a segment");
                c = int.Parse(raw.Substring(i + 1, 2), NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture);
                i += 2;
            }
            if (c < 32 || c == 127 || c > 255) throw new FormatException("not a segment");
            b.Add((byte)c);
        }
        if (b.Count == 0) throw new FormatException("not a segment");
        return UTF8.GetString(b.ToArray());
    }

    static (int, string, string) Submit(string type, string caller, object args, object[] native)
    {
        if (!Host.Has("verb:submit")) return Error(405);
        if (!type.Split(';')[0].Trim().Equals("application/json", StringComparison.OrdinalIgnoreCase)) return Error(415);
        if (!Submission(args)) return Error(400);
        var a = (object[])args;
        var o = Rows("verb:submit", caller, a);
        int code = Status(o);
        if (code != 200 && code != 409 && code != 422) return Error(500);
        if (native == null) return Json(code, Fields(o));
        // the verdict is an operand of its own, and only a completed submission supplies it
        Func<string, object> said = n => Said(o, n) ?? new object[0];
        object[] request = native, receipt = { said("outcome"), a[2], said("details") };
        if (a[0] is object[])
        {
            request = (object[])native.Clone();
            request[1] = said("path");
            receipt = new[] { said("outcome"), a[1], said("details"), "crud", a[2] };
        }
        return Json(code, Wire.Write(Host.Ask("verb:navigate", caller, request, receipt, o)));
    }

    // A native submit is a tagged link and then the field pairs. An ordinary path, even one starting with submit, is a read.
    static (int, string, string) Navigate(string type, string caller, object body)
    {
        if (!Host.Has("verb:navigate")) return Error(404);
        if (!(body is object[] p) || p.Length < 2 || !(p[1] is object[] path)) return Error(400);
        if (path.Length > 0 && path[0] is object[] link && link.Length == 4 && "submit".Equals(link[0]))
        {
            var request = (object[])p.Clone();
            request[1] = link[1] is object[] ? link[1] : new[] { link[1], link[2] };
            return Frame(request) ? Submit(type, caller, new[] { link[1], link[2], link[3], path.Skip(1).ToArray() }, request) : Error(400);
        }
        return Frame(p) ? Json(200, Wire.Write(Host.Ask("verb:navigate", caller, body))) : Error(400);
    }

    static bool WantsHtml(string accept)
    {
        Func<string, bool> refused = f => f.StartsWith("q=", StringComparison.OrdinalIgnoreCase) &&
            double.TryParse(f.Substring(2), NumberStyles.AllowDecimalPoint, CultureInfo.InvariantCulture, out var q) && q == 0;
        return accept.Split(',').Select(t => t.Split(';').Select(f => f.Trim()).ToArray())
            .Any(t => t[0].Equals("text/html", StringComparison.OrdinalIgnoreCase) && !t.Skip(1).Any(refused));
    }

    // the browser's viewer, with its client in it
    static string Viewer()
    {
        Func<string, string> held = name =>
        {
            using var r = new StreamReader(typeof(Http).Assembly.GetManifestResourceStream(name), UTF8);
            return r.ReadToEnd();
        };
        return held("browser.html").Replace("/* AREST_RESOURCE_CLIENT */", held("resource-client.mjs"));
    }

    static (int, string, string) Answer(string method, string path, string accept, string type, string text, string caller)
    {
        if (method == "POST")
        {
            object body;
            try { using var doc = JsonDocument.Parse(text); body = Wire.Core(doc.RootElement); } catch (Exception) { body = ""; }
            if (path == "submit") return Submit(type, caller, body, null);
            if (path == "navigate") return Navigate(type, caller, body);
            if (path != "panes") return Error(405);
            if (!Host.Has("verb:panes")) return Error(404);
            return Panes(body) ? Json(200, Wire.Write(Host.Ask("verb:panes", caller, body))) : Error(400);
        }
        if (method != "GET") return Error(405);
        if (!Host.Has("verb:resource") || path == "events" || path.StartsWith("events/", StringComparison.Ordinal)) return Error(404);
        object[] at;
        try { at = path == "" ? new object[0] : path.Split('/').Select(s => (object)Segment(s)).ToArray(); }
        catch (ArgumentException) { return Error(400); }
        catch (FormatException) { return Error(400); }
        var o = Rows("verb:resource", caller, new object[] { at });
        int code = Status(o);
        if (code < 200 || code > 599) return Error(500);
        // What may not be read, or is not there, is a page too: it says so, and a person can sign in on it.
        return code is 200 or 401 or 403 or 404 && WantsHtml(accept) ? (code, HTML, Viewer()) : Json(code, Fields(o));
    }

    // ---- a listener on loopback --------------------------------------------------------------------------------------

    // a request's head without its last CRLF, and its body; or the status that refuses it. Null where the peer left.
    static (string[], byte[], int)? Read(Stream peer)
    {
        var head = new List<byte>();
        for (int b; !(head.Count >= 4 && head[^4] == 13 && head[^3] == 10 && head[^2] == 13 && head[^1] == 10);)
        {
            if (head.Count == HEAD_CAP) return (null, null, 431);
            if ((b = peer.ReadByte()) < 0) return null;
            head.Add((byte)b);
        }
        var lines = Encoding.Latin1.GetString(head.ToArray()).Split("\r\n");
        // a body whose length is not said once, plainly, is refused: nothing else says where it ends
        if (Named(lines, "transfer-encoding").Length > 0) return (null, null, 411);
        var said = Named(lines, "content-length");
        if (said.Length > 1 || (said.Length == 1 && (said[0] == "" || !said[0].All(char.IsAsciiDigit)))) return (null, null, 400);
        long n = 0;
        if (said.Length == 1 && (!long.TryParse(said[0], NumberStyles.None, CultureInfo.InvariantCulture, out n) || n > BODY_CAP)) return (null, null, 413);
        var body = new byte[n];
        for (int at = 0, r; at < n; at += r) if ((r = peer.Read(body, at, (int)n - at)) <= 0) return null;
        return (lines, body, 0);
    }

    static string[] Named(string[] lines, string name)
    {
        return lines.Skip(1).Select(l => l.Split(':', 2)).Where(l => l.Length == 2 && l[0].Trim().Equals(name, StringComparison.OrdinalIgnoreCase))
            .Select(l => l[1].Trim()).ToArray();
    }

    // A loopback binding alone lets a browser send requests on behalf of an unrelated site.
    static bool Local(string[] lines, int port)
    {
        Func<string, string> one = n => Named(lines, n).FirstOrDefault() ?? "";
        var here = "http://" + one("host").ToLowerInvariant();
        var origin = Named(lines, "origin");
        var from = one("referer").ToLowerInvariant();
        return Named(lines, "host").Length == 1 &&
            new[] { "localhost", "127.0.0.1", "[::1]" }.Any(h => here == "http://" + h || here == "http://" + h + ":" + port) &&
            new[] { "", "same-origin", "none" }.Contains(one("sec-fetch-site")) &&
            origin.Length <= 1 && origin.All(o => o.ToLowerInvariant() == here) &&
            (from == "" || from.StartsWith(here + "/", StringComparison.Ordinal));
    }

    static (int, string, string) Respond(string[] lines, byte[] body, int port, string caller, out string allow)
    {
        var first = lines[0].Split(' ');
        var method = first[0];
        var target = first.Length > 1 ? first[1].Split('?')[0] : "";
        allow = target == "/navigate" || target == "/submit" || target == "/panes" ? "Allow: GET, POST\r\n" : "Allow: GET\r\n";
        if (!Local(lines, port)) return Error(403);
        if (!target.StartsWith('/') || target.StartsWith("//", StringComparison.Ordinal)) return Error(400);
        string text;
        try { text = UTF8.GetString(body); } catch (ArgumentException) { return Error(400); }
        Func<string, string> one = n => Named(lines, n).FirstOrDefault() ?? "";
        try { return Answer(method, target.Substring(1), one("accept"), one("content-type"), text, caller); }
        catch (Exception e)
        {
            // the caller is told no more than that; the operator reads why
            Console.Error.WriteLine("host: " + method + " " + target + ": " + e.Message.Substring(0, Math.Min(600, e.Message.Length)));
            return Error(500);
        }
    }

    static void Serve(Socket peer, int port, string caller)
    {
        using var stream = new NetworkStream(peer);
        using var input = new BufferedStream(stream, 16384);
        peer.ReceiveTimeout = 10000;
        if (!(Read(input) is var (lines, body, refused))) return;
        var allow = "";
        var (status, type, said) = refused != 0 ? Error(refused) : Respond(lines, body, port, caller, out allow);
        var bytes = UTF8.GetBytes(said);
        stream.Write(UTF8.GetBytes("HTTP/1.1 " + status + (status < 400 ? " OK" : " Error") + "\r\n" + HEADERS + (status == 405 ? allow : "") +
            "Content-Type: " + type + "\r\nContent-Length: " + bytes.Length + "\r\nConnection: close\r\n\r\n"));
        stream.Write(bytes);
        // what is still coming is read, or closing would take the answer back
        peer.Shutdown(SocketShutdown.Send);
        var rest = new byte[16384];
        while (stream.Read(rest, 0, rest.Length) > 0) { }
    }

    public static void Listen(int port, string caller)
    {
        var at = new TcpListener(IPAddress.Loopback, port);
        at.Start();
        port = ((IPEndPoint)at.LocalEndpoint).Port;
        Console.Error.WriteLine("host: HTTP on 127.0.0.1:" + port);
        while (true)
        {
            using var peer = at.AcceptSocket();
            try { Serve(peer, port, caller); } catch (IOException) { } catch (SocketException) { }
        }
    }
}
