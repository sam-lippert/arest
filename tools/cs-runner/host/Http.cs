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
// every write's verdict, and lambda/base says which verb a request asks and what is answered. Only HTTP itself is read
// here. One request is answered at a time, one to a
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

    // ---- an answer -------------------------------------------------------------------------------------------------

    // a resource's rows <name, value> as JSON's object of them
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

    // Which verb a request asks, the shape its body must have and what is answered are lambda/base's (http:asked and
    // http:answered), the same in every host.
    static (int, string, string) Answer(string method, string path, string accept, string type, string text, string caller)
    {
        if (path == "events" || path.StartsWith("events/", StringComparison.Ordinal)) return Error(404);
        object[] at;
        try { at = path == "" ? new object[0] : path.Split('/').Select(s => (object)Segment(s)).ToArray(); }
        catch (ArgumentException) { return Error(400); }
        catch (FormatException) { return Error(400); }
        object body = "";
        // what is no JSON has none of the shapes
        if (method == "POST") try { using var doc = JsonDocument.Parse(text); body = Wire.Core(doc.RootElement); } catch (Exception) { }
        var asked = (object[])Arest.Ev("http:asked", new object[] { method, at, type, body });
        if (asked.Length == 1) return Error(Number(asked[0]));
        var verb = "verb:" + asked[0];
        if (!Host.Has(verb)) return Error(Number(asked[3]));
        var o = Host.Invoke(verb, caller, (object[])asked[1]);
        var said = (object[])Host.Ask("http:answered", caller, accept, asked, o);
        int status = Number(said[0]);
        return "page".Equals(said[1]) ? (status, HTML, Viewer()) : Json(status, "object".Equals(said[1]) ? Fields(said[2]) : Wire.Write(said[2]));
    }

    static int Number(object status) { return int.Parse(Arest.Show(status), NumberStyles.None, CultureInfo.InvariantCulture); }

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
