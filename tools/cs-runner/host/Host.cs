using System;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Text;
using System.Text.Json;

// ONE APP SERVED BY THE CORE, a peer of tools/java-runner/Host.java and tools/js-runner/host.js. JSON-RPC on stdio, one
// message to a line, and every answer is a DEF the census wrote for the app (tools/lean-host, Core.Serve): app:tools
// for the tools listed, verb:<name> for a call, over <database, caller, arguments>. The store directory holds those
// DEFs (app.lam) and the database (store.db), both written by tools/java-runner/Compile.java. The core reads lambda/base,
// the driver of the store and the app's DEFs, and no other lambda.
//
//   dotnet cs-host.dll <store directory>                        serve MCP on stdio
//   dotnet cs-host.dll <store directory> --call <tool> <json>   one call, answered on stdout
//   dotnet cs-host.dll <store directory> --http <port>          the generated HTTP on loopback (Http.cs), 0 for a free port
//
// AREST_BASE names lambda/base, by default where it stands in this repository, and AREST_DRIVER the driver of the store,
// by default the file sqlite beside it. The caller is this process's login, AREST_LOGIN; a login by credential
// (AREST_LOGIN_URL) is the Java host's, and this one does not start with one. A call (--call) the verb does not answer
// exits 1.
public static class Host
{
    static string db;

    static string Slash(string p) { return Path.GetFullPath(p).Replace('\\', '/'); }
    static string Login() { return Reader.Path("AREST_LOGIN", ""); }
    static string Say(string name, params object[] operands) { return Wire.Write(Arest.Ev(name, operands)); }

    static string DefaultBase()
    {
        for (var d = new DirectoryInfo(AppContext.BaseDirectory); d != null; d = d.Parent)
            if (File.Exists(Path.Combine(d.FullName, "lambda", "base"))) return Path.Combine(d.FullName, "lambda", "base");
        throw new Exception("host: AREST_BASE names no lambda/base, and none stands above " + AppContext.BaseDirectory);
    }

    // The DEFs of the app in a store directory. A cell of a store holds a whole store, in cells/<name> of its directory,
    // and has the program of the one it is in until one of its own is compiled into it.
    static string Program(string dir)
    {
        for (var at = new DirectoryInfo(dir); at != null; at = at.Parent.Parent)
        {
            if (File.Exists(Path.Combine(at.FullName, "app.lam"))) return Slash(Path.Combine(at.FullName, "app.lam"));
            if (at.Parent == null || at.Parent.Name != "cells") break;
        }
        return dir + "/app.lam";
    }

    static void Boot(string dir)
    {
        if (Reader.Path("AREST_LOGIN_URL", "") != "") throw new Exception("host: a login by credential is the Java host's");
        db = dir + "/store.db";
        if (!File.Exists(db)) throw new Exception("host: " + dir + " has no store.db; the Java host's Compile writes one");
        var named = Reader.Path("AREST_BASE", "");
        var at = Slash(named != "" ? named : DefaultBase());
        Reader.Load(at);
        var driver = Reader.Path("AREST_DRIVER", "");
        Reader.Load(Slash(driver != "" ? driver : Path.Combine(Path.GetDirectoryName(at)!, "sqlite")));
        Reader.Load(Program(dir));
        Registrations.Register(at);
    }

    public static bool Has(string name) { return Arest.DEFS.ContainsKey(name); }
    public static object Ask(string verb, string caller, params object[] argv)
    {
        return Arest.Ev(verb, new object[] { db, caller }.Concat(argv).ToArray());
    }

    // a verb over its arguments; what reads the store to say what it writes holds the store's writer from before it reads
    // (lambda/base's host:holds)
    public static object Invoke(string verb, string caller, object argv)
    {
        Func<object> ask = () => Ask(verb, caller, argv);
        return "T".Equals(Arest.Ev("host:holds", verb)) ? Registrations.Reserve(db, ask) : ask();
    }

    // a call of a verb: the JSON text of its answer, or what went wrong, and whether it went wrong
    static (string, bool) Call(string name, JsonElement given, string caller)
    {
        var argv = given.ValueKind == JsonValueKind.Object
            ? given.TryGetProperty("args", out var args) ? Wire.Core(args) : new object[0]
            : Wire.Core(given);
        if (!(argv is object[])) argv = new[] { argv };
        try { return (Wire.Write(Invoke("verb:" + name, caller, argv)), false); }
        catch (Exception e) { return (Say("route:unanswered", name, e.Message), true); }
    }

    static string Reply(string id, string result) { return "{\"jsonrpc\":\"2.0\",\"id\":" + id + ",\"result\":" + result + "}"; }
    static string Fail(string id, string message)
    {
        return "{\"jsonrpc\":\"2.0\",\"id\":" + id + ",\"error\":{\"code\":-32603,\"message\":" + Wire.Text(message) + "}}";
    }

    static string Handle(string line)
    {
        using var doc = JsonDocument.Parse(line);
        var msg = doc.RootElement;
        var id = msg.TryGetProperty("id", out var i) ? i.GetRawText() : "null";
        var method = msg.TryGetProperty("method", out var m) ? m.GetString() : "";
        if (method == "initialize")
            return Reply(id, "{\"protocolVersion\":\"2024-11-05\",\"capabilities\":{\"tools\":{}},\"serverInfo\":{\"name\":\"arest\",\"version\":\"1.0.0\"}}");
        if (method == "tools/list")
            return Reply(id, "{\"tools\":[" + string.Join(",", Arest.Seq(Arest.Ev("app:tools", db)).Select(r =>
                "{\"name\":" + Wire.Text(Arest.Show(Arest.At(r, 0))) + ",\"description\":" + Wire.Text(Arest.Show(Arest.At(r, 1))) +
                ",\"inputSchema\":{\"type\":\"object\",\"properties\":{\"args\":{\"type\":\"array\"}}}}")) + "]}");
        if (method == "tools/call")
        {
            var p = msg.GetProperty("params");
            var given = p.TryGetProperty("arguments", out var a) ? a : JsonDocument.Parse("{}").RootElement;
            var (text, wrong) = Call(p.GetProperty("name").GetString(), given, Login());
            return Reply(id, "{\"content\":[{\"type\":\"text\",\"text\":" + Wire.Text(text) + "}],\"isError\":" + (wrong ? "true" : "false") + "}");
        }
        return id == "null" ? null : Fail(id, Say("route:unknown_method", method));
    }

    static int Run(string[] args, TextWriter answers)
    {
        var t = Stopwatch.StartNew();
        var dir = Slash(args[0]);
        Boot(dir);
        Console.Error.WriteLine("host: " + dir + " loaded in " + t.ElapsedMilliseconds + " ms");
        if (args.Length > 2 && args[1] == "--call")
        {
            t.Restart();
            using var given = JsonDocument.Parse(args.Length > 3 ? args[3] : "[]");
            var (text, wrong) = Call(args[2], given.RootElement, Login());
            Console.Error.WriteLine("host: " + args[2] + " answered in " + t.ElapsedMilliseconds + " ms");
            answers.Write(text + "\n");
            return wrong ? 1 : 0;
        }
        if (args.Length > 2 && args[1] == "--http") Http.Listen(int.Parse(args[2]), Login());
        using var lines = new StreamReader(Console.OpenStandardInput(), new UTF8Encoding(false));
        for (string line; (line = lines.ReadLine()) != null;)
        {
            if (line.Trim() == "") continue;
            string reply;
            try { reply = Handle(line); } catch (Exception e) { reply = Fail("null", e.Message); }
            if (reply != null) answers.Write(reply + "\n");
        }
        return 0;
    }

    public static int Main(string[] args)
    {
        using var answers = new StreamWriter(Console.OpenStandardOutput(), new UTF8Encoding(false)) { AutoFlush = true };
        return Arest.Deep(() => Run(args, answers));
    }
}
