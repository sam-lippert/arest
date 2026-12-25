using System.Text;

/// AREST in C#: what a host registers beside the shared file, and the turning of requests into answers.
static class Arest
{
    /// No answer: the state and every store stay as they were.
    sealed class Bottom(string why) : Exception(why);
    static readonly Dictionary<(string, object), Sqlite> stores = [];
    static Sqlite Side(string file, object old) => stores.TryGetValue((file, old), out var s) ? s : stores[(file, old)] = new Sqlite(file);

    static void Register()
    {
        var r = Fp.Primitives;
        r["sql"] = x => { var v = Fp.Items(x); try { return Side(Fp.Str(v[0]), v[1]).Rows(Fp.Str(v[2]), Fp.Items(v[3])); } catch (InvalidOperationException e) { throw new Bottom(e.Message); } };
        r["close"] = Fp.Two((path, gone) =>
        {
            var file = Fp.Str(path);
            foreach (var old in new[] { "F", "T" }) if (stores.Remove((file, old), out var s)) s.End();
            if (gone is "T") foreach (var p in new[] { file, file + "-wal", file + "-shm" }) File.Delete(p);
            return Fp.Nil;
        });
        r["fail"] = why => throw new Bottom(Fp.Str(why));
        r["clock"] = _ => (DateTime.UtcNow - DateTime.UnixEpoch).Ticks / 10;
        r["file"] = p => { try { return new object[] { new UTF8Encoding(false, true).GetString(File.ReadAllBytes(Fp.Str(p))) }; } catch (Exception e) when (e is IOException or UnauthorizedAccessException or ArgumentException) { return Fp.Nil; } };
        r["folder"] = p => !Directory.Exists(Fp.Str(p)) ? Fp.Nil : new object[]
            { new DirectoryInfo(Fp.Str(p)).EnumerateFileSystemInfos().Select(f => (object)new[] { f.Name, Fp.Truth(f is DirectoryInfo) }).ToArray() };
        r["object"] = t => { var i = 0; return Fp.Read(Fp.Str(t), ref i); };
        r["setting"] = n => Environment.GetEnvironmentVariable(Fp.Str(n)) ?? "";
        r["call"] = x =>
        {
            var v = Fp.Items(x);
            try
            {
                using var c = new HttpClient { Timeout = TimeSpan.FromSeconds(30) };
                using var q = new HttpRequestMessage(new HttpMethod((string)v[0]), (string)v[1]);
                if ((string)v[3] != "") q.Content = new ByteArrayContent(Encoding.UTF8.GetBytes((string)v[3]));
                foreach (var h in Fp.Items(v[2]))
                    if (!q.Headers.TryAddWithoutValidation(Fp.Str(Fp.Part(h, 0)), Fp.Str(Fp.Part(h, 1)))) q.Content?.Headers.TryAddWithoutValidation(Fp.Str(Fp.Part(h, 0)), Fp.Str(Fp.Part(h, 1)));
                using var a = c.Send(q);
                using var t = new StreamReader(a.Content.ReadAsStream(), new UTF8Encoding(false));
                return new object[] { (long)a.StatusCode, t.ReadToEnd() };
            }
            catch (Exception e) when (e is HttpRequestException or TaskCanceledException or UriFormatException or InvalidOperationException) { return new object[] { 0L, e.Message }; }
        };
    }

    static object state = Fp.Nil;
    /// The transition: a request gives an answer, and the state goes on.
    static object[] Ask(params object[] x)
    {
        try
        {
            var a = Fp.Items(Fp.Apply("system", new object[] { x, state }));
            state = a[1];
            return Fp.Items(a[0]);
        }
        catch (Bottom e)
        {
            foreach (var s in stores.Values) try { s.Rows("ROLLBACK", []); } catch (InvalidOperationException) { } // where a step had begun
            return [e.Message, 1L, ""];
        }
    }

    static int Main(string[] args)
    {
        var code = 1;
        // definitions call one another as deep as sentences nest
        var t = new Thread(() =>
        {
            using var o = new StreamWriter(Console.OpenStandardOutput(), new UTF8Encoding(false)) { AutoFlush = true, NewLine = "\n" };
            Register();
            Fp.Load();
            state = Fp.Apply("start", Fp.Nil);
            var r = Ask([.. args]);
            if (r[0] is not "") o.WriteLine(r[0]);
            code = (int)Fp.Num(r[1]);
            if (r[2] is "lines")
            {
                using var i = new StreamReader(Console.OpenStandardInput(), new UTF8Encoding(false));
                while (i.ReadLine() is { } l) if (Ask("line", l)[0] is not "" and var a) o.WriteLine(a);
            }
            foreach (var s in stores.Values) s.End();
        }, 1 << 29);
        t.Start();
        t.Join();
        return code;
    }
}
