using System;
using System.Collections.Generic;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Net;
using System.Net.Http;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;
using SQLitePCL;

// The platform's registrations, a peer of tools/java-runner/Registrations.java and
// tools/js-runner/registrations.js, written from the JS host's line for line: one body for each Function
// metamodel/resolution.md declares with Definition Origin 'registered' and lambda applies. Each is outside D
// (a clock, a file, entropy, a database engine), which is why it is registered and not defined (AREST.tex
// Def. 9); a body that decides more than its row says is meaning in the host.
//
// A write call is one transaction: it commits whole or leaves the database as it was (Backus 14.3.1).
// SQLite is reached through its own C API (SQLitePCLRaw), as bun:sqlite and sqlite-jdbc reach it: positional
// parameters, integers as 64-bit, every value answered as the text SQLite gives it and NULL as #.
public static class Registrations
{
    const string KEY = "AREST_MASTER_KEY";

    static string Text(object x)
    {
        if (x is object[]) throw new Exception("a sequence where a text belongs");
        return Arest.Show(x);
    }

    static bool Present(string s) { return !string.IsNullOrEmpty(s); }

    static byte[] Sha256(byte[] b) { using (var h = SHA256.Create()) return h.ComputeHash(b); }

    static string Hex(byte[] b) { var sb = new StringBuilder(); foreach (var x in b) sb.Append(x.ToString("x2")); return sb.ToString(); }

    // The master key: the AREST_MASTER_KEY line of the .env in the app's own package (app:package), else the
    // environment's, else that line of the .env beside the lambda. Never printed.
    static string MasterKey(string root)
    {
        var own = Arest.DEFS.ContainsKey("app:package") ? KeyIn(Text(Arest.Ev("app:package", ""))) : null;
        if (Present(own)) return own;
        var env = Environment.GetEnvironmentVariable(KEY);
        return Present(env) ? env : KeyIn(root);
    }

    static string KeyIn(string dir)
    {
        var p = Path.Combine(dir, ".env");
        if (!File.Exists(p)) return null;
        foreach (var line in File.ReadAllText(p).Split('\n'))
        {
            var m = Regex.Match(line.TrimEnd('\r'), @"^\s*AREST_MASTER_KEY\s*=(.*)$");
            if (!m.Success) continue;
            var v = m.Groups[1].Value.Trim();
            if (v.Length > 1 && ((v.StartsWith("\"") && v.EndsWith("\"")) || (v.StartsWith("'") && v.EndsWith("'")))) v = v.Substring(1, v.Length - 2);
            return Present(v) ? v : null;
        }
        return null;
    }

    public static void Register(string lambdaPath)
    {
        Batteries_V2.Init();
        var root = Path.GetDirectoryName(Path.GetFullPath(lambdaPath)).Replace('\\', '/');

        // sequence -> text: now, ISO 8601 in UTC
        Arest.Register("clock", x => DateTime.UtcNow.ToString("yyyy-MM-dd'T'HH:mm:ss.fff'Z'", CultureInfo.InvariantCulture));
        // number-pair -> number: <x, s> to x at scale s, half away from zero
        Arest.Register("round", Round);

        Arest.Register("fs:dir", x =>
        {
            var p = Text(x);
            if (!Directory.Exists(p)) throw new Exception("fs:dir: not a directory: " + p);
            return Directory.EnumerateFileSystemEntries(p).Select(e => (object)Path.GetFileName(e)).ToArray();
        });
        Arest.Register("fs:read", x => File.ReadAllText(Text(x), new UTF8Encoding(false)));
        // path -> path: the directory and its parents, made where they are not (the copy compile:csdp_check1 checks a draft over)
        Arest.Register("fs:mkdir", x => { var p = Text(x); Directory.CreateDirectory(p); return p; });
        Arest.Register("fs:write", x =>
        {
            var p = Text(Arest.At(x, 0));
            File.WriteAllText(p + ".build", Text(Arest.At(x, 1)), new UTF8Encoding(false));
            File.Move(p + ".build", p, true);
            return p;
        });
        // text -> cell-list: a carrier read as cells, registering nothing
        Arest.Register("carrier:cells", x => Reader.Cells(Text(x)));
        // object -> path: the directory the composition's lambda was read from
        Arest.Register("module:root", x => root);
        // object -> text: the lambda file's text as this host read it when it loaded its definitions
        Arest.Register("module:text", x =>
        {
            string t;
            if (!Reader.LOADED.TryGetValue(lambdaPath, out t)) throw new Exception("module:text: no lambda was loaded from " + lambdaPath);
            return t;
        });
        // object -> identifier: the storage engine this host provides
        Arest.Register("storage:engine", x => "sqlite");

        Arest.Register("crypt:digest", x => Hex(Sha256(Encoding.UTF8.GetBytes(Text(x)))));
        // text -> text: the base64 of its UTF-8 bytes
        Arest.Register("text:base64", x => Convert.ToBase64String(Encoding.UTF8.GetBytes(Text(x))));
        Arest.Register("crypt:encrypt", Encrypt);
        Arest.Register("crypt:decrypt", Decrypt);
        // <path, offset, length> -> ciphertext: the value a package's .env holds at that place, sealed under this
        // host's key.
        Arest.Register("env:seal", x => EnvSeal(x, MasterKey(root)));
        Arest.Register("crypt:genkey", GenKey);
        // <algorithm, key, text, signature> -> boolean: whether the signature is the text's under the public key, by
        // RS256 or ES256. The key is a JSON Web Key's text and the signature is in base64url, as a signed token and its
        // issuer write them (RFC 7515, 7517, 7518). A malformed signature is none, and so is any under a key the
        // algorithm does not take.
        Arest.Register("crypt:verify", Verify);
        Arest.Register("crypt:keyed", x => Present(MasterKey(root)) ? "T" : "F");
        // <request, credential, wait> -> <status, text, address>: a request the core wrote, a JSON object, sent once with no
        // redirect followed, after so many milliseconds where a wait is given; the credential <header, encoding, the
        // connection's Secret Reference as the store holds it>, or none. The reference is opened here and nowhere else. Where
        // no answer came the status is 0 and the text says why: "not sent: " where this host cannot send the request, "not
        // reached: " where no connection was made, else it may have arrived. Nothing answered quotes the credential.
        Arest.Register("fetch", x => Fetch(x, root));
        Arest.Register("hook:seal", x =>
        {
            var key = MasterKey(root);
            if (!Present(key)) throw new Exception("hook:seal: there is no " + KEY + " to store a value through a Function with");
            return Arest.Ev("hook:write", new object[] { key, Arest.At(x, 0), Arest.At(x, 1), Arest.At(x, 2) });
        });

        Arest.Register("sqlite:exec", x =>
        {
            var p = Text(Arest.At(x, 0));
            Write<object>(p, db => { Exec(db, Text(Arest.At(x, 1))); return null; });
            return p;
        });
        Arest.Register("sqlite:run", Run);
        // a read asks on the path's kept read connection (watched)
        // a failed read names its statement, as sqlite:program's error names its step's
        Arest.Register("sqlite:query", x =>
        {
            var p = Text(Arest.At(x, 0));
            var q = Text(Arest.At(x, 1));
            try { return Query(Watched(p), q, Arest.Seq(Arest.At(x, 2)), false, CACHE[p]); }
            catch (Exception e) { throw new Exception("sqlite:query: " + e.Message + " -- " + q.Substring(0, Math.Min(300, q.Length)).Replace('\n', ' '), e); }
        });
        Arest.Register("sqlite:scratch", x =>
        {
            var db = Open(":memory:", false);
            try { Exec(db, Text(Arest.At(x, 0))); return Query(db, Text(Arest.At(x, 1)), Arest.Seq(Arest.At(x, 2)), false); }
            finally { raw.sqlite3_close_v2(db); }
        });
        // <script ending in begin immediate, path, identity, script, sql, parameters> -> rows, or #moved: the rest run
        // only where the store's identity, read while the lock is held, is the one given (a check's put, compile:pt_run)
        Arest.Register("sqlite:scratch_if", x =>
        {
            // the header is read through a handle opened before the lock and closed after the connection: closing a
            // file on a POSIX system releases every lock the process holds on it, SQLite's among them
            using (var h = HeaderOpen(Text(Arest.At(x, 1))))
            {
                var db = Open(":memory:", false);
                try
                {
                    Exec(db, Text(Arest.At(x, 0)));
                    if (Identity(h) != Text(Arest.At(x, 2))) { Exec(db, "rollback"); return "#moved"; }
                    Exec(db, Text(Arest.At(x, 3)));
                    return Query(db, Text(Arest.At(x, 4)), Arest.Seq(Arest.At(x, 5)), false);
                }
                finally { raw.sqlite3_close_v2(db); }
            }
        });
        // path -> text: the store's identity (Commits)
        Arest.Register("sqlite:commits", x => Commits(Text(x)));
        Arest.Register("sqlite:program", Program_);
        Arest.Register("sqlite:data_version", x => Scalar(Watched(Text(x)), "pragma data_version"));
        Arest.Register("sqlite:fresh", x =>
        {
            var p = Text(x);
            Unwatch(p);
            foreach (var f in new[] { p, p + "-wal", p + "-shm", p + "-journal", p + ".commits" }) if (File.Exists(f)) File.Delete(f);
            return p;
        });
        Arest.Register("sqlite:install", x =>
        {
            var build = Text(Arest.At(x, 0)); var p = Text(Arest.At(x, 1));
            if (File.Exists(p)) throw new Exception("sqlite:install refuses: " + p + " exists; a store that exists is changed in place, never overwritten by a fresh build");
            Unwatch(build); Unwatch(p);
            File.Move(build, p);
            return p;
        });
        Arest.Register("sqlite:copy", x =>
        {
            var from = Text(Arest.At(x, 0)); var to = Text(Arest.At(x, 1));
            if (from == to || !File.Exists(from)) throw new Exception("sqlite:copy refuses: nothing to copy from " + from + " to " + to);
            Unwatch(to);
            foreach (var f in new[] { to, to + "-wal", to + "-shm", to + "-journal" }) if (File.Exists(f)) File.Delete(f);
            var db = Open(from, true);
            try { Step(db, "vacuum into ?", new object[] { to }, false); }
            finally { raw.sqlite3_close_v2(db); }
            return to;
        });
        Arest.Register("sqlite:replace", x =>
        {
            var build = Text(Arest.At(x, 0)); var p = Text(Arest.At(x, 1));
            Unwatch(build); Unwatch(p); Unwatch(p + ".prior");
            if (File.Exists(p))
            {
                if (File.Exists(p + ".prior")) File.Delete(p + ".prior");
                File.Move(p, p + ".prior");
            }
            File.Move(build, p);
            return p;
        });
    }

    // ---- the number ----------------------------------------------------------------------------------------

    static object Round(object x)
    {
        var v0 = Arest.At(x, 0); var s0 = Arest.At(x, 1);
        if (!(v0 is long v)) throw new Exception("round on non-number");
        if (!(s0 is long s)) throw new Exception("round to a non-integer scale");
        if (s >= 0) return v;
        // a 64-bit number is under half of 10^20, so it rounds to 0 there and beyond
        if (s <= -20) return 0L;
        var pow = System.Numerics.BigInteger.Pow(10, (int)-s);
        var bv = new System.Numerics.BigInteger(v);
        var q = System.Numerics.BigInteger.Divide(bv, pow);
        var r = System.Numerics.BigInteger.Remainder(bv, pow);
        if (System.Numerics.BigInteger.Abs(r) * 2 >= pow) q += v < 0 ? -1 : 1;
        var outp = q * pow;
        if (outp < long.MinValue || outp > long.MaxValue) throw new Exception("a number past 64 bits: " + outp);
        return (long)outp;
    }

    // ---- crypt ---------------------------------------------------------------------------------------------

    // what base64url says without padding, and no other writing of it
    static byte[] Octets(string s)
    {
        var padding = new string('=', (4 - s.Length % 4) % 4);
        var b = Convert.FromBase64String(s.Replace('-', '+').Replace('_', '/') + padding);
        if (Convert.ToBase64String(b).TrimEnd('=').Replace('+', '-').Replace('/', '_') != s)
            throw new FormatException("not base64url");
        return b;
    }

    // a number's bits, where its octets are as few as it takes
    static long Bits(byte[] b) { return b[0] == 0 ? 0 : new System.Numerics.BigInteger(b, true, true).GetBitLength(); }

    static object Verify(object x)
    {
        string algorithm = Text(Arest.At(x, 0)), key = Text(Arest.At(x, 1));
        string signed = Text(Arest.At(x, 2)), signature = Text(Arest.At(x, 3));
        var rsa = algorithm == "RS256";
        if (!rsa && algorithm != "ES256")
            throw new Exception("crypt:verify: this host knows no algorithm " + algorithm);
        try
        {
            using (var doc = JsonDocument.Parse(key))
            {
                Func<string, string> member = n => doc.RootElement.GetProperty(n).GetString();
                byte[] said = Encoding.UTF8.GetBytes(signed), given = Octets(signature);
                if (rsa)
                {
                    byte[] n = Octets(member("n")), e = Octets(member("e"));
                    if (member("kty") != "RSA" || Bits(n) < 2048 || Bits(n) > 8192 || Bits(e) == 0) return "F";
                    using (var k = RSA.Create(new RSAParameters { Modulus = n, Exponent = e }))
                    {
                        var valid = k.VerifyData(said, given, HashAlgorithmName.SHA256, RSASignaturePadding.Pkcs1);
                        return valid ? "T" : "F";
                    }
                }
                byte[] px = Octets(member("x")), py = Octets(member("y"));
                if (member("kty") != "EC" || member("crv") != "P-256" || px.Length != 32 || py.Length != 32) return "F";
                var point = new ECPoint { X = px, Y = py };
                using (var k = ECDsa.Create(new ECParameters { Curve = ECCurve.NamedCurves.nistP256, Q = point }))
                    return k.VerifyData(said, given, HashAlgorithmName.SHA256) ? "T" : "F";
            }
        }
        catch (Exception) { return "F"; }
    }

    static object Encrypt(object x)
    {
        return Sealed(Text(Arest.At(x, 0)), Encoding.UTF8.GetBytes(Text(Arest.At(x, 1))));
    }

    // The iv is drawn from the key and the text, so one text is one ciphertext.
    static string Sealed(string key, byte[] plain)
    {
        byte[] iv;
        using (var mac = new HMACSHA256(Sha256(Encoding.UTF8.GetBytes("iv " + key)))) iv = mac.ComputeHash(plain).Take(12).ToArray();
        var ct = new byte[plain.Length]; var tag = new byte[16];
        using (var g = new AesGcm(Sha256(Encoding.UTF8.GetBytes(key)), 16)) g.Encrypt(iv, plain, ct, tag);
        return Convert.ToBase64String(iv.Concat(tag).Concat(ct).ToArray());
    }

    static object EnvSeal(object x, string key)
    {
        var p = Text(Arest.At(x, 0));
        int off = int.Parse(Text(Arest.At(x, 1))), len = int.Parse(Text(Arest.At(x, 2)));
        if (Path.GetFileName(p) != ".env") throw new Exception("env:seal reads a file named .env and no other: " + p);
        var all = File.ReadAllBytes(p);
        if (off < 1 || len < 0 || off + len >= all.Length || all[off - 1] != 39 || all[off + len] != 39)
            throw new Exception("env:seal: " + p + " is not as it was compiled from; compile the app again");
        if (!Present(key)) throw new Exception("env:seal: there is no " + KEY + " to store a value of " + p + " through crypt:encrypt");
        return Sealed(key, Encoding.UTF8.GetBytes(Encoding.UTF8.GetString(all, off, len).Replace("''", "'")));
    }

    // ---- fetch ---------------------------------------------------------------------------------------------

    static readonly HttpClient HTTP = new HttpClient(new SocketsHttpHandler
    {
        AllowAutoRedirect = false, UseCookies = false, ConnectTimeout = TimeSpan.FromSeconds(15),
        AutomaticDecompression = DecompressionMethods.All,
    }) { Timeout = TimeSpan.FromSeconds(120) };

    // a value as a form writes it, as java.net.URLEncoder does
    static string Formed(string v)
    {
        var sb = new StringBuilder();
        foreach (var b in Encoding.UTF8.GetBytes(v))
            if (b < 128 && (char.IsLetterOrDigit((char)b) || "*-._".IndexOf((char)b) >= 0)) sb.Append((char)b);
            else if (b == 32) sb.Append('+');
            else sb.Append('%').Append(b.ToString("X2"));
        return sb.ToString();
    }

    static string Said(JsonElement v) { return v.ValueKind == JsonValueKind.String ? v.GetString() : v.GetRawText(); }

    // a JSON array of arrays as its rows, each value its text or null; anything else as none
    static List<string[]> Rows(JsonElement o, string name)
    {
        var got = new List<string[]>();
        JsonElement v;
        if (o.TryGetProperty(name, out v) && v.ValueKind == JsonValueKind.Array)
            foreach (var r in v.EnumerateArray())
                if (r.ValueKind == JsonValueKind.Array) got.Add(r.EnumerateArray().Select(e => e.ValueKind == JsonValueKind.Null ? null : Said(e)).ToArray());
        return got;
    }

    static object Fetch(object x, string root)
    {
        string url = "", held = "";
        // nothing answered quotes the credential: where a reply does, it says the reference the store holds
        var opened = new string[0];
        Func<string, object> not = why => new object[] { "0", why, url };
        try
        {
            using (var doc = JsonDocument.Parse(Text(Arest.At(x, 0))))
            {
                var req = doc.RootElement;
                if (req.ValueKind != JsonValueKind.Object) return not("not sent: the request is not a JSON object");
                Func<string, string> member = n => { JsonElement v; return req.TryGetProperty(n, out v) && v.ValueKind != JsonValueKind.Null ? Said(v) : null; };
                var address = member("address") ?? "null";
                var query = string.Join("&", Rows(req, "params").Where(p => p.Length > 1 && p[1] != null).Select(p => Formed(p[0]) + "=" + Formed(p[1])));
                url = address + (query == "" ? "" : (address.Contains('?') ? "&" : "?") + query);
                var headers = Rows(req, "headers").Select(h => new[] { h[0], h.Length > 1 && h[1] != null ? h[1] : "" }).ToList();
                var cred = Arest.Seq(Arest.At(x, 1)).Select(Text).ToArray();
                if (cred.Length >= 3 && Present(cred[2]) && cred[2] != "#")
                {
                    string key = MasterKey(root), plain;
                    if (!Present(key)) return not("not sent: this host holds no " + KEY + " to open the connection's Secret Reference");
                    try { plain = Text(Decrypt(new object[] { key, cred[2] })); }
                    catch (Exception) { return not("not sent: the connection's Secret Reference does not open under this host's " + KEY); }
                    var secret = plain;
                    if (cred[1] == "base64") plain = Convert.ToBase64String(Encoding.UTF8.GetBytes(plain));
                    else if (Present(cred[1]) && cred[1] != "#") return not("not sent: the credential encoding the connection declares, " + cred[1] + ", is not one written");
                    var named = headers.Where(h => h[0].Equals(cred[0], StringComparison.OrdinalIgnoreCase)).ToList();
                    foreach (var h in named) h[1] = h[1] == "" ? plain : h[1] + " " + plain;
                    if (named.Count == 0) headers.Add(new[] { cred[0], plain });
                    held = cred[2];
                    opened = new[] { plain, secret };
                }
                var body = member("body");
                var typed = headers.Any(h => h[0].Equals("Content-Type", StringComparison.OrdinalIgnoreCase));
                if (Present(body) && !typed) headers.Add(new[] { "Content-Type", "text/plain;charset=UTF-8" });
                // what refuses a header may quote its value, which may be the credential
                if (headers.Any(h => h[1].Any(c => c < 32 && c != 9 || c == 127))) return not("not sent: invalid HTTP request");
                using (var message = new HttpRequestMessage(new HttpMethod(member("method") ?? "GET"), new Uri(url)))
                {
                    if (Present(body)) message.Content = new ByteArrayContent(Encoding.UTF8.GetBytes(body));
                    // a header said twice keeps its last value; one that describes the body goes with the body
                    foreach (var h in headers.GroupBy(h => h[0], StringComparer.OrdinalIgnoreCase).Select(g => g.Last()))
                    {
                        if (message.Headers.TryAddWithoutValidation(h[0], h[1])) continue;
                        if (message.Content == null) message.Content = new ByteArrayContent(new byte[0]);
                        if (!message.Content.Headers.TryAddWithoutValidation(h[0], h[1])) return not("not sent: invalid HTTP request");
                    }
                    var given = Arest.Seq(x);
                    if (given.Length > 2) System.Threading.Thread.Sleep(int.Parse(Text(given[2]), CultureInfo.InvariantCulture));
                    using (var reply = HTTP.Send(message))
                    using (var text = new StreamReader(reply.Content.ReadAsStream(), new UTF8Encoding(false)))
                        return new object[] { ((int)reply.StatusCode).ToString(CultureInfo.InvariantCulture),
                            opened.Where(Present).Aggregate(text.ReadToEnd(), (said, o) => said.Replace(o, held)), url };
                }
            }
        }
        catch (JsonException) { return not("not sent: the request is not JSON"); }
        catch (Exception e) when (e is FormatException || e is ArgumentException || e is InvalidOperationException) { return not("not sent: invalid HTTP request"); }
        catch (HttpRequestException e) when (e.HttpRequestError is HttpRequestError.NameResolutionError or HttpRequestError.ConnectionError or HttpRequestError.SecureConnectionError)
        {
            return not("not reached: " + e.Message);
        }
        catch (Exception e) { return not(e.GetType().Name + ": " + e.Message); }
    }

    static object Decrypt(object x)
    {
        var all = Convert.FromBase64String(Text(Arest.At(x, 1)));
        if (all.Length < 28) throw new Exception("crypt:decrypt on a ciphertext shorter than its iv and tag");
        var plain = new byte[all.Length - 28];
        try
        {
            using (var g = new AesGcm(Sha256(Encoding.UTF8.GetBytes(Text(Arest.At(x, 0)))), 16))
                g.Decrypt(all.AsSpan(0, 12), all.AsSpan(28), all.AsSpan(12, 16), plain);
        }
        catch (Exception e) { throw new Exception("crypt:decrypt: " + e.Message); }
        return Encoding.UTF8.GetString(plain);
    }

    static object GenKey(object x)
    {
        var p = Text(x);
        if (Present(Environment.GetEnvironmentVariable(KEY))) throw new Exception("crypt:genkey refuses: " + KEY + " is already set in the environment");
        var had = File.Exists(p) ? File.ReadAllText(p) : "";
        if (Regex.IsMatch(had, "^\\s*" + KEY + "\\s*=", RegexOptions.Multiline)) throw new Exception("crypt:genkey refuses: " + KEY + " is already in " + p);
        var key = Convert.ToBase64String(RandomNumberGenerator.GetBytes(32));
        File.AppendAllText(p, (had == "" || had.EndsWith("\n") ? "" : "\n") + KEY + "=" + key + "\n", new UTF8Encoding(false));
        return Hex(Sha256(Encoding.UTF8.GetBytes(key))).Substring(0, 12);
    }

    // ---- sqlite --------------------------------------------------------------------------------------------

    // the store's identity: its header's file change counter (bytes 24 to 27), which every commit of a rollback-journal
    // store moves, whoever commits; -1 where there is no file yet; in WAL mode, where no commit moves it, a value that
    // never repeats (compile:mark_commits)
    static long unique;
    static FileStream HeaderOpen(string p) => File.Exists(p) ? new FileStream(p, FileMode.Open, FileAccess.Read, FileShare.ReadWrite | FileShare.Delete, 1) : null;
    static string Commits(string p) { using (var f = HeaderOpen(p)) return Identity(f); }
    static string Identity(FileStream f)
    {
        if (f == null) return "-1";
        var h = new byte[100];
        f.Seek(0, SeekOrigin.Begin);
        int n = 0, r;
        while (n < 100 && (r = f.Read(h, n, 100 - n)) > 0) n += r;
        if (n < 100) return "-1";
        if (h[18] == 2 || h[19] == 2) return "wal:" + DateTime.UtcNow.Ticks + ":" + System.Threading.Interlocked.Increment(ref unique);
        return (((long)h[24] << 24) | ((long)h[25] << 16) | ((long)h[26] << 8) | h[27]).ToString(CultureInfo.InvariantCulture);
    }

    static sqlite3 Open(string p, bool readOnly)
    {
        sqlite3 db;
        int flags = readOnly ? raw.SQLITE_OPEN_READONLY : raw.SQLITE_OPEN_READWRITE | raw.SQLITE_OPEN_CREATE;
        int rc = raw.sqlite3_open_v2(p, out db, flags, null);
        if (rc != raw.SQLITE_OK) { var m = raw.sqlite3_errmsg(db).utf8_to_string(); raw.sqlite3_close_v2(db); throw new Exception("sqlite: cannot open " + p + ": " + m); }
        // another process can be writing to the same store: a statement waits that long for it, on every host alike
        raw.sqlite3_busy_timeout(db, 30000);
        return db;
    }

    static void Check(sqlite3 db, int rc)
    {
        if (rc != raw.SQLITE_OK && rc != raw.SQLITE_ROW && rc != raw.SQLITE_DONE) throw new Exception(raw.sqlite3_errmsg(db).utf8_to_string());
    }

    static void Exec(sqlite3 db, string sql) { Check(db, raw.sqlite3_exec(db, sql)); }

    // one write call, one transaction
    static T Write<T>(string p, Func<sqlite3, T> work)
    {
        var db = Open(p, false);
        try
        {
            Exec(db, "begin");
            try { var o = work(db); Exec(db, "commit"); return o; }
            catch { try { Exec(db, "rollback"); } catch { } throw; }
        }
        finally { raw.sqlite3_close_v2(db); }
    }

    // SQLite's own text for a real (%!.15g): an exponent where it is below -4, or where the digits run out before the point
    static string RealText(double v)
    {
        if (double.IsNaN(v)) return "NaN";
        if (double.IsInfinity(v)) return v > 0 ? "Inf" : "-Inf";
        var s = Digits15(v);
        int e = s.IndexOf('e');
        if (e >= 0)
        {
            var m = s.Substring(0, e); var ex = s.Substring(e + 1);
            if (m.IndexOf('.') >= 0) { m = m.TrimEnd('0'); if (m.EndsWith(".")) m += "0"; } else m += ".0";
            var sign = ex[0] == '-' ? "-" : "+";
            return m + "e" + sign + ex.TrimStart('+', '-').PadLeft(2, '0');
        }
        if (s.IndexOf('.') >= 0) { s = s.TrimEnd('0'); if (s.EndsWith(".")) s += "0"; } else s += ".0";
        return s;
    }

    // the same with its zeros at the end
    static string Digits15(double v)
    {
        if (v == 0) return "0.00000000000000";
        var r = v.ToString("E14", CultureInfo.InvariantCulture);   // d.ddddddddddddddE+xxx
        int ei = r.IndexOf('E');
        int exp = int.Parse(r.Substring(ei + 1), CultureInfo.InvariantCulture);
        bool neg = r[0] == '-';
        var digits = r.Substring(neg ? 1 : 0, ei - (neg ? 1 : 0)).Replace(".", "");
        string body;
        if (exp < -4 || exp >= 15) body = digits[0] + "." + digits.Substring(1) + "e" + (exp < 0 ? "-" : "+") + Math.Abs(exp);
        else if (exp >= 0) body = digits.Substring(0, exp + 1) + (exp + 1 < 15 ? "." + digits.Substring(exp + 1) : "");
        else body = "0." + new string('0', -exp - 1) + digits;
        return (neg ? "-" : "") + body;
    }

    static void Bind(sqlite3 db, sqlite3_stmt st, object[] ps, bool hashIsNull)
    {
        for (int i = 0; i < ps.Length; i++)
        {
            var v = ps[i];
            if (v is object[]) throw new Exception("a sequence where a value belongs");
            int rc;
            if (hashIsNull && "#".Equals(v as string)) rc = raw.sqlite3_bind_null(st, i + 1);
            else if (v is long n) rc = raw.sqlite3_bind_int64(st, i + 1, n);
            else rc = raw.sqlite3_bind_text(st, i + 1, Arest.Show(v));
            Check(db, rc);
        }
    }

    static sqlite3_stmt Prepare(sqlite3 db, string sql)
    {
        sqlite3_stmt st = null;
        int rc = raw.sqlite3_prepare_v2(db, sql, out st);
        if (rc != raw.SQLITE_OK) throw new Exception(raw.sqlite3_errmsg(db).utf8_to_string());
        return st;
    }

    static string Cell(sqlite3_stmt st, int i)
    {
        switch (raw.sqlite3_column_type(st, i))
        {
            case raw.SQLITE_NULL: return "#";
            case raw.SQLITE_INTEGER: return raw.sqlite3_column_int64(st, i).ToString(CultureInfo.InvariantCulture);
            case raw.SQLITE_FLOAT: return RealText(raw.sqlite3_column_double(st, i));
            case raw.SQLITE_BLOB: return Encoding.UTF8.GetString(raw.sqlite3_column_blob(st, i));
            default: return raw.sqlite3_column_text(st, i).utf8_to_string();
        }
    }

    // a statement's rows, each value the text SQLite gives it and NULL as #. On a kept read connection the statement is
    // prepared once and kept, as bun:sqlite's db.query keeps it: preparing lambda's deep view chains again for every read
    // is most of a read's cost.
    static object[] Query(sqlite3 db, string sql, object[] ps, bool hashIsNull, Dictionary<string, sqlite3_stmt> cache = null)
    {
        sqlite3_stmt st = null;
        bool kept = cache != null && cache.TryGetValue(sql, out st);
        if (kept) { raw.sqlite3_reset(st); raw.sqlite3_clear_bindings(st); }
        else { st = Prepare(db, sql); if (cache != null) { cache[sql] = st; kept = true; } }
        try
        {
            Bind(db, st, ps, hashIsNull);
            var rows = new List<object>();
            int n = raw.sqlite3_column_count(st);
            while (true)
            {
                int rc = raw.sqlite3_step(st);
                if (rc == raw.SQLITE_DONE) break;
                if (rc != raw.SQLITE_ROW) throw new Exception(raw.sqlite3_errmsg(db).utf8_to_string());
                var r = new object[n];
                for (int i = 0; i < n; i++) r[i] = Cell(st, i);
                rows.Add(r);
            }
            return rows.ToArray();
        }
        finally { if (kept) raw.sqlite3_reset(st); else raw.sqlite3_finalize(st); }
    }

    // run one statement to its end, rows discarded
    static void Step(sqlite3 db, string sql, object[] ps, bool hashIsNull)
    {
        var st = Prepare(db, sql);
        try
        {
            Bind(db, st, ps, hashIsNull);
            int rc;
            while ((rc = raw.sqlite3_step(st)) == raw.SQLITE_ROW) { }
            if (rc != raw.SQLITE_DONE) throw new Exception(raw.sqlite3_errmsg(db).utf8_to_string());
        }
        finally { raw.sqlite3_finalize(st); }
    }

    static object Scalar(sqlite3 db, string sql)
    {
        var st = Prepare(db, sql);
        try
        {
            if (raw.sqlite3_step(st) != raw.SQLITE_ROW) throw new Exception("sqlite: no row from " + sql);
            return raw.sqlite3_column_int64(st, 0);
        }
        finally { raw.sqlite3_finalize(st); }
    }

    // path-and-sql-and-rows -> number: one prepared statement per row, # bound as NULL, the count of rows run
    static object Run(object x)
    {
        var p = Text(Arest.At(x, 0)); var sql = Text(Arest.At(x, 1)); var rows = Arest.Seq(Arest.At(x, 2));
        return Write<object>(p, db =>
        {
            var st = Prepare(db, sql);
            try
            {
                long n = 0;
                foreach (var r in rows)
                {
                    try
                    {
                        raw.sqlite3_reset(st);
                        raw.sqlite3_clear_bindings(st);
                        Bind(db, st, Arest.Seq(r), true);
                        int rc;
                        while ((rc = raw.sqlite3_step(st)) == raw.SQLITE_ROW) { }
                        if (rc != raw.SQLITE_DONE) throw new Exception(raw.sqlite3_errmsg(db).utf8_to_string());
                    }
                    catch (Exception e) { throw new Exception(e.Message + " -- row " + (n + 1) + " of " + rows.Length); }
                    n++;
                }
                return n;
            }
            finally { raw.sqlite3_finalize(st); }
        });
    }

    static long Changes(sqlite3 db) { return raw.sqlite3_total_changes(db); }

    // ask with p's writer held from before it reads until its program ends, so no other process changes in between
    // what it judges; released where it runs no program
    static sqlite3 HELD;
    static string HELD_PATH;
    public static object Reserve(string p, Func<object> ask)
    {
        var db = Open(p, false);
        try
        {
            Exec(db, "begin immediate");
            HELD = db; HELD_PATH = p;
            try { return ask(); }
            finally { if (HELD != null) { HELD = null; Exec(db, "rollback"); } }
        }
        finally { raw.sqlite3_close_v2(db); }
    }

    // path-and-steps -> program-answer: the steps in order between one begin and one commit: exec, put, rows, fix,
    // refuse and deny, each optionally guarded by a select
    static object Program_(object x)
    {
        var p = Text(Arest.At(x, 0)); var steps = Arest.Seq(Arest.At(x, 1));
        var held = HELD != null && HELD_PATH == p;
        var db = held ? HELD : Open(p, false);
        try
        {
            if (held) HELD = null; else Exec(db, "begin");
            try
            {
                var o = RunSteps(db, steps);
                Exec(db, "committed".Equals(o[0] as string) ? "commit" : "rollback");
                return o;
            }
            catch { try { Exec(db, "rollback"); } catch { } throw; }
        }
        finally { if (!held) raw.sqlite3_close_v2(db); }
    }

    static object[] RunSteps(sqlite3 db, object[] steps)
    {
        var answers = new List<object>(); var denied = new List<object>();
        long n = 0;
        foreach (var step in steps)
        {
            n++;
            var s = Arest.Seq(step);
            var kind = Text(s[0]); var sql = Text(s[1]);
            var ps = s.Length > 2 ? Arest.Seq(s[2]) : new object[0];
            var guard = s.Length > 3 && kind != "fix" ? Text(s[3]) : "";
            try
            {
                if (guard != "" && Query(db, guard, new object[0], true).Length == 0) { answers.Add(new object[0]); continue; }
                if (kind == "exec" || kind == "put")
                {
                    var was = Changes(db);
                    // a put stores its values as they are, # among them
                    if (ps.Length > 0) Step(db, sql, ps, kind == "exec"); else Exec(db, sql);
                    answers.Add(Changes(db) - was);
                }
                else if (kind == "rows") answers.Add(Query(db, sql, ps, true));
                else if (kind == "fix")
                {
                    var was = Changes(db);
                    for (long before = -1; before != Changes(db);) { before = Changes(db); Step(db, sql, ps, true); }
                    answers.Add(Changes(db) - was);
                }
                else if (kind == "refuse")
                {
                    var rows = Query(db, sql, ps, true);
                    if (rows.Length > 0) return new object[] { "refused", n, rows };
                    answers.Add(rows);
                }
                else if (kind == "deny")
                {
                    var rows = Query(db, sql, ps, true);
                    answers.Add(rows);
                    if (rows.Length > 0) denied.Add(new object[] { n, rows });
                }
                else throw new Exception("no step of kind " + kind);
            }
            catch (Exception e)
            {
                throw new Exception("sqlite:program, step " + n + " (" + kind + "): " + e.Message + " -- " + (sql.Length > 300 ? sql.Substring(0, 300) : sql));
            }
        }
        if (denied.Count > 0) return new object[] { "denied", denied.ToArray() };
        return new object[] { "committed", answers.ToArray() };
    }

    // PRAGMA data_version moves when ANOTHER connection commits, so it is asked on a connection kept read-only,
    // one per path, closed before its file is removed or renamed; sqlite:query reads on it too
    static readonly Dictionary<string, sqlite3> WATCHED = new Dictionary<string, sqlite3>(StringComparer.Ordinal);
    static readonly Dictionary<string, Dictionary<string, sqlite3_stmt>> CACHE = new Dictionary<string, Dictionary<string, sqlite3_stmt>>(StringComparer.Ordinal);

    static sqlite3 Watched(string p)
    {
        sqlite3 db;
        if (!WATCHED.TryGetValue(p, out db)) { db = Open(p, true); WATCHED[p] = db; CACHE[p] = new Dictionary<string, sqlite3_stmt>(StringComparer.Ordinal); }
        return db;
    }

    static void Unwatch(string p)
    {
        sqlite3 db;
        if (WATCHED.TryGetValue(p, out db))
        {
            WATCHED.Remove(p);
            Dictionary<string, sqlite3_stmt> kept;
            if (CACHE.TryGetValue(p, out kept)) { foreach (var st in kept.Values) raw.sqlite3_finalize(st); CACHE.Remove(p); }
            try { raw.sqlite3_close_v2(db); } catch { }
        }
    }
}
