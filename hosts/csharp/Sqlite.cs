using System.Globalization;
using System.Runtime.InteropServices;
using System.Text;
using System.Text.RegularExpressions;

/// The database: SQLite's own library, called as it is.
public sealed unsafe partial class Sqlite
{
    const string Lib = "sqlite";
    static Sqlite() => NativeLibrary.SetDllImportResolver(typeof(Sqlite).Assembly, (name, _, _) =>
    {
        if (name != Lib) return 0;
        foreach (var n in OperatingSystem.IsWindows() ? new[] { "winsqlite3.dll", "sqlite3.dll" } : ["libsqlite3.so.0", "libsqlite3.so", "libsqlite3.dylib"])
            if (NativeLibrary.TryLoad(n, out var h)) return h;
        return 0;
    });
    [DllImport(Lib)] static extern int sqlite3_open_v2(byte[] path, out nint db, int flags, nint vfs);
    [DllImport(Lib)] static extern int sqlite3_close_v2(nint db);
    [DllImport(Lib)] static extern int sqlite3_busy_timeout(nint db, int ms);
    [DllImport(Lib)] static extern int sqlite3_prepare_v2(nint db, byte[] sql, int n, out nint st, nint tail);
    [DllImport(Lib)] static extern int sqlite3_step(nint st);
    [DllImport(Lib)] static extern int sqlite3_reset(nint st);
    [DllImport(Lib)] static extern int sqlite3_finalize(nint st);
    [DllImport(Lib)] static extern int sqlite3_bind_parameter_count(nint st);
    [DllImport(Lib)] static extern int sqlite3_column_count(nint st);
    [DllImport(Lib)] static extern int sqlite3_column_type(nint st, int c);
    [DllImport(Lib)] static extern byte* sqlite3_column_text(nint st, int c);
    [DllImport(Lib)] static extern int sqlite3_column_bytes(nint st, int c);
    [DllImport(Lib)] static extern double sqlite3_column_double(nint st, int c);
    [DllImport(Lib)] static extern nint sqlite3_errmsg(nint db);
    [DllImport(Lib)] static extern int sqlite3_bind_text(nint st, int i, byte[] s, int n, nint free);
    [DllImport(Lib)] static extern int sqlite3_bind_int64(nint st, int i, long v);
    [DllImport(Lib)] static extern int sqlite3_bind_double(nint st, int i, double v);
    [DllImport(Lib)] static extern int sqlite3_bind_null(nint st, int i);

    readonly nint db;
    readonly Dictionary<string, nint> prepared = [];
    public Sqlite(string path)
    {
        if (sqlite3_open_v2(Encoding.UTF8.GetBytes(path + "\0"), out db, 6, 0) != 0) throw new InvalidOperationException("the store cannot be opened");
        sqlite3_busy_timeout(db, 5000);
    }
    void Forget() { foreach (var s in prepared.Values) sqlite3_finalize(s); prepared.Clear(); }
    public void End() { Forget(); sqlite3_close_v2(db); }
    InvalidOperationException Error(string sql) => new($"{Marshal.PtrToStringUTF8(sqlite3_errmsg(db))} in {sql}");

    /// A number as C writes it with %.15g.
    static string Shown(double r)
    {
        if (r == 0) return "0";
        var s = r.ToString("E14", CultureInfo.InvariantCulture);
        var e = int.Parse(s[(s.IndexOf('E') + 1)..], CultureInfo.InvariantCulture);
        if (e is >= -4 and < 15) { s = r.ToString("F" + (14 - e), CultureInfo.InvariantCulture); return s.Contains('.') ? s.TrimEnd('0').TrimEnd('.') : s; }
        return s[..s.IndexOf('E')].TrimEnd('0').TrimEnd('.') + (e < 0 ? "e-" : "e+") + Math.Abs(e).ToString("00", CultureInfo.InvariantCulture);
    }
    [GeneratedRegex(@"^(?:(0|-?[1-9][0-9]{0,17})|-?[0-9]+\.[0-9]+)\z")] private static partial Regex Numeral();

    /// The rows a statement answers, every value a text; a NULL is the text of the one character 0. A numeral that reads back
    /// as it was written is stored as the number it says, so that numbers order as numbers.
    public object[] Rows(string sql, object[] args)
    {
        if (!prepared.TryGetValue(sql, out var st))
        {
            if (sqlite3_prepare_v2(db, Encoding.UTF8.GetBytes(sql + "\0"), -1, out st, 0) != 0) throw Error(sql);
            if (prepared.Count > 1000) Forget();
            prepared[sql] = st;
        }
        for (int i = 0, n = Math.Min(sqlite3_bind_parameter_count(st), args.Length); i < n; i++)
        {
            var s = (string)args[i];
            var m = s.Length is > 0 and <= 24 && (s[0] == '-' || char.IsAsciiDigit(s[0])) ? Numeral().Match(s) : Match.Empty;
            if (s == "\0") sqlite3_bind_null(st, i + 1);
            else if (m.Groups[1].Success) sqlite3_bind_int64(st, i + 1, long.Parse(s, CultureInfo.InvariantCulture));
            else if (m.Success && double.Parse(s, CultureInfo.InvariantCulture) is var r && Shown(r) == s) sqlite3_bind_double(st, i + 1, r);
            else { var b = Encoding.UTF8.GetBytes(s + "\0"); sqlite3_bind_text(st, i + 1, b, b.Length - 1, -1); }
        }
        var rows = new List<object>();
        int rc;
        while ((rc = sqlite3_step(st)) == 100)
        {
            var row = new object[sqlite3_column_count(st)];
            for (var c = 0; c < row.Length; c++)
            {
                var t = sqlite3_column_type(st, c);
                if (t == 5) row[c] = "\0";
                else if (t == 2) row[c] = Shown(sqlite3_column_double(st, c));
                else { var p = sqlite3_column_text(st, c); row[c] = Encoding.UTF8.GetString(p, sqlite3_column_bytes(st, c)); }
            }
            rows.Add(row);
        }
        var bad = rc == 101 ? null : Error(sql);
        sqlite3_reset(st);
        return bad == null ? [.. rows] : throw bad;
    }
}
