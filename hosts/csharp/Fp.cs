using System.Text;

/// AREST's evaluator in C# (Backus 1978, sections 11, 13 and 14). The shared file is calls of the functions A, N, K, S, PHI
/// and DEF below, so it runs here as it stands. An atom is a string or a long, truth is the atoms "T" and "F", a sequence is
/// an object[], or a Seq where it grows or is taken apart, and a store of cells is a Cells. Code makes a definition a method
/// of the machine.
public static partial class Fp
{
    /* ---- the shared file ---- */

    public static readonly Dictionary<string, object> Defs = [];
    public static readonly object[] Nil = [];
    static object A(string s) => s;
    static object N(long n) => n;
    static object S(params object[] v) => v;
    static object PHI() => Nil;
    static object K(object x) => new object[] { "CONST", x };
    static void DEF(string name, object x) => Defs[name] = x;
    static void Each(Action f) => f();
    static partial void Definitions();
    public static void Load() => Definitions();

    /// The same calls, read from a text at i: what an app is compiled to is there only once the program runs.
    public static object Read(string t, ref int i)
    {
        var f = t[i++];
        if (f == 'P') { i += 4; return PHI(); }
        i++;
        object r;
        if (f == 'A')
        {
            var b = new StringBuilder();
            for (i++; t[i] != '"'; i++) b.Append(t[i] != '\\' ? t[i] : t[++i] switch { 'n' => '\n', 'r' => '\r', 't' => '\t', var c => c });
            i++;
            r = A(b.ToString());
        }
        else if (f == 'N') { var a = i; while (char.IsAsciiDigit(t[i])) i++; r = N(long.Parse(t.AsSpan(a, i - a))); }
        else if (f == 'K') r = K(Read(t, ref i));
        else if (f == 'S') { var v = new List<object>(); while (t[i] != ')') { v.Add(Read(t, ref i)); if (t[i] == ',') i++; } r = S(v.ToArray()); }
        else throw new FormatException("no object");
        i++;
        return r;
    }

    /* ---- sequences ---- */

    /// n members of b from o on, b being filled up to used[0]; or h before t.
    public sealed class Seq
    {
        public object[]? b; public int o, n; public int[]? used; public object? h, t;
        public Seq(object[] b, int o, int n, int[] used) { this.b = b; this.o = o; this.n = n; this.used = used; }
        public Seq(object h, object t, int n) { this.h = h; this.t = t; this.n = n; }
        public Seq Flat()
        {
            if (b == null)
            {
                var c = new object[n];
                var i = 0;
                object x = this;
                while (x is Seq s && s.b == null) { c[i++] = s.h!; x = s.t!; }
                for (int j = 0, m = Len(x); j < m; j++) c[i++] = Sel(x, j);
                b = c; used = [n]; h = t = null;
            }
            return this;
        }
    }
    public static object[] Items(object x)
    {
        if (x is object[] a) return a;
        var s = ((Seq)x).Flat();
        return s.o == 0 && s.n == s.b!.Length ? s.b : s.b![s.o..(s.o + s.n)];
    }
    static bool IsSeq(object x) => x is object[] or Seq;
    public static object Sel(object x, int i)
    {
        if (x is object[] a) return a[i];
        var s = (Seq)x;
        if (s.b == null) { if (i == 0) return s.h!; s.Flat(); }
        return s.b![s.o + i];
    }
    static int Len(object x) => x is object[] a ? a.Length : ((Seq)x).n;
    public static long Length(object x) => Len(x);
    public static bool Empty(object x) => Len(x) == 0;
    public static bool Atom(object x) => !IsSeq(x) || Len(x) == 0;
    public static object At(object none, object x, long i) => i < Len(x) ? Sel(x, (int)i) : none;
    public static object Tl(object x)
    {
        if (x is object[] a) return a.Length <= 8 ? a[1..] : new Seq(a, 1, a.Length - 1, [a.Length]);
        var s = (Seq)x;
        return s.b == null ? s.t! : new Seq(s.b, s.o + 1, s.n - 1, s.used!);
    }
    public static object Apndl(object y, object x)
    {
        var n = Len(x);
        if (n > 8) return new Seq(y, x, n + 1);
        var r = new object[n + 1];
        r[0] = y;
        for (var i = 0; i < n; i++) r[i + 1] = Sel(x, i);
        return r;
    }
    public static object Apndr(object x, object y) => Cat(x, new object[] { y });
    public static object Cat(object x, object y)
    {
        int n = Len(x), m = Len(y);
        if (m == 0) return x;
        if (n == 0) return y;
        if (n + m <= 8)
        {
            var r = new object[n + m];
            for (var i = 0; i < n; i++) r[i] = Sel(x, i);
            for (var i = 0; i < m; i++) r[n + i] = Sel(y, i);
            return r;
        }
        var s = x is Seq q ? q.Flat() : new Seq((object[])x, 0, n, [n]);
        var b = s.b!;
        var o = s.o;
        var used = s.used!;
        if (o + n != used[0] || used[0] + m > b.Length)
        {
            b = new object[Math.Max(n + m, n * 2)];
            Array.Copy(s.b!, o, b, 0, n);
            o = 0; used = [n];
        }
        for (var i = 0; i < m; i++) b[o + n + i] = Sel(y, i);
        used[0] = o + n + m;
        return new Seq(b, o, n + m, used);
    }
    public static object Extract(object x, long i, long j)
    {
        int n = Len(x), k = (int)Math.Min(j, n);
        if (i >= k) return Nil;
        if (i == 0 && k == n) return x;
        if (x is object[] a) return a[(int)i..k];
        var s = ((Seq)x).Flat();
        return new Seq(s.b!, s.o + (int)i, k - (int)i, s.used!);
    }
    public static object Set(object x, long i, object y)
    {
        if (i >= Len(x)) return x;
        var b = (object[])Items(x).Clone();
        b[(int)i] = y;
        return b;
    }
    public static object Reverse(object x)
    {
        var b = (object[])Items(x).Clone();
        Array.Reverse(b);
        return b;
    }
    public static bool Eq(object x, object y)
    {
        if (ReferenceEquals(x, y)) return true;
        if (!IsSeq(x)) return x.Equals(y);
        if (!IsSeq(y) || Len(x) != Len(y)) return false;
        for (var i = 0; i < Len(x); i++) if (!Eq(Sel(x, i), Sel(y, i))) return false;
        return true;
    }
    public static bool Is(object x) => "T".Equals(x);
    public static object Truth(bool b) => b ? "T" : "F";

    /* ---- stores of cells: the newest has the map, and each before it says how it differs ---- */

    /// The cells in the order they came in. One that is taken away leaves its place empty.
    public sealed class Map
    {
        public readonly Dictionary<object, int> places = [];
        public readonly List<(object k, object? x)> cells = [];
        public object? Get(object k) => places.TryGetValue(k, out var i) ? cells[i].x : null;
        public object? Put(object k, object? x)
        {
            if (places.TryGetValue(k, out var i))
            {
                var was = cells[i].x;
                if (x == null) { places.Remove(k); if (i == cells.Count - 1) cells.RemoveAt(i); else cells[i] = (k, null); }
                else cells[i] = (k, x);
                return was;
            }
            if (x != null) { places[k] = cells.Count; cells.Add((k, x)); }
            return null;
        }
        public IEnumerable<(object k, object x)> All => cells.Where(c => c.x != null).Select(c => (c.k, c.x!));
    }
    public sealed class Cells(Map m)
    {
        public Map? m = m; public object? k, x; public Cells? next;
        public Map Root()
        {
            if (this.m != null) return this.m;
            var chain = new Stack<Cells>();
            var s = this;
            for (; s.m == null; s = s.next!) chain.Push(s);
            var m = s.m;
            foreach (var p in chain)
            {
                var now = m.Put(p.k!, p.x);
                s.k = p.k; s.x = now; s.next = p; s.m = null;
                p.m = m; p.next = null; p.k = p.x = null; s = p;
            }
            return m;
        }
    }
    public static object None(object _) => new Cells(new Map());
    public static object Fetch(object none, object s, object k) => ((Cells)s).Root().Get(k) ?? none;
    public static bool Has(object s, object k) => ((Cells)s).Root().places.ContainsKey(k);
    public static object Store(object o, object k, object x)
    {
        var s = (Cells)o;
        var m = s.Root();
        if (m.places.Count == 0) { m = new Map(); m.Put(k, x); return new Cells(m); }
        var r = new Cells(m);
        s.k = k; s.x = m.Put(k, x); s.next = r; s.m = null;
        return r;
    }
    public static object Remove(object s, object k)
    {
        var m = new Map();
        foreach (var (i, x) in ((Cells)s).Root().All) if (!i.Equals(k)) m.Put(i, x);
        return new Cells(m);
    }
    public static object Values(object s) => ((Cells)s).Root().All.Select(c => c.x).ToArray();

    /* ---- texts: their characters are those of Unicode ---- */

    static bool Wide(string s) { foreach (var c in s) if (char.IsSurrogate(c)) return true; return false; }
    public static long Size(object x) { var s = (string)x; return Wide(s) ? s.EnumerateRunes().Count() : s.Length; }
    public static object Codes(object x)
    {
        var s = (string)x;
        if (Wide(s)) return s.EnumerateRunes().Select(r => (object)(long)r.Value).ToArray();
        var v = new object[s.Length];
        for (var i = 0; i < v.Length; i++) v[i] = (long)s[i];
        return v;
    }
    public static object OfCodes(object x)
    {
        var b = new StringBuilder();
        for (int i = 0, n = Len(x); i < n; i++) { var c = (long)Sel(x, i); if (c < 0x10000) b.Append((char)c); else b.Append(char.ConvertFromUtf32((int)c)); }
        return b.ToString();
    }
    public static object Sub(object x, long i, long j)
    {
        var s = (string)x;
        if (Wide(s)) return string.Concat(s.EnumerateRunes().Skip((int)i).Take((int)Math.Max(0, j - i)).Select(r => r.ToString()));
        j = Math.Min(j, s.Length);
        return i >= j ? "" : s[(int)i..(int)j];
    }
    public static object Split(object x, object sep) => Array.ConvertAll(((string)x).Split((string)sep), s => (object)s);
    public static object Implode(object sep, object x)
    {
        var b = new StringBuilder();
        for (int i = 0, n = Len(x); i < n; i++) { if (i > 0) b.Append((string)sep); b.Append(Sel(x, i)); }
        return b.ToString();
    }
    public static object Bytes(object x) => Array.ConvertAll(Encoding.UTF8.GetBytes((string)x), b => (object)(long)b);
    static readonly UTF8Encoding strict = new(false, true);
    public static object OfBytes(object x)
    {
        try { return strict.GetString(Array.ConvertAll(Items(x), b => (byte)(long)b)); } catch (DecoderFallbackException) { return ""; }
    }
    /// The order of numbers, and of texts by their characters.
    public static bool Less(object x, object y)
    {
        if (x is long m) return m < (long)y;
        string a = (string)x, b = (string)y;
        for (var i = 0; i < a.Length && i < b.Length; i++)
        {
            char c = a[i], d = b[i];
            if (c != d) return char.IsSurrogate(c) == char.IsSurrogate(d) ? c < d : char.IsSurrogate(d);
        }
        return a.Length < b.Length;
    }
    public static bool AtMost(object x, object y) => !Less(y, x);

    /* ---- numbers ---- */

    public static long Num(object x) => (long)x;
    static readonly object[] small = Array.ConvertAll(new object[1024], _ => _);
    public static object Box(long n) => n is >= 0 and < 1024 ? small[n] ??= n : n;
    public static long Add(long a, long b) => a + b;
    public static long Times(long a, long b) => a * b;
    public static long Monus(long a, long b) => a > b ? a - b : 0;
    public static long Over(long a, long b) => b == 0 ? 0 : a / b;
    public static long Mod(long a, long b) => b == 0 ? a : a % b;
    public static bool Lt(long a, long b) => a < b;
    public static bool Le(long a, long b) => a <= b;
    public static bool Same(long a, long b) => a == b;
    public static bool Not(bool a) => !a;

    /* ---- application ---- */

    /// What a host registers, or a definition: a function of a number of arguments.
    public static readonly Dictionary<string, (int takes, Func<object[], object> f)> Registered = [];
    public static object Call(string name, object[] v) => Registered[name].f(v);

    /// f:x, for a function that is an object: a definition or a primitive by its name, a selector, or one that waits for the
    /// rest of its arguments.
    public static object Apply(object f, object x)
    {
        if (f is string s) { var v = Items(x); return Code.Function(s, v.Length)(v); }
        if (f is long n) return Sel(x, (int)n - 1);
        var o = Items(f);
        if (!"pap".Equals(o[0])) throw new InvalidOperationException("no function: " + Show(f));
        object[] all = [.. o[2..], .. Items(x)];
        return Code.Function((string)o[1], all.Length)(all);
    }
    public static string Show(object x) => x is long ? $"N({x})" : IsSeq(x) ? $"S({string.Join(',', Items(x).Select(Show))})" : $"A(\"{x}\")";
}
