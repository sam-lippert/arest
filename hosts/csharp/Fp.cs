using System.Text;

/// AREST's evaluator in C# (Backus 1978, sections 11, 13 and 14). The shared file is calls of the functions A, N, K, S, PHI
/// and DEF below, so it runs here as it stands. An atom is a string, or a long where it is a numeral; truth is the atoms "T"
/// and "F"; a sequence is an object[], or a Seq where it grows or is taken apart; a store of cells is a Cells.
static partial class Fp
{
    /* ---- the shared file ---- */

    static readonly Dictionary<string, object> defs = [];
    public static readonly object[] Nil = [];
    static object A(string s) => s;
    static object N(long n) => n;
    static object S(params object[] v) => v;
    static object PHI() => Nil;
    static object K(object x) => new object[] { "CONST", x };
    static void DEF(string name, object x) => defs[name] = x;
    static void Each(Action f) => f();
    static partial void Definitions();
    public static void Load() => Definitions();

    /// The object that the same calls give in a text: what an app is compiled to is there only once the program runs.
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
    sealed class Seq
    {
        public object[]? b; public int o, n; public int[]? used; public object? h, t;
        public Seq(object[] b, int o, int n, int[] used) { this.b = b; this.o = o; this.n = n; this.used = used; }
        public Seq(object h, object t, int n) { this.h = h; this.t = t; this.n = n; }
    }
    static Seq Flat(object x)
    {
        if (x is object[] a) return new Seq(a, 0, a.Length, [a.Length]);
        if (x is Cells c) return Flat(c.Root().All.Select(e => (object)new object[] { "CELL", e.k, e.x }).ToArray());
        var s = (Seq)x;
        if (s.b == null)
        {
            var b = new object[s.n];
            var i = 0;
            for (; x is Seq q && q.b == null; x = q.t!) b[i++] = q.h!;
            foreach (var y in Items(x)) b[i++] = y;
            s.b = b; s.used = [s.n]; s.h = s.t = null;
        }
        return s;
    }
    public static object[] Items(object x)
    {
        if (x is object[] a) return a;
        var s = Flat(x);
        return s.o == 0 && s.n == s.b!.Length ? s.b : s.b![s.o..(s.o + s.n)];
    }
    static bool IsSeq(object x) => x is object[] or Seq or Cells;
    static int Len(object x) => x is object[] a ? a.Length : x is Seq s ? s.n : Root(x).places.Count;
    static object At(object none, object x, long i)
    {
        if (x is object[] a) return i < a.Length ? a[i] : none;
        if (i == 0 && x is Seq { b: null } l) return l.h!;
        var s = Flat(x);
        return i < s.n ? s.b![s.o + i] : none;
    }
    public static object Part(object x, int i) => At(Nil, x, i);
    static object Tl(object x)
    {
        if (x is object[] a && a.Length <= 8) return a[1..];
        if (x is Seq { b: null } l) return l.t!;
        var s = Flat(x);
        return new Seq(s.b!, s.o + 1, s.n - 1, s.used!);
    }
    static object Apndl(object y, object x)
    {
        var n = Len(x);
        if (n > 8) return new Seq(y, x, n + 1);
        var r = new object[n + 1];
        r[0] = y;
        for (var i = 0; i < n; i++) r[i + 1] = Part(x, i);
        return r;
    }
    static object Cat(object x, object y)
    {
        int n = Len(x), m = Len(y);
        if (m == 0) return x;
        if (n == 0) return y;
        if (n + m <= 8)
        {
            var r = new object[n + m];
            for (var i = 0; i < n; i++) r[i] = Part(x, i);
            for (var i = 0; i < m; i++) r[n + i] = Part(y, i);
            return r;
        }
        var s = Flat(x);
        var b = s.b!;
        var o = s.o;
        var used = s.used!;
        if (o + n != used[0] || used[0] + m > b.Length)
        {
            b = new object[Math.Max(n + m, n * 2)];
            Array.Copy(s.b!, o, b, 0, n);
            o = 0; used = [n];
        }
        for (var i = 0; i < m; i++) b[o + n + i] = Part(y, i);
        used[0] = o + n + m;
        return new Seq(b, o, n + m, used);
    }
    static object Extract(object x, long i, long j)
    {
        var k = (int)Math.Min(j, Len(x));
        if (i >= k) return Nil;
        if (x is object[] a) return a[(int)i..k];
        var s = Flat(x);
        return new Seq(s.b!, s.o + (int)i, k - (int)i, s.used!);
    }
    static object Set(object x, long i, object y)
    {
        if (i >= Len(x)) return x;
        object[] b = [.. Items(x)];
        b[i] = y;
        return b;
    }
    static object Reverse(object x) { object[] b = [.. Items(x)]; Array.Reverse(b); return b; }
    static bool Eq(object x, object y)
    {
        if (ReferenceEquals(x, y)) return true;
        if (!IsSeq(x) || !IsSeq(y)) return !IsSeq(x) && !IsSeq(y) && (x.GetType() == y.GetType() ? x.Equals(y) : Str(x) == Str(y));
        if (Len(x) != Len(y)) return false;
        for (var i = 0; i < Len(x); i++) if (!Eq(Part(x, i), Part(y, i))) return false;
        return true;
    }

    /* ---- stores of cells: the newest has the map, and each before it says how it differs, so a change costs the same
       however many cells there are ---- */

    /// The cells in the order they came in. One that is taken away leaves its place empty.
    sealed class Map
    {
        public readonly Dictionary<object, int> places = [];
        readonly List<(object k, object? x)> cells = [];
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
    sealed class Cells(Map m)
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
    static Map Root(object s)
    {
        if (s is Cells c) return c.Root();
        var m = new Map();
        foreach (var x in Items(s)) if (!m.places.ContainsKey(Key(Part(x, 1)))) m.Put(Key(Part(x, 1)), Part(x, 2));
        return m;
    }
    static object Key(object k) => k is string { Length: > 0 and < 16 } s && s[0] <= '9' && s.All(char.IsAsciiDigit) && (s[0] != '0' || s.Length == 1) ? long.Parse(s) : k;
    static object Store(object o, object k, object x)
    {
        var m = Root(o);
        k = Key(k);
        var r = new Cells(m);
        var was = m.Put(k, x);
        if (o is Cells s) { s.k = k; s.x = was; s.next = r; s.m = null; }
        return r;
    }

    /* ---- atoms: the characters of a text are those of Unicode ---- */

    public static long Num(object x) => x is long n ? n : long.Parse((string)x);
    public static string Str(object x) => x as string ?? x.ToString()!;
    public static string Truth(bool b) => b ? "T" : "F";
    static bool Wide(string s) { foreach (var c in s) if (char.IsSurrogate(c)) return true; return false; }
    static object[] Codes(object x) => Array.ConvertAll([.. Str(x).EnumerateRunes()], r => (object)(long)r.Value);
    static object Text(object sep, object x)
    {
        var b = new StringBuilder();
        for (int i = 0, n = Len(x); i < n; i++) { if (i > 0) b.Append(sep); b.Append(Part(x, i)); }
        return b.ToString();
    }
    static object OfCodes(object x) { var b = new StringBuilder(); foreach (var c in Items(x)) b.Append(new Rune((int)Num(c)).ToString()); return b.ToString(); }
    static object Sub(object x, long i, long j)
    {
        var s = Str(x);
        if (Wide(s)) return string.Concat(s.EnumerateRunes().Skip((int)i).Take((int)Math.Max(0, j - i)).Select(r => r.ToString()));
        j = Math.Min(j, s.Length);
        return i >= j ? "" : s[(int)i..(int)j];
    }
    static bool Less(object x, object y)
    {
        string a = Str(x), b = Str(y);
        for (var i = 0; i < a.Length && i < b.Length; i++)
        {
            char c = a[i], d = b[i];
            if (c != d) return char.IsSurrogate(c) == char.IsSurrogate(d) ? c < d : char.IsSurrogate(d);
        }
        return a.Length < b.Length;
    }

    /* ---- the primitives: what is given, and the functions of its own that this host has for definitions of the file ---- */

    public delegate object F(object x);
    public static readonly Dictionary<string, F> Primitives = new()
    {
        ["id"] = x => x, ["tl"] = Tl, ["null"] = x => Truth(IsSeq(x) && Len(x) == 0), ["atom"] = x => Truth(!IsSeq(x) || Len(x) == 0),
        ["apndl"] = Two(Apndl), ["eq"] = Two((x, y) => Truth(Eq(x, y))), ["apply"] = Two(Apply),
        ["chars"] = x => Array.ConvertAll([.. Str(x).EnumerateRunes()], r => (object)r.ToString()), ["text"] = x => Text("", x),
        ["code"] = c => (long)Str(c).EnumerateRunes().First().Value, ["char"] = n => new Rune((int)Num(n)).ToString(),

        ["length"] = x => (long)Len(x), ["not"] = x => x is "T" ? "F" : "T", ["reverse"] = Reverse, ["apndr"] = Two((x, y) => Cat(x, new[] { y })), ["cat"] = Two(Cat),
        ["at"] = Three((none, x, i) => At(none, x, Num(i))), ["extract"] = Three((x, i, j) => Extract(x, Num(i), Num(j))), ["set"] = Three((x, i, y) => Set(x, Num(i), y)),
        ["+"] = Two((x, y) => Num(x) + Num(y)), ["*"] = Two((x, y) => Num(x) * Num(y)), ["monus"] = Two((x, y) => Math.Max(Num(x) - Num(y), 0)),
        ["/"] = Two((x, y) => Num(y) == 0 ? 0L : Num(x) / Num(y)), ["mod"] = Two((x, y) => Num(y) == 0 ? Num(x) : Num(x) % Num(y)), ["lt"] = Two((x, y) => Truth(Num(x) < Num(y))),
        ["size"] = x => { var s = Str(x); return Wide(s) ? s.EnumerateRunes().LongCount() : (long)s.Length; }, ["codes"] = Codes, ["ofcodes"] = OfCodes, ["implode"] = Two(Text),
        ["sub"] = Three((x, i, j) => Sub(x, Num(i), Num(j))), ["split"] = Two((x, sep) => Array.ConvertAll(Str(x).Split(Str(sep)), s => (object)s)), ["less"] = Two((x, y) => Truth(Less(x, y))),
        ["fetch"] = Three((none, s, k) => Root(s).Get(Key(k)) ?? none), ["has"] = Two((s, k) => Truth(Root(s).places.ContainsKey(Key(k)))), ["store"] = Three(Store),
        ["values"] = x => Root(x).All.Select(c => c.x).ToArray(),
    };
    public static F Two(Func<object, object, object> f) => x => f(Part(x, 0), Part(x, 1));
    static F Three(Func<object, object, object, object> f) => x => f(Part(x, 0), Part(x, 1), Part(x, 2));

    /* ---- the forms, as functions of functions ---- */

    // What a definition ends in is applied after it and not within it, so a loop of definitions needs no stack.
    static readonly object last = new();
    static F next = x => x;
    static object operand = Nil;
    static F Whole(F f) => x => { var r = f(x); while (ReferenceEquals(r, last)) r = next(operand); return r; };
    static F[] All(object[] v) => Array.ConvertAll(v, f => Rho(f));
    static readonly Dictionary<string, Func<object[], bool, F>> forms = new()
    {
        ["CONST"] = (o, _) => { var k = o[1]; return _ => k; },
        ["COMP"] = (o, end) =>
        {
            var f = o.Length > 1 ? Rho(o[1], end) : x => x;
            var gs = o.Length > 2 ? All(o[2..]) : [];
            if (gs.Length == 1) { var g = gs[0]; return x => f(g(x)); }
            return x => { for (var i = gs.Length; i-- > 0;) x = gs[i](x); return f(x); };
        },
        ["CONS"] = (o, _) =>
        {
            var fs = All(o[1..]);
            if (fs.Length == 1) { var f = fs[0]; return x => new[] { f(x) }; }
            if (fs.Length == 2) { F f = fs[0], g = fs[1]; return x => new[] { f(x), g(x) }; }
            return x => { var r = new object[fs.Length]; for (var i = 0; i < r.Length; i++) r[i] = fs[i](x); return r; };
        },
        ["COND"] = (o, end) => { F p = Rho(o[1]), f = Rho(o[2], end), g = Rho(o[3], end); return x => p(x) is "T" ? f(x) : g(x); },
        // these two are defined in the file, as `= let` and `= pap`
        ["let"] = (o, end) => { F e = Rho(o[1]), f = Rho(o[2], end); return x => f(new Seq(e(x), x, Len(x) + 1)); },
        ["pap"] = (o, _) => { var f = Rho(o[1]); var v = o[2..]; return x => f(Cat(v, x)); },
    };
    /// Each definition, made when it is first applied: as it is applied, and as what another ends in.
    static readonly Dictionary<string, (F whole, F end)> functions = [];
    /// The function that an object stands for (13.3.2), and with `end` one that may leave what it ends in to be applied.
    static F Rho(object o, bool end = false)
    {
        if (o is long n)
        {
            var i = (int)n - 1;
            return x =>
            {
                var j = i;
                for (; x is Seq { b: null } s; x = s.t!) if (j-- == 0) return s.h!;
                return Part(x, j);
            };
        }
        if (o is string name)
        {
            if (Primitives.TryGetValue(name, out var p)) return p;
            if (!functions.TryGetValue(name, out var d))
            {
                if (!defs.TryGetValue(name, out var b) && !defs.TryGetValue("= " + name, out b)) throw new InvalidOperationException("nothing is defined as " + name);
                F? f = null;
                F start = x => (f ??= Rho(b, true))(x);
                functions[name] = d = (Whole(start), x => { next = start; operand = x; return last; });
            }
            return end ? d.end : d.whole;
        }
        var v = Items(o);
        if (v[0] is string h && forms.TryGetValue(h, out var form)) return form(v, end);
        var meta = Rho(v[0], end);
        return x => meta(new[] { o, x });
    }
    public static object Apply(object f, object x) => Rho(f)(x);
}
