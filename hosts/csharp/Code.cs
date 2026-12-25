using System.Reflection;
using System.Reflection.Emit;

/// A definition made a method of the machine. Its forms are applied to where its arguments are, in place of what they are,
/// and what comes of that is the method: `COMP` puts one after the other, `CONS` keeps the parts apart, a selector takes its
/// part, and only what a primitive has to do is left to be done.
public sealed class Code
{
    /* ---- what stands for a value ---- */

    enum Kind { Object, Number, Truth, Constant, Sequence }
    /// A variable that holds an object, a number or a truth; a constant; or a sequence of such.
    sealed record Val(Kind Kind, LocalBuilder? Slot = null, object? K = null, Val[]? S = null, int Arg = -1);
    static Val Const(object k) => k is object[] { Length: 0 } ? Seq() : new(Kind.Constant, K: k);
    static Val Seq(params Val[] s) => new(Kind.Sequence, S: s);
    static bool IsNumber(Val v) => v.Kind == Kind.Number || v.K is long;
    static bool IsTruth(Val v) => v.Kind == Kind.Truth || v.K is "T" or "F";
    static Type TypeOf(Kind k) => k == Kind.Number ? typeof(long) : k == Kind.Truth ? typeof(bool) : typeof(object);

    static readonly Dictionary<string, MethodInfo> methods = typeof(Fp).GetMethods(BindingFlags.Public | BindingFlags.Static | BindingFlags.DeclaredOnly)
        .ToDictionary(m => m.Name);
    /// The primitives: the method each one is.
    static readonly Dictionary<string, MethodInfo> primitives = new Dictionary<string, string>
    {
        ["length"] = "Length", ["null"] = "Empty", ["atom"] = "Atom", ["tl"] = "Tl", ["reverse"] = "Reverse", ["size"] = "Size", ["codes"] = "Codes", ["ofcodes"] = "OfCodes",
        ["bytes"] = "Bytes", ["ofbytes"] = "OfBytes", ["cells"] = "None", ["values"] = "Values", ["+"] = "Add", ["*"] = "Times", ["monus"] = "Monus",
        ["/"] = "Over", ["mod"] = "Mod", ["eq"] = "Eq", ["lt"] = "Less", ["le"] = "AtMost", ["apndl"] = "Apndl", ["apndr"] = "Apndr", ["cat"] = "Cat",
        ["at"] = "At", ["extract"] = "Extract", ["set"] = "Set", ["implode"] = "Implode", ["sub"] = "Sub", ["split"] = "Split", ["fetch"] = "Fetch",
        ["has"] = "Has", ["store"] = "Store", ["remove"] = "Remove", ["apply"] = "Apply", ["not"] = "Not",
    }.ToDictionary(p => p.Key, p => methods[p.Value]);
    static int Takes(MethodInfo m) => m.GetParameters().Length;

    /* ---- the instructions, kept until what they are part of is known ---- */

    readonly string name; readonly int arity; readonly ILGenerator il;
    readonly Dictionary<string, (Label at, Val[] args)> parts = [];
    List<Action> steps = [];
    Code(string name, int arity, ILGenerator il) { this.name = name; this.arity = arity; this.il = il; }

    /// Puts a value on the stack as a kind.
    void Push(Val v, Kind kind)
    {
        switch (v.Kind)
        {
            case Kind.Constant:
                if (kind == Kind.Number) { var n = (long)v.K!; steps.Add(() => il.Emit(OpCodes.Ldc_I8, n)); }
                else if (kind == Kind.Truth) { var t = v.K is "T"; steps.Add(() => il.Emit(t ? OpCodes.Ldc_I4_1 : OpCodes.Ldc_I4_0)); }
                else if (v.K is string s) steps.Add(() => il.Emit(OpCodes.Ldstr, s));
                else
                {
                    var i = constants.Count;
                    constants.Add(v.K!);
                    steps.Add(() => { il.Emit(OpCodes.Ldsfld, kept); il.Emit(OpCodes.Ldc_I4, i); il.Emit(OpCodes.Ldelem_Ref); });
                }
                return;
            case Kind.Sequence:
                steps.Add(() => { il.Emit(OpCodes.Ldc_I4, v.S!.Length); il.Emit(OpCodes.Newarr, typeof(object)); });
                for (var i = 0; i < v.S!.Length; i++)
                {
                    var j = i;
                    steps.Add(() => { il.Emit(OpCodes.Dup); il.Emit(OpCodes.Ldc_I4, j); });
                    Push(v.S[i], Kind.Object);
                    steps.Add(() => il.Emit(OpCodes.Stelem_Ref));
                }
                return;
        }
        steps.Add(() => { if (v.Arg >= 0) il.Emit(OpCodes.Ldarg, (short)v.Arg); else il.Emit(OpCodes.Ldloc, v.Slot!); });
        var turn = (v.Kind, kind) switch
        {
            (Kind.Object, Kind.Number) => "Num", (Kind.Object, Kind.Truth) => "Is", (Kind.Number, Kind.Object) => "Box", (Kind.Truth, Kind.Object) => "Truth", _ => null,
        };
        if (turn != null) Invoke(methods[turn]);
    }
    void Invoke(MethodInfo m) => steps.Add(() => il.Emit(OpCodes.Call, m));
    void Keep(Val to) => steps.Add(() => { if (to.Arg >= 0) il.Emit(OpCodes.Starg, (short)to.Arg); else il.Emit(OpCodes.Stloc, to.Slot!); });
    /// Takes what is on the stack into a variable of its own.
    Val Hold(Kind kind) { var v = new Val(kind, il.DeclareLocal(TypeOf(kind))); Keep(v); return v; }

    /* ---- the forms ---- */

    Val Part(Val v, int i)
    {
        if (v.Kind == Kind.Sequence) return i < v.S!.Length ? v.S[i] : Seq();
        if (v.K is object[] a) return i < a.Length ? Const(a[i]) : Seq();
        if (v.Kind != Kind.Object) return Seq();
        Push(v, Kind.Object);
        steps.Add(() => il.Emit(OpCodes.Ldc_I4, i));
        Invoke(methods["Sel"]);
        return Hold(Kind.Object);
    }
    Val[] Operands(Val x, int n) => x.Kind == Kind.Sequence ? x.S! : [.. Enumerable.Range(0, n).Select(i => Part(x, i))];

    static Kind KindOf(Type t) => t == typeof(long) ? Kind.Number : t == typeof(bool) ? Kind.Truth : Kind.Object;
    Val Primitive(string o, Val[] v)
    {
        // what is known of a sequence is not left to be done
        if (v[0].Kind == Kind.Sequence) switch (o)
        {
            case "length": return Const((long)v[0].S!.Length);
            case "null": return Const(v[0].S!.Length == 0 ? "T" : "F");
            case "tl": return Seq(v[0].S![1..]);
            case "apndr": return Seq([.. v[0].S!, v[1]]);
            case "cat" when v[1].Kind == Kind.Sequence: return Seq([.. v[0].S!, .. v[1].S!]);
        }
        if (o == "apndl" && v[1].Kind == Kind.Sequence) return Seq([v[0], .. v[1].S!]);
        var m = primitives[o];
        if (v.Length == 2 && (IsNumber(v[0]) || IsNumber(v[1])) && o is "eq" or "lt" or "le" && v.Any(IsNumber)) m = methods[o == "eq" ? "Same" : o == "lt" ? "Lt" : "Le"];
        var ps = m.GetParameters();
        for (var i = 0; i < ps.Length; i++) Push(v[i], KindOf(ps[i].ParameterType));
        Invoke(m);
        return Hold(KindOf(m.ReturnType));
    }

    static Exception Wrong(string why) => new InvalidOperationException(why);
    Val Gen(object o, Val x)
    {
        if (o is long n) return Part(x, (int)n - 1);
        if (o is string s)
        {
            if (s == "id") return x;
            if (primitives.TryGetValue(s, out var p)) return Primitive(s, Takes(p) == 1 ? [x] : Operands(x, Takes(p)));
            if (Fp.Registered.TryGetValue(s, out var r))
            {
                Push(Const(s), Kind.Object);
                steps.Add(() => il.Emit(OpCodes.Castclass, typeof(string)));
                Push(Seq(r.takes == 1 ? [x] : Operands(x, r.takes)), Kind.Object);
                Invoke(methods["Call"]);
                return Hold(Kind.Object);
            }
            if (!Fp.Defs.ContainsKey(s)) throw Wrong($"nothing is defined as {s}, in {name}");
            if (x.Kind != Kind.Sequence) throw Wrong($"{s} is applied to what is not known to be a sequence, in {name}");
            if (x.S!.Length == 0) { steps.Add(() => il.Emit(OpCodes.Ldstr, s)); Invoke(typeof(Code).GetMethod("Once")!); }
            else { foreach (var a in x.S) Push(a, Kind.Object); Invoke(MethodOf(s, x.S.Length)); }
            return Hold(Kind.Object);
        }
        var f = (object[])o;
        switch (f[0])
        {
            case "CONST": return Const(f[1]);
            case "COMP": for (var i = f.Length - 1; i > 0; i--) x = Gen(f[i], x); return x;
            case "CONS": return Seq([.. f.Skip(1).Select(g => Gen(g, x))]);
            case "let": return Gen(f[2], Seq([Gen(f[1], x), .. x.S!]));
            case "COND":
                var c = Gen(f[1], x);
                if (c.Kind == Kind.Constant) return Gen(c.K is "T" ? f[2] : f[3], x);
                List<Action> whole = steps, a = [], b = [];
                steps = a; var y = Gen(f[2], x);
                steps = b; var z = Gen(f[3], x);
                var both = Joined(a, b, y, z);
                steps = whole;
                Label no = il.DefineLabel(), end = il.DefineLabel();
                Push(c, Kind.Truth);
                steps.Add(() => il.Emit(OpCodes.Brfalse, no));
                steps.AddRange(a);
                steps.Add(() => { il.Emit(OpCodes.Br, end); il.MarkLabel(no); });
                steps.AddRange(b);
                steps.Add(() => il.MarkLabel(end));
                return both;
        }
        throw Wrong("no form " + Fp.Show(o));
    }
    /// One variable for what two ways give, or one for each part where both give as many.
    Val Joined(List<Action> a, List<Action> b, Val y, Val z)
    {
        if (y.Kind == Kind.Sequence && z.Kind == Kind.Sequence && y.S!.Length == z.S!.Length) return Seq([.. y.S.Zip(z.S, (p, q) => Joined(a, b, p, q))]);
        var kind = IsTruth(y) && IsTruth(z) ? Kind.Truth : IsNumber(y) && IsNumber(z) ? Kind.Number : Kind.Object;
        steps = a; Push(y, kind); var r = Hold(kind);
        steps = b; Push(z, kind); Keep(r);
        return r;
    }

    /// What comes last. A definition there that is this one or a part of it is gone on with in place, so a loop of definitions
    /// needs no stack.
    void Last(object o, Val x)
    {
        if (o is string s && x.Kind == Kind.Sequence && Fp.Defs.ContainsKey(s) && (s == name && x.S!.Length == arity || s.StartsWith(name + "/", StringComparison.Ordinal)))
        {
            if (!parts.TryGetValue(s, out var to))
                parts[s] = to = (il.DefineLabel(), [.. x.S!.Select(_ => new Val(Kind.Object, il.DeclareLocal(typeof(object))))]);
            var moved = Enumerable.Range(0, x.S!.Length).Where(i => x.S[i] != to.args[i]).ToArray();
            foreach (var i in moved) Push(x.S[i], Kind.Object);
            foreach (var i in moved.Reverse()) Keep(to.args[i]);
            steps.Add(() => il.Emit(OpCodes.Br, to.at));
            return;
        }
        if (o is object[] f) switch (f[0])
        {
            case "COMP": for (var i = f.Length - 1; i > 1; i--) x = Gen(f[i], x); Last(f[1], x); return;
            case "let": Last(f[2], Seq([Gen(f[1], x), .. x.S!])); return;
            case "COND":
                var c = Gen(f[1], x);
                if (c.Kind == Kind.Constant) { Last(c.K is "T" ? f[2] : f[3], x); return; }
                var no = il.DefineLabel();
                Push(c, Kind.Truth);
                steps.Add(() => il.Emit(OpCodes.Brfalse, no));
                Last(f[2], x);
                steps.Add(() => il.MarkLabel(no));
                Last(f[3], x);
                return;
        }
        Push(Gen(o, x), Kind.Object);
        steps.Add(() => il.Emit(OpCodes.Ret));
    }

    void Write()
    {
        parts[name] = (il.DefineLabel(), [.. Enumerable.Range(0, arity).Select(i => new Val(Kind.Object, Arg: i))]);
        var todo = new List<string> { name };
        for (var i = 0; i < todo.Count; i++)
        {
            var (at, args) = parts[todo[i]];
            steps.Add(() => il.MarkLabel(at));
            // a primitive's function is one that applies it
            var body = Fp.Defs.GetValueOrDefault(todo[i]);
            Last(body ?? name, body == null && args.Length == 1 ? args[0] : Seq(args));
            todo.AddRange(parts.Keys.Where(k => !todo.Contains(k)));
        }
        foreach (var s in steps) s();
    }

    /* ---- each made when it is first applied, with all it relies on ---- */

    static readonly List<object> constants = [];
    public static object[] Constants = [];
    static readonly FieldInfo kept = typeof(Code).GetField("Constants")!;
    static readonly ModuleBuilder module = AssemblyBuilder.DefineDynamicAssembly(new("definitions"), AssemblyBuilderAccess.Run).DefineDynamicModule("definitions");
    static readonly Dictionary<(string, int), MethodBuilder> made = [];
    static readonly Queue<(string, int)> todo = [];
    static TypeBuilder? type;
    static MethodBuilder Define(string name, params Type[] takes) => type!.DefineMethod(name, MethodAttributes.Public | MethodAttributes.Static, typeof(object), takes);
    static MethodBuilder MethodOf(string name, int arity)
    {
        if (made.TryGetValue((name, arity), out var m)) return m;
        todo.Enqueue((name, arity));
        return made[(name, arity)] = Define($"{name} {arity}", [.. Enumerable.Repeat(typeof(object), arity)]);
    }
    static readonly Dictionary<string, object> values = [];
    /// What takes no arguments is a value, found once.
    public static object Once(string s) => values.TryGetValue(s, out var v) ? v : values[s] = Function(s, 0)([]);
    static readonly Dictionary<(string, int), Func<object[], object>> functions = [];
    public static Func<object[], object> Function(string name, int arity)
    {
        if (functions.TryGetValue((name, arity), out var f)) return f;
        type = module.DefineType($"D{functions.Count}", TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.Abstract);
        var m = MethodOf(name, arity);
        while (todo.TryDequeue(out var t)) new Code(t.Item1, t.Item2, made[t].GetILGenerator()).Write();
        Constants = [.. constants];
        var il = Define("of", typeof(object[])).GetILGenerator();
        for (var i = 0; i < arity; i++) { il.Emit(OpCodes.Ldarg_0); il.Emit(OpCodes.Ldc_I4, i); il.Emit(OpCodes.Ldelem_Ref); }
        il.Emit(OpCodes.Call, m);
        il.Emit(OpCodes.Ret);
        return functions[(name, arity)] = type.CreateType().GetMethod("of")!.CreateDelegate<Func<object[], object>>();
    }
}
