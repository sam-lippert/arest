using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Text;
using System.Text.Json;

// JSON as the core's objects, and back: an array, or an object's members in order, is a sequence, an object's member
// being <key, value>; a string is an atom; a number is its numeral as text, as the store holds every value; true and
// false are T and F; null is the empty sequence. An answer is written as JSON, a sequence as an array, a text as a
// string and the core's own number as a number.
public static class Wire
{
    public static object Core(JsonElement j)
    {
        switch (j.ValueKind)
        {
            case JsonValueKind.Object: return j.EnumerateObject().Select(m => (object)new object[] { m.Name, Core(m.Value) }).ToArray();
            case JsonValueKind.Array: return j.EnumerateArray().Select(Core).ToArray();
            case JsonValueKind.String: return j.GetString();
            case JsonValueKind.True: return "T";
            case JsonValueKind.False: return "F";
            case JsonValueKind.Number: return Numeral(j.GetRawText());
            default: return new object[0];
        }
    }

    // a numeral without exponent or trailing zeros after the point: 1.50 is 1.5 and 1e3 is 1000
    public static string Numeral(string t)
    {
        bool minus = t[0] == '-';
        if (minus) t = t.Substring(1);
        int e = t.IndexOfAny(new[] { 'e', 'E' }), exp = 0;
        if (e >= 0)
        {
            if (!int.TryParse(t.Substring(e + 1), NumberStyles.AllowLeadingSign, CultureInfo.InvariantCulture, out exp) || Math.Abs(exp) > 10000)
                throw new Exception("a number out of range: " + t.Substring(0, Math.Min(40, t.Length)));
            t = t.Substring(0, e);
        }
        int dot = t.IndexOf('.');
        var digits = dot < 0 ? t : t.Remove(dot, 1);
        int point = (dot < 0 ? t.Length : dot) + exp;
        if (point <= 0) { digits = new string('0', 1 - point) + digits; point = 1; }
        if (point > digits.Length) digits = digits.PadRight(point, '0');
        var front = digits.Substring(0, point).TrimStart('0');
        var back = digits.Substring(point).TrimEnd('0');
        if (front == "") front = "0";
        var n = back == "" ? front : front + "." + back;
        return minus && n != "0" ? "-" + n : n;
    }

    public static string Text(string s)
    {
        var o = new StringBuilder("\"");
        foreach (var c in s)
        {
            if (c == '"' || c == '\\') o.Append('\\').Append(c);
            else if (c == '\n') o.Append("\\n");
            else if (c == '\r') o.Append("\\r");
            else if (c == '\t') o.Append("\\t");
            else if (c < 32) o.Append("\\u").Append(((int)c).ToString("x4"));
            else o.Append(c);
        }
        return o.Append('"').ToString();
    }

    public static string Write(object x)
    {
        var o = new StringBuilder();
        Write(x, o);
        return o.ToString();
    }

    static void Write(object x, StringBuilder o)
    {
        if (x is object[] a)
        {
            o.Append('[');
            for (int i = 0; i < a.Length; i++) { if (i > 0) o.Append(','); Write(a[i], o); }
            o.Append(']');
        }
        else if (x is long n) o.Append(n.ToString(CultureInfo.InvariantCulture));
        else o.Append(Text(Arest.Show(x)));
    }
}
