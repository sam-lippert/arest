using System;
using System.Collections.Generic;
using System.Linq;
using System.Net.Http;
using System.Text;
using System.Text.Json;

namespace Arest.Wpf
{
    /// <summary>What lambda answers for one navigation, read positionally as ui:frame_out built it.</summary>
    public sealed class Frame
    {
        public object Stacks = new object[0];
        public object[] Style = new object[0];
        public readonly List<KeyValuePair<string, object[]>> Panes = new List<KeyValuePair<string, object[]>>();
        public readonly List<string> Unpaired = new List<string>();
        public object[] Alert;
        public object[] Tabs;
        public int Status;

        public static Frame From(object answer, int status, object address = null)
        {
            var a = answer as object[] ?? new object[0];
            var f = new Frame { Status = status };
            if (a.Length > 0) f.Stacks = a[0];
            if (a.Length > 1 && a[1] is object[] style) f.Style = style;
            if (a.Length > 2 && a[2] is object[] panes)
                foreach (var e in panes.OfType<object[]>().Where(e => e.Length >= 2))
                    if (Rows.Text(e[0]) == "tabs" && Rows.NonEmpty(e[1])) f.Tabs = (object[])e[1];
                    else f.Panes.Add(new KeyValuePair<string, object[]>(Rows.Text(e[0]), e[1] as object[] ?? new object[0]));
            if (a.Length > 3 && a[3] is object[] unpaired) f.Unpaired.AddRange(unpaired.Select(Rows.Text));
            f.Alert = a.Length > 4 && Rows.NonEmpty(a[4]) ? (object[])a[4] : null;
            if (f.Unpaired.Count == 0) f.RestoreFields(address);
            return f;
        }

        /// <summary>Only carry rejected text into the same offered form. The link includes
        /// its nested resource path and witness, so stale edits cannot cross records.</summary>
        internal void RestoreFields(object address)
        {
            if (Status != 422 || address is not object[] sent || sent.Length == 0 || sent[0] is not object[] target) return;
            if (Alert != null && Rows.Props(Alert).GetValueOrDefault("Outcome") is "unavailable" or "committed") return;
            var values = new Dictionary<string, string>();
            foreach (var pair in sent.Skip(1).OfType<object[]>())
                if (pair.Length == 2 && pair[0] is string key && pair[1] is string value) values[key] = value;
            foreach (var pane in Panes)
            {
                var rows = pane.Value.OfType<object[]>();
                var button = rows.Where(r => Rows.KindOf(r) == "button").Select(Rows.Props).FirstOrDefault(p =>
                    Rows.Enabled(p) && "Submit".Equals(p.GetValueOrDefault("Action")) &&
                    p.GetValueOrDefault("NavigationLink") is object[] nav && nav is [object[] link] &&
                    System.Collections.StructuralComparisons.StructuralEqualityComparer.Equals(link, target));
                if (button?.GetValueOrDefault("SubmitGroup") is not string group) continue;
                var operation = Rows.Text(button.GetValueOrDefault("Operation"));
                foreach (var row in rows.Where(r => r.Length >= 6 && Rows.KindOf(r) is "textbox" or "textarea"))
                {
                    var p = Rows.Props(row);
                    if (Rows.Enabled(p) && p.GetValueOrDefault("Control") is not "passwordbox" &&
                        group.Equals(p.GetValueOrDefault("SubmitGroup")) &&
                        operation == Rows.Text(p.GetValueOrDefault("Operation")) &&
                        p.GetValueOrDefault("SubmitKey") is string k && values.TryGetValue(k, out var v))
                    {
                        p["_DraftBaseline"] = Rows.Text(p.GetValueOrDefault("Text"));
                        p["Text"] = v;
                        row[5] = p.Select(kv => new object[] { kv.Key, kv.Value }).ToArray();
                    }
                }
            }
        }
    }

    /// <summary>
    /// The platform sends its stacks, address, widths, registrations, defaults and source pane
    /// to POST /navigate. A submitted address includes the link followed by the values of its
    /// fields. The reply carries the resulting stacks, style, panes, unpaired controls and alert.
    /// An omitted pane keeps what it displayed. Only paths returned by the server enter history.
    /// </summary>
    public sealed class Platform
    {
        public const int MasterWidth = 320;
        public const int SplitMinWidth = 900;
        // A frame request can carry a command. Never replay it on a redirect.
        internal static readonly HttpClient Http = new(new HttpClientHandler { AllowAutoRedirect = false })
            { Timeout = TimeSpan.FromMinutes(2) };

        public readonly string[] PaneNames;
        public int Width { get; internal set; }
        public readonly List<string> Registered;
        public object Stacks;
        public readonly List<KeyValuePair<string, object[]>> Placed = new List<KeyValuePair<string, object[]>>();
        public object[] Alert;
        public object[] Tabs;
        public List<string> Unpaired = new List<string>();
        public int Status;

        public Platform(int width, List<string> registered)
        {
            Width = width;
            PaneNames = width >= SplitMinWidth ? new[] { "master", "detail" } : new[] { "master" };
            Registered = registered;
            Stacks = PaneNames.Select(p => (object)new object[] { p, new object[0] }).ToArray();
        }

        public int PaneWidth(int i)
        {
            if (PaneNames.Length <= 1) return Width;
            var rest = Math.Max(Width - MasterWidth * (PaneNames.Length - 1), MasterWidth);
            return i < PaneNames.Length - 1 ? MasterWidth : rest;
        }

        public static string ServeBase()
        {
            var url = Environment.GetEnvironmentVariable("AREST_SERVE");
            if (!string.IsNullOrEmpty(url)) return url;
            var port = Environment.GetEnvironmentVariable("AREST_PORT");
            return "http://127.0.0.1:" + (string.IsNullOrEmpty(port) ? "8787" : port);
        }

        /// <summary>
        /// Hand one navigation to lambda. A refused write answers its frame with the refusal as its
        /// alert; any other non-2xx answer, or a transport failure, is an error, never an empty frame.
        /// A frame naming an unpaired kind moves nothing: it is a refusal to draw.
        /// </summary>
        public Frame Go(object address, string from, int paneChrome = 0)
        {
            var f = Fetch(Request(address, from, paneChrome));
            Accept(f);
            return f;
        }

        internal object[] Request(object address, string from, int paneChrome)
        {
            // Send usable canvas widths. Keep the supplied rectangles intact
            // even when one pane needs a vertical scroll bar.
            var widths = PaneNames.Select((p, i) => (object)new object[] { p, Math.Max(32, PaneWidth(i) - paneChrome) }).ToArray();
            var request = new object[] { Stacks, address, widths, Registered.ToArray(), Registry.PlatformDefaults(),
                                         from == null ? (object)new object[0] : from };
            // The App this container was opened at, by its id: lambda roots every navigation there and its lists are the tabs.
            var app = Environment.GetEnvironmentVariable("AREST_APP");
            return string.IsNullOrEmpty(app) ? request : request.Append(app).ToArray();
        }

        internal static Frame Fetch(object[] body, System.Threading.CancellationToken cancel = default)
        {
            using var request = new StringContent(Json.Write(body), Encoding.UTF8, "application/json");
            using var response = Http.PostAsync(ServeBase() + "/navigate", request, cancel).GetAwaiter().GetResult();
            var status = (int)response.StatusCode;
            var text = response.Content.ReadAsStringAsync().GetAwaiter().GetResult();
            object answer;
            try { answer = Json.Parse(text); } catch (JsonException) { answer = null; }
            if (!response.IsSuccessStatusCode && !(answer is object[] a5 && a5.Length == 5))
                throw new InvalidOperationException("navigate answered " + status + ": " + text.Substring(0, Math.Min(200, text.Length)));
            return Frame.From(answer, status, body[1]);
        }

        internal void Accept(Frame f, bool complete = false)
        {
            Unpaired = f.Unpaired;
            Status = f.Status;
            if (f.Unpaired.Count > 0) return;
            Stacks = f.Stacks;
            // A live read is a complete projection. Legacy navigation can
            // still send an incremental change to just one pane.
            if (complete) Placed.Clear();
            foreach (var pane in f.Panes)
            {
                var at = Placed.FindIndex(p => p.Key == pane.Key);
                if (at >= 0) Placed[at] = pane; else Placed.Add(pane);
            }
            Alert = f.Alert;
            Tabs = f.Tabs;
        }

        /// <summary>
        /// Who the serving host has signed this window in as (Router.session), or null where it has no sign-in: with a key,
        /// sign in with it, with an empty one, sign out, and with none, ask. The key is sent once and kept nowhere. The host
        /// answers with a cookie, which this process holds until the window closes.
        /// </summary>
        internal static Dictionary<string, object> Session(string key)
        {
            var at = new Uri(ServeBase()).GetLeftPart(UriPartial.Authority) + "/session";
            using var request = new HttpRequestMessage(key == null ? HttpMethod.Get : HttpMethod.Post, at);
            request.Headers.Accept.ParseAdd("application/json");
            if (key != null) request.Content = new StringContent(
                JsonSerializer.Serialize(new Dictionary<string, string> { ["key"] = key }), Encoding.UTF8, "application/json");
            using var response = Http.Send(request);
            if ((int)response.StatusCode == 401) throw new InvalidOperationException("No one was found for this key.");
            if (!response.IsSuccessStatusCode)
                return key == null ? null : throw new InvalidOperationException("Signing in answered " + (int)response.StatusCode + ".");
            using var said = response.Content.ReadAsStream();
            try
            {
                using var answer = JsonDocument.Parse(said);
                if (answer.RootElement.ValueKind != JsonValueKind.Object || !answer.RootElement.TryGetProperty("signIn", out var may) ||
                    may.ValueKind != JsonValueKind.True) return null;
                return answer.RootElement.EnumerateObject().ToDictionary(p => p.Name,
                    p => p.Value.ValueKind == JsonValueKind.String ? (object)p.Value.GetString() : "");
            }
            catch (JsonException) { return null; }
        }
    }

    /// <summary>The request's and the answer's encoding: arrays, strings and numbers.</summary>
    public static class Json
    {
        public static object Parse(string text)
        {
            using var doc = JsonDocument.Parse(text);
            return From(doc.RootElement);
        }

        static object From(JsonElement e) => e.ValueKind switch
        {
            JsonValueKind.Array => e.EnumerateArray().Select(From).ToArray(),
            JsonValueKind.String => e.GetString(),
            JsonValueKind.Number => e.TryGetInt32(out var i) ? i : e.TryGetInt64(out var l) ? l : (object)e.GetDouble(),
            JsonValueKind.True => true,
            JsonValueKind.False => false,
            JsonValueKind.Object => e.EnumerateObject().ToDictionary(p => p.Name, p => From(p.Value)),
            _ => null,
        };

        public static string Write(object value) => JsonSerializer.Serialize<object>(value);
    }
}
