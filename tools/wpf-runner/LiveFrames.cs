using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Net.Http;
using System.Threading;
using System.Threading.Tasks;
using System.Windows.Threading;

namespace Arest.Wpf
{
    /// <summary>One subscription per distinct visible resource. An event has
    /// no authority to supply a command or data. Re-read the current Path on
    /// the first ready, on reconnect and whenever a projection changes.</summary>
    public sealed class LiveFrames : IDisposable
    {
        readonly CancellationTokenSource Stop = new();
        readonly Dispatcher Dispatcher = Dispatcher.CurrentDispatcher;
        readonly Action<Frame> Present;
        readonly object[] Request;
        bool Busy, Pending;

        public LiveFrames(Platform platform, Action<Frame> present)
        {
            if (platform.Unpaired.Count > 0) return;
            Present = present;
            var urls = new HashSet<string>();
            foreach (var pane in platform.Placed)
            {
                var header = pane.Value.OfType<object[]>().FirstOrDefault(r => Rows.KindOf(r) == "listview");
                if (header == null) return;
                var p = Rows.Props(header);
                if (p.GetValueOrDefault("Layout") is not "Flow" ||
                    p.GetValueOrDefault("Path") is not object[] path ||
                    path.Any(s => s is not string || s is "" or "." or "..")) return;
                urls.Add(Platform.ServeBase() + "/events" + string.Concat(path.Cast<string>().Select(s => "/" + Uri.EscapeDataString(s))));
                // The last pane contains the current resource. Never replay the
                // previous address, which could have submitted a form.
                Request = platform.Request(path, pane.Key, Program.PaneChrome);
            }
            foreach (var url in urls) _ = Watch(url, Stop.Token);
        }

        async Task Watch(string url, CancellationToken cancel)
        {
            while (!cancel.IsCancellationRequested)
            {
                try
                {
                    using var req = new HttpRequestMessage(HttpMethod.Get, url);
                    req.Headers.Accept.ParseAdd("text/event-stream");
                    using var timeout = CancellationTokenSource.CreateLinkedTokenSource(cancel);
                    timeout.CancelAfter(TimeSpan.FromSeconds(15));
                    using var response = await Platform.Http.SendAsync(req, HttpCompletionOption.ResponseHeadersRead,
                        timeout.Token).ConfigureAwait(false);
                    if ((int)response.StatusCode == 429 || (int)response.StatusCode >= 500)
                        throw new HttpRequestException("Event stream unavailable");
                    if (!response.IsSuccessStatusCode || response.Content.Headers.ContentType?.MediaType != "text/event-stream")
                        return; // Navigation still works against earlier hosts.
                    using var reader = new StreamReader(await response.Content.ReadAsStreamAsync(timeout.Token).ConfigureAwait(false));
                    while (!cancel.IsCancellationRequested)
                    {
                        timeout.CancelAfter(TimeSpan.FromSeconds(15)); // includes heartbeats
                        var line = await reader.ReadLineAsync(timeout.Token).ConfigureAwait(false);
                        if (line == null) break;
                        if (line is "event: ready" or "event: invalidate") _ = Dispatcher.BeginInvoke(Refresh);
                    }
                }
                catch (Exception e) when (e is HttpRequestException or IOException or OperationCanceledException) { }
                await Task.Delay(2000, cancel).ConfigureAwait(false);
            }
        }

        async void Refresh()
        {
            Pending = true;
            if (Busy) return;
            Busy = true;
            try
            {
                while (Pending && !Stop.IsCancellationRequested)
                {
                    try
                    {
                        // Two panes can invalidate together. Keep at most one read
                        // in flight and coalesce additional events during that read.
                        await Task.Delay(40, Stop.Token);
                        Pending = false;
                        var frame = await Task.Run(() => Platform.Fetch(Request, Stop.Token), Stop.Token);
                        if (!Stop.IsCancellationRequested) Present(frame);
                    }
                    catch (OperationCanceledException) when (Stop.IsCancellationRequested) { return; }
                    catch (Exception e) when (e is HttpRequestException or IOException or OperationCanceledException)
                    {
                        Pending = true;
                        if (!Stop.IsCancellationRequested) await Task.Delay(2000);
                    }
                    catch (Exception e) { Console.Error.WriteLine("Live refresh failed: " + e.Message); }
                }
            }
            finally { Busy = false; }
        }

        public void Dispose() => Stop.Cancel();
    }
}
