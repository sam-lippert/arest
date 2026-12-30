using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Threading.Tasks;
using System.Windows;
using System.Windows.Controls;
using System.Windows.Media;
using System.Windows.Media.Imaging;

namespace Arest.Wpf
{
    // THE WPF CONTAINER: a registration surface per platform -- Slint in Rust,
    // WPF in C#, React for the web -- and any host language registers through
    // the same surface. This is the C# one: Registry.cs is the pairing table and
    // the platform's defaults, Controls.cs the elements and the render:wpf layout
    // engine, Navigate.cs the one call. It starts from navigate: a UI host that
    // is not a registration is not a platform.
    //
    //   arest-wpf [address]            the window, master and detail, over AREST_PORT, at the resource of an address as
    //                                  the browser has it (Order/17), or at the root
    //   arest-wpf snapshot <dir>       the same container with no window, each frame
    //                                  it draws written to a PNG (the evidence)
    public static class Program
    {
        internal static int PaneChrome => 1 + (int)Math.Ceiling(SystemParameters.VerticalScrollBarWidth);

        // The path that an address names: its segments, as the browser's address bar has them, or a JSON list.
        public static object[] Address(string text) => text.TrimStart().StartsWith('[') ? (object[])Json.Parse(text)
            : text.Split('/', StringSplitOptions.RemoveEmptyEntries).Select(s => (object)Uri.UnescapeDataString(s)).ToArray();

        [STAThread]
        public static int Main(string[] args)
        {
            if (args.Length >= 2 && args[0] == "snapshot") return Snapshot.Run(args[1], args.Skip(2));
            var start = Address(args.FirstOrDefault() ?? "");
            var app = new Application();
            var platform = new Platform(1100, Registry.RegisteredNames());
            var window = new Window { Title = "AREST", Width = platform.Width, Height = 760, MinWidth = 670, MinHeight = 360 };
            var root = new DockPanel { UseLayoutRounding = true, Background = Brushes.White };
            var alert = new ScrollViewer { MaxHeight = 140, VerticalScrollBarVisibility = ScrollBarVisibility.Auto,
                HorizontalScrollBarVisibility = ScrollBarVisibility.Disabled, Focusable = false };
            DockPanel.SetDock(alert, Dock.Top);
            var tabs = new ContentControl { Focusable = false };
            DockPanel.SetDock(tabs, Dock.Top);
            var panes = new Grid();
            var offsets = new Dictionary<string, double>();
            var signIn = new SignIn(() => Controls.Navigator(start, null));
            DockPanel.SetDock(signIn, Dock.Top);
            root.Children.Add(signIn);
            root.Children.Add(tabs);
            root.Children.Add(alert);
            root.Children.Add(panes);
            window.Content = root;
            LiveFrames live = null;
            window.Closing += (_, e) => e.Cancel = !Controls.CanLeave(panes.Children.OfType<Controls.View>(), null, null);
            window.Closed += (_, _) => live?.Dispose();
            void Refresh(Frame fresh)
            {
                // A resource read does not consume a receipt from the last user action.
                fresh.Alert ??= platform.Alert;
                platform.Accept(fresh, complete: true);
                Redraw(platform, alert, tabs, panes, offsets, true);
            }
            Controls.Navigator = async (address, from) =>
            {
                // Hold the displayed controls until their response arrives.
                if (!panes.IsEnabled) return;
                if (!Controls.CanLeave(panes.Children.OfType<Controls.View>(), address, from)) return;
                live?.Dispose();
                panes.IsEnabled = false;
                alert.Content = Pending(address);
                alert.ScrollToTop();
                try
                {
                    platform.Width = (int)root.ActualWidth;
                    int chrome = PaneChrome;
                    await Task.Run(() => platform.Go(address, from, chrome));
                    Redraw(platform, alert, tabs, panes, offsets);
                }
                catch (Exception e)
                {
                    alert.Content = Controls.Alert(new object[] { "alert", new object[] {
                        new object[] { "Title", "error" }, new object[] { "Message", e.Message } } }, null);
                }
                finally
                {
                    panes.IsEnabled = true;
                    if (window.IsVisible) live = new LiveFrames(platform, Refresh);
                }
            };
            window.Loaded += (s, e) => signIn.Ask(null);   // and then the start address or the root (MonoCross's NavigateOnLoad), as whoever that is
            return app.Run(window);
        }

        // Pending describes local work only. A commit, its target and
        // any resulting facts must come from the new server response.
        public static FrameworkElement Pending(object address)
        {
            if (address is not object[] submission || submission is not [object[] command, ..] ||
                command is not ["submit", ..]) return null;
            var title = command switch
            {
                ["submit", object[], "create", ..] => "Creating record…",
                ["submit", object[], "update", ..] => "Saving changes…",
                ["submit", object[], "delete", ..] => "Deleting record…",
                _ => "Applying transition…"
            };
            var area = new StackPanel { Background = new SolidColorBrush(Color.FromRgb(230, 241, 252)) };
            area.Children.Add(new TextBlock { Text = title, Foreground = new SolidColorBrush(Color.FromRgb(20, 68, 110)),
                Margin = new Thickness(16, 10, 16, 10), FontSize = 15, FontWeight = FontWeights.SemiBold });
            area.Children.Add(new ProgressBar { IsIndeterminate = true, Height = 3 });
            System.Windows.Automation.AutomationProperties.SetName(area, title);
            System.Windows.Automation.AutomationProperties.SetLiveSetting(area, System.Windows.Automation.AutomationLiveSetting.Polite);
            return area;
        }

        sealed class RefreshWarning : StackPanel
        {
            internal RefreshWarning(FrameworkElement receipt)
            {
                Children.Add(Controls.Alert(new object[] { "alert", new object[] {
                    new object[] { "Title", "The form changed." },
                    new object[] { "Message", "Some unsaved edits were cleared. Review the current values before submitting." },
                    new object[] { "Outcome", "unavailable" } } }, null));
                if (receipt != null) Children.Add(receipt);
                System.Windows.Automation.AutomationProperties.SetLiveSetting(this, System.Windows.Automation.AutomationLiveSetting.Polite);
            }
        }

        /// <summary>The strip that says who is signed in, or takes a person's own key. It is empty where the host has no sign-in.</summary>
        sealed class SignIn : Border
        {
            readonly Action Changed;

            internal SignIn(Action changed)
            {
                Changed = changed;
                Visibility = Visibility.Collapsed;
                Padding = new Thickness(12, 6, 12, 6);
                BorderThickness = new Thickness(0, 0, 0, 1);
                BorderBrush = new SolidColorBrush(Color.FromRgb(0xE1, 0xE7, 0xEC));
            }

            internal async void Ask(string key)
            {
                Dictionary<string, object> found = null;
                var why = "";
                await Task.Run(() =>
                {
                    try { found = Platform.Session(key); }
                    catch (Exception e)
                    {
                        why = e.Message;
                        try { found = Platform.Session(null); } catch (Exception) { }
                    }
                });
                Show(found, key == null ? "" : why);
                Changed();
            }

            void Show(Dictionary<string, object> answer, string refused)
            {
                Visibility = answer == null ? Visibility.Collapsed : Visibility.Visible;
                if (answer == null) return;
                var bar = new DockPanel();
                var act = new Button { Style = (Style)Controls.PaneStyles["Back"] };
                DockPanel.SetDock(act, Dock.Right);
                bar.Children.Add(act);
                var caption = new Label { VerticalAlignment = VerticalAlignment.Center, FontSize = 14 };
                bar.Children.Add(caption);
                if (Rows.Text(answer.GetValueOrDefault("user")) != "")
                {
                    caption.Content = "Signed in as " + Rows.Text(answer.GetValueOrDefault("name"));
                    act.Content = "Sign out";
                    act.Click += (_, _) => { act.IsEnabled = false; Ask(""); };
                    Child = bar;
                    return;
                }
                var typed = new PasswordBox { VerticalContentAlignment = VerticalAlignment.Center, MinHeight = 32 };
                caption.Content = "Your " + Rows.Text(answer.GetValueOrDefault("provider")) + " key";
                caption.Target = typed;
                System.Windows.Automation.AutomationProperties.SetName(typed, (string)caption.Content);
                act.Content = "Sign in";
                void Go()
                {
                    var key = typed.Password.Trim();
                    typed.Clear();
                    if (key == "") return;
                    act.IsEnabled = false;
                    Ask(key);
                }
                act.Click += (_, _) => Go();
                typed.KeyDown += (_, e) => { if (e.Key == System.Windows.Input.Key.Enter) Go(); };
                bar.Children.Add(typed);
                var box = new StackPanel { Children = { bar } };
                if (refused != "")
                {
                    var note = new TextBlock { Text = refused, Foreground = new SolidColorBrush(Color.FromRgb(0x96, 0x2D, 0x2A)), Margin = new Thickness(5, 4, 0, 2) };
                    System.Windows.Automation.AutomationProperties.SetLiveSetting(note, System.Windows.Automation.AutomationLiveSetting.Polite);
                    box.Children.Add(note);
                }
                Child = box;
            }
        }

        static void Redraw(Platform platform, ScrollViewer alert, ContentControl tabs, Grid panes, Dictionary<string, double> offsets, bool live = false)
        {
            foreach (var view in panes.Children.OfType<Controls.View>())
                offsets[view.Page] = view.Scroll.VerticalOffset;
            if (!live || platform.Unpaired.Count > 0) panes.Children.Clear();
            panes.ColumnDefinitions.Clear();
            if (platform.Unpaired.Count > 0)
            {
                // THE GATE IS LAMBDA'S: a frame naming an unpaired kind is a refusal to draw, by name
                var refusal = "refusing to draw: lambda declares control kinds this container does not pair: "
                    + string.Join(", ", platform.Unpaired);
                Console.Error.WriteLine(refusal);
                alert.Content = new TextBlock { Text = refusal, Foreground = Brushes.Firebrick, Margin = new Thickness(16) };
                return;
            }
            var receipt = platform.Alert != null ? Controls.Draw(platform.Alert, null) : null;
            tabs.Content = platform.Tabs == null ? null : Controls.Tabs(platform.Tabs);
            bool lost = DrawPanes(platform, panes);
            alert.Content = live && (lost || alert.Content is RefreshWarning) ? new RefreshWarning(receipt) : receipt;
            alert.ScrollToTop();
            panes.UpdateLayout();
            foreach (var view in panes.Children.OfType<Controls.View>())
                if (live) view.Scroll.ScrollToVerticalOffset(offsets.GetValueOrDefault(view.Page));
                else view.Restore(offsets.GetValueOrDefault(view.Page));
        }

        // The header is fixed inside each pane. Only its content canvas
        // scrolls, in the space left after the measured alert and header.
        internal static bool DrawPanes(Platform platform, Grid panes)
        {
            var previous = panes.Children.OfType<Controls.View>().ToList();
            bool lost = false;
            panes.Background = new SolidColorBrush(Color.FromRgb(0xD9, 0xE1, 0xE8));
            for (var i = 0; i < platform.Placed.Count; i++)
            {
                var pane = platform.Placed[i];
                panes.ColumnDefinitions.Add(new ColumnDefinition
                {
                    Width = i == platform.Placed.Count - 1 ? new GridLength(1, GridUnitType.Star)
                        : new GridLength(platform.PaneWidth(i))
                });
                var prior = previous.FirstOrDefault(p => p.Source.Name == pane.Key);
                if (prior != null) previous.Remove(prior);
                var view = prior;
                if (prior == null || !System.Collections.StructuralComparisons.StructuralEqualityComparer.Equals(prior.Rows, pane.Value))
                {
                    view = Screen.Draw(pane.Value, new Pane(pane.Key));
                    panes.Children.Add(view);
                    if (prior != null)
                    {
                        lost |= view.RestoreDrafts(prior);
                        panes.Children.Remove(prior);
                    }
                }
                view.Margin = new Thickness(0, 0, i < platform.Placed.Count - 1 ? 1 : 0, 0);
                Grid.SetColumn(view, i);
            }
            foreach (var old in previous)
            {
                lost |= old.Source.PendingEdits().Count != 0;
                panes.Children.Remove(old);
            }
            return lost;
        }
    }

    /// <summary>
    /// THE CONTAINER WITH NO WINDOW: every frame below is one navigate the container sends with its
    /// own registration and defaults, and every image is that frame laid out by its own elements and
    /// layout engine and rendered offscreen (RenderTargetBitmap). The submit is the form's own Submit
    /// button, clicked.
    /// </summary>
    static class Snapshot
    {
        public static int Run(string outDir, IEnumerable<string> paths)
        {
            Directory.CreateDirectory(outDir);
            var names = Registry.RegisteredNames();
            Console.WriteLine("registered " + names.Count + ": " + string.Join(", ", names));
            var p = new Platform(980, names);
            Step(p, outDir, "1-root", new object[0], null);
            // Explicit resource paths are reads, even when a form is on screen.
            // Keep the older base-store fixture separate from generated apps.
            int index = 1;
            foreach (var path in paths)
            {
                if (Json.Parse(path) is not object[] segments || segments.Any(s => s is not string))
                    throw new ArgumentException("Expected a JSON array of path segments.");
                Step(p, outDir, (++index) + "-resource", segments, "master");
                if (p.Unpaired.Count > 0 || p.Alert != null) return 1;
            }
            if (index > 1) return 0;
            Step(p, outDir, "2-collection", new object[] { "Function" }, "master");
            Step(p, outDir, "3-entity", new object[] { "Function", "render:listview" }, "master");
            Step(p, outDir, "4-form", new object[] { "new", "Function" }, "master");
            var address = ClickSubmit(p, "detail", "Function", "f-wpf");
            Console.WriteLine("submit address " + Json.Write(address));
            Step(p, outDir, "5-submitted", address, "detail");
            Step(p, outDir, "6-form-again", new object[] { "new", "Function" }, "master");
            var bare = ClickSubmit(p, "detail", "Function", "");
            Console.WriteLine("submit address " + Json.Write(bare));
            Step(p, outDir, "7-refused", bare, "detail");
            // THE PAIRING IS LAMBDA'S: the same container short of one control, and short of its engine
            Refused("render:gridcell");
            Refused(Registry.LayoutEngine);
            return 0;
        }

        static void Step(Platform p, string outDir, string name, object address, string from)
        {
            var t0 = DateTime.UtcNow;
            var f = p.Go(address, from, Program.PaneChrome);
            var ms = (int)(DateTime.UtcNow - t0).TotalMilliseconds;
            Console.WriteLine(name + ": status " + f.Status + ", " + ms + " ms, unpaired [" + string.Join(", ", f.Unpaired)
                + "], stacks " + Json.Write(p.Stacks));
            foreach (var pane in f.Panes)
                Console.WriteLine("  pane " + pane.Key + ": " + pane.Value.Length + " rows " + Kinds(pane.Value));
            if (p.Alert != null) Console.WriteLine("  alert " + Json.Write(p.Alert));
            Save(Paint(p, 1400), Path.Combine(outDir, name + ".png"));
        }

        static string Kinds(object[] rows)
        {
            var k = new SortedDictionary<string, int>(StringComparer.Ordinal);
            void Count(object[] row)
            {
                var kind = Rows.KindOf(row);
                k[kind] = k.TryGetValue(kind, out var n) ? n + 1 : 1;
                var props = Rows.Props(row);
                foreach (var m in new[] { "Children", "Buttons" })
                    if (props.GetValueOrDefault(m) is object[] kids) foreach (var c in kids.OfType<object[]>()) Count(c);
                foreach (var m in new[] { "Menu", "SearchBox" })
                    if (Rows.NonEmpty(props.GetValueOrDefault(m))) Count((object[])props[m]);
            }
            foreach (var r in rows.OfType<object[]>()) Count(r);
            return "{" + string.Join(", ", k.Select(e => e.Key + "=" + e.Value)) + "}";
        }

        /// <summary>Type the identifier into the pane's control for it and click the view's Submit; answer what it sends.</summary>
        static object ClickSubmit(Platform p, string paneName, string key, string value)
        {
            var pane = new Pane(paneName);
            var view = Screen.Draw(p.Placed.First(e => e.Key == paneName).Value, pane);
            foreach (var s in pane.Submits)
                if (s.Key == key && s.Value is TextBox t) { t.Text = value; break; }
            var save = Find(view, "save") ?? throw new InvalidOperationException("the form offers no save");
            object captured = null;
            Controls.Navigator = (address, from) => captured = address;
            save.RaiseEvent(new RoutedEventArgs(System.Windows.Controls.Primitives.ButtonBase.ClickEvent));
            return captured;
        }

        static System.Windows.Controls.Button Find(DependencyObject d, string title)
        {
            if (d is System.Windows.Controls.Button b && title.Equals(b.Content)) return b;
            foreach (var child in LogicalTreeHelper.GetChildren(d).OfType<DependencyObject>())
            {
                var found = Find(child, title);
                if (found != null) return found;
            }
            return null;
        }

        static void Refused(string drop)
        {
            var names = Registry.RegisteredNames().Where(n => n != drop).ToList();
            var p = new Platform(980, names);
            var f = p.Go(new object[0], null);
            Console.WriteLine("without " + drop + ": unpaired [" + string.Join(", ", f.Unpaired) + "], panes drawn " + p.Placed.Count);
        }

        /// <summary>The platform's frame laid out with no window: the alert, then each pane at its width, up to maxHeight.</summary>
        static BitmapSource Paint(Platform p, int maxHeight)
        {
            var grid = new Grid { Background = Brushes.White, Width = p.Width };
            grid.RowDefinitions.Add(new RowDefinition { Height = GridLength.Auto });
            grid.RowDefinitions.Add(new RowDefinition());
            var head = new StackPanel();
            if (p.Tabs != null) head.Children.Add(Controls.Tabs(p.Tabs));
            if (p.Alert != null) head.Children.Add(Controls.Draw(p.Alert, null));
            grid.Children.Add(head);
            var panes = new Grid();
            Program.DrawPanes(p, panes);
            Grid.SetRow(panes, 1);
            grid.Children.Add(panes);
            grid.Measure(new Size(p.Width, double.PositiveInfinity));
            var height = Math.Min(maxHeight, Math.Max(1, grid.DesiredSize.Height));
            grid.Height = height;
            grid.Measure(new Size(p.Width, height));
            grid.Arrange(new Rect(0, 0, p.Width, height));
            grid.UpdateLayout();
            foreach (var view in panes.Children.OfType<Controls.View>()) view.Restore(0);
            grid.UpdateLayout();
            var bmp = new RenderTargetBitmap(p.Width, (int)Math.Ceiling(height), 96, 96, PixelFormats.Pbgra32);
            bmp.Render(grid);
            return bmp;
        }

        static void Save(BitmapSource bmp, string path)
        {
            var enc = new PngBitmapEncoder();
            enc.Frames.Add(BitmapFrame.Create(bmp));
            using var s = File.Create(path);
            enc.Save(s);
        }
    }
}
