using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Windows;
using System.Windows.Automation;
using System.Windows.Controls;
using System.Windows.Input;
using System.Windows.Media;
using System.Windows.Media.Imaging;
using WpfButton = System.Windows.Controls.Button;
using WpfImage = System.Windows.Controls.Image;

namespace Arest.Wpf
{
    /// <summary>Where a navigation comes from, and what a Submit sends.</summary>
    public sealed class Pane
    {
        public readonly string Name;
        public Brush Separator;
        internal FrameworkElement Selected;
        internal bool Flow;
        internal readonly List<WpfButton> ReadLinks = new();
        /// <summary>Operation separates edits from transitions with the same group text.</summary>
        public readonly List<(string Key, FrameworkElement Value, object Group, bool Required, bool SendEmpty, string Operation)> Submits = new();
        internal readonly List<(object Group, string Operation, WpfButton Button, object Link)> Actions = new();
        readonly Dictionary<FrameworkElement, Func<bool>> edited = new();
        public Pane(string name) { Name = name; }

        public void Submit(Dictionary<string, object> properties, FrameworkElement control)
        {
            if (properties.GetValueOrDefault("Label") is string label)
            {
                AutomationProperties.SetName(control, label);
                control.ToolTip ??= label;
            }
            if (properties.GetValueOrDefault("SubmitKey") is not string key) return;
            var required = properties.GetValueOrDefault("Required");
            AutomationProperties.SetIsRequiredForForm(control, Rows.True(required));
            var group = properties.GetValueOrDefault("SubmitGroup");
            var op = Rows.Text(properties.GetValueOrDefault("Operation"));
            Submits.Add((key, control, group, Rows.True(required), required is "F", op));
            if (Flow && Rows.Enabled(properties))
            {
                if (control is PasswordBox password)
                {
                    // Do not retain an extra copy of a secret for comparison.
                    bool changed = false;
                    using var original = password.SecurePassword;
                    bool initiallyEmpty = original.Length == 0;
                    password.PasswordChanged += (_, _) =>
                    {
                        using var current = password.SecurePassword;
                        changed = !initiallyEmpty || current.Length > 0;
                    };
                    edited[password] = () => changed;
                }
                else
                {
                    string initial = properties.GetValueOrDefault("_DraftBaseline") as string ?? FieldValue(control, op);
                    edited[control] = () => initial != FieldValue(control, op);
                }
            }
            var hint = string.Join(" · ", new[] { "Placeholder", "Format", "Expression" }
                .Select(k => Rows.Text(properties.GetValueOrDefault(k))).Where(s => s.Length > 0));
            if (hint.Length > 0)
            {
                AutomationProperties.SetHelpText(control, hint);
                control.ToolTip = hint;
            }
            if (control is not (TextBox { AcceptsReturn: false } or PasswordBox)) return;
            var action = properties.GetValueOrDefault("KeyboardReturnType");
            if (action is not ("next" or "go")) return;
            control.KeyDown += (_, e) =>
            {
                if (e.Key != Key.Enter || e.IsRepeat || Keyboard.Modifiers != ModifierKeys.None) return;
                e.Handled = true;
                if (action is "next")
                {
                    var target = Submits.FirstOrDefault(s => Equals(group, s.Group) && op == s.Operation &&
                        Equals(s.Key, properties.GetValueOrDefault("NextField")) && s.Value.IsEnabled).Value;
                    target?.BringIntoView();
                    target?.Focus();
                    return;
                }
                var button = Actions.FirstOrDefault(a => Equals(a.Group, group) && a.Operation == op && a.Button.IsEnabled).Button;
                button?.RaiseEvent(new RoutedEventArgs(System.Windows.Controls.Primitives.ButtonBase.ClickEvent));
            };
        }

        static string FieldValue(FrameworkElement field, string operation) => field switch
        {
            CheckBox c => c.IsChecked == true ? (operation.Length > 0 ? "T" : "true") : "",
            ComboBox c => c.SelectedItem as string ?? c.Text,
            Slider c => c.Tag is string original ? original : Math.Round(c.Value).ToString(CultureInfo.InvariantCulture),
            PasswordBox c => c.Password,
            DatePicker c => c.SelectedDate?.ToString("yyyy-MM-dd", CultureInfo.InvariantCulture) ?? "",
            TextBox { IsReadOnly: false } c => c.Text,
            _ => null
        };

        internal HashSet<FrameworkElement> PendingEdits() =>
            edited.Where(pair => pair.Value()).Select(pair => pair.Key).ToHashSet();

        // A submission carries its own edits. Any other modified field in a
        // pane replaced by navigation still gets a chance to veto departure.
        internal bool WouldDiscard(object address, string from)
        {
            foreach (var field in Submits)
            {
                if (!edited.TryGetValue(field.Value, out var dirty) || !dirty()) continue;
                if (from == Name && address is object[] sent && sent is [object[] command, ..] &&
                    Actions.Any(a => Equals(a.Group, field.Group) && a.Operation == field.Operation &&
                        a.Link is object[] nav && nav is [object[] link] &&
                        System.Collections.StructuralComparisons.StructuralEqualityComparer.Equals(link, command)) &&
                    sent.Skip(1).OfType<object[]>().Any(pair => pair.Length == 2 && field.Key.Equals(pair[0]))) continue;
                return true;
            }
            return false;
        }

        /// <summary>
        /// IListView.GetSubmissionValues: each control carrying a SubmitKey as a key and value pair,
        /// the value as the control holds it. An optional field can clear a prefilled value.
        /// A read-only label or disabled field never supplies a parameter.
        /// </summary>
        public List<object> SubmissionValues(object group = null, string operation = "")
        {
            var pairs = new List<object>();
            foreach (var s in Submits)
            {
                if (!Equals(group, s.Group) || s.Operation != operation || !s.Value.IsEnabled) continue;
                string v = FieldValue(s.Value, s.Operation);
                if (v == null) continue;
                if (s.Required && string.IsNullOrWhiteSpace(v))
                {
                    s.Value.BringIntoView();
                    s.Value.Focus();
                    return null;
                }
                if (!s.SendEmpty && string.IsNullOrEmpty(v)) continue;
                pairs.Add(new object[] { s.Key, v ?? "" });
            }
            return pairs;
        }
    }

    // THE WIDGETS: one WPF element per iFactr interface lambda places. Each draws
    // the members its interface names -- ITextBox.Text, ISelectList.Items and
    // SelectedItem, IGridCell.NavigationLink and Children, the Font and colors of
    // its row, set by lambda as iFactr's Converter sets them from the Style.
    // The platform supplies defaults for members the frame leaves unspecified.
    public static class Controls
    {
        /// <summary>The event half of the shim: a container that hands its events to lambda sets this.</summary>
        public static Action<object, string> Navigator = (address, from) => { };
        public static Func<string, string, bool> Confirm = (title, question) =>
            MessageBox.Show(question, title, MessageBoxButton.OKCancel, MessageBoxImage.Warning,
                            MessageBoxResult.Cancel) == MessageBoxResult.OK;

        public static bool CanLeave(IEnumerable<View> views, object address, string from) =>
            !views.Any(v => v.Source?.WouldDiscard(address, from) == true) ||
                Confirm("Unsaved changes", "Discard unsaved changes?");

        internal static readonly ResourceDictionary PaneStyles = (ResourceDictionary)Application.LoadComponent(
            new Uri("/arest-wpf;component/PaneStyles.xaml", UriKind.Relative));

        static bool Selected(Dictionary<string, object> props) =>
            Rows.True(props.GetValueOrDefault("Selected"));

        public static void Follow(object address, Pane pane)
        {
            if (Rows.NonEmpty(address)) Navigator(address, pane?.Name);
        }

        static Brush BrushOf(object v)
        {
            var s = Rows.Text(v);
            if (s.Length == 0) return null;
            try { return (Brush)new BrushConverter().ConvertFromString(s); } catch (FormatException) { return null; }
        }

        static void Font(Control c, object font)
        {
            if (font is object[] f && f.Length >= 2)
            {
                c.FontFamily = new FontFamily(Rows.Text(f[0]));
                c.FontSize = Rows.Num(f[1]);   // lambda measures a size as pixels, and so does WPF
                if (f.Length > 2 && "bold".Equals(f[2])) c.FontWeight = FontWeights.Bold;
            }
        }

        static void Font(TextBlock c, object font)
        {
            if (font is object[] f && f.Length >= 2)
            {
                c.FontFamily = new FontFamily(Rows.Text(f[0]));
                c.FontSize = Rows.Num(f[1]);   // lambda measures a size as pixels, and so does WPF
                if (f.Length > 2 && "bold".Equals(f[2])) c.FontWeight = FontWeights.Bold;
            }
        }

        /// <summary>Draw one row through the element paired to its kind; a kind with none refuses, never a blank.</summary>
        public static FrameworkElement Draw(object[] row, Pane pane)
        {
            if (!Registry.Widgets.TryGetValue("render:" + Rows.KindOf(row), out var w))
                throw new InvalidOperationException("no widget paired to render:" + Rows.KindOf(row)
                    + "; lambda placed a control this container does not have");
            var e = w(row, pane);
            if (!Rows.Enabled(Rows.Props(row))) e.IsEnabled = false;
            if (row.Length >= 5)
            {
                Canvas.SetLeft(e, Rows.Num(row[1]));
                Canvas.SetTop(e, Rows.Num(row[2]));
                e.Width = Rows.Num(row[3]);
                e.Height = Rows.Num(row[4]);
            }
            return e;
        }

        /// <summary>IListView: the view's chrome around either a placed canvas or a measured list.</summary>
        public sealed class View : DockPanel
        {
            public readonly Panel Content;
            internal readonly ScrollViewer Scroll = new()
            {
                VerticalScrollBarVisibility = ScrollBarVisibility.Auto,
                HorizontalScrollBarVisibility = ScrollBarVisibility.Auto,
                CanContentScroll = false
            };
            internal string Page;
            internal FrameworkElement Selected;
            internal readonly StackPanel Header = new();
            internal LinkPages Pages;
            internal Pane Source;
            internal object[] Rows;
            internal readonly List<Fold> Folds = new();

            // Keep edits only on the same server-offered command, including
            // its nested resource and witness. A replacement offer starts clean.
            public bool RestoreDrafts(View prior)
            {
                var lost = prior.Source.PendingEdits();
                if (Page != prior.Page || Source.Name != prior.Source.Name) return lost.Count != 0;
                foreach (var fold in Folds)
                    if (prior.Folds.Any(old => old.Open && old.Title == fold.Title)) fold.Show(true);
                if (prior.Pages != null && Pages != null)
                {
                    Pages.Restore(prior.Pages);
                    if (prior.Pages.Search.IsKeyboardFocusWithin) Pages.Search.Focus();
                }
                foreach (var action in Source.Actions.Where(a => a.Button.IsEnabled))
                {
                    if (!prior.Source.Actions.Any(a => a.Button.IsEnabled && Equals(a.Group, action.Group) &&
                        a.Operation == action.Operation && System.Collections.StructuralComparisons.StructuralEqualityComparer.Equals(a.Link, action.Link))) continue;
                    foreach (var field in Source.Submits.Where(s => Equals(s.Group, action.Group) && s.Operation == action.Operation && s.Value.IsEnabled))
                    {
                        var old = prior.Source.Submits.FirstOrDefault(s => Equals(s.Group, action.Group) &&
                            s.Operation == action.Operation && s.Key == field.Key && s.Value.IsEnabled).Value;
                        switch (old, field.Value)
                        {
                            case (TextBox a, TextBox b) when a.AcceptsReturn == b.AcceptsReturn && !b.IsReadOnly:
                                b.Text = a.Text;
                                b.Select(a.SelectionStart, a.SelectionLength);
                                break;
                            case (CheckBox a, CheckBox b): b.IsChecked = a.IsChecked; break;
                            case (DatePicker a, DatePicker b): b.SelectedDate = a.SelectedDate; break;
                            case (ComboBox a, ComboBox b) when b.Items.Contains(a.SelectedItem): b.SelectedItem = a.SelectedItem; break;
                            case (Slider a, Slider b) when a.Minimum == b.Minimum && a.Maximum == b.Maximum:
                                b.Value = a.Value;
                                b.Tag = a.Tag;
                                break;
                            default: continue;
                        }
                        lost.Remove(old);
                        if (old.IsKeyboardFocusWithin) field.Value.Focus();
                    }
                }
                return lost.Count != 0;
            }

            internal View(bool flow)
            {
                Content = flow ? new StackPanel() : new Canvas { ClipToBounds = true };
                if (flow) Scroll.HorizontalScrollBarVisibility = ScrollBarVisibility.Disabled;
            }

            internal void Restore(double offset)
            {
                // Keep the current scroll position if the selected link is
                // visible. A long list can open directly at a sibling.
                var height = Scroll.ViewportHeight;
                if (height <= 0) return;
                offset = Math.Clamp(offset, 0, Scroll.ScrollableHeight);
                if (Selected != null && Selected.Visibility == Visibility.Visible)
                {
                    var top = Selected.TranslatePoint(new Point(), Content).Y;
                    if (top < offset || top + Selected.ActualHeight > offset + height)
                        offset = top - Math.Max(0, (height - Selected.ActualHeight) / 2);
                }
                Scroll.ScrollToVerticalOffset(Math.Max(0, offset));
            }
        }

        /// <summary>The rows under a section header that shows its header alone until a person opens it.</summary>
        internal sealed class Fold
        {
            internal readonly string Title;
            internal bool Open { get; private set; }
            readonly WpfButton Header;
            readonly List<FrameworkElement> Rows = new();

            internal Fold(WpfButton header)
            {
                (Header, Title) = (header, (string)header.Tag);
                header.Click += (_, _) => Show(!Open);
                Show(false);
            }
            internal void Add(FrameworkElement row)
            {
                Rows.Add(row);
                row.Visibility = Open ? Visibility.Visible : Visibility.Collapsed;
            }
            internal void Show(bool open)
            {
                Open = open;
                Header.Content = (open ? "\u25BE  " : "\u25B8  ") + Title;
                AutomationProperties.SetItemStatus(Header, open ? "Open" : "Closed");
                foreach (var row in Rows) row.Visibility = open ? Visibility.Visible : Visibility.Collapsed;
            }
        }

        public static FrameworkElement ListView(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            bool flow = p.GetValueOrDefault("Layout") is "Flow" && row.Length >= 5;
            if (pane != null) pane.Flow = flow;
            var v = new View(flow) { LastChildFill = true };
            System.Windows.Documents.TextElement.SetFontSize(v, 15);
            v.Background = BrushOf(p.GetValueOrDefault("BackgroundColor")) ?? Brushes.White;
            var sep = BrushOf(p.GetValueOrDefault("SeparatorColor")) ?? BrushOf("#D9E1E8");
            if (pane != null) pane.Separator = sep;
            var header = new DockPanel { LastChildFill = true, MinHeight = 40 };
            var back = p.GetValueOrDefault("BackLink");
            var tc = BrushOf(p.GetValueOrDefault("TitleColor"));
            var caption = Rows.Text(p.GetValueOrDefault("Title"));
            v.Page = Json.Write(new object[] { pane?.Name, p.GetValueOrDefault("Path") ?? new object[] { caption, back } });
            if (Rows.NonEmpty(back))
            {
                var parent = Rows.Text(p.GetValueOrDefault("BackTitle"));
                var named = !string.IsNullOrWhiteSpace(parent);
                var hint = named ? "Back to " + parent : "Back";
                var width = row.Length >= 5 ? Rows.Num(row[3]) : 0;
                var b = new WpfButton { Content = "←  " + (named ? parent : "Back"), Style = (Style)PaneStyles["Back"],
                    MaxWidth = width > 0 ? Math.Min(240, width * 0.43) : 240,
                    Margin = new Thickness(0, 0, 8, 0), ToolTip = hint };
                if (tc != null) b.Foreground = tc;
                AutomationProperties.SetName(b, hint);
                b.Click += (s, e) => Follow(back, pane);
                DockPanel.SetDock(b, Dock.Left);
                header.Children.Add(b);
            }
            var menu = p.GetValueOrDefault("Menu");
            if (Rows.NonEmpty(menu))
            {
                var m = Draw((object[])menu, pane);
                DockPanel.SetDock(m, Dock.Right);
                header.Children.Add(m);
            }
            var title = new TextBlock { Text = caption, ToolTip = caption, FontWeight = FontWeights.SemiBold,
                FontSize = 16, Foreground = tc ?? BrushOf("#19324B"), TextAlignment = TextAlignment.Center,
                VerticalAlignment = VerticalAlignment.Center, TextTrimming = TextTrimming.CharacterEllipsis };
            header.Children.Add(title);
            var top = v.Header;
            top.Children.Add(new Border { Child = header, Padding = new Thickness(8, 4, 8, 4),
                Background = BrushOf(p.GetValueOrDefault("HeaderColor")) ?? BrushOf("#F4F7FA"),
                BorderBrush = sep, BorderThickness = new Thickness(0, 0, 0, 1) });
            var search = p.GetValueOrDefault("SearchBox");
            if (Rows.NonEmpty(search))
                top.Children.Add(new Border { Child = Draw((object[])search, pane), Padding = new Thickness(14, 8, 14, 8) });
            DockPanel.SetDock(top, Dock.Top);
            v.Children.Add(top);
            if (!flow && row.Length >= 5)
            {
                v.Content.Width = Rows.Num(row[3]);
                v.Content.Height = Rows.Num(row[4]);
                v.Content.HorizontalAlignment = HorizontalAlignment.Left;
            }
            v.Content.VerticalAlignment = VerticalAlignment.Top;
            v.Scroll.Content = v.Content;
            v.Children.Add(v.Scroll);
            return v;
        }

        /// <summary>ISectionHeader.</summary>
        public static FrameworkElement SectionHeader(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var caption = Rows.Text(p.GetValueOrDefault("Text"));
            bool flow = pane?.Flow is true;
            if (flow && Rows.True(p.GetValueOrDefault("Collapsed")))
            {
                var fold = new WpfButton { Tag = caption, Style = (Style)PaneStyles["Back"], Foreground = BrushOf("#5B6B78"),
                    HorizontalAlignment = HorizontalAlignment.Left };
                AutomationProperties.SetName(fold, caption);
                return fold;
            }
            var t = new TextBlock { Text = caption, FontSize = 14, FontWeight = FontWeights.SemiBold, Foreground = BrushOf("#1D3346"),
                VerticalAlignment = flow ? VerticalAlignment.Bottom : VerticalAlignment.Center, TextTrimming = TextTrimming.CharacterEllipsis };
            if (flow) t.TextWrapping = TextWrapping.Wrap;
            System.Windows.Automation.AutomationProperties.SetHeadingLevel(t, AutomationHeadingLevel.Level2);
            Font(t, p.GetValueOrDefault("Font"));
            var fg = BrushOf(p.GetValueOrDefault("ForegroundColor"));
            if (fg != null) t.Foreground = fg;
            return new Border { Child = t, Padding = flow ? new Thickness(8, 8, 8, 6) : new Thickness(10, 0, 10, 0),
                Background = BrushOf(p.GetValueOrDefault("BackgroundColor")) ?? (flow ? Brushes.Transparent : BrushOf("#F1F5F8")) };
        }

        /// <summary>IGridCell: a Canvas holding its Children placed relative to it; with a NavigationLink, the cell is the link.</summary>
        public static FrameworkElement GridCell(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var cell = new Canvas { ClipToBounds = true };
            var bg = BrushOf(p.GetValueOrDefault("BackgroundColor"));
            cell.Background = bg ?? Brushes.Transparent;
            if (p.GetValueOrDefault("Children") is object[] kids)
                foreach (var k in kids)
                    if (k is object[] kr) cell.Children.Add(Draw(kr, pane));
            var border = new Border { Child = cell, BorderBrush = pane?.Separator, BorderThickness = new Thickness(0, 0, 0, 1) };
            var link = p.GetValueOrDefault("NavigationLink");
            if (Rows.NonEmpty(link))
            {
                var sel = BrushOf(p.GetValueOrDefault("SelectionColor")) ?? BrushOf("#DFEEFC");
                var current = Selected(p);
                if (current)
                {
                    cell.Background = sel;
                    if (pane != null) pane.Selected = border;
                }
                border.Cursor = Cursors.Hand;
                border.MouseLeftButtonUp += (s, e) => Follow(link, pane);
                border.MouseEnter += (s, e) => { cell.Background = sel; };
                border.MouseLeave += (s, e) => { if (!current) cell.Background = bg ?? Brushes.Transparent; };
            }
            return border;
        }

        /// <summary>ILabel; one carrying a SubmitKey is a value a person does not type, shown read-only and not sent.</summary>
        public static FrameworkElement Label(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var fg = BrushOf(p.GetValueOrDefault("ForegroundColor"));
            if (p.GetValueOrDefault("SubmitKey") is string)
            {
                var t = new TextBox { Text = Rows.Text(p.GetValueOrDefault("Text")), IsReadOnly = true };
                Font(t, p.GetValueOrDefault("Font"));
                if (fg != null) t.Foreground = fg;
                return t;
            }
            var l = new TextBlock { Text = Rows.Text(p.GetValueOrDefault("Text")), TextTrimming = TextTrimming.CharacterEllipsis };
            if (pane?.Flow is true)
            {
                l.TextWrapping = TextWrapping.Wrap;
                l.Padding = new Thickness(8, 4, 8, 4);
                l.VerticalAlignment = VerticalAlignment.Center;
            }
            Font(l, p.GetValueOrDefault("Font"));
            if (fg != null) l.Foreground = fg;
            return l;
        }

        /// <summary>
        /// An IRichContentCell of Lines, each a label with its value beside it. A value is wrapped text, which a person can
        /// select and copy, and a moment is shown in the reader's own time. A value with an address is a link to its page.
        /// The labels share one column, as wide as the widest of them and no wider than two fifths of the page.
        /// </summary>
        static FrameworkElement LinesCell(object[] lines, Pane pane)
        {
            var grid = new Grid { Margin = new Thickness(8) };
            grid.ColumnDefinitions.Add(new ColumnDefinition { Width = GridLength.Auto });
            grid.ColumnDefinitions.Add(new ColumnDefinition());
            grid.SizeChanged += (_, e) => grid.ColumnDefinitions[0].MaxWidth = Math.Max(80, e.NewSize.Width * 0.4);
            foreach (var pair in lines.OfType<object[]>().Where(l => l.Length > 1))
            {
                int at = grid.RowDefinitions.Count;
                grid.RowDefinitions.Add(new RowDefinition { Height = GridLength.Auto });
                var caption = Rows.Text(pair[0]);
                var label = new TextBlock { Text = caption, ToolTip = caption, FontSize = 14, Foreground = BrushOf("#5B6B78"),
                    TextTrimming = TextTrimming.CharacterEllipsis, Margin = new Thickness(0, 3, 16, 3) };
                Grid.SetRow(label, at);
                grid.Children.Add(label);
                var said = ItemButton.DateText(Rows.Text(pair[1]));
                FrameworkElement value;
                if (pair.Length > 2 && Rows.NonEmpty(pair[2]))
                {
                    var link = new System.Windows.Documents.Hyperlink(new System.Windows.Documents.Run(said))
                        { Foreground = BrushOf("#145A96"), TextDecorations = null };
                    link.Click += (_, _) => Follow(pair[2], pane);
                    AutomationProperties.SetName(link, caption + " " + said);
                    value = new TextBlock(link) { TextWrapping = TextWrapping.Wrap, FontSize = 15, Margin = new Thickness(0, 2, 0, 2) };
                }
                else value = new TextBox { Text = said, IsReadOnly = true, IsTabStop = false, TextWrapping = TextWrapping.Wrap, FontSize = 15,
                    BorderThickness = new Thickness(0), Padding = new Thickness(0), Margin = new Thickness(-2, 2, 0, 2),
                    Background = Brushes.Transparent, Foreground = BrushOf("#1D3346") };
                AutomationProperties.SetName(value, caption);
                Grid.SetRow(value, at);
                Grid.SetColumn(value, 1);
                grid.Children.Add(value);
            }
            return grid;
        }

        /// <summary>ITabView: the App's own lists in one row above the panes, each as wide as its title needs and a share of
        /// what is left over.</summary>
        public static FrameworkElement TabView(object[] row, Pane pane) => new TabRow { Background = BrushOf("#F4F7FA") };

        internal sealed class TabRow : Panel
        {
            protected override Size MeasureOverride(Size available)
            {
                double width = 0, height = 0;
                foreach (UIElement child in InternalChildren)
                {
                    child.Measure(new Size(double.PositiveInfinity, available.Height));
                    width += child.DesiredSize.Width;
                    height = Math.Max(height, child.DesiredSize.Height);
                }
                return new Size(double.IsInfinity(available.Width) ? width : available.Width, height);
            }
            protected override Size ArrangeOverride(Size size)
            {
                double wanted = InternalChildren.Cast<UIElement>().Sum(c => c.DesiredSize.Width), x = 0;
                foreach (UIElement child in InternalChildren)
                {
                    var own = child.DesiredSize.Width;
                    var width = wanted <= size.Width ? own + (size.Width - wanted) / InternalChildren.Count : own * size.Width / wanted;
                    child.Arrange(new Rect(x, 0, width, size.Height));
                    x += width;
                }
                return size;
            }
        }

        /// <summary>ITabItem: one of the App's lists, the one shown marked.</summary>
        public static FrameworkElement TabItem(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            bool selected = Selected(p);
            var title = Rows.Text(p.GetValueOrDefault("Title"));
            var b = new WpfButton { Content = title, ToolTip = title, Style = (Style)PaneStyles["Navigation"], MinHeight = 42,
                IsEnabled = Rows.Enabled(p) && Rows.NonEmpty(p.GetValueOrDefault("NavigationLink")),
                HorizontalContentAlignment = HorizontalAlignment.Center, FontWeight = selected ? FontWeights.SemiBold : FontWeights.Normal,
                Foreground = BrushOf(selected ? "#103D6D" : "#15548B"), Background = BrushOf(selected ? "#FFFFFF" : "#F4F7FA"),
                BorderBrush = BrushOf(selected ? "#145B95" : "#C9D3DC"), BorderThickness = new Thickness(0, 0, 0, selected ? 3 : 1) };
            AutomationProperties.SetName(b, title);
            if (selected) AutomationProperties.SetItemStatus(b, "Current tab");
            b.Click += (_, _) => Activate(p, pane);
            return b;
        }

        /// <summary>A pane of tabs: its view with the items in it.</summary>
        internal static FrameworkElement Tabs(object[] rows)
        {
            var pane = new Pane("tabs");
            var view = Draw((object[])rows[0], pane);
            foreach (var row in rows.Skip(1).OfType<object[]>()) ((Panel)view).Children.Add(Draw(row, pane));
            return view;
        }

        /// <summary>IRichContentCell: a block of text, wrapped and scrollable.</summary>
        public static FrameworkElement RichContentCell(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            if (pane?.Flow is true && Rows.NonEmpty(p.GetValueOrDefault("Lines")))
                return LinesCell((object[])p.GetValueOrDefault("Lines"), pane);
            var t = new TextBox { Text = Rows.Text(p.GetValueOrDefault("Text")), IsReadOnly = true, TextWrapping = TextWrapping.Wrap,
                Padding = new Thickness(8, 0, 8, 0), Foreground = BrushOf("#1D3346"), VerticalContentAlignment = VerticalAlignment.Center,
                VerticalScrollBarVisibility = ScrollBarVisibility.Auto, BorderThickness = new Thickness(0) };
            if (pane?.Flow is true)
            {
                t.IsTabStop = false;
                t.VerticalScrollBarVisibility = ScrollBarVisibility.Disabled;
            }
            Font(t, p.GetValueOrDefault("Font"));
            var fg = BrushOf(p.GetValueOrDefault("ForegroundColor"));
            if (fg != null) t.Foreground = fg;
            var bg = BrushOf(p.GetValueOrDefault("BackgroundColor"));
            if (bg != null) t.Background = bg;
            return t;
        }

        /// <summary>ITextBox; a KeyboardType of symbolic or pin is a number's, right-aligned.</summary>
        public static FrameworkElement TextBox(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var value = Rows.Text(p.GetValueOrDefault("Text"));
            // The generated row carries one binding. Pair the field design
            // with the registered input while preserving its submitted text.
            if (p.GetValueOrDefault("Control") is string kind && kind != "textbox")
            {
                switch (kind)
                {
                    case "textarea": return TextArea(row, pane);
                    case "passwordbox": return PasswordBox(row, pane);
                    case "timepicker": return TimePicker(row, pane);
                    case "datepicker" when value == "" || DateTime.TryParseExact(value, "yyyy-MM-dd",
                        CultureInfo.InvariantCulture, DateTimeStyles.None, out _): return DatePicker(row, pane);
                    case "selectlist": return SelectList(row, pane);
                    case "switch" when value is "" or "T": return Switch(row, pane);
                    case "slider" when Rows.SliderRange(p, value): return Slider(row, pane);
                }
            }
            if (value.Contains('\n') || value.Contains('\r')) return TextArea(row, pane);
            var t = new TextBox { Text = value, VerticalContentAlignment = VerticalAlignment.Center };
            Font(t, p.GetValueOrDefault("Font"));
            var k = p.GetValueOrDefault("KeyboardType");
            t.TextAlignment = p.GetValueOrDefault("TextAlignment") switch
            {
                "right" => TextAlignment.Right, "center" => TextAlignment.Center, "left" => TextAlignment.Left,
                "justified" => TextAlignment.Justify,
                _ when k is "symbolic" or "pin" or "number" or "decimal" => TextAlignment.Right,
                _ => TextAlignment.Left
            };
            var scope = k switch
            {
                "pin" or "number" => InputScopeNameValue.Digits, "decimal" => InputScopeNameValue.Number,
                "email" => InputScopeNameValue.EmailSmtpAddress, "phone" => InputScopeNameValue.TelephoneNumber,
                "url" => InputScopeNameValue.Url, _ => InputScopeNameValue.Default
            };
            t.InputScope = new InputScope { Names = { new InputScopeName(scope) } };
            t.SpellCheck.IsEnabled = Rows.Text(p.GetValueOrDefault("TextCompletion")).Contains("offer-suggestions");
            pane?.Submit(p, t);
            return WithPlaceholder(t, p);
        }

        static FrameworkElement WithPlaceholder(TextBox input, Dictionary<string, object> p)
        {
            var caption = Rows.Text(p.GetValueOrDefault("Placeholder"));
            if (caption.Length == 0) return input;
            var hint = new TextBlock { Text = caption, Foreground = Brushes.DimGray, IsHitTestVisible = false,
                Margin = new Thickness(5, 3, 5, 3), VerticalAlignment = input.AcceptsReturn ? VerticalAlignment.Top : VerticalAlignment.Center,
                TextTrimming = TextTrimming.CharacterEllipsis };
            void Update() => hint.Visibility = input.Text.Length == 0 ? Visibility.Visible : Visibility.Collapsed;
            input.TextChanged += (_, _) => Update();
            Update();
            return new Grid { Children = { input, hint } };
        }

        /// <summary>IPasswordBox: masked entry of its Password.</summary>
        public static FrameworkElement PasswordBox(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var t = new PasswordBox { Password = Rows.Value(p, "Password"), VerticalContentAlignment = VerticalAlignment.Center };
            Font(t, p.GetValueOrDefault("Font"));
            pane?.Submit(p, t);
            return t;
        }

        /// <summary>ITextArea: multi-line entry of its Text.</summary>
        public static FrameworkElement TextArea(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var t = new TextBox { Text = Rows.Text(p.GetValueOrDefault("Text")), AcceptsReturn = true, TextWrapping = TextWrapping.Wrap,
                                  VerticalScrollBarVisibility = ScrollBarVisibility.Auto };
            if (pane?.Flow is true) { t.MinLines = 3; t.MaxLines = 8; }
            Font(t, p.GetValueOrDefault("Font"));
            pane?.Submit(p, t);
            return WithPlaceholder(t, p);
        }

        /// <summary>IDatePicker: WPF's own, its Date when there is one.</summary>
        public static FrameworkElement DatePicker(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var d = new DatePicker { SelectedDateFormat = DatePickerFormat.Short };
            if (DateTime.TryParseExact(Rows.Value(p, "Date"), "yyyy-MM-dd", CultureInfo.InvariantCulture,
                                       DateTimeStyles.None, out var when))
                d.SelectedDate = when;
            Font(d, p.GetValueOrDefault("Font"));
            pane?.Submit(p, d);
            return d;
        }

        /// <summary>ITimePicker: WPF has none of its own, so a text box holding HH:mm.</summary>
        public static FrameworkElement TimePicker(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var t = new TextBox { Text = Rows.Value(p, "Time"), ToolTip = "HH:mm", VerticalContentAlignment = VerticalAlignment.Center };
            Font(t, p.GetValueOrDefault("Font"));
            pane?.Submit(p, t);
            return t;
        }

        /// <summary>ISelectList: its SelectedItem among its Items, nothing chosen first.</summary>
        public static FrameworkElement SelectList(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var c = new ComboBox { VerticalContentAlignment = VerticalAlignment.Center };
            c.Items.Add("");
            if (p.GetValueOrDefault("Items") is object[] items)
                foreach (var i in items) c.Items.Add(Rows.Text(i));
            var selected = Rows.Value(p, "SelectedItem");
            if (c.Items.Contains(selected)) c.SelectedItem = selected;
            else { c.IsEditable = true; c.IsReadOnly = true; c.Text = selected; }
            Font(c, p.GetValueOrDefault("Font"));
            pane?.Submit(p, c);
            return c;
        }

        /// <summary>ISwitch: on when its Value is true.</summary>
        public static FrameworkElement Switch(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var c = new CheckBox { IsChecked = Rows.True(p.GetValueOrDefault("Value") ?? p.GetValueOrDefault("Text")),
                                   VerticalAlignment = VerticalAlignment.Center };
            pane?.Submit(p, c);
            return c;
        }

        /// <summary>ISlider: its Value between MinValue and MaxValue.</summary>
        public static FrameworkElement Slider(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            double min = Rows.Num(p.GetValueOrDefault("MinValue")), max = Math.Max(min, Rows.Num(p.GetValueOrDefault("MaxValue")));
            var value = Rows.Value(p, "Value");
            var s = new Slider { Minimum = min, Maximum = max, Value = Math.Clamp(Rows.Num(value), min, max),
                                 VerticalAlignment = VerticalAlignment.Center };
            if (p.ContainsKey("Control"))
            {
                s.Tag = value;
                s.AutoToolTipPlacement = System.Windows.Controls.Primitives.AutoToolTipPlacement.TopLeft;
                s.IsSnapToTickEnabled = true;
                s.TickFrequency = 1;
                s.ValueChanged += (_, _) => s.Tag = null;
            }
            pane?.Submit(p, s);
            return s;
        }

        /// <summary>IImage: the image at its FilePath, scaled into its rectangle.</summary>
        public static FrameworkElement Image(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var i = new WpfImage { Stretch = Stretch.Uniform };
            var path = Rows.Text(p.GetValueOrDefault("FilePath"));
            if (path.Length > 0 && System.IO.File.Exists(path))
                i.Source = new BitmapImage(new Uri(System.IO.Path.GetFullPath(path)));
            return i;
        }

        /// <summary>Only an explicit Submit collects the fields belonging to its link.</summary>
        static void Activate(Dictionary<string, object> p, Pane pane)
        {
            var link = p.GetValueOrDefault("NavigationLink");
            if (!Rows.NonEmpty(link) || !Rows.Enabled(p)) return;
            if ("Submit".Equals(p.GetValueOrDefault("Action")))
            {
                var values = pane?.SubmissionValues(p.GetValueOrDefault("SubmitGroup"), Rows.Text(p.GetValueOrDefault("Operation")));
                if (values == null) return;
                link = Rows.Concat(link, values);
            }
            var question = Rows.Text(p.GetValueOrDefault("ConfirmationText"));
            if (!string.IsNullOrWhiteSpace(question) && !Confirm(Rows.Text(p.GetValueOrDefault("Title")), question)) return;
            Follow(link, pane);
        }

        /// <summary>IButton: its Title, following its NavigationLink.</summary>
        public static FrameworkElement Button(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            bool submit = "Submit".Equals(p.GetValueOrDefault("Action"));
            bool current = !submit && Selected(p);
            var text = Rows.Text(p.GetValueOrDefault("Title"));
            bool item = !submit && (p.ContainsKey("Subtext") || p.ContainsKey("DateText") || p.ContainsKey("MessageText"));
            var b = item ? new ItemButton { Date = ItemButton.DateText(Rows.Text(p.GetValueOrDefault("DateText"))),
                Subtext = Rows.Text(p.GetValueOrDefault("Subtext")), MessageText = Rows.Text(p.GetValueOrDefault("MessageText")),
                Template = (ControlTemplate)PaneStyles["Item"] } : new WpfButton();
            (b.Content, b.ToolTip) = (text, text);
            // What an action looks like is the readings' to say: the one a page is for, one to think about, one beside it.
            var style = submit ? Rows.Text(p.GetValueOrDefault("Style")) : "";
            (b.IsEnabled, b.Style) = (Rows.Enabled(p) && Rows.NonEmpty(p.GetValueOrDefault("NavigationLink")),
                (Style)PaneStyles[submit ? p.GetValueOrDefault("Operation") is "delete" ? "Delete" : style is "neutral" or "secondary" ? "Quiet" : "Submit"
                                         : current ? "Current" : "Navigation"]);
            if (style is "danger" or "warning" or "success")
                b.Background = BrushOf(style == "danger" ? "#A3312D" : style == "warning" ? "#8A5A00" : "#1F6B45");
            AutomationProperties.SetName(b, text);
            if (b is ItemButton shown) AutomationProperties.SetHelpText(b, string.Join(", ",
                new[] { shown.Subtext, shown.MessageText, shown.Date }.Where(t => t != "")));
            if (submit) pane?.Actions.Add((p.GetValueOrDefault("SubmitGroup"), Rows.Text(p.GetValueOrDefault("Operation")), b,
                p.GetValueOrDefault("NavigationLink")));
            else if (pane?.Flow is true && Rows.NonEmpty(p.GetValueOrDefault("NavigationLink"))) pane.ReadLinks.Add(b);
            if (submit) AutomationProperties.SetHelpText(b, Rows.Text(p.GetValueOrDefault("ConfirmationText")));
            if (current)
            {
                AutomationProperties.SetItemStatus(b, "Current");
                if (pane != null) pane.Selected = b;
            }
            Font(b, p.GetValueOrDefault("Font"));
            var fg = BrushOf(p.GetValueOrDefault("ForegroundColor"));
            if (fg != null) b.Foreground = fg;
            var bg = BrushOf(current ? p.GetValueOrDefault("SelectionColor") : p.GetValueOrDefault("BackgroundColor"));
            if (bg != null) b.Background = bg;
            b.Click += (s, e) => Activate(p, pane);
            return b;
        }

        /// <summary>IMenu: the view's Buttons, drawn in its chrome.</summary>
        public static FrameworkElement Menu(object[] row, Pane pane)
        {
            var m = new StackPanel { Orientation = Orientation.Horizontal, HorizontalAlignment = HorizontalAlignment.Right };
            if (Rows.Props(row).GetValueOrDefault("Buttons") is object[] buttons)
                foreach (var b in buttons)
                    if (b is object[] br) m.Children.Add(Draw(br, pane));
            return m;
        }

        /// <summary>IMenuButton: one action; a Submit sends the view's values with its link, as IListView.Submit does.</summary>
        public static FrameworkElement MenuButton(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var b = new WpfButton { Content = Rows.Text(p.GetValueOrDefault("Title")), Padding = new Thickness(8, 2, 8, 2), Margin = new Thickness(6, 0, 0, 0) };
            b.IsEnabled = Rows.Enabled(p) && Rows.NonEmpty(p.GetValueOrDefault("NavigationLink"));
            b.Click += (s, e) => Activate(p, pane);
            return b;
        }

        /// <summary>ISearchBox: its Placeholder and Text; a search follows its NavigationLink with the text appended.</summary>
        public static FrameworkElement SearchBox(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var t = new TextBox { Text = Rows.Text(p.GetValueOrDefault("Text")), VerticalContentAlignment = VerticalAlignment.Center, MinHeight = 24 };
            var placeholder = new TextBlock { Text = Rows.Text(p.GetValueOrDefault("Placeholder")), Foreground = Brushes.Gray,
                                              Margin = new Thickness(5, 0, 0, 0), VerticalAlignment = VerticalAlignment.Center, IsHitTestVisible = false };
            placeholder.Visibility = t.Text.Length == 0 ? Visibility.Visible : Visibility.Collapsed;
            t.TextChanged += (s, e) => placeholder.Visibility = t.Text.Length == 0 ? Visibility.Visible : Visibility.Collapsed;
            var link = p.GetValueOrDefault("NavigationLink");
            t.KeyDown += (s, e) =>
            {
                if (e.Key == Key.Enter) Follow(Rows.Concat(link, new List<object> { t.Text }), pane);
            };
            var g = new Grid();
            g.Children.Add(t);
            g.Children.Add(placeholder);
            return g;
        }

        /// <summary>IAlert: a Title and a Message over the screen.</summary>
        public static FrameworkElement Alert(object[] row, Pane pane)
        {
            var p = Rows.Props(row);
            var (background, foreground, mark) = Rows.Text(p.GetValueOrDefault("Outcome")) switch
            {
                "committed" => ("#E8F6EF", "#14583B", "✓"),
                "refused" => ("#FDEDEC", "#8E2624", "!"),
                "unavailable" => ("#FFF3DF", "#78420B", "!"),
                _ => ("#FFF4E5", "#5E4220", "")
            };
            var title = Rows.Text(p.GetValueOrDefault("Title"));
            var message = Rows.Text(p.GetValueOrDefault("Message"));
            if (p.GetValueOrDefault("Outcome") is "committed")
            {
                var target = p.GetValueOrDefault("Target") is object[] path
                    ? string.Join(" / ", path.OfType<string>().Where(s => !string.IsNullOrWhiteSpace(s))) : "";
                var state = Rows.Text(p.GetValueOrDefault("State"));
                if (!string.IsNullOrWhiteSpace(state)) target += (target.Length == 0 ? "" : " → ") + state;
                if (target.Length > 0) message += (message.Length == 0 ? "" : "   ·   ") + target;
            }
            var t = new TextBlock { TextWrapping = TextWrapping.Wrap, Foreground = BrushOf(foreground), FontSize = 15 };
            t.Inlines.Add(new System.Windows.Documents.Run((mark == "" ? "" : mark + "   ") + title) { FontWeight = FontWeights.SemiBold });
            if (message.Length > 0) t.Inlines.Add(new System.Windows.Documents.Run("   " + message));
            AutomationProperties.SetName(t, title + " " + message);
            AutomationProperties.SetLiveSetting(t, AutomationLiveSetting.Polite);
            return new Border { Child = t, Padding = new Thickness(16, 12, 16, 12), Background = BrushOf(background),
                BorderThickness = new Thickness(4, 0, 0, 0), BorderBrush = t.Foreground };
        }
    }

    /// <summary>An IButton with what an iFactr item shows: a DateText beside its Title, and a Subtext and a MessageText under it.</summary>
    internal sealed class ItemButton : WpfButton
    {
        public string Date { get; init; }
        public string Subtext { get; init; }
        public string MessageText { get; init; }

        /// <summary>A MessageText that is one line cut short takes two lines at most, and one that is whole what it needs.</summary>
        public double MessageHeight => MessageText.Length > 160 || MessageText.Contains('\n') ? double.PositiveInfinity : 36;

        /// <summary>The words a row is found by.</summary>
        internal static string Shown(WpfButton b) =>
            b is ItemButton item ? $"{b.Content}\n{item.Subtext}\n{item.MessageText}" : (string)b.Content;

        /// <summary>A date or a moment in the reader's own words. Any other value is shown as it is.</summary>
        internal static string DateText(string v) =>
            DateTime.TryParseExact(v, "yyyy-MM-dd", CultureInfo.InvariantCulture, DateTimeStyles.None, out var day) ? day.ToString("d") :
            v.Length > 10 && DateTimeOffset.TryParse(v, CultureInfo.InvariantCulture, DateTimeStyles.None, out var at) ? at.LocalDateTime.ToString("g") : v;
    }

    /// <summary>A placed row as lambda answers it: kind, x, y, w, h, properties; or kind, properties.</summary>
    public static class Rows
    {
        public static string KindOf(object[] row) => row.Length > 0 && row[0] is string s ? s : "";

        /// <summary>A row's properties by member: sixth on a placed row, second on an unplaced one.</summary>
        public static Dictionary<string, object> Props(object[] row)
        {
            var out_ = new Dictionary<string, object>();
            var list = row.Length >= 6 ? row[5] : row.Length >= 2 ? row[1] : null;
            if (list is object[] pairs)
                foreach (var pair in pairs)
                    if (pair is object[] pv && pv.Length >= 2 && pv[0] is string m) out_[m] = pv[1];
            return out_;
        }

        public static double Num(object n) => n switch
        {
            int i => i,
            long l => l,
            double d => d,
            string s when double.TryParse(s, NumberStyles.Float, CultureInfo.InvariantCulture, out var d2) => d2,
            _ => 0,
        };

        public static string Text(object v) => v switch
        {
            string s => s,
            int or long or double => Convert.ToString(v, CultureInfo.InvariantCulture),
            _ => "",
        };

        public static bool NonEmpty(object v) => v is object[] a && a.Length > 0;
        public static string Value(Dictionary<string, object> p, string name) =>
            Text(p.ContainsKey("Control") ? p.GetValueOrDefault("Text") : p.GetValueOrDefault(name));
        public static bool SliderRange(Dictionary<string, object> p, string value) =>
            int.TryParse(Text(p.GetValueOrDefault("MinValue")), out int lo) &&
            int.TryParse(Text(p.GetValueOrDefault("MaxValue")), out int hi) && lo < hi &&
            (value == "" || int.TryParse(value, out int n) && lo <= n && n <= hi);
        public static bool True(object v) => v is "true" or "T" or true;
        public static bool Enabled(Dictionary<string, object> props) =>
            !props.TryGetValue("IsEnabled", out var value) || True(value);

        public static object[] Concat(object link, List<object> more)
        {
            var all = new List<object>();
            if (link is object[] a) all.AddRange(a);
            all.AddRange(more);
            return all.ToArray();
        }
    }

    /// <summary>
    /// THE LAYOUT ENGINE, render:wpf: a screen's placed rows to its WPF view. Lambda decided every
    /// position (ui:arrange) and every color and font (each row's members), so this takes the
    /// first row, the view, as the container. A Flow frame gives the minimum rectangles of
    /// Core.Layout.flow. Keep the insets and gaps while WPF measures at the current viewport
    /// width. An absolute frame still permits overlapping elements on its canvas.
    /// </summary>
    public static class Screen
    {
        public static Controls.View Draw(object[] placed, Pane pane)
        {
            var view = placed.OfType<object[]>().FirstOrDefault(r => Rows.KindOf(r) == "listview")
                       ?? new object[] { "listview", 0, 0, 0, 0, new object[0] };
            var v = (Controls.View)Registry.Widgets["render:listview"](view, pane);
            v.Source = pane;
            v.Rows = placed;
            double bottom = 0;
            Controls.Fold fold = null;
            foreach (var r in placed.OfType<object[]>())
            {
                if (ReferenceEquals(r, view)) continue;
                var control = Controls.Draw(r, pane);
                if (v.Content is StackPanel && Rows.KindOf(r) == "sectionheader")
                {
                    fold = control is System.Windows.Controls.Button header ? new Controls.Fold(header) : null;
                    if (fold != null) v.Folds.Add(fold);
                }
                else fold?.Add(control);
                if (v.Content is StackPanel && r.Length >= 5)
                {
                    var x = Rows.Num(r[1]);
                    var y = Rows.Num(r[2]);
                    var right = Rows.Num(view[3]) - x - Rows.Num(r[3]);
                    control.Margin = new Thickness(x, y - bottom, right, 0);
                    control.MinHeight = Math.Max(control.MinHeight, Rows.Num(r[4]));
                    control.Width = control.Height = double.NaN;
                    bottom = y + Rows.Num(r[4]);
                }
                v.Content.Children.Add(control);
            }
            if (v.Content is StackPanel) v.Content.Margin = new Thickness(0, 0, 0, Math.Max(0, Rows.Num(view[4]) - bottom));
            v.Selected = pane?.Selected;
            if (pane?.ReadLinks.Count > LinkPages.Size)
                v.Pages = new LinkPages(v, pane.ReadLinks, (Style)Controls.PaneStyles["Back"]);
            return v;
        }
    }
}
