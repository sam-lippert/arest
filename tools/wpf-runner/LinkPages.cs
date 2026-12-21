using System;
using System.Collections.Generic;
using System.Linq;
using System.Windows;
using System.Windows.Automation;
using System.Windows.Controls;
using System.Windows.Input;

namespace Arest.Wpf
{
    /// <summary>Filter only server-issued read links. Fields and submit controls
    /// stay in the same visual tree while the user changes pages.</summary>
    internal sealed class LinkPages
    {
        internal const int Size = 50;
        internal readonly TextBox Search = new() { MinHeight = 32, VerticalContentAlignment = VerticalAlignment.Center };
        readonly Button Previous = new() { Content = "Previous" };
        readonly Button Next = new() { Content = "Next" };
        readonly TextBlock Count = new() { HorizontalAlignment = HorizontalAlignment.Center, VerticalAlignment = VerticalAlignment.Center };
        readonly Controls.View View;
        readonly List<Button> Links;
        int Start;

        internal LinkPages(Controls.View view, List<Button> links, Style style)
        {
            View = view;
            Links = links;
            var bar = new StackPanel { Margin = new Thickness(8, 6, 8, 0) };
            var filter = new DockPanel();
            var caption = new Label { Content = "Find links", Target = Search, VerticalAlignment = VerticalAlignment.Center };
            AutomationProperties.SetName(Search, "Find links");
            AutomationProperties.SetLiveSetting(Count, AutomationLiveSetting.Polite);
            Search.TextChanged += (_, _) => Show(0);
            Search.KeyDown += (_, e) => { if (e.Key == Key.Escape) Search.Clear(); };
            Previous.Style = Next.Style = style;
            Previous.Click += (_, _) => Show(Start - Size);
            Next.Click += (_, _) => Show(Start + Size);
            filter.Children.Add(caption);
            filter.Children.Add(Search);
            bar.Children.Add(filter);
            DockPanel.SetDock(Next, Dock.Right);
            bar.Children.Add(new DockPanel { Children = { Previous, Next, Count } });
            view.Header.Children.Add(bar);
            Show(Math.Max(0, links.IndexOf(view.Selected as Button)) / Size * Size, false);
        }

        internal void Restore(LinkPages prior)
        {
            Search.Text = prior.Search.Text;
            Show(prior.Start, false);
        }

        void Show(int start, bool scroll = true)
        {
            var query = Search.Text.Trim();
            var matches = Links.Where(b => ((string)b.Content).Contains(query, StringComparison.OrdinalIgnoreCase)).ToList();
            Start = Math.Clamp(start, 0, Math.Max(0, matches.Count - 1) / Size * Size);
            var page = matches.Skip(Start).Take(Size).ToHashSet();
            foreach (var b in Links) b.Visibility = page.Contains(b) ? Visibility.Visible : Visibility.Collapsed;
            Previous.IsEnabled = Start > 0;
            Next.IsEnabled = Start + Size < matches.Count;
            Count.Text = matches.Count == 0 ? "No matches" : $"{Start + 1}–{Start + page.Count} of {matches.Count}";
            if (scroll && page.Count > 0) matches[Start].BringIntoView();
        }
    }
}
