import java.nio.file.Files;
import java.nio.file.Paths;
import javax.swing.JButton;
import javax.swing.JTextField;
import javax.swing.SwingUtilities;

/** Exercise the Swing widgets on the same offline frame as Check.ps1. */
public class GuiCheck {
    static final String UPDATE = "[[\"submit\",[\"Record\",\"42\"],\"update\",[[\"revision\",\"a\"]]],[\"1\",\"draft\"],[\"2\",\"\"]]";
    static String sent = "";
    static boolean approved;

    static Gui.ViewPanel draw(String response, int status) {
        Gui.Frame frame = Gui.frameFrom(Gui.Json.parse(response), status);
        Gui.restoreFields(frame, Gui.Json.parse(UPDATE));
        return (Gui.ViewPanel) Gui.screen(frame.panes.get("detail"), new Gui.Pane("detail"));
    }

    static java.awt.Component item(Gui.ViewPanel view, int index) {
        return view.content.getComponent(view.content.getComponentCount() - index - 1);
    }

    static JTextField field(Gui.ViewPanel view, int index) {
        return (JTextField) item(view, index);
    }

    static void press(Gui.ViewPanel view, int index, String expected) {
        sent = "";
        ((JButton) item(view, index)).doClick(0);
        if (!expected.equals(sent)) throw new AssertionError("Button " + index + " sent '" + sent + "', expected '" + expected + "'");
    }

    static int measure(Gui.ViewPanel view, int width) {
        view.setSize(width, 520);
        Gui.layout(view);
        int height = item(view, 0).getHeight();
        if (item(view, 1).getY() < height + 12) throw new AssertionError("Overlapping flow rows");
        return height;
    }

    static void reply(String response, int status, String name, String note) {
        Gui.ViewPanel view = draw(response, status);
        if (!name.equals(field(view, 1).getText()) || !note.equals(field(view, 2).getText()) ||
                !"second".equals(field(view, 5).getText()) || !"event".equals(field(view, 11).getText()))
            throw new AssertionError("Draft crossed a command, resource or revision boundary");
    }

    static void check(String fixture) {
        Gui.ViewPanel view = draw(fixture, 200);
        Gui.NAVIGATOR = (address, origin) -> {
            if (!"detail".equals(origin)) throw new AssertionError("Unexpected source " + origin);
            sent = Gui.Json.write(address);
        };
        Gui.CONFIRM = (title, question) -> {
            if (!"Remove".equals(title) || !"Remove record 42?".equals(question)) throw new AssertionError("Lost confirmation text");
            return approved;
        };
        if (!"Name".equals(field(view, 1).getAccessibleContext().getAccessibleName())) throw new AssertionError("Missing accessible name");
        if (item(view, 3).isEnabled() || item(view, 8).isEnabled()) throw new AssertionError("Disabled control is active");
        field(view, 1).setText("");
        press(view, 4, "");
        field(view, 1).setText("draft");
        field(view, 2).setText("");
        if (measure(view, 230) <= measure(view, 760) || !sent.isEmpty()) throw new AssertionError("Resize did not reflow cleanly");
        press(view, 4, UPDATE);
        press(view, 6, "[[\"submit\",[\"Record\"],\"create\",[]],[\"1\",\"second\"]]");
        press(view, 7, "");
        approved = true;
        press(view, 7, "[[\"submit\",[\"Record\",\"42\"],\"delete\",[[\"revision\",\"a\"]]]]");
        press(view, 8, "");
        press(view, 9, "[\"Record\"]");
        press(view, 10, "[\"Record\",\"43\"]");
        press(view, 12, "[[\"submit\",\"Record\",\"42\",\"edit\"],[\"1\",\"event\"]]");
        reply(fixture, 422, "draft", "");
        reply(fixture.replace("\"42\"", "\"43\""), 422, "first", "old");
        reply(fixture.replace("\"revision\",\"a\"", "\"revision\",\"b\""), 422, "first", "old");
        reply(fixture, 409, "first", "old");
        reply(fixture, 200, "first", "old");
        Gui.ViewPanel multi = draw(fixture.replace("\"second\"", "\"one\\ntwo\\r\\nthree\""), 200);
        press(multi, 6, "[[\"submit\",[\"Record\"],\"create\",[]],[\"1\",\"one\\ntwo\\r\\nthree\"]]");
        Gui.ViewPanel refresh = draw(fixture, 200);
        if (refresh.restoreDrafts(view)) throw new AssertionError("Matching edit reported as cleared");
        press(refresh, 4, UPDATE);
        Gui.ViewPanel stale = draw(fixture.replace("\"revision\",\"a\"", "\"revision\",\"b\""), 200);
        if (!stale.restoreDrafts(view)) throw new AssertionError("Changed witness silently cleared an edit");
        if (!"first".equals(field(stale, 1).getText())) throw new AssertionError("Stale live draft");
        if (stale.restoreDrafts(draw(fixture, 200))) throw new AssertionError("Untouched form reported a loss");
        Gui.ViewPanel restricted = draw(fixture.replace("[\"SubmitKey\",\"1\"],[\"Text\",\"first\"]",
            "[\"SubmitKey\",\"1\"],[\"IsEnabled\",\"F\"],[\"Text\",\"first\"]"), 200);
        if (!restricted.restoreDrafts(view) || !"first".equals(field(restricted, 1).getText()) ||
                !"".equals(field(restricted, 2).getText())) throw new AssertionError("Field permission changed");
        Gui.ViewPanel removed = draw(fixture.replace("[\"SubmitKey\",\"1\"],[\"Text\",\"first\"]",
            "[\"Text\",\"first\"]"), 200);
        if (!removed.restoreDrafts(view)) throw new AssertionError("Removed field silently cleared an edit");

        approved = false;
        Gui.CONFIRM = (title, question) -> {
            if (!"Unsaved changes".equals(title) || !"Discard unsaved changes?".equals(question))
                throw new AssertionError("Wrong discard prompt");
            return approved;
        };
        Object update = Gui.Json.parse(UPDATE);
        Object[] parent = { "Record" };
        java.awt.Component[] visible = { view };
        if (Gui.canLeave(visible, parent, "master") || Gui.canLeave(visible, null, null)
                || !Gui.canLeave(visible, update, "detail") || Gui.canLeave(visible, update, "master")
                || Gui.canLeave(new java.awt.Component[] { refresh }, parent, "detail")
                || Gui.canLeave(new java.awt.Component[] { draw(fixture, 422) }, parent, "detail")
                || !Gui.canLeave(new java.awt.Component[] { stale }, parent, "detail"))
            throw new AssertionError("Cannot distinguish outstanding and submitted edits");
        field(view, 5).setText("other form");
        if (Gui.canLeave(visible, update, "detail")) throw new AssertionError("Lost another form");
        approved = true;
        if (!Gui.canLeave(visible, parent, "detail")) throw new AssertionError("Approved discard blocked");
        approved = false;
        field(view, 5).setText("second");
        field(view, 1).setText("first");
        field(view, 2).setText("old");
        if (!Gui.canLeave(visible, parent, "detail")) throw new AssertionError("Reverted change blocked navigation");
    }

    static void controls(String fixture) {
        Gui.ViewPanel v = draw(fixture, 200);
        String expected = "[[\"submit\",[\"Record\"],\"create\",[]],[\"1\",\"T\"],[\"2\",\"green\"],[\"3\",\"\"],[\"4\",\"2026-12-10\"],[\"5\",\"14:26\"],[\"6\",\"a\\nb\"],[\"7\",\"\"],[\"8\",\"one\"],[\"9\",\"two\"]]";
        if (!(item(v, 0) instanceof javax.swing.JCheckBox) || !(item(v, 1) instanceof javax.swing.JComboBox)
                || !(item(v, 2) instanceof javax.swing.JSlider) || !(item(v, 3) instanceof javax.swing.JFormattedTextField)
                || !(item(v, 4) instanceof javax.swing.JFormattedTextField) || !(item(v, 5) instanceof javax.swing.JScrollPane)
                || !(item(v, 6) instanceof javax.swing.JPasswordField) || field(v, 8).getHorizontalAlignment() != JTextField.RIGHT)
            throw new AssertionError("Wrong field control");
        sent = "";
        field(v, 7).postActionEvent();
        if (!sent.isEmpty()) throw new AssertionError("Next submitted a command");
        field(v, 8).postActionEvent();
        if (!expected.equals(sent)) throw new AssertionError("Wrong keyboard submission: " + sent);
        ((javax.swing.JCheckBox) item(v, 0)).setSelected(false);
        ((javax.swing.JComboBox<?>) item(v, 1)).setSelectedItem("red");
        ((javax.swing.JSlider) item(v, 2)).setValue(6);
        field(v, 6).setText("private");
        if (Gui.canLeave(new java.awt.Component[] { v }, null, null)) throw new AssertionError("Lost typed edits");
        Gui.ViewPanel next = draw(fixture, 200);
        if (!next.restoreDrafts(v)) throw new AssertionError("Cleared password went unnoticed");
        press(next, 9, expected.replace("\"T\"", "\"\"").replace("green", "red").replace("\"3\",\"\"", "\"3\",\"6\""));

        Object[] rows = java.util.Arrays.copyOf(v.rows, v.rows.length + 53);
        for (int i = 0; i < 53; i++)
            rows[v.rows.length + i] = new Object[] { "button", 8, 604 + i * 60, 404, 52, new Object[] {
                Gui.member("Title", "Link " + i), Gui.member("Selected", i == 52 ? "T" : "F"),
                Gui.member("NavigationLink", new Object[] { "Record", String.valueOf(i) }) } };
        Gui.ViewPanel paged = (Gui.ViewPanel) Gui.screen(rows, new Gui.Pane("detail"));
        if (paged.pages.start != 50 || !paged.current.isVisible()) throw new AssertionError("Selection not visible");
        paged.pages.previous.doClick(0);
        if (paged.pages.start != 0 || paged.current.isVisible()) throw new AssertionError("Previous page failed");
        paged.pages.search.setText("LINK 52");
        if (!paged.current.isVisible() || paged.pages.links.stream().filter(b -> b.isVisible()).count() != 1)
            throw new AssertionError("Search failed");
        press(paged, 9, expected);
        press(paged, 62, "[\"Record\",\"52\"]");
    }

    static void liveNotice(String fixture) {
        for (String[] start : new String[][] { { "", "[]" }, { "Record/a%2Fb%20c", "[\"Record\",\"a/b c\"]" },
                { "/Record/", "[\"Record\"]" }, { "[\"Record\",\"42\"]", "[\"Record\",\"42\"]" } })
            if (!start[1].equals(Gui.Json.write(Gui.address(start[0]))))
                throw new AssertionError("Address '" + start[0] + "' read as " + Gui.Json.write(Gui.address(start[0])));
        if (!"Saving changes…".equals(Gui.pendingTitle(Gui.Json.parse(UPDATE))) ||
                !"Creating record…".equals(Gui.pendingTitle(new Object[] { new Object[] { "submit", new Object[0], "create", new Object[0] } })) ||
                !"Deleting record…".equals(Gui.pendingTitle(new Object[] { new Object[] { "submit", new Object[0], "delete", new Object[0] } })) ||
                !"Applying transition…".equals(Gui.pendingTitle(new Object[] { new Object[] { "submit", "Record", "42", "edit" } })) ||
                Gui.pendingTitle(new Object[] { "submit", "42" }) != null)
            throw new AssertionError("Incorrect pending feedback");
        Gui.Platform p = new Gui.Platform(1100, Gui.registeredNames());
        javax.swing.JPanel alerts = new javax.swing.JPanel(new java.awt.BorderLayout());
        javax.swing.JPanel panes = new javax.swing.JPanel();
        p.accept(Gui.frameFrom(Gui.Json.parse(fixture), 200));
        Gui.updateViews(p, alerts, panes, false);
        Gui.ViewPanel view = (Gui.ViewPanel) panes.getComponent(0);
        field(view, 1).setText("unsaved");
        Gui.Frame changed = Gui.frameFrom(Gui.Json.parse(fixture.replace("\"revision\",\"a\"", "\"revision\",\"b\"")), 200);
        changed.alert = new Object[] { "alert", new Object[] {
            Gui.member("Title", "Server"), Gui.member("Message", "Updated") } };
        p.acceptLive(changed);
        Gui.updateViews(p, alerts, panes, true);
        String notice = "Unsaved changes The form changed. Some unsaved edits were cleared. Review the current values before submitting.";
        if (alerts.getComponentCount() != 2 ||
                !"Server Updated".equals(alerts.getComponent(0).getAccessibleContext().getAccessibleName()) ||
                !notice.equals(alerts.getComponent(1).getAccessibleContext().getAccessibleName()))
            throw new AssertionError("Missing server message or live warning");
        Gui.updateViews(p, alerts, panes, true);
        if (alerts.getComponentCount() != 2) throw new AssertionError("Repeated refresh lost or duplicated the notice");
        Gui.updateViews(p, alerts, panes, false);
        if (alerts.getComponentCount() != 1) throw new AssertionError("Manual navigation retained the notice");
        field((Gui.ViewPanel) panes.getComponent(0), 1).setText("unsaved");
        p.acceptLive(new Gui.Frame());
        Gui.updateViews(p, alerts, panes, true);
        if (panes.getComponentCount() != 0 || alerts.getComponentCount() != 2)
            throw new AssertionError("Removed pane silently cleared an edit");
    }

    public static void main(String[] args) throws Exception {
        String fixture = Files.readString(Paths.get(args[0]));
        String fields = Files.readString(Paths.get(args[0]).resolveSibling("fields.json"));
        SwingUtilities.invokeAndWait(() -> { check(fixture); controls(fields); liveNotice(fixture); });
        if (args.length > 1 && "--events".equals(args[1])) stream(fixture);
        System.out.println("Swing frame checks passed");
    }

    static void stream(String fixture) throws Exception {
        Gui.Platform p = new Gui.Platform(780, Gui.registeredNames());
        p.transport = new Gui.RemoteTransport(Gui.serveBase());
        p.accept(Gui.frameFrom(Gui.Json.parse(fixture), 200));
        java.util.concurrent.CountDownLatch reads = new java.util.concurrent.CountDownLatch(2);
        Gui.LiveFrames[] stream = new Gui.LiveFrames[1];
        StringBuilder failures = new StringBuilder();
        SwingUtilities.invokeAndWait(() -> {
            Gui.ViewPanel prior = draw(fixture, 200);
            field(prior, 1).setText("unsent");
            stream[0] = new Gui.LiveFrames(p, f -> {
                Gui.ViewPanel next = (Gui.ViewPanel) Gui.screen(f.panes.get("detail"), new Gui.Pane("detail"));
                if (next.restoreDrafts(prior) != (reads.getCount() == 1)) failures.append("Incorrect draft warning");
                String expected = reads.getCount() == 2 ? "unsent" : "changed";
                if (!expected.equals(field(next, 1).getText())) failures.append("Expected ").append(expected);
                reads.countDown();
            });
        });
        try {
            if (!reads.await(15, java.util.concurrent.TimeUnit.SECONDS)) throw new AssertionError("Live reads timed out");
            if (failures.length() > 0) throw new AssertionError(failures);
        } finally { SwingUtilities.invokeAndWait(() -> stream[0].close()); }
    }
}
