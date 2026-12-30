import java.awt.BorderLayout;
import java.awt.Color;
import java.awt.Component;
import java.awt.Container;
import java.awt.Cursor;
import java.awt.Dimension;
import java.awt.FlowLayout;
import java.awt.Font;
import java.awt.Graphics;
import java.awt.Graphics2D;
import java.awt.Image;
import java.awt.RenderingHints;
import java.awt.event.MouseAdapter;
import java.awt.event.MouseEvent;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import javax.swing.BorderFactory;
import javax.swing.BoxLayout;
import javax.swing.ImageIcon;
import javax.swing.JButton;
import javax.swing.JCheckBox;
import javax.swing.JComboBox;
import javax.swing.JComponent;
import javax.swing.JFormattedTextField;
import javax.swing.JFrame;
import javax.swing.JLabel;
import javax.swing.JOptionPane;
import javax.swing.JPanel;
import javax.swing.JPasswordField;
import javax.swing.JScrollPane;
import javax.swing.JSlider;
import javax.swing.JTextArea;
import javax.swing.JTextField;
import javax.swing.SwingUtilities;
import javax.swing.UIManager;
import javax.swing.text.JTextComponent;

// THE SWING CONTAINER: a shim that registers its paired controls, hands each
// event to lambda and draws what lambda answers, and nothing else. There is a
// registration surface per platform -- Slint in Rust, WPF in C#, React for the
// web -- and any host language registers through the same surface. This is the
// Java one, and it holds the same four things:
//
//   - THE REGISTRATION: one widget per iFactr interface lambda places,
//     render:<kind>, and its own layout engine, render:swing
//     (metamodel/resolution.md declares each, named as iFactr names it).
//   - ITS IPlatformDefaults: the Swing look and feel's own fonts and the
//     iFactr margins, so lambda places and measures this platform's screen.
//   - THE ONE CALL: navigate, the request
//     <stacks, address, widths, registered, defaults, from, app> and the answer
//     <stacks, style, panes, unpaired, alert> (the note above DEF("navigate")),
//     handed to the transport this container registered (AREST_TRANSPORT): remote,
//     POST /navigate on a serving host, or local, the host in this process.
//     The App is the one this container was opened at, by its id (AREST_APP):
//     lambda roots every navigation there. A transition this container fires
//     names the host's login (AREST_LOGIN) as the actor, an Admin approving a
//     draft as that Admin.
//   - THE STACKS, the platform's form factor, carried from one answer to the
//     next request.
//
// Each request carries the names registered here. The client declines to draw
// a frame with unpaired controls. Submit buttons append the values of their
// fields to the supplied link. The application judges the write and returns
// the frame to display. Only paths returned by the server enter history.
public class Gui {

    // ---- THE REGISTRATION -------------------------------------------------

    static final String TOOLKIT = "swing";
    static final String LAYOUT_ENGINE = "render:swing";
    static final String[] CONTROL_KINDS = {
        "listview", "sectionheader", "gridcell", "label", "richcontentcell", "textbox",
        "passwordbox", "textarea", "datepicker", "timepicker", "selectlist", "switch",
        "slider", "image", "button", "menu", "menubutton", "searchbox", "alert", "tabview", "tabitem" };

    /** register(control, impl) IS the pairing (iFactr's IPairable): a placed row to its Swing component. */
    interface Widget { JComponent draw(Object[] row, Pane pane); }

    static final Map<String, Widget> WIDGETS = new LinkedHashMap<String, Widget>();
    static {
        WIDGETS.put("render:listview", Gui::listView);
        WIDGETS.put("render:sectionheader", Gui::sectionHeader);
        WIDGETS.put("render:gridcell", Gui::gridCell);
        WIDGETS.put("render:label", Gui::label);
        WIDGETS.put("render:richcontentcell", Gui::richContentCell);
        WIDGETS.put("render:textbox", Gui::textBox);
        WIDGETS.put("render:passwordbox", Gui::passwordBox);
        WIDGETS.put("render:textarea", Gui::textArea);
        WIDGETS.put("render:datepicker", (row, pane) -> formatted(row, pane, "Date", "yyyy-MM-dd"));
        WIDGETS.put("render:timepicker", (row, pane) -> formatted(row, pane, "Time", "HH:mm"));
        WIDGETS.put("render:selectlist", Gui::selectList);
        WIDGETS.put("render:switch", Gui::switchBox);
        WIDGETS.put("render:slider", Gui::slider);
        WIDGETS.put("render:image", Gui::image);
        WIDGETS.put("render:button", Gui::button);
        WIDGETS.put("render:menu", Gui::menu);
        WIDGETS.put("render:menubutton", Gui::menuButton);
        WIDGETS.put("render:searchbox", Gui::searchBox);
        WIDGETS.put("render:alert", Gui::alert);
        WIDGETS.put("render:tabview", Gui::tabView);
        WIDGETS.put("render:tabitem", Gui::tabItem);
        // the table cannot drift from the list: a kind with no widget refuses here, at load
        for (String kind : CONTROL_KINDS)
            if (!WIDGETS.containsKey("render:" + kind))
                throw new IllegalStateException("no widget paired to render:" + kind);
    }

    /** Every name this container registers: the widgets, then the layout engine. */
    static List<String> registeredNames() {
        List<String> names = new ArrayList<String>(WIDGETS.keySet());
        names.add(LAYOUT_ENGINE);
        return names;
    }

    // ---- ITS IPlatformDefaults --------------------------------------------

    static Object[] fontOf(Font f) {
        return new Object[] { f.getFamily(), Long.valueOf(f.getSize()), f.isBold() ? "bold" : "normal" };
    }

    static Object[] member(String name, Object value) { return new Object[] { name, value }; }

    /**
     * IPlatformDefaults, member by member: the margins and spacings of the
     * iFactr bindings, and a font for each use from the look and feel this
     * container draws with, so a row's font is the one its widget shows.
     */
    static Object[] platformDefaults() {
        Font label = UIManager.getFont("Label.font");
        Font text = UIManager.getFont("TextField.font");
        Font button = UIManager.getFont("Button.font");
        Font combo = UIManager.getFont("ComboBox.font");
        Font area = UIManager.getFont("TextArea.font");
        Font small = label.deriveFont(Math.max(9f, label.getSize2D() - 1f));
        return new Object[] {
            member("LeftMargin", 8), member("RightMargin", 8), member("TopMargin", 8), member("BottomMargin", 8),
            member("LargeHorizontalSpacing", 10), member("SmallHorizontalSpacing", 4),
            member("LargeVerticalSpacing", 10), member("SmallVerticalSpacing", 4),
            member("CellHeight", 40),
            member("ButtonFont", fontOf(button)),
            member("DateTimePickerFont", fontOf(text)),
            member("HeaderFont", fontOf(small)),
            member("LabelFont", fontOf(label)),
            member("MessageBodyFont", fontOf(area)),
            member("MessageTitleFont", fontOf(label.deriveFont(Font.BOLD))),
            member("SectionHeaderFont", fontOf(small)),
            member("SectionFooterFont", fontOf(small)),
            member("SelectListFont", fontOf(combo)),
            member("SmallFont", fontOf(small)),
            member("TabFont", fontOf(small)),
            member("TextBoxFont", fontOf(text)),
            member("ValueFont", fontOf(label)),
        };
    }

    // ---- THE ROWS ---------------------------------------------------------

    static String kindOf(Object[] row) { return row.length > 0 && row[0] instanceof String ? (String) row[0] : ""; }

    /** A row's properties by member: sixth on a placed row, second on an unplaced one. */
    static Map<String, Object> props(Object[] row) {
        Map<String, Object> out = new LinkedHashMap<String, Object>();
        Object list = row.length >= 6 ? row[5] : (row.length >= 2 ? row[1] : null);
        if (list instanceof Object[])
            for (Object pair : (Object[]) list)
                if (pair instanceof Object[] && ((Object[]) pair).length >= 2 && ((Object[]) pair)[0] instanceof String)
                    out.put((String) ((Object[]) pair)[0], ((Object[]) pair)[1]);
        return out;
    }

    static int num(Object n) {
        if (n instanceof Number) return ((Number) n).intValue();
        try { return (int) Math.round(Double.parseDouble(String.valueOf(n))); } catch (NumberFormatException e) { return 0; }
    }

    static String text(Object v) {
        if (v instanceof String) return (String) v;
        if (v instanceof Number) return String.valueOf(v);
        return "";
    }

    static boolean nonEmpty(Object v) { return v instanceof Object[] && ((Object[]) v).length > 0; }
    static boolean flag(Object v) { return Boolean.TRUE.equals(v) || "T".equals(v) || "true".equals(v); }
    static boolean enabled(Map<String, Object> p) { return !p.containsKey("IsEnabled") || flag(p.get("IsEnabled")); }

    // Resource captions are text, even if a value starts with Swing's HTML marker.
    static JLabel plainLabel(String text) {
        JLabel l = new JLabel();
        l.putClientProperty("html.disable", true);
        l.setText(text);
        return l;
    }

    static JButton plainButton(String text) {
        JButton b = new JButton();
        b.putClientProperty("html.disable", true);
        b.setText(text);
        return b;
    }

    /** A date or a moment in the reader's own words. Any other value is shown as it is. */
    static String dateText(String v) {
        try {
            if (v.length() == 10) return java.time.LocalDate.parse(v).format(java.time.format.DateTimeFormatter.ofLocalizedDate(java.time.format.FormatStyle.MEDIUM));
            return java.time.OffsetDateTime.parse(v.replace(' ', 'T')).atZoneSameInstant(java.time.ZoneId.systemDefault())
                .format(java.time.format.DateTimeFormatter.ofLocalizedDateTime(java.time.format.FormatStyle.MEDIUM, java.time.format.FormatStyle.SHORT));
        } catch (java.time.DateTimeException e) { return v; }
    }

    /** Text in lines no wider than a width, its own line breaks kept, and what is past the last of them left out. */
    static List<String> wrapped(String text, java.awt.FontMetrics fm, int width, int most) {
        List<String> out = new ArrayList<String>();
        for (String line : text.strip().split("\\R")) {
            StringBuilder now = new StringBuilder();
            for (String word : line.split(" ")) {
                if (now.length() > 0 && fm.stringWidth(now + " " + word) > width) { out.add(now.toString()); now.setLength(0); }
                if (now.length() > 0) now.append(' ');
                now.append(word);
            }
            out.add(now.toString());
        }
        if (out.size() <= most) return out;
        List<String> shown = new ArrayList<String>(out.subList(0, most));
        shown.set(most - 1, shown.get(most - 1) + " …");
        return shown;
    }

    /** An IButton with what an iFactr item shows: a DateText beside its Title, and a Subtext and a MessageText under it. A
     *  MessageText that is one line cut short takes two lines at most, and one that is whole takes what it needs. */
    static final class ItemButton extends JButton implements Measured {
        final String date;
        final List<String> under = new ArrayList<String>();
        final String message;

        ItemButton(Map<String, Object> p) {
            putClientProperty("html.disable", true);
            setText(text(p.get("Title")));
            date = dateText(text(p.get("DateText")));
            if (!text(p.get("Subtext")).isEmpty()) under.add(text(p.get("Subtext")));
            message = text(p.get("MessageText"));
            getAccessibleContext().setAccessibleDescription(String.join(", ", under) + (message.isEmpty() ? "" : ", " + message)
                + (date.isEmpty() ? "" : ", " + date));
        }
        static boolean shown(Map<String, Object> p) {
            return p.containsKey("Subtext") || p.containsKey("DateText") || p.containsKey("MessageText");
        }
        Font small() { return getFont().deriveFont(Font.PLAIN, getFont().getSize2D() - 2f); }
        int line(Font f) { return getFontMetrics(f).getHeight() + 2; }

        List<String> message(int width) {
            if (message.isEmpty()) return new ArrayList<String>();
            boolean whole = message.length() > 160 || message.indexOf('\n') >= 0;
            return wrapped(message, getFontMetrics(small()), Math.max(40, width), whole ? 60 : 2);
        }
        public int heightFor(int width) {
            java.awt.Insets in = getInsets();
            int lines = under.size() + message(width - in.left - in.right).size();
            return Math.max(52, in.top + in.bottom + 14 + line(getFont()) + lines * line(small()));
        }
        @Override public Dimension getPreferredSize() {
            int width = super.getPreferredSize().width;
            return new Dimension(width, heightFor(getWidth() > 0 ? getWidth() : Math.max(width, 600)));
        }
        @Override protected void paintComponent(Graphics g) {
            java.awt.Graphics2D d = (java.awt.Graphics2D) g.create();
            d.setRenderingHint(java.awt.RenderingHints.KEY_TEXT_ANTIALIASING, java.awt.RenderingHints.VALUE_TEXT_ANTIALIAS_LCD_HRGB);
            d.setColor(getBackground());
            d.fillRect(0, 0, getWidth(), getHeight());
            java.awt.Insets in = getInsets();
            Font small = small();
            Color quiet = new Color(0x5B6B78);
            int width = getWidth() - in.left - in.right, y = in.top + 7 + getFontMetrics(getFont()).getAscent();
            int beside = date.isEmpty() ? 0 : getFontMetrics(small).stringWidth(date);
            draw(d, date, small, quiet, in.left + width - beside, y, beside + 1);
            draw(d, getText(), getFont(), getForeground(), in.left, y, width - (beside == 0 ? 0 : beside + 14));
            y += getFontMetrics(getFont()).getDescent() + 2;
            for (String text : under) {
                draw(d, text, small, quiet, in.left, y + getFontMetrics(small).getAscent(), width);
                y += line(small);
            }
            for (String text : message(width)) {
                draw(d, text, small, new Color(0x33424F), in.left, y + getFontMetrics(small).getAscent(), width);
                y += line(small);
            }
            if (isFocusOwner()) {
                d.setColor(getForeground());
                d.drawRect(1, 1, getWidth() - 3, getHeight() - 4);
            }
            d.dispose();
        }
        void draw(java.awt.Graphics2D d, String text, Font f, Color c, int x, int y, int width) {
            d.setFont(f);
            d.setColor(c);
            d.drawString(javax.swing.SwingUtilities.layoutCompoundLabel(this, d.getFontMetrics(), text, null, CENTER, LEFT, CENTER, RIGHT,
                new java.awt.Rectangle(0, 0, Math.max(0, width), 1000), new java.awt.Rectangle(), new java.awt.Rectangle(), 0), x, y);
        }
    }

    static Color color(Object v) {
        String s = text(v);
        if (s.isEmpty()) return null;
        try { return Color.decode(s); } catch (NumberFormatException e) { return null; }
    }

    static Font font(Object v, Font fallback) {
        if (!(v instanceof Object[]) || ((Object[]) v).length < 2) return fallback;
        Object[] f = (Object[]) v;
        return new Font(text(f[0]), "bold".equals(f.length > 2 ? f[2] : null) ? Font.BOLD : Font.PLAIN, num(f[1]));
    }

    static void place(JComponent c, Object[] row) {
        if (row.length >= 5) c.setBounds(num(row[1]), num(row[2]), num(row[3]), num(row[4]));
    }

    /** Draw one row through the widget paired to its kind; a kind with none is a refusal, never a blank. */
    static JComponent draw(Object[] row, Pane pane) {
        Widget w = WIDGETS.get("render:" + kindOf(row));
        if (w == null)
            throw new IllegalStateException("no widget paired to render:" + kindOf(row)
                + "; lambda placed a control this container does not have");
        JComponent c = w.draw(row, pane);
        if (!enabled(props(row))) c.setEnabled(false);
        place(c, row);
        return c;
    }

    static Object[] concat(Object link, List<Object> more) {
        List<Object> all = new ArrayList<Object>();
        if (link instanceof Object[]) for (Object o : (Object[]) link) all.add(o);
        all.addAll(more);
        return all.toArray();
    }

    // ---- THE PANE: where a navigation comes from, and what a Submit sends --

    static final class Pane {
        final String name;
        Color separator;
        boolean flow;
        /** <SubmitKey, control, SubmitGroup, Required, SendEmpty, Operation>, in placement order. */
        final List<Object[]> submits = new ArrayList<Object[]>();
        final List<JButton> actions = new ArrayList<>();
        Pane(String name) { this.name = name; }

        void submits(Map<String, Object> p, JComponent control) {
            if (p.get("Label") instanceof String) {
                String label = (String) p.get("Label");
                control.getAccessibleContext().setAccessibleName(label);
                if (control.getToolTipText() == null) control.setToolTipText(label);
            }
            List<String> help = new ArrayList<>();
            if (flag(p.get("Required"))) help.add("Required");
            for (String hint : new String[] { "Placeholder", "Format", "Expression" })
                if (!text(p.get(hint)).isEmpty()) help.add(text(p.get(hint)));
            if (!help.isEmpty()) {
                String hint = String.join(" · ", help);
                control.getAccessibleContext().setAccessibleDescription(hint);
                control.setToolTipText(hint);
            }
            if (!enabled(p)) control.setEnabled(false);
            Object key = p.get("SubmitKey");
            if (!(key instanceof String)) return;
            Object group = p.get("SubmitGroup");
            String operation = text(p.get("Operation"));
            submits.add(new Object[] { key, control, group, flag(p.get("Required")), "F".equals(p.get("Required")), operation });
            if (flow && enabled(p)) {
                if (control instanceof JPasswordField) {
                    // Track edits without retaining another copy of the secret.
                    javax.swing.text.Document doc = ((JPasswordField) control).getDocument();
                    boolean initiallyEmpty = doc.getLength() == 0;
                    doc.addDocumentListener(new javax.swing.event.DocumentListener() {
                        private void changed() { control.putClientProperty("edited", !initiallyEmpty || doc.getLength() > 0); }
                        public void insertUpdate(javax.swing.event.DocumentEvent e) { changed(); }
                        public void removeUpdate(javax.swing.event.DocumentEvent e) { changed(); }
                        public void changedUpdate(javax.swing.event.DocumentEvent e) { changed(); }
                    });
                } else control.putClientProperty("baseline", p.getOrDefault("_DraftBaseline", fieldValue(control, operation)));
            }
            if (!(control instanceof JTextField)) return;
            ((JTextField) control).addActionListener(event -> {
                if ("next".equals(p.get("KeyboardReturnType"))) {
                    for (Object[] field : submits) {
                        JComponent target = (JComponent) field[1];
                        if (java.util.Objects.equals(group, field[2]) && operation.equals(field[5]) &&
                                field[0].equals(p.get("NextField")) && target.isEnabled()) {
                            target.scrollRectToVisible(new java.awt.Rectangle(target.getSize()));
                            target.requestFocusInWindow();
                            return;
                        }
                    }
                } else if ("go".equals(p.get("KeyboardReturnType"))) {
                    for (JButton button : actions)
                        if (java.util.Objects.equals(group, button.getClientProperty("SubmitGroup")) &&
                                operation.equals(button.getClientProperty("Operation")) && button.isEnabled()) {
                            button.doClick(0);
                            return;
                        }
                }
            });
        }

        static String fieldValue(JComponent c, String operation) {
            if (c instanceof JCheckBox) return ((JCheckBox) c).isSelected() ? (operation.isEmpty() ? "true" : "T") : "";
            if (c instanceof JComboBox) return text(((JComboBox<?>) c).getSelectedItem());
            if (c instanceof JSlider) return c.getClientProperty("original") instanceof String ?
                (String) c.getClientProperty("original") : String.valueOf(((JSlider) c).getValue());
            if (c instanceof JPasswordField) return new String(((JPasswordField) c).getPassword());
            if (c instanceof JTextComponent && ((JTextComponent) c).isEditable()) return ((JTextComponent) c).getText();
            return null;
        }

        static boolean edited(Object[] field) {
            JComponent c = (JComponent) field[1];
            if (c instanceof JPasswordField) return Boolean.TRUE.equals(c.getClientProperty("edited"));
            Object baseline = c.getClientProperty("baseline");
            return baseline != null && !baseline.equals(fieldValue(c, (String) field[5]));
        }

        boolean hasEdits() { return submits.stream().anyMatch(Pane::edited); }

        boolean wouldDiscard(Object address, String from) {
            Object[] sent = address instanceof Object[] ? (Object[]) address : new Object[0];
            for (Object[] s : submits) {
                if (!edited(s)) continue;
                // Only edits in the submitted command travel with a write.
                if (name.equals(from) && sent.length > 0 && sent[0] instanceof Object[] &&
                        actions.stream().anyMatch(b -> java.util.Objects.equals(s[2], b.getClientProperty("SubmitGroup")) &&
                            s[5].equals(b.getClientProperty("Operation")) && java.util.Objects.deepEquals(
                                b.getClientProperty("NavigationLink"), new Object[] { sent[0] })) &&
                        java.util.Arrays.stream(sent).skip(1).anyMatch(pair -> pair instanceof Object[] &&
                            ((Object[]) pair).length == 2 && s[0].equals(((Object[]) pair)[0]))) continue;
                return true;
            }
            return false;
        }

        /**
         * IListView.GetSubmissionValues: each control carrying a SubmitKey as a
         * <key, value> pair. Explicit optional inputs may clear an existing
         * value. Read-only labels and disabled fields supply no parameter.
         */
        List<Object> submissionValues(Object group, String operation) {
            List<Object> pairs = new ArrayList<Object>();
            for (Object[] s : submits) {
                if (!java.util.Objects.equals(group, s[2]) || !operation.equals(s[5])) continue;
                JComponent c = (JComponent) s[1];
                if (!c.isEnabled()) continue;
                String v = fieldValue(c, operation);
                if (v == null) continue;
                if (Boolean.TRUE.equals(s[3]) && v.trim().isEmpty()) {
                    c.scrollRectToVisible(new java.awt.Rectangle(c.getSize()));
                    c.requestFocusInWindow();
                    return null;
                }
                if (!Boolean.TRUE.equals(s[4]) && v.isEmpty()) continue;
                pairs.add(new Object[] { s[0], v });
            }
            return pairs;
        }
    }

    /** The event half of the shim: a container that hands its events to lambda sets this. */
    interface Navigator { void go(Object address, String from); }
    static Navigator NAVIGATOR = (address, from) -> {};
    static java.util.function.BiPredicate<String, String> CONFIRM = (title, question) -> {
        if (java.awt.GraphicsEnvironment.isHeadless()) return false;
        Object[] buttons = { UIManager.getString("OptionPane.okButtonText"), UIManager.getString("OptionPane.cancelButtonText") };
        return JOptionPane.showOptionDialog(null, plainLabel(question), title, JOptionPane.OK_CANCEL_OPTION,
            JOptionPane.WARNING_MESSAGE, null, buttons, buttons[1]) == 0;
    };

    static void follow(Object address, Pane pane) {
        if (nonEmpty(address)) NAVIGATOR.go(address, pane == null ? null : pane.name);
    }

    static boolean canLeave(Component[] views, Object address, String from) {
        for (Component view : views)
            if (view instanceof ViewPanel && ((ViewPanel) view).source.wouldDiscard(address, from))
                return CONFIRM.test("Unsaved changes", "Discard unsaved changes?");
        return true;
    }

    // ---- THE WIDGETS: one per iFactr interface ----------------------------

    /** A control whose height depends on the width that it is given. */
    interface Measured { int heightFor(int width); }

    /**
     * An IRichContentCell of Lines, each a label with its value beside it. A value is wrapped text, which a person can
     * select and copy, and a moment is shown in the reader's own time. A value with an address is a link to its page.
     */
    static final class LinesCell extends JPanel implements Measured {
        static final int GAP = 6;
        final List<JLabel> labels = new ArrayList<JLabel>();
        final List<JTextArea> values = new ArrayList<JTextArea>();

        LinesCell(Object[] lines, Font font, Pane pane) {
            super(null);
            setOpaque(false);
            setBorder(BorderFactory.createEmptyBorder(8, 8, 8, 8));
            for (Object line : lines) {
                Object[] pair = (Object[]) line;
                JLabel label = plainLabel(text(pair[0]));
                label.setFont(font.deriveFont(Font.PLAIN, 14f));
                label.setForeground(new Color(0x5B6B78));
                label.setToolTipText(label.getText());
                JTextArea value = new JTextArea(dateText(text(pair[1])));
                value.setEditable(false);
                value.setLineWrap(true);
                value.setWrapStyleWord(true);
                value.setOpaque(false);
                value.setBorder(null);
                value.setFont(font.deriveFont(15f));
                value.setForeground(new Color(0x1D3346));
                value.getAccessibleContext().setAccessibleName(label.getText());
                if (pair.length > 2 && nonEmpty(pair[2])) {
                    value.setForeground(new Color(0x145A96));
                    value.setCursor(Cursor.getPredefinedCursor(Cursor.HAND_CURSOR));
                    value.addMouseListener(new MouseAdapter() {
                        @Override public void mouseClicked(MouseEvent e) {
                            if (value.getSelectedText() == null) follow(pair[2], pane);
                        }
                    });
                    value.getInputMap().put(javax.swing.KeyStroke.getKeyStroke("ENTER"), "follow");
                    value.getActionMap().put("follow", new javax.swing.AbstractAction() {
                        @Override public void actionPerformed(java.awt.event.ActionEvent e) { follow(pair[2], pane); }
                    });
                }
                labels.add(label);
                values.add(value);
                add(label);
                add(value);
            }
        }
        /** The labels share one column, as wide as the widest of them and no wider than two fifths of the page. */
        int column(int inner) {
            int widest = 0;
            for (JLabel label : labels) widest = Math.max(widest, label.getPreferredSize().width);
            return Math.min(widest, inner * 2 / 5) + 16;
        }
        int measure(int width, boolean arrange) {
            java.awt.Insets in = getInsets();
            int inner = Math.max(1, width - in.left - in.right), column = column(inner), y = in.top;
            for (int i = 0; i < values.size(); i++) {
                int beside = Math.max(1, inner - column), h = Math.max(textHeight(values.get(i), beside), labels.get(i).getPreferredSize().height);
                if (arrange) {
                    labels.get(i).setBounds(in.left, y, column - 16, labels.get(i).getPreferredSize().height);
                    values.get(i).setBounds(in.left + column, y, beside, h);
                }
                y += h + GAP;
            }
            return y - (values.isEmpty() ? 0 : GAP) + in.bottom;
        }
        public int heightFor(int width) { return measure(width, false); }
        @Override public void doLayout() { measure(getWidth(), true); }
        @Override public Dimension getPreferredSize() { return new Dimension(200, heightFor(getWidth() > 0 ? getWidth() : 600)); }
    }

    /** The height of a wrapped text at a width. */
    static int textHeight(JTextArea text, int width) {
        java.awt.Insets insets = text.getInsets();
        javax.swing.text.View lines = text.getUI().getRootView(text);
        lines.setSize(Math.max(1, width - insets.left - insets.right), Integer.MAX_VALUE);
        return insets.top + (int) Math.ceil(lines.getPreferredSpan(javax.swing.text.View.Y_AXIS)) + insets.bottom;
    }

    /** The rows under a section header that shows its header alone until a person opens it. */
    static final class Fold {
        final JButton header;
        final String title;
        final List<JComponent> rows = new ArrayList<JComponent>();
        boolean open;
        Fold(JButton header) {
            this.header = header;
            this.title = (String) header.getClientProperty("fold");
            header.addActionListener(e -> show(!open));
            show(false);
        }
        void add(JComponent row) { rows.add(row); row.setVisible(open); }
        void show(boolean open) {
            this.open = open;
            header.setText((open ? "\u25BE  " : "\u25B8  ") + title);
            header.getAccessibleContext().setAccessibleDescription(open ? "Open" : "Closed");
            for (JComponent row : rows) row.setVisible(open);
            if (header.getParent() != null) { header.getParent().revalidate(); header.getParent().repaint(); }
        }
    }

    /**
     * A Flow frame supplies minimum rectangles. Preserve each inset and gap,
     * adding only the excess of the native measured height over the minimum
     * to the following rows (Core.Layout.flow). Reflow never follows a link.
     */
    static final class FlowPanel extends JPanel implements javax.swing.Scrollable {
        final int width, height;
        FlowPanel(int width, int height) {
            super(null);
            this.width = width;
            this.height = height;
        }

        int viewportWidth() {
            return getParent() != null && getParent().getWidth() > 0 ? getParent().getWidth() : width;
        }

        int measure(int available, boolean arrange) {
            int extra = 0, bottom = 0;
            // Components are inserted at z-order zero, the last row on top.
            for (int i = getComponentCount() - 1; i >= 0; i--) {
                JComponent c = (JComponent) getComponent(i);
                java.awt.Rectangle r = (java.awt.Rectangle) c.getClientProperty("frame");
                int gap = r.y - bottom;
                bottom = r.y + r.height;
                if (!c.isVisible()) {
                    extra -= r.height + gap;
                    continue;
                }
                int w = Math.max(0, r.width + available - width);
                int h = r.height;
                if (c instanceof JTextArea) {
                    h = Math.max(h, textHeight((JTextArea) c, w));
                } else if (c instanceof Measured) {
                    h = ((Measured) c).heightFor(w);
                } else {
                    h = Math.max(h, c.getPreferredSize().height);
                }
                if (arrange) c.setBounds(r.x, r.y + extra, w, h);
                extra += h - r.height;
            }
            return height + extra;
        }

        @Override public Dimension getPreferredSize() {
            int available = viewportWidth();
            return new Dimension(available, measure(available, false));
        }
        @Override public void doLayout() { measure(getWidth(), true); }
        public Dimension getPreferredScrollableViewportSize() { return getPreferredSize(); }
        public int getScrollableUnitIncrement(java.awt.Rectangle r, int axis, int direction) { return 16; }
        public int getScrollableBlockIncrement(java.awt.Rectangle r, int axis, int direction) { return Math.max(16, r.height - 16); }
        public boolean getScrollableTracksViewportWidth() { return true; }
        public boolean getScrollableTracksViewportHeight() { return false; }
    }

    /** IListView: the view's chrome (BackLink, Title, Menu, SearchBox) around its content. */
    static final class ViewPanel extends JPanel {
        final JPanel content;
        final JScrollPane scroll;
        final String page;
        final JPanel north = new JPanel();
        LinkPages pages;
        final List<Fold> folds = new ArrayList<Fold>();
        Pane source;
        Object[] rows;
        JButton current;
        ViewPanel(JPanel content, String page) {
            super(new BorderLayout());
            this.content = content;
            this.page = page;
            scroll = new JScrollPane(content);
        }

        /** Report any edit the new offer cannot keep. Track the controls
         * themselves so a removed field counts without copying its value. */
        boolean restoreDrafts(ViewPanel prior) {
            if (!page.equals(prior.page)) return prior.source.hasEdits();
            for (Fold fold : folds)
                for (Fold old : prior.folds) if (old.open && old.title.equals(fold.title)) fold.show(true);
            java.util.Set<JComponent> pending = new java.util.HashSet<>();
            for (Object[] field : prior.source.submits)
                if (Pane.edited(field)) pending.add((JComponent) field[1]);
            if (pages != null && prior.pages != null) {
                pages.restore(prior.pages);
                if (prior.pages.search.hasFocus()) pages.search.requestFocusInWindow();
            }
            for (JButton action : source.actions) {
                if (!action.isEnabled() || prior.source.actions.stream().noneMatch(a -> a.isEnabled() &&
                        java.util.Objects.equals(a.getClientProperty("SubmitGroup"), action.getClientProperty("SubmitGroup")) &&
                        a.getClientProperty("Operation").equals(action.getClientProperty("Operation")) &&
                        java.util.Objects.deepEquals(a.getClientProperty("NavigationLink"), action.getClientProperty("NavigationLink"))))
                    continue;
                for (Object[] field : source.submits) {
                    JComponent next = (JComponent) field[1];
                    if (!next.isEnabled() || !java.util.Objects.equals(field[2], action.getClientProperty("SubmitGroup")) ||
                            !field[5].equals(action.getClientProperty("Operation"))) continue;
                    for (Object[] prev : prior.source.submits) {
                        JComponent old = (JComponent) prev[1];
                        if (!old.isEnabled() || !prev[0].equals(field[0]) || !java.util.Objects.equals(prev[2], field[2]) ||
                                !prev[5].equals(field[5]) || old.getClass() != next.getClass()) continue;
                        if (old instanceof JPasswordField) continue;
                        if (!pending.contains(old)) {
                            if (old.hasFocus()) next.requestFocusInWindow();
                            break;
                        }
                        if (old instanceof JTextComponent) {
                            JTextComponent a = (JTextComponent) old, b = (JTextComponent) next;
                            if (!b.isEditable()) continue;
                            b.setText(a.getText());
                            b.select(a.getSelectionStart(), a.getSelectionEnd());
                        } else if (old instanceof JCheckBox) ((JCheckBox) next).setSelected(((JCheckBox) old).isSelected());
                        else if (old instanceof JComboBox) ((JComboBox<?>) next).setSelectedItem(((JComboBox<?>) old).getSelectedItem());
                        else if (old instanceof JSlider) {
                            JSlider a = (JSlider) old, b = (JSlider) next;
                            if (a.getMinimum() != b.getMinimum() || a.getMaximum() != b.getMaximum()) continue;
                            b.setValue(a.getValue());
                            b.putClientProperty("original", a.getClientProperty("original"));
                        } else continue;
                        String operation = (String) field[5];
                        if (java.util.Objects.equals(Pane.fieldValue(old, operation), Pane.fieldValue(next, operation)))
                            pending.remove(old);
                        if (old.hasFocus()) next.requestFocusInWindow();
                        break;
                    }
                }
            }
            return !pending.isEmpty();
        }

        /** The selected row is a frame property. Keep the header and BackLink in view. */
        void revealCurrent() {
            if (current == null || !current.isVisible()) return;
            java.awt.Rectangle window = scroll.getViewport().getViewRect();
            int top = current.getY(), height = current.getHeight();
            if (top < window.y || top + height > window.y + window.height)
                scroll.getVerticalScrollBar().setValue(top - Math.max(0, (window.height - height) / 2));
        }
    }

    /** Restrict only the visible read links. Field controls keep their
     * identity and the original button always owns the navigation address. */
    static final class LinkPages {
        static final int SIZE = 50;
        final ViewPanel view;
        final List<JButton> links;
        final JTextField search = new JTextField();
        final JButton previous = linkButton("Previous"), next = linkButton("Next");
        final JLabel count = plainLabel("");
        int start;
        LinkPages(ViewPanel panel, List<JButton> links) {
            this.view = panel;
            this.links = links;
            JPanel bar = new JPanel(new BorderLayout(6, 6));
            bar.setBorder(BorderFactory.createEmptyBorder(6, 12, 6, 12));
            JLabel caption = plainLabel("Find links");
            caption.setLabelFor(search);
            search.getAccessibleContext().setAccessibleName("Find links");
            search.getDocument().addDocumentListener(new javax.swing.event.DocumentListener() {
                public void insertUpdate(javax.swing.event.DocumentEvent e) { show(0, true); }
                public void removeUpdate(javax.swing.event.DocumentEvent e) { show(0, true); }
                public void changedUpdate(javax.swing.event.DocumentEvent e) { show(0, true); }
            });
            search.registerKeyboardAction(e -> search.setText(""), javax.swing.KeyStroke.getKeyStroke("ESCAPE"), JComponent.WHEN_FOCUSED);
            previous.setFocusPainted(true);
            next.setFocusPainted(true);
            previous.addActionListener(e -> show(start - SIZE, true));
            next.addActionListener(e -> show(start + SIZE, true));
            count.setHorizontalAlignment(JLabel.CENTER);
            JPanel actions = new JPanel(new BorderLayout());
            actions.add(previous, BorderLayout.WEST);
            actions.add(next, BorderLayout.EAST);
            actions.add(count);
            bar.add(caption, BorderLayout.WEST);
            bar.add(search);
            bar.add(actions, BorderLayout.SOUTH);
            bar.setMaximumSize(new Dimension(Integer.MAX_VALUE, bar.getPreferredSize().height));
            view.north.add(bar);
            show(Math.max(0, links.indexOf(view.current)) / SIZE * SIZE, false);
        }
        void restore(LinkPages prior) {
            search.setText(prior.search.getText());
            show(prior.start, false);
        }
        void show(int offset, boolean scroll) {
            String query = search.getText().trim().toLowerCase(java.util.Locale.ROOT);
            List<JButton> matches = new ArrayList<>();
            for (JButton b : links)
                if ((b.getText() + (b instanceof ItemButton ? "\n" + String.join("\n", ((ItemButton) b).under) : ""))
                        .toLowerCase(java.util.Locale.ROOT).contains(query)) matches.add(b);
            start = Math.max(0, Math.min(offset, (matches.size() - 1) / SIZE * SIZE));
            int end = Math.min(start + SIZE, matches.size());
            java.util.Set<JButton> page = new java.util.HashSet<>(matches.subList(start, end));
            for (JButton b : links) b.setVisible(page.contains(b));
            previous.setEnabled(start > 0);
            next.setEnabled(end < matches.size());
            count.setText(matches.isEmpty() ? "No matches" : (start + 1) + "–" + end + " of " + matches.size());
            view.content.revalidate();
            view.content.repaint();
            if (scroll && !page.isEmpty()) {
                JButton first = matches.get(start);
                SwingUtilities.invokeLater(() -> view.scroll.getVerticalScrollBar().setValue(first.getY()));
            }
        }
    }

    static JComponent listView(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        int w = row.length >= 5 ? num(row[3]) : 0, h = row.length >= 5 ? num(row[4]) : 0;
        boolean flow = "Flow".equals(p.get("Layout")) && row.length >= 5;
        if (pane != null) pane.flow = flow;
        Object identity = p.getOrDefault("Path", new Object[] { p.get("Title"), p.get("BackLink") });
        ViewPanel v = new ViewPanel(flow ? new FlowPanel(w, h) : new JPanel(null),
            Json.write(new Object[] { pane == null ? "" : pane.name, identity }));
        Color bg = color(p.get("BackgroundColor"));
        if (bg != null) v.setBackground(bg);
        Color sep = color(p.get("SeparatorColor"));
        if (pane != null) pane.separator = sep;
        JPanel header = new JPanel(new BorderLayout(8, 0));
        Color hc = color(p.get("HeaderColor"));
        if (hc != null) header.setBackground(hc);
        header.setBorder(BorderFactory.createCompoundBorder(
            BorderFactory.createMatteBorder(0, 0, 1, 0, sep != null ? sep : header.getBackground()),
            BorderFactory.createEmptyBorder(6, 8, 6, 8)));
        Object back = p.get("BackLink");
        if (nonEmpty(back)) {
            String parent = text(p.get("BackTitle"));
            boolean named = !parent.trim().isEmpty();
            String hint = named ? "Back to " + parent : "Back";
            JButton b = linkButton("←  " + (named ? parent : "Back"));
            b.setFont(b.getFont().deriveFont(Font.BOLD, 14f));
            b.setFocusPainted(true);
            b.setBorder(BorderFactory.createEmptyBorder(6, 6, 6, 6));
            b.setToolTipText(hint);
            b.getAccessibleContext().setAccessibleName(hint);
            int width = row.length >= 5 ? num(row[3]) : 0;
            int cap = width > 0 ? Math.min(240, width * 43 / 100) : 240;
            Dimension size = b.getPreferredSize();
            if (size.width > cap) b.setPreferredSize(new Dimension(cap, size.height));
            b.addActionListener(e -> follow(back, pane));
            header.add(b, BorderLayout.WEST);
        }
        JLabel title = plainLabel(text(p.get("Title")));
        title.setFont(title.getFont().deriveFont(Font.BOLD));
        title.setToolTipText(title.getText());
        Color tc = color(p.get("TitleColor"));
        if (tc != null) title.setForeground(tc);
        header.add(title, BorderLayout.CENTER);
        Object menu = p.get("Menu");
        if (nonEmpty(menu)) header.add(draw((Object[]) menu, pane), BorderLayout.EAST);
        JPanel north = v.north;
        north.setLayout(new BoxLayout(north, BoxLayout.Y_AXIS));
        north.add(header);
        Object search = p.get("SearchBox");
        if (nonEmpty(search)) {
            JPanel s = new JPanel(new BorderLayout());
            s.setOpaque(false);
            s.setBorder(BorderFactory.createEmptyBorder(8, 14, 8, 14));
            s.add(draw((Object[]) search, pane), BorderLayout.CENTER);
            north.add(s);
        }
        north.setOpaque(false);
        v.add(north, BorderLayout.NORTH);
        v.content.setOpaque(false);
        if (!flow) v.content.setPreferredSize(new Dimension(w, h));
        v.scroll.setBorder(null);
        v.scroll.getViewport().setBackground(v.getBackground());
        v.scroll.getVerticalScrollBar().setUnitIncrement(16);
        v.add(v.scroll, BorderLayout.CENTER);
        return v;
    }

    static JButton linkButton(String label) {
        JButton b = plainButton(label);
        b.setBorderPainted(false);
        b.setContentAreaFilled(false);
        b.setFocusPainted(false);
        b.setMargin(new java.awt.Insets(0, 0, 0, 0));
        b.setCursor(Cursor.getPredefinedCursor(Cursor.HAND_CURSOR));
        return b;
    }

    /** ISectionHeader. */
    static JComponent sectionHeader(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        if (pane != null && pane.flow && flag(p.get("Collapsed"))) {
            JButton b = linkButton(text(p.get("Text")));
            b.putClientProperty("fold", text(p.get("Text")));
            b.setHorizontalAlignment(JButton.LEADING);
            b.setBorder(BorderFactory.createEmptyBorder(8, 8, 8, 8));
            b.setFont(font(p.get("Font"), b.getFont().deriveFont(Font.BOLD, 14f)));
            b.setForeground(new Color(0x5B6B78));
            b.setFocusPainted(true);
            return b;
        }
        JLabel l = plainLabel(text(p.get("Text")));
        l.setFont(font(p.get("Font"), l.getFont().deriveFont(Font.BOLD, 14f)));
        if (pane != null && pane.flow) {
            l.setVerticalAlignment(JLabel.BOTTOM);
            l.setBorder(BorderFactory.createEmptyBorder(8, 8, 6, 8));
        }
        Color fg = color(p.get("ForegroundColor")), bg = color(p.get("BackgroundColor"));
        if (fg != null) l.setForeground(fg);
        if (bg != null) { l.setOpaque(true); l.setBackground(bg); }
        return l;
    }

    /** IGridCell: a rectangle holding its Children placed relative to it; with a NavigationLink, the cell is the link. */
    static JComponent gridCell(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        JPanel cell = new JPanel(null);
        Color bg = color(p.get("BackgroundColor"));
        if (bg != null) cell.setBackground(bg);
        if (pane != null && pane.separator != null)
            cell.setBorder(BorderFactory.createMatteBorder(0, 0, 1, 0, pane.separator));
        Object kids = p.get("Children");
        if (kids instanceof Object[])
            for (Object k : (Object[]) kids)
                if (k instanceof Object[]) cell.add(draw((Object[]) k, pane), 0);
        Object link = p.get("NavigationLink");
        if (nonEmpty(link)) {
            Color sel = color(p.get("SelectionColor"));
            cell.setCursor(Cursor.getPredefinedCursor(Cursor.HAND_CURSOR));
            cell.addMouseListener(new MouseAdapter() {
                public void mouseClicked(MouseEvent e) { follow(link, pane); }
                public void mouseEntered(MouseEvent e) { if (sel != null) cell.setBackground(sel); }
                public void mouseExited(MouseEvent e) { if (bg != null) cell.setBackground(bg); }
            });
        }
        return cell;
    }

    /** ILabel; one carrying a SubmitKey is a value a person does not type, shown read-only and not sent. */
    static JComponent label(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        Color fg = color(p.get("ForegroundColor"));
        if (p.get("SubmitKey") instanceof String) {
            JTextField t = new JTextField(text(p.get("Text")));
            t.setEditable(false);
            t.setFont(font(p.get("Font"), t.getFont()));
            if (fg != null) t.setForeground(fg);
            return t;
        }
        if (pane != null && pane.flow) return richContentCell(row, pane);
        JLabel l = plainLabel(text(p.get("Text")));
        l.setFont(font(p.get("Font"), l.getFont()));
        if (fg != null) l.setForeground(fg);
        return l;
    }

    /** IRichContentCell: a block of text, wrapped and scrollable. */
    static JComponent richContentCell(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        if (pane != null && pane.flow && nonEmpty(p.get("Lines")))
            return new LinesCell((Object[]) p.get("Lines"), font(p.get("Font"), UIManager.getFont("TextArea.font")), pane);
        JTextArea t = new JTextArea(text(p.get("Text")));
        t.setEditable(false);
        t.setLineWrap(true);
        t.setWrapStyleWord(true);
        t.setFont(font(p.get("Font"), t.getFont()));
        Color fg = color(p.get("ForegroundColor")), bg = color(p.get("BackgroundColor"));
        if (pane != null && pane.flow) {
            if (!p.containsKey("Font")) t.setFont(t.getFont().deriveFont(15f));
            t.setBorder(BorderFactory.createEmptyBorder(8, 8, 8, 8));
            t.setOpaque(bg != null);
            t.setFocusable(false);
            if (fg == null) fg = new Color(0x1D3346);
        }
        if (fg != null) t.setForeground(fg);
        if (bg != null) t.setBackground(bg);
        if (pane != null && pane.flow) return t;
        JScrollPane s = new JScrollPane(t);
        s.setBorder(null);
        return s;
    }

    /** ITextBox; a KeyboardType of symbolic or pin is a number's, right-aligned as Swing aligns one. */
    static JComponent textBox(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        String value = text(p.get("Text"));
        switch (text(p.get("Control"))) {
            case "passwordbox": return passwordBox(row, pane);
            case "textarea": return textArea(row, pane);
            case "selectlist": return selectList(row, pane);
            case "switch": if (value.isEmpty() || "T".equals(value)) return switchBox(row, pane); break;
            case "datepicker": return formatted(row, pane, "Date", "yyyy-MM-dd");
            case "timepicker": return formatted(row, pane, "Time", "HH:mm");
            case "slider":
                // Keep the original spelling if a native integer slider
                // cannot represent a declared range or its current value.
                try {
                    int lo = Integer.parseInt(text(p.get("MinValue"))), hi = Integer.parseInt(text(p.get("MaxValue")));
                    if (lo < hi && (long) hi - lo <= Integer.MAX_VALUE &&
                            (value.isEmpty() || lo <= Integer.parseInt(value) && Integer.parseInt(value) <= hi))
                        return slider(row, pane);
                } catch (NumberFormatException ex) { /* retain text */ }
                break;
        }
        // JTextField silently replaces newlines with spaces. Preserve a
        // prefilled multiline role even when a different field is edited.
        if (value.contains("\n") || value.contains("\r")) return textArea(row, pane);
        JTextField t = hintedField(value, text(p.get("Placeholder")));
        t.setFont(font(p.get("Font"), t.getFont()));
        Object k = p.get("KeyboardType");
        switch (text(p.get("TextAlignment"))) {
            case "left": t.setHorizontalAlignment(JTextField.LEFT); break;
            case "right": t.setHorizontalAlignment(JTextField.RIGHT); break;
            case "center": t.setHorizontalAlignment(JTextField.CENTER); break;
            default:
                if ("symbolic".equals(k) || "pin".equals(k) || "number".equals(k) || "decimal".equals(k))
                    t.setHorizontalAlignment(JTextField.RIGHT);
        }
        if (pane != null && pane.flow && !p.containsKey("Font")) t.setFont(t.getFont().deriveFont(15f));
        if (pane != null) pane.submits(p, t);
        return t;
    }

    static String fieldValue(Map<String, Object> p, String member) {
        return text(p.get(p.containsKey("Control") ? "Text" : member));
    }

    /** IPasswordBox: masked entry of its Password. */
    static JComponent passwordBox(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        JPasswordField t = new JPasswordField(fieldValue(p, "Password"));
        t.setFont(font(p.get("Font"), t.getFont()));
        if (pane != null) pane.submits(p, t);
        return t;
    }

    /** ITextArea: multi-line entry of its Text. */
    static JComponent textArea(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        JTextArea t = new JTextArea(text(p.get("Text")));
        t.setLineWrap(true);
        t.setWrapStyleWord(true);
        t.setFont(font(p.get("Font"), t.getFont()));
        if (pane != null && pane.flow) {
            if (!p.containsKey("Font")) t.setFont(t.getFont().deriveFont(15f));
            t.setRows(Math.max(3, Math.min(8, t.getLineCount())));
        }
        if (pane != null) pane.submits(p, t);
        return new JScrollPane(t);
    }

    /** IDatePicker and ITimePicker: Swing's formatted entry of a Date or a Time, empty until one is entered. */
    static JComponent formatted(Object[] row, Pane pane, String member, String pattern) {
        Map<String, Object> p = props(row);
        JFormattedTextField t = new JFormattedTextField(new java.text.SimpleDateFormat(pattern));
        t.setFocusLostBehavior(JFormattedTextField.PERSIST);
        t.setText(fieldValue(p, member));
        t.setFont(font(p.get("Font"), t.getFont()));
        t.setToolTipText(pattern);
        if (pane != null) pane.submits(p, t);
        return t;
    }

    /** ISelectList: its SelectedItem among its Items, nothing chosen first. */
    static JComponent selectList(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        JComboBox<String> c = new JComboBox<String>();
        c.addItem("");
        Object items = p.get("Items");
        if (items instanceof Object[]) for (Object i : (Object[]) items) c.addItem(text(i));
        c.getModel().setSelectedItem(fieldValue(p, "SelectedItem"));
        c.setFont(font(p.get("Font"), c.getFont()));
        if (pane != null) pane.submits(p, c);
        return c;
    }

    /** ISwitch: on when its Value is true. */
    static JComponent switchBox(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        JCheckBox c = new JCheckBox();
        c.setOpaque(false);
        c.setSelected(flag(p.get(p.containsKey("Control") ? "Text" : "Value")));
        if (pane != null) pane.submits(p, c);
        return c;
    }

    /** ISlider: its Value between MinValue and MaxValue. */
    static JComponent slider(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        int min = num(p.get("MinValue")), max = num(p.get("MaxValue"));
        if (max < min) max = min;
        String original = fieldValue(p, "Value");
        int value = Math.max(min, Math.min(max, num(original)));
        JSlider s = new JSlider(min, max, value);
        if (p.containsKey("Control")) {
            s.putClientProperty("original", original);
            s.addChangeListener(e -> {
                s.putClientProperty("original", null);
                s.setToolTipText(String.valueOf(s.getValue()));
            });
        }
        s.setOpaque(false);
        if (pane != null) pane.submits(p, s);
        return s;
    }

    /** IImage: the image at its FilePath, scaled into its rectangle. */
    static JComponent image(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        JLabel l = new JLabel();
        String path = text(p.get("FilePath"));
        if (!path.isEmpty() && new java.io.File(path).isFile() && row.length >= 5) {
            Image img = new ImageIcon(path).getImage();
            l.setIcon(new ImageIcon(img.getScaledInstance(num(row[3]), num(row[4]), Image.SCALE_SMOOTH)));
        }
        return l;
    }

    /** Only an explicit Submit collects the fields belonging to its link. */
    static void activate(Map<String, Object> p, Pane pane) {
        Object link = p.get("NavigationLink");
        if (!nonEmpty(link) || !enabled(p)) return;
        if ("Submit".equals(p.get("Action"))) {
            if (pane == null) return;
            List<Object> values = pane.submissionValues(p.get("SubmitGroup"), text(p.get("Operation")));
            if (values == null) return;
            link = concat(link, values);
        }
        String question = text(p.get("ConfirmationText"));
        if (!question.trim().isEmpty() && !CONFIRM.test(text(p.get("Title")), question)) return;
        follow(link, pane);
    }

    /** IButton: its Title, following its NavigationLink. */
    static JComponent button(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        boolean submit = "Submit".equals(p.get("Action"));
        JButton b = !submit && ItemButton.shown(p) ? new ItemButton(p) : plainButton(text(p.get("Title")));
        boolean selected = !submit && flag(p.get("Selected"));
        boolean delete = submit && "delete".equals(p.get("Operation"));
        b.setEnabled(enabled(p) && nonEmpty(p.get("NavigationLink")));
        if (submit && pane != null) {
            b.putClientProperty("SubmitGroup", p.get("SubmitGroup"));
            b.putClientProperty("Operation", text(p.get("Operation")));
            b.putClientProperty("NavigationLink", p.get("NavigationLink"));
            pane.actions.add(b);
        }
        b.setToolTipText(b.getText());
        Font base = b.getFont();
        if (submit || nonEmpty(p.get("NavigationLink"))) {
            base = base.deriveFont(submit || selected ? Font.BOLD : Font.PLAIN, 15f);
            b.setSelected(selected);
            b.setCursor(Cursor.getPredefinedCursor(Cursor.HAND_CURSOR));
            b.setHorizontalAlignment(submit ? JButton.CENTER : JButton.LEADING);
            b.setContentAreaFilled(false);
            b.setOpaque(true);
            // What an action looks like is the readings' to say: the one a page is for, one to think about, one beside it.
            String style = submit ? text(p.get("Style")) : "";
            boolean quiet = style.equals("neutral") || style.equals("secondary");
            int filled = style.equals("danger") ? 0xA3312D : style.equals("warning") ? 0x8A5A00 :
                style.equals("success") ? 0x1F6B45 : 0x145B95;
            b.setForeground(new Color(delete ? 0x962D2A : submit && !quiet ? 0xFFFFFF : selected ? 0x103D6D : 0x15548B));
            b.setBackground(new Color(delete ? 0xFFF7F6 : submit && !quiet ? filled : selected ? 0xDFEEFC : 0xFFFFFF));
            b.setBorder(BorderFactory.createCompoundBorder(
                delete ? BorderFactory.createLineBorder(new Color(0xC86865)) :
                quiet ? BorderFactory.createLineBorder(new Color(0x8FA9BE)) :
                BorderFactory.createMatteBorder(0, selected ? 4 : 0, submit ? 0 : 1, 0,
                    new Color(selected ? 0x145B95 : 0xE1E7EC)),
                BorderFactory.createEmptyBorder(0, selected ? 8 : 12, 0, 12)));
            if (selected) b.getAccessibleContext().setAccessibleDescription("Current item");
            if (submit) b.getAccessibleContext().setAccessibleDescription(
                p.containsKey("ConfirmationText") ? text(p.get("ConfirmationText")) : "Submit");
        }
        b.setFont(font(p.get("Font"), base));
        Color fg = color(p.get("ForegroundColor"));
        if (fg != null) b.setForeground(fg);
        Color bg = color(p.get(selected ? "SelectionColor" : "BackgroundColor"));
        if (bg != null) b.setBackground(bg);
        b.addActionListener(e -> activate(p, pane));
        return b;
    }

    /** IMenu: the view's Buttons, drawn in its chrome. */
    static JComponent menu(Object[] row, Pane pane) {
        JPanel m = new JPanel(new FlowLayout(FlowLayout.RIGHT, 6, 0));
        m.setOpaque(false);
        Object buttons = props(row).get("Buttons");
        if (buttons instanceof Object[])
            for (Object b : (Object[]) buttons)
                if (b instanceof Object[]) m.add(draw((Object[]) b, pane));
        return m;
    }

    /** IMenuButton: one action; a Submit sends the view's values with its link, as IListView.Submit does. */
    static JComponent menuButton(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        JButton b = plainButton(text(p.get("Title")));
        b.setEnabled(enabled(p) && nonEmpty(p.get("NavigationLink")));
        b.setMargin(new java.awt.Insets(2, 8, 2, 8));
        b.addActionListener(e -> activate(p, pane));
        return b;
    }

    static JTextField hintedField(String value, String placeholder) {
        return new JTextField(value) {
            protected void paintComponent(Graphics g) {
                super.paintComponent(g);
                if (getText().isEmpty() && !placeholder.isEmpty()) {
                    g.setColor(Color.GRAY);
                    g.drawString(placeholder, getInsets().left + 2, getHeight() / 2 + g.getFontMetrics().getAscent() / 2 - 2);
                }
            }
        };
    }

    /** ISearchBox: its Placeholder and Text; a search follows its NavigationLink with the text appended. */
    static JComponent searchBox(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        JTextField t = hintedField(text(p.get("Text")), text(p.get("Placeholder")));
        Object link = p.get("NavigationLink");
        t.addActionListener(e -> {
            List<Object> words = new ArrayList<Object>();
            words.add(t.getText());
            follow(concat(link, words), pane);
        });
        return t;
    }

    /** IAlert: a Title and a Message over the screen. */
    static JComponent alert(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        int bg, fg;
        String mark;
        switch (text(p.get("Outcome"))) {
            case "committed":   bg = 0xE8F6EF; fg = 0x14583B; mark = "✓   "; break;
            case "refused":     bg = 0xFDEDEC; fg = 0x8E2624; mark = "!   "; break;
            case "unavailable": bg = 0xFFF3DF; fg = 0x78420B; mark = "!   "; break;
            default:            bg = 0xFFF4E5; fg = 0x5E4220; mark = "";
        }
        JPanel a = new JPanel(new BorderLayout(12, 0));
        a.setBackground(new Color(bg));
        a.setBorder(BorderFactory.createCompoundBorder(
            BorderFactory.createMatteBorder(0, 4, 0, 0, new Color(fg)),
            BorderFactory.createEmptyBorder(12, 16, 12, 16)));
        String heading = text(p.get("Title")), body = text(p.get("Message"));
        if ("committed".equals(p.get("Outcome"))) {
            List<String> segments = new ArrayList<>();
            if (p.get("Target") instanceof Object[])
                for (Object part : (Object[]) p.get("Target"))
                    if (part instanceof String && !((String) part).trim().isEmpty()) segments.add((String) part);
            String target = String.join(" / ", segments), state = text(p.get("State"));
            if (!state.trim().isEmpty()) target += (target.isEmpty() ? "" : " → ") + state;
            if (!target.isEmpty()) body += (body.isEmpty() ? "" : "   ·   ") + target;
        }
        JLabel title = plainLabel(mark + heading);
        title.setForeground(new Color(fg));
        title.setFont(title.getFont().deriveFont(Font.BOLD, 15f));
        JLabel message = new JLabel();
        message.putClientProperty("html.disable", true);
        message.setText(body);
        if (!body.isEmpty()) message.setToolTipText(heading + "   " + body);
        message.setForeground(new Color(fg));
        message.setFont(message.getFont().deriveFont(Font.PLAIN, 15f));
        a.getAccessibleContext().setAccessibleName(heading + " " + body);
        a.add(title, BorderLayout.WEST);
        a.add(message, BorderLayout.CENTER);
        return a;
    }

    /** ITabView: the App's own lists in one row above the panes. */
    static JComponent tabView(Object[] row, Pane pane) {
        JPanel t = new JPanel(new TabRow());
        t.setBackground(new Color(0xF4F7FA));
        t.setBorder(BorderFactory.createMatteBorder(0, 0, 1, 0, new Color(0xC9D3DC)));
        return t;
    }

    /** Tabs side by side over the whole width, each as wide as its title needs and an equal share of what is left over. */
    static final class TabRow implements java.awt.LayoutManager {
        public void addLayoutComponent(String name, Component c) { }
        public void removeLayoutComponent(Component c) { }
        public Dimension preferredLayoutSize(Container row) {
            int w = 0, h = 0;
            for (Component c : row.getComponents()) {
                Dimension d = c.getPreferredSize();
                w += d.width;
                h = Math.max(h, d.height);
            }
            java.awt.Insets in = row.getInsets();
            return new Dimension(w + in.left + in.right, h + in.top + in.bottom);
        }
        public Dimension minimumLayoutSize(Container row) { return new Dimension(0, preferredLayoutSize(row).height); }
        public void layoutContainer(Container row) {
            java.awt.Insets in = row.getInsets();
            int count = row.getComponentCount(), inner = row.getWidth() - in.left - in.right, wanted = 0, x = in.left;
            for (Component c : row.getComponents()) wanted += c.getPreferredSize().width;
            for (int i = 0; i < count; i++) {
                Component c = row.getComponent(i);
                int own = c.getPreferredSize().width;
                int w = i == count - 1 ? in.left + inner - x :
                    wanted <= inner ? own + (inner - wanted) / count : (int) ((long) own * inner / wanted);
                c.setBounds(x, in.top, w, row.getHeight() - in.top - in.bottom);
                x += w;
            }
        }
    }

    /** ITabItem: a tab, which leads to its list; the open one is marked. */
    static JComponent tabItem(Object[] row, Pane pane) {
        Map<String, Object> p = props(row);
        JButton b = plainButton(text(p.get("Title")));
        boolean selected = flag(p.get("Selected"));
        b.setEnabled(enabled(p) && nonEmpty(p.get("NavigationLink")));
        b.setToolTipText(b.getText());
        b.setFont(b.getFont().deriveFont(selected ? Font.BOLD : Font.PLAIN, 15f));
        b.setSelected(selected);
        b.setCursor(Cursor.getPredefinedCursor(Cursor.HAND_CURSOR));
        b.setContentAreaFilled(false);
        b.setOpaque(true);
        b.setForeground(new Color(selected ? 0x103D6D : 0x15548B));
        b.setBackground(new Color(selected ? 0xFFFFFF : 0xF4F7FA));
        b.setBorder(BorderFactory.createCompoundBorder(
            BorderFactory.createMatteBorder(0, 0, 3, 0, new Color(selected ? 0x145B95 : 0xF4F7FA)),
            BorderFactory.createEmptyBorder(11, 8, 8, 8)));
        if (selected) b.getAccessibleContext().setAccessibleDescription("Current tab");
        b.addActionListener(e -> activate(p, pane));
        return b;
    }

    /** A pane of tabs: its view with the items in it. */
    static JComponent tabs(Object[] rows) {
        Pane pane = new Pane("tabs");
        JComponent view = draw((Object[]) rows[0], pane);
        for (int i = 1; i < rows.length; i++) view.add(draw((Object[]) rows[i], pane));
        return view;
    }

    /** What stands above the panes: the tabs, and below them the alert. */
    static void head(Platform platform, JPanel holder, JComponent alert) {
        holder.removeAll();
        if (platform.tabs != null) holder.add(tabs(platform.tabs), BorderLayout.NORTH);
        if (alert != null) holder.add(alert, BorderLayout.CENTER);
    }

    // ---- THE LAYOUT ENGINE: render:swing ----------------------------------

    /**
     * A screen's placed rows to its Swing view. The frame supplies every
     * position and can override the toolkit's colors and fonts. This takes
     * the first row as the container. Flow supplies minimum rectangles for
     * the native measurement pass. Other layouts retain absolute placement.
     */
    static JComponent screen(Object[] placed, Pane pane) {
        Object[] view = new Object[] { "listview", 0, 0, 0, 0, new Object[0] };
        for (Object r : placed) if (r instanceof Object[] && "listview".equals(kindOf((Object[]) r))) { view = (Object[]) r; break; }
        ViewPanel v = (ViewPanel) WIDGETS.get("render:listview").draw(view, pane);
        v.source = pane;
        v.rows = placed;
        List<JButton> links = new ArrayList<>();
        Fold fold = null;
        for (Object r : placed) {
            if (r == view || !(r instanceof Object[])) continue;
            JComponent control = draw((Object[]) r, pane);
            if (control instanceof JButton && ((JButton) control).isSelected()) v.current = (JButton) control;
            if (v.content instanceof FlowPanel && "sectionheader".equals(kindOf((Object[]) r))) {
                fold = control.getClientProperty("fold") == null ? null : new Fold((JButton) control);
                if (fold != null) v.folds.add(fold);
            } else if (fold != null) fold.add(control);
            else if (v.content instanceof FlowPanel && control instanceof JButton) {
                Map<String, Object> p = props((Object[]) r);
                if (!"Submit".equals(p.get("Action")) && nonEmpty(p.get("NavigationLink"))) links.add((JButton) control);
            }
            if (v.content instanceof FlowPanel) control.putClientProperty("frame", control.getBounds());
            v.content.add(control, 0);
        }
        if (links.size() > LinkPages.SIZE) v.pages = new LinkPages(v, links);
        return v;
    }

    // ---- THE ONE CALL ------------------------------------------------------

    static String serveBase() {
        String url = System.getenv("AREST_SERVE");
        if (url != null && !url.isEmpty()) return url;
        String port = System.getenv("AREST_PORT");
        return "http://127.0.0.1:" + (port == null || port.isEmpty() ? "8787" : port);
    }

    /** What lambda answers for one navigation, read positionally as ui:frame_out built it. */
    static final class Frame {
        Object stacks;
        Object[] style = new Object[0];
        final LinkedHashMap<String, Object[]> panes = new LinkedHashMap<String, Object[]>();
        final List<String> unpaired = new ArrayList<String>();
        Object[] tabs;
        Object[] alert;
        int status;
    }

    static Frame frameFrom(Object answer, int status) {
        Object[] a = answer instanceof Object[] ? (Object[]) answer : new Object[0];
        Frame f = new Frame();
        f.status = status;
        f.stacks = a.length > 0 ? a[0] : new Object[0];
        if (a.length > 1 && a[1] instanceof Object[]) f.style = (Object[]) a[1];
        if (a.length > 2 && a[2] instanceof Object[])
            for (Object e : (Object[]) a[2])
                if (e instanceof Object[] && ((Object[]) e).length >= 2) {
                    String name = text(((Object[]) e)[0]);
                    Object rows = ((Object[]) e)[1];
                    if ("tabs".equals(name) && nonEmpty(rows)) f.tabs = (Object[]) rows;
                    else f.panes.put(name, rows instanceof Object[] ? (Object[]) rows : new Object[0]);
                }
        if (a.length > 3 && a[3] instanceof Object[]) for (Object u : (Object[]) a[3]) f.unpaired.add(text(u));
        f.alert = a.length > 4 && nonEmpty(a[4]) ? (Object[]) a[4] : null;
        return f;
    }

    /** Carry rejected text into this frame only. The same role key can occur
     *  on different forms, so require the server to offer the same link. */
    static void restoreFields(Frame frame, Object address) {
        if (frame.status != 422 || !nonEmpty(address)) return;
        Object outcome = frame.alert == null ? null : props(frame.alert).get("Outcome");
        if ("unavailable".equals(outcome) || "committed".equals(outcome)) return;
        Object[] sent = (Object[]) address;
        if (!(sent[0] instanceof Object[])) return;
        Map<Object, Object> values = new LinkedHashMap<>();
        for (int i = 1; i < sent.length; i++) {
            if (!(sent[i] instanceof Object[]) || ((Object[]) sent[i]).length != 2) return;
            Object[] pair = (Object[]) sent[i];
            values.put(pair[0], pair[1]);
        }
        for (Object[] rows : frame.panes.values()) {
            Object group = null;
            String operation = "";
            for (Object item : rows) {
                if (!(item instanceof Object[]) || !"button".equals(kindOf((Object[]) item))) continue;
                Map<String, Object> p = props((Object[]) item);
                if (enabled(p) && "Submit".equals(p.get("Action")) &&
                    java.util.Objects.deepEquals(p.get("NavigationLink"), new Object[] { sent[0] })) {
                    group = p.get("SubmitGroup");
                    operation = text(p.get("Operation"));
                    break;
                }
            }
            if (!(group instanceof String)) continue;
            for (Object item : rows) {
                if (!(item instanceof Object[])) continue;
                Object[] row = (Object[]) item;
                if (row.length < 6 || !("textbox".equals(kindOf(row)) || "textarea".equals(kindOf(row)))) continue;
                Map<String, Object> p = props(row);
                Object value = values.get(p.get("SubmitKey"));
                if (enabled(p) && !"passwordbox".equals(p.get("Control")) && group.equals(p.get("SubmitGroup")) &&
                        operation.equals(text(p.get("Operation"))) && value instanceof String) {
                    p.put("_DraftBaseline", text(p.get("Text")));
                    p.put("Text", value);
                    row[5] = p.entrySet().stream().map(e -> member(e.getKey(), e.getValue())).toArray();
                }
            }
        }
    }

    /**
     * Hand one navigation to lambda. A write answers its status, and a refused
     * one answers its frame with the refusal as its alert; any other non-2xx
     * answer, or a transport failure, is an error and never an empty frame.
     */
    static Frame navigate(Object stacks, Object address, Object[] widths, List<String> registered, String from)
            throws java.io.IOException {
        return navigate(transportOf(), stacks, address, widths, registered, from, null, null);
    }

    static Frame navigate(Transport transport, Object stacks, Object address, Object[] widths, List<String> registered,
                          String from, String app, String caller) throws java.io.IOException {
        return frameOf(transport.navigate(requestBody(stacks, address, widths, registered, from, app), caller));
    }

    /** The request body, in the order lambda reads it (ui:req_at). */
    static String requestBody(Object stacks, Object address, Object[] widths, List<String> registered, String from, String app) {
        Object[] body = new Object[] { stacks, address, widths, registered.toArray(), platformDefaults(),
                                       from == null ? new Object[0] : from,
                                       app == null || app.isEmpty() ? new Object[0] : app };
        return Json.write(body);
    }

    /** A navigation's answer read as a frame, or the error it is. */
    static Frame frameOf(Answer a) throws java.io.IOException {
        Object answer;
        try { answer = Json.parse(a.text); } catch (RuntimeException e) { answer = null; }
        if ((a.status < 200 || a.status >= 300) && !(answer instanceof Object[] && ((Object[]) answer).length == 5))
            throw new java.io.IOException("navigate answered " + a.status + ": " + a.text.substring(0, Math.min(200, a.text.length())));
        return frameFrom(answer, a.status);
    }

    // ---- THE TRANSPORTS ----------------------------------------------------
    //
    // A navigation is one request and one answer whichever way it goes: a
    // platform supports both local and remote rendering, and an admin can boot
    // this container and approve drafts with it.
    //   - remote: POST /navigate on a serving host (AREST_SERVE, or AREST_PORT on
    //     this machine). Who asks is that host's own login. A Workers host reads
    //     the x-arest-caller sent beside it, from a front it trusts.
    //   - local: the same host in this process. Host.open reads the app from its
    //     store directory (AREST_STORE), as `Host <store directory>` does, and
    //     the request goes to HttpTransport.request, which the listener calls, as
    //     this process's login (AREST_LOGIN). A write is committed to the
    //     directory's store.db.
    // WHICH ONE A PLATFORM USES IS A REGISTRATION: each is registered under its
    // name, and the platform asks for the one AREST_TRANSPORT names, remote when
    // it names none. A registration is a factory, so a transport nobody asks for
    // costs nothing; local reads the app when first asked.

    /** What one navigation answers: its status and its JSON text. */
    static final class Answer {
        final int status;
        final String text;
        Answer(int status, String text) { this.status = status; this.text = text; }
    }

    /** One way to hand a navigation to lambda: the request body as JSON text, and who is signed in. */
    interface Transport { Answer navigate(String body, String caller) throws java.io.IOException; }

    /** remote: POST /navigate on the serving host at base. */
    static final class RemoteTransport implements Transport {
        final String base;
        RemoteTransport(String base) { this.base = base; }
        public Answer navigate(String body, String caller) throws java.io.IOException {
            java.net.HttpURLConnection c =
                (java.net.HttpURLConnection) new java.net.URL(base + "/navigate").openConnection();
            c.setRequestMethod("POST");
            // A frame request can carry a command. Never replay it on a redirect.
            c.setInstanceFollowRedirects(false);
            c.setConnectTimeout(3000);
            c.setReadTimeout(120000);
            c.setDoOutput(true);
            c.setRequestProperty("content-type", "application/json");
            if (caller != null && !caller.isEmpty()) c.setRequestProperty("x-arest-caller", caller);
            byte[] bytes = body.getBytes(java.nio.charset.StandardCharsets.UTF_8);
            c.setFixedLengthStreamingMode(bytes.length);
            try (java.io.OutputStream stream = c.getOutputStream()) { stream.write(bytes); }
            int status = c.getResponseCode();
            return new Answer(status, read(status < 400 ? c.getInputStream() : c.getErrorStream()));
        }
    }

    /**
     * Who the serving host has signed this window in as (Router.session), or null where it has no sign-in: with a key,
     * sign in with it, with an empty one, sign out, and with none, ask. The key is sent once and kept nowhere. The host
     * answers with a cookie, which this process holds until the window closes.
     */
    static Map<?, ?> session(String base, String key) throws java.io.IOException {
        java.net.URI at = java.net.URI.create(base);
        java.net.HttpURLConnection c = (java.net.HttpURLConnection)
            new java.net.URL(at.getScheme() + "://" + at.getRawAuthority() + "/session").openConnection();
        c.setInstanceFollowRedirects(false);
        c.setConnectTimeout(3000);
        c.setReadTimeout(30000);
        c.setRequestProperty("Accept", "application/json");
        if (key != null) {
            c.setRequestMethod("POST");
            c.setDoOutput(true);
            c.setRequestProperty("content-type", "application/json");
            Map<String, Object> body = new LinkedHashMap<String, Object>();
            body.put("key", key);
            try (java.io.OutputStream stream = c.getOutputStream()) {
                stream.write(Json.write(body).getBytes(java.nio.charset.StandardCharsets.UTF_8));
            }
        }
        int status = c.getResponseCode();
        String text = read(status < 400 ? c.getInputStream() : c.getErrorStream());
        if (status == 401) throw new java.io.IOException("No one was found for this key.");
        if (status != 200) {
            if (key != null) throw new java.io.IOException("Signing in answered " + status + ".");
            return null;
        }
        Object answer = null;
        try { answer = Json.parse(text); } catch (RuntimeException e) { }
        return answer instanceof Map && Boolean.TRUE.equals(((Map<?, ?>) answer).get("signIn")) ? (Map<?, ?>) answer : null;
    }

    /** The strip that says who is signed in, or takes a person's own key. It is empty where the host has no sign-in. */
    static final class SignIn extends JPanel {
        final String base;
        final Runnable changed;
        SignIn(String base, Runnable changed) {
            super(new BorderLayout(8, 0));
            this.base = base;
            this.changed = changed;
            setBorder(BorderFactory.createCompoundBorder(BorderFactory.createMatteBorder(0, 0, 1, 0, new Color(0xE1E7EC)),
                BorderFactory.createEmptyBorder(6, 12, 6, 12)));
            setVisible(false);
        }
        void ask(String key) {
            LiveFrames.background(() -> {
                Map<?, ?> found = null;
                String why = "";
                try { found = session(base, key); }
                catch (java.io.IOException | RuntimeException e) {
                    why = String.valueOf(e.getMessage());
                    try { found = session(base, null); } catch (java.io.IOException | RuntimeException again) { }
                }
                Map<?, ?> answer = found;
                String refused = key == null ? "" : why;
                SwingUtilities.invokeLater(() -> { show(answer, refused); changed.run(); });
            });
        }
        void show(Map<?, ?> answer, String refused) {
            removeAll();
            setVisible(answer != null);
            if (answer != null && !text(answer.get("user")).isEmpty()) {
                JButton out = linkButton("Sign out");
                out.addActionListener(e -> { out.setEnabled(false); ask(""); });
                add(plainLabel("Signed in as " + text(answer.get("name"))), BorderLayout.CENTER);
                add(out, BorderLayout.EAST);
            } else if (answer != null) {
                JPasswordField key = new JPasswordField();
                JButton in = plainButton("Sign in");
                JLabel caption = plainLabel("Your " + text(answer.get("provider")) + " key");
                caption.setLabelFor(key);
                key.getAccessibleContext().setAccessibleName(caption.getText());
                Runnable go = () -> {
                    char[] typed = key.getPassword();
                    String value = new String(typed).trim();
                    java.util.Arrays.fill(typed, ' ');
                    key.setText("");
                    if (value.isEmpty()) return;
                    in.setEnabled(false);
                    ask(value);
                };
                key.addActionListener(e -> go.run());
                in.addActionListener(e -> go.run());
                add(caption, BorderLayout.WEST);
                add(key, BorderLayout.CENTER);
                add(in, BorderLayout.EAST);
                if (!refused.isEmpty()) {
                    JLabel note = plainLabel(refused);
                    note.setForeground(new Color(0x962D2A));
                    add(note, BorderLayout.SOUTH);
                }
            }
            revalidate();
            repaint();
        }
    }

    /** local: the host in this process, over the app a store directory holds. */
    static final class LocalTransport implements Transport {
        LocalTransport(String store) { Host.open(store.replace('\\', '/')); }

        public Answer navigate(String body, String caller) {
            Map<String, Object> out = HttpTransport.request(Host.obj("method", "POST", "resource", "navigate",
                "caller", Router.login(), "contentType", "application/json", "body", Json.parse(body)));
            return new Answer(((Number) out.get("status")).intValue(), String.valueOf(out.get("body")));
        }
    }

    interface TransportFactory { Transport make(); }

    static final LinkedHashMap<String, TransportFactory> TRANSPORTS = new LinkedHashMap<String, TransportFactory>();
    static final Map<String, Transport> MADE = new java.util.HashMap<String, Transport>();

    static {
        registerTransport("remote", () -> new RemoteTransport(serveBase()));
        registerTransport("local", () -> new LocalTransport(Reader.path("AREST_STORE", ".")));
    }

    /** Register a transport under its name; the last registration of a name is the one asked for. */
    static void registerTransport(String name, TransportFactory factory) {
        TRANSPORTS.put(name, factory);
        MADE.remove(name);
    }

    /** The transport registered under a name, made once; a name nothing registered is an error, never a default. */
    static synchronized Transport transportNamed(String name) {
        Transport made = MADE.get(name);
        if (made != null) return made;
        TransportFactory f = TRANSPORTS.get(name);
        if (f == null) throw new IllegalArgumentException("no transport is registered as '" + name + "' (registered: " + TRANSPORTS.keySet() + ")");
        made = f.make();
        MADE.put(name, made);
        return made;
    }

    /** The transport this container's deployment names (AREST_TRANSPORT), remote when it names none. */
    static Transport transportOf() { return transportNamed(Reader.path("AREST_TRANSPORT", "remote")); }

    static String read(java.io.InputStream in) throws java.io.IOException {
        if (in == null) return "";
        java.io.ByteArrayOutputStream b = new java.io.ByteArrayOutputStream();
        byte[] buf = new byte[8192];
        for (int n = in.read(buf); n > 0; n = in.read(buf)) b.write(buf, 0, n);
        in.close();
        return new String(b.toByteArray(), "UTF-8");
    }

    // ---- THE PLATFORM: its stacks, its pane widths, the last frame ---------

    /** The master pane's width in a split view; the detail takes the rest. */
    static final int MASTER_WIDTH = 320;
    /** Below this window width the platform registers one pane, as a phone does. */
    static final int SPLIT_MIN_WIDTH = 900;

    static String[] panesFor(int width) {
        return width >= SPLIT_MIN_WIDTH ? new String[] { "master", "detail" } : new String[] { "master" };
    }

    static Object stacksFor(String[] panes) {
        Object[] s = new Object[panes.length];
        for (int i = 0; i < panes.length; i++) s[i] = new Object[] { panes[i], new Object[0] };
        return s;
    }

    static int paneWidth(String[] panes, int width, int i) {
        if (panes.length <= 1) return width;
        int rest = Math.max(width - MASTER_WIDTH * (panes.length - 1), MASTER_WIDTH);
        return i < panes.length - 1 ? MASTER_WIDTH : rest;
    }

    static Object[] widths(String[] panes, int width) {
        Object[] w = new Object[panes.length];
        for (int i = 0; i < panes.length; i++) w[i] = new Object[] { panes[i], paneWidth(panes, width, i) };
        return w;
    }

    /** The App this container was opened at (AREST_APP), by its id, or none. */
    static String appOf() { String a = System.getenv("AREST_APP"); return a == null || a.isEmpty() ? null : a; }

    /** Who a front that a Workers host trusts asks for (AREST_CALLER), or nobody. */
    static String callerOf() { String c = System.getenv("AREST_CALLER"); return c == null || c.isEmpty() ? null : c; }

    /** One platform: what it registered and the last frame lambda answered, panes it left out kept. */
    static final class Platform {
        final String[] panes;
        int width;
        final List<String> registered;
        String app = appOf();
        String caller = callerOf();
        Transport transport;
        Object stacks;
        final LinkedHashMap<String, Object[]> placed = new LinkedHashMap<String, Object[]>();
        Object[] tabs;
        Object[] alert;
        boolean editsCleared;
        List<String> unpaired = new ArrayList<String>();
        int status;

        Platform(int width, List<String> registered) {
            this.width = width;
            this.panes = panesFor(width);
            this.registered = registered;
            this.stacks = stacksFor(panes);
        }

        Frame go(Object address, String from) throws java.io.IOException {
            if (transport == null) transport = transportOf();
            Frame f = navigate(transport, stacks, address, widths(panes, width), registered, from, app, caller);
            if (f.unpaired.isEmpty()) restoreFields(f, address);
            accept(f);
            return f;
        }

        void accept(Frame f) {
            unpaired = f.unpaired;
            status = f.status;
            if (!f.unpaired.isEmpty()) return;     // a refusal to draw: nothing moves
            stacks = f.stacks;
            placed.putAll(f.panes);                  // a pane the answer leaves out keeps what it showed
            tabs = f.tabs;
            alert = f.alert;
        }

        // A live Flow read supplies the complete authorized projection.
        // A pane omitted from that answer must disappear with its commands.
        void acceptLive(Frame f) {
            if (f.alert == null) f.alert = alert;
            placed.clear();
            accept(f);
        }
    }

    /** Subscribe once per visible Path. The only effect of a server event
     * is to re-read the currently displayed resource, never the last command. */
    static final class LiveFrames implements AutoCloseable {
        final java.util.Set<java.net.HttpURLConnection> streams = java.util.concurrent.ConcurrentHashMap.newKeySet();
        final java.util.function.Consumer<Frame> present;
        final javax.swing.Timer timer;
        volatile boolean closed;
        boolean busy, pending;
        String request;

        LiveFrames(Platform p, java.util.function.Consumer<Frame> present) {
            this.present = present;
            this.timer = new javax.swing.Timer(40, e -> refresh(p));
            timer.setRepeats(false);
            if (!(p.transport instanceof RemoteTransport) || !p.unpaired.isEmpty()) return;
            java.util.Set<String> urls = new java.util.LinkedHashSet<>();
            for (Map.Entry<String, Object[]> pane : p.placed.entrySet()) {
                if (pane.getValue().length == 0 || !(pane.getValue()[0] instanceof Object[])) return;
                Object[] header = (Object[]) pane.getValue()[0];
                Map<String, Object> h = props(header);
                if (!"listview".equals(kindOf(header)) || !"Flow".equals(h.get("Layout")) || !(h.get("Path") instanceof Object[])) return;
                Object[] path = (Object[]) h.get("Path");
                StringBuilder url = new StringBuilder(((RemoteTransport) p.transport).base + "/events");
                for (Object part : path) {
                    if (!(part instanceof String) || "".equals(part) || ".".equals(part) || "..".equals(part)) return;
                    url.append('/').append(java.net.URLEncoder.encode((String) part, java.nio.charset.StandardCharsets.UTF_8).replace("+", "%20"));
                }
                urls.add(url.toString());
                // Last pane is current. Snapshot this request before the next navigation.
                request = requestBody(p.stacks, path, widths(p.panes, p.width), p.registered, pane.getKey(), p.app);
            }
            for (String url : urls) background(() -> watch(url));
        }

        static void background(Runnable task) {
            Thread thread = new Thread(task, "arest-live");
            thread.setDaemon(true);
            thread.start();
        }

        void watch(String url) {
            while (!closed) {
                java.net.HttpURLConnection c = null;
                try {
                    c = (java.net.HttpURLConnection) new java.net.URL(url).openConnection();
                    streams.add(c);
                    if (closed) return;
                    c.setRequestProperty("Accept", "text/event-stream");
                    c.setInstanceFollowRedirects(false);
                    c.setConnectTimeout(3000);
                    c.setReadTimeout(15000); // includes heartbeats
                    int status = c.getResponseCode();
                    if (status == 429 || status >= 500) throw new java.io.IOException("Event stream unavailable");
                    if (status != 200 || !"text/event-stream".equalsIgnoreCase(String.valueOf(c.getContentType()).split(";")[0].trim()))
                        return; // still works against hosts without event support
                    try (java.io.BufferedReader in = new java.io.BufferedReader(new java.io.InputStreamReader(
                            c.getInputStream(), java.nio.charset.StandardCharsets.UTF_8))) {
                        String line;
                        while (!closed && (line = in.readLine()) != null) {
                            if ("event: ready".equals(line) || "event: invalidate".equals(line))
                                SwingUtilities.invokeLater(() -> {
                                    if (!closed && !timer.isRunning()) {
                                        timer.setInitialDelay(40);
                                        timer.start();
                                    }
                                });
                        }
                    }
                } catch (java.io.IOException ex) { /* re-read on reconnect */ }
                finally { if (c != null) { streams.remove(c); c.disconnect(); } }
                try { Thread.sleep(2000); } catch (InterruptedException ex) { return; }
            }
        }

        void refresh(Platform p) {
            if (closed) return;
            if (busy) { pending = true; return; }
            busy = true;
            pending = false;
            background(() -> {
                Frame fresh = null;
                try { fresh = frameOf(p.transport.navigate(request, p.caller)); }
                catch (java.io.IOException ex) { /* retry the read, never a write */ }
                finally {
                    Frame result = fresh;
                    SwingUtilities.invokeLater(() -> {
                        busy = false;
                        if (closed) return; // a later navigation owns the screen
                        if (result != null) present.accept(result);
                        if (pending || result == null) {
                            timer.setInitialDelay(pending ? 40 : 2000);
                            timer.restart();
                        }
                    });
                }
            });
        }

        public void close() {
            closed = true;
            timer.stop();
            // Disconnect can block waiting for the next heartbeat.
            if (!streams.isEmpty()) background(() -> streams.forEach(java.net.HttpURLConnection::disconnect));
        }
    }

    // ---- THE WINDOW --------------------------------------------------------

    // Editing must pause too. In Swing, disabling a panel alone leaves its
    // children interactive. Only resume controls which were enabled to begin with.
    static void hold(Component c, List<Component> held) {
        if (c instanceof JButton || c instanceof JTextComponent || c instanceof JComboBox ||
                c instanceof JSlider || c instanceof JCheckBox) {
            if (c.isEnabled()) {
                held.add(c);
                c.setEnabled(false);
            }
        } else if (c instanceof Container) {
            for (Component child : ((Container) c).getComponents()) hold(child, held);
        }
    }

    /** Opens the window at the address given, as the browser has it (Order/17), or at the root. */
    public static void main(String[] args) {
        Object[] start = address(args.length > 0 ? args[0] : "");
        SwingUtilities.invokeLater(() -> open(start));
    }

    // The path that an address names: its segments, as the browser's address bar has them, or a JSON list.
    static Object[] address(String text) {
        if (text.trim().startsWith("[")) return (Object[]) Json.parse(text);
        List<Object> path = new ArrayList<>();
        for (String s : text.split("/")) if (!s.isEmpty())
            path.add(java.net.URLDecoder.decode(s.replace("+", "%2B"), java.nio.charset.StandardCharsets.UTF_8));
        return path.toArray();
    }

    // A submission starts with a nested server-supplied link. A plain
    // resource path may itself begin with the word "submit".
    static String pendingTitle(Object address) {
        if (!(address instanceof Object[])) return null;
        Object[] sent = (Object[]) address;
        if (sent.length == 0 || !(sent[0] instanceof Object[])) return null;
        Object[] link = (Object[]) sent[0];
        if (link.length != 4 || !"submit".equals(link[0])) return null;
        if (link[1] instanceof String) return "Applying transition…";
        if ("create".equals(link[2])) return "Creating record…";
        if ("delete".equals(link[2])) return "Deleting record…";
        return "Saving changes…";
    }

    static void open(Object[] start) {
        try { UIManager.setLookAndFeel(UIManager.getSystemLookAndFeelClassName()); } catch (Exception e) { /* the cross-platform one */ }
        // The serving host's session cookie, for this window alone.
        java.net.CookieHandler.setDefault(new java.net.CookieManager());
        final Platform platform = new Platform(1100, registeredNames());
        final JFrame frame = new JFrame("AREST");
        frame.setDefaultCloseOperation(JFrame.DO_NOTHING_ON_CLOSE);
        final JPanel alertHolder = new JPanel(new BorderLayout());
        final JPanel panes = new JPanel();
        panes.setLayout(new BoxLayout(panes, BoxLayout.X_AXIS));
        final JPanel top = new JPanel(new BorderLayout());
        final SignIn signIn = new SignIn(serveBase(), () -> NAVIGATOR.go(start, null));
        top.add(signIn, BorderLayout.NORTH);
        top.add(alertHolder, BorderLayout.SOUTH);
        frame.getContentPane().add(top, BorderLayout.NORTH);
        frame.getContentPane().add(panes, BorderLayout.CENTER);
        frame.setMinimumSize(new Dimension(670, 360));
        frame.setSize(platform.width, 760);
        // Only one request may consume the displayed controls before the
        // returned frame replaces them, even when a button is double clicked.
        final java.util.concurrent.atomic.AtomicBoolean pending = new java.util.concurrent.atomic.AtomicBoolean();
        final LiveFrames[] live = new LiveFrames[1];
        frame.addWindowListener(new java.awt.event.WindowAdapter() {
            @Override public void windowClosing(java.awt.event.WindowEvent e) {
                if (!canLeave(panes.getComponents(), null, null)) return;
                if (live[0] != null) live[0].close();
                frame.dispose();
            }
        });
        NAVIGATOR = (address, from) -> {
            if (!pending.compareAndSet(false, true)) return;
            if (!canLeave(panes.getComponents(), address, from)) { pending.set(false); return; }
            if (live[0] != null) live[0].close();
            frame.setCursor(Cursor.getPredefinedCursor(Cursor.WAIT_CURSOR));
            List<Component> held = new ArrayList<>();
            hold(panes, held);
            String title = pendingTitle(address);
            if (title != null) {
                platform.alert = null;
                head(platform, alertHolder, alert(new Object[] { "alert", new Object[] { member("Title", title) } }, null));
                alertHolder.revalidate();
                alertHolder.repaint();
            }
            platform.width = frame.getContentPane().getWidth();
            new Thread(() -> {
                try {
                    platform.go(address, from);
                    SwingUtilities.invokeLater(() -> redraw(platform, alertHolder, panes, frame, false));
                } catch (Exception e) {
                    SwingUtilities.invokeLater(() -> {
                        head(platform, alertHolder, alert(new Object[] { "alert", new Object[] {
                            new Object[] { "Title", "error" }, new Object[] { "Message", String.valueOf(e.getMessage()) } } }, null));
                        frame.revalidate();
                    });
                } finally {
                    SwingUtilities.invokeLater(() -> {
                        for (Component control : held) control.setEnabled(true);
                        frame.setCursor(Cursor.getDefaultCursor());
                        pending.set(false);
                        if (!frame.isDisplayable()) return;
                        live[0] = new LiveFrames(platform, fresh -> {
                            platform.acceptLive(fresh);
                            redraw(platform, alertHolder, panes, frame, true);
                        });
                    });
                }
            }).start();
        };
        frame.setVisible(true);
        if (transportOf() instanceof RemoteTransport) signIn.ask(null);   // and then the start, as whoever that is
        else NAVIGATOR.go(start, null);              // MonoCross's NavigateOnLoad: the root, or the address given
    }

    static void redraw(Platform platform, JPanel alertHolder, JPanel panes, JFrame frame, boolean live) {
        Map<String, Integer> offsets = new LinkedHashMap<>();
        for (Component child : panes.getComponents()) {
            ViewPanel v = (ViewPanel) child;
            offsets.put(v.page, v.scroll.getVerticalScrollBar().getValue());
        }
        updateViews(platform, alertHolder, panes, live);
        frame.validate();
        for (Component child : panes.getComponents()) {
            ViewPanel v = (ViewPanel) child;
            v.scroll.getVerticalScrollBar().setValue(offsets.getOrDefault(v.page, 0));
            if (!live) v.revealCurrent();
        }
        frame.repaint();
    }

    static void updateViews(Platform platform, JPanel alertHolder, JPanel panes, boolean live) {
        Map<String, ViewPanel> priorViews = new LinkedHashMap<>();
        if (live) {
            for (Component child : panes.getComponents()) {
                ViewPanel prior = (ViewPanel) child;
                priorViews.put(prior.source.name, prior);
            }
        } else {
            panes.removeAll();
            platform.editsCleared = false;
        }
        alertHolder.removeAll();
        if (!platform.unpaired.isEmpty()) {
            // THE GATE IS LAMBDA'S: a frame naming an unpaired kind is a refusal to draw, by name
            JLabel refusal = new JLabel("refusing to draw: lambda declares control kinds this container does not pair: "
                + String.join(", ", platform.unpaired));
            refusal.setForeground(new Color(0xB0, 0x00, 0x20));
            alertHolder.add(refusal);
            System.err.println(refusal.getText());
        } else {
            head(platform, alertHolder, platform.alert != null ? draw(platform.alert, null) : null);
            int i = 0;
            for (Map.Entry<String, Object[]> e : platform.placed.entrySet()) {
                ViewPanel prior = priorViews.remove(e.getKey());
                boolean unchanged = prior != null && java.util.Objects.deepEquals(prior.rows, e.getValue());
                ViewPanel s = unchanged ? prior : (ViewPanel) screen(e.getValue(), new Pane(e.getKey()));
                int w = paneWidth(platform.panes, platform.width, i++);
                boolean fill = i == platform.placed.size();
                s.setMinimumSize(new Dimension(fill ? 0 : w, 0));
                s.setPreferredSize(new Dimension(w, 0));
                s.setMaximumSize(new Dimension(fill ? Integer.MAX_VALUE : w, Integer.MAX_VALUE));
                if (unchanged) {
                    if (panes.getComponent(i - 1) != prior) panes.setComponentZOrder(prior, i - 1);
                } else {
                    panes.add(s, i - 1);
                    if (prior != null) {
                        platform.editsCleared |= s.restoreDrafts(prior);
                        panes.remove(prior);
                    }
                }
            }
        }
        for (ViewPanel removed : priorViews.values()) {
            platform.editsCleared |= removed.source.hasEdits();
            panes.remove(removed);
        }
        if (platform.editsCleared)
            alertHolder.add(alert(new Object[] { "alert", new Object[] {
                member("Title", "Unsaved changes"),
                member("Message", "The form changed. Some unsaved edits were cleared. Review the current values before submitting.")
            } }, null), BorderLayout.SOUTH);
    }

    // ---- OFFSCREEN: a frame painted without a window -----------------------

    /** Lay a component tree out at its size, with no window: what the toolkit would do on show. */
    static void layout(Component c) {
        synchronized (c.getTreeLock()) { c.doLayout(); }
        if (c instanceof Container) for (Component k : ((Container) c).getComponents()) layout(k);
    }

    /** The platform's frame as an image: the alert, then each pane at its width, up to maxHeight. */
    static java.awt.image.BufferedImage paint(Platform platform, int maxHeight) {
        List<JComponent> views = new ArrayList<JComponent>();
        int height = 0;
        for (Map.Entry<String, Object[]> e : platform.placed.entrySet()) {
            JComponent v = screen(e.getValue(), new Pane(e.getKey()));
            views.add(v);
            height = Math.max(height, v.getPreferredSize().height);
        }
        JPanel head = new JPanel(new BorderLayout());
        head(platform, head, platform.alert != null ? draw(platform.alert, null) : null);
        int headH = head.getPreferredSize().height;
        height = Math.min(maxHeight, Math.max(1, height));
        java.awt.image.BufferedImage img = new java.awt.image.BufferedImage(
            platform.width, headH + height, java.awt.image.BufferedImage.TYPE_INT_RGB);
        Graphics2D g = img.createGraphics();
        g.setRenderingHint(RenderingHints.KEY_TEXT_ANTIALIASING, RenderingHints.VALUE_TEXT_ANTIALIAS_ON);
        g.setColor(Color.WHITE);
        g.fillRect(0, 0, img.getWidth(), img.getHeight());
        if (headH > 0) {
            head.setSize(platform.width, headH);
            layout(head);
            head.printAll(g);
        }
        int x = 0;
        for (int i = 0; i < views.size(); i++) {
            JComponent v = views.get(i);
            int w = paneWidth(platform.panes, platform.width, i);
            v.setSize(w, height);
            layout(v);
            ((ViewPanel) v).revealCurrent();
            Graphics2D pg = (Graphics2D) g.create(x, headH, w, height);
            v.printAll(pg);
            pg.dispose();
            g.setColor(new Color(0xDD, 0xDD, 0xDD));
            g.drawLine(x + w - 1, headH, x + w - 1, headH + height);
            x += w;
        }
        g.dispose();
        return img;
    }

    // ---- JSON, the request's and the answer's encoding ---------------------

    static final class Json {
        private final String s;
        private int i;
        private Json(String s) { this.s = s; }

        static Object parse(String text) {
            Json j = new Json(text);
            j.ws();
            Object v = j.value();
            j.ws();
            if (j.i != j.s.length()) throw new IllegalArgumentException("json: trailing text at " + j.i);
            return v;
        }

        private void ws() { while (i < s.length() && Character.isWhitespace(s.charAt(i))) i++; }

        private Object value() {
            if (i >= s.length()) throw new IllegalArgumentException("json: unexpected end");
            char c = s.charAt(i);
            if (c == '[') {
                i++;
                List<Object> out = new ArrayList<Object>();
                ws();
                if (s.charAt(i) == ']') { i++; return out.toArray(); }
                while (true) {
                    ws(); out.add(value()); ws();
                    char d = s.charAt(i++);
                    if (d == ']') return out.toArray();
                    if (d != ',') throw new IllegalArgumentException("json: expected , or ] at " + (i - 1));
                }
            }
            if (c == '{') {
                i++;
                Map<String, Object> out = new LinkedHashMap<String, Object>();
                ws();
                if (s.charAt(i) == '}') { i++; return out; }
                while (true) {
                    ws(); String k = string(); ws();
                    if (s.charAt(i++) != ':') throw new IllegalArgumentException("json: expected : at " + (i - 1));
                    ws(); out.put(k, value()); ws();
                    char d = s.charAt(i++);
                    if (d == '}') return out;
                    if (d != ',') throw new IllegalArgumentException("json: expected , or } at " + (i - 1));
                }
            }
            if (c == '"') return string();
            if (s.startsWith("true", i)) { i += 4; return Boolean.TRUE; }
            if (s.startsWith("false", i)) { i += 5; return Boolean.FALSE; }
            if (s.startsWith("null", i)) { i += 4; return null; }
            int start = i;
            while (i < s.length() && "+-0123456789.eE".indexOf(s.charAt(i)) >= 0) i++;
            String n = s.substring(start, i);
            if (n.isEmpty()) throw new IllegalArgumentException("json: unexpected " + c + " at " + start);
            if (n.indexOf('.') < 0 && n.indexOf('e') < 0 && n.indexOf('E') < 0) {
                return Long.valueOf(Long.parseLong(n));
            }
            return Double.valueOf(n);
        }

        private String string() {
            if (s.charAt(i) != '"') throw new IllegalArgumentException("json: expected a string at " + i);
            i++;
            StringBuilder b = new StringBuilder();
            while (true) {
                char c = s.charAt(i++);
                if (c == '"') return b.toString();
                if (c != '\\') { b.append(c); continue; }
                char e = s.charAt(i++);
                switch (e) {
                    case '"': b.append('"'); break;
                    case '\\': b.append('\\'); break;
                    case '/': b.append('/'); break;
                    case 'b': b.append('\b'); break;
                    case 'f': b.append('\f'); break;
                    case 'n': b.append('\n'); break;
                    case 'r': b.append('\r'); break;
                    case 't': b.append('\t'); break;
                    case 'u': b.append((char) Integer.parseInt(s.substring(i, i + 4), 16)); i += 4; break;
                    default: throw new IllegalArgumentException("json: bad escape at " + (i - 1));
                }
            }
        }

        static String write(Object v) {
            StringBuilder b = new StringBuilder();
            write(v, b);
            return b.toString();
        }

        private static void write(Object v, StringBuilder b) {
            if (v == null) { b.append("null"); return; }
            if (v instanceof Object[]) {
                b.append('[');
                Object[] a = (Object[]) v;
                for (int k = 0; k < a.length; k++) { if (k > 0) b.append(','); write(a[k], b); }
                b.append(']');
                return;
            }
            if (v instanceof List) { write(((List<?>) v).toArray(), b); return; }
            if (v instanceof Map) {
                b.append('{');
                boolean first = true;
                for (Map.Entry<?, ?> e : ((Map<?, ?>) v).entrySet()) {
                    if (!first) b.append(',');
                    first = false;
                    write(String.valueOf(e.getKey()), b);
                    b.append(':');
                    write(e.getValue(), b);
                }
                b.append('}');
                return;
            }
            if (v instanceof Boolean || v instanceof Integer || v instanceof Long) { b.append(v); return; }
            if (v instanceof Number) {
                double d = ((Number) v).doubleValue();
                if (d == Math.rint(d) && Math.abs(d) < 1e15) b.append((long) d); else b.append(d);
                return;
            }
            String t = String.valueOf(v);
            b.append('"');
            for (int k = 0; k < t.length(); k++) {
                char c = t.charAt(k);
                if (c == '"') b.append("\\\"");
                else if (c == '\\') b.append("\\\\");
                else if (c == '\n') b.append("\\n");
                else if (c == '\r') b.append("\\r");
                else if (c == '\t') b.append("\\t");
                else if (c < 0x20) b.append(String.format("\\u%04x", (int) c));
                else b.append(c);
            }
            b.append('"');
        }
    }
}
