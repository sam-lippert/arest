import java.util.List;

// The two transports answer alike (Gui.java, THE TRANSPORTS). A screen is the same bytes whether the host
// ran in this process or behind its HTTP listener. This walks one fixed sequence of navigations through the
// local and the remote transport in step. Each request is built once, by Gui.requestBody, and handed to
// both. Per screen it prints each side's status, its length and its time, and whether the texts are the
// same bytes. The exit status is 0 only when every screen is.
//
//   java TransportCheck [app] [caller]
//
// The sequence writes, so the serving host (AREST_SERVE, or AREST_PORT on this machine) and the local
// transport (AREST_STORE) are each given a copy of one store directory, built from
// tools/lean-host/examples/desk. The screens are the root, a collection, an entity, a transition the server
// offers, and the same link again, which it no longer offers. tools/lean-host/tests/streams.py runs it.
public class TransportCheck {
    static final Object[] ASSIGN = { "submit", "SupportCase", "SC-1042", "Assign case" };
    static final Object[][] SCREENS = {
        { "root", new Object[0], null, 200 },
        { "collection", new Object[] { "SupportCase" }, "master", 200 },
        { "entity", new Object[] { "SupportCase", "SC-1042" }, "master", 200 },
        { "transition", new Object[] { ASSIGN }, "detail", 200 },
        { "transition no longer offered", new Object[] { ASSIGN }, "detail", 409 },
    };

    public static void main(String[] args) throws Exception {
        String app = args.length > 0 && !args[0].isEmpty() ? args[0] : null;
        String caller = args.length > 1 && !args[1].isEmpty() ? args[1] : null;
        long t0 = System.nanoTime();
        Gui.Transport local = Gui.transportNamed("local");
        System.out.println(String.format("local: loaded in %.1f s", (System.nanoTime() - t0) / 1e9));
        Gui.Transport remote = Gui.transportNamed("remote");
        String[] panes = { "master", "detail" };
        Object stacks = Gui.stacksFor(panes);
        Object[] widths = Gui.widths(panes, 980);
        List<String> registered = Gui.registeredNames();
        boolean all = true;
        for (Object[] screen : SCREENS) {
            String body = Gui.requestBody(stacks, screen[1], widths, registered, (String) screen[2], app);
            long a = System.nanoTime();
            Gui.Answer left = local.navigate(body, caller);
            long b = System.nanoTime();
            Gui.Answer right = remote.navigate(body, caller);
            long c = System.nanoTime();
            boolean same = left.status == (Integer) screen[3] && left.status == right.status && left.text.equals(right.text);
            all &= same;
            System.out.println(String.format("%s  %s: status %d / %d, %d / %d B, local %d ms, remote %d ms",
                same ? "same" : "DIFFERENT", screen[0], left.status, right.status,
                left.text.getBytes("UTF-8").length, right.text.getBytes("UTF-8").length,
                (b - a) / 1000000, (c - b) / 1000000));
            try { stacks = Gui.frameFrom(Gui.Json.parse(left.text), left.status).stacks; } catch (RuntimeException e) { /* keep the stacks */ }
        }
        System.exit(all ? 0 : 1);
    }
}
