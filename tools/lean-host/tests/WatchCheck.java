import java.nio.file.Path;
import java.sql.Connection;
import java.sql.PreparedStatement;
import java.util.Map;

// Run from streams.py on its disposable compiled app. Observe the private
// gate as well as the public bytes: a quiet stream alone cannot distinguish
// an omitted projection from a redundant query returning the same rows.
final class WatchCheck {
    static void check(boolean ok, String message) {
        if (!ok) throw new AssertionError(message);
    }

    static void observe(String id, String... path) {
        ChangeFeed.observe(id, path, ChangeFeed.sample());
        check(ChangeFeed.current(id, ChangeFeed.sample()), "unstable watch");
    }

    public static void main(String[] args) throws Exception {
        String base = Compile.basePath();
        Reader.load(base);
        Reader.load(Path.of(args[0], "app.lam").toString());
        Registrations.register(base);
        Host.db = Path.of(args[0], "store.db").toString();
        String a = ChangeFeed.open(), b = ChangeFeed.open(), listing = ChangeFeed.open();
        try {
            Object[] facts = {
                new Object[] { "MemoCardHasMemoText", "A", "one" },
                new Object[] { "MemoCardHasMemoText", "B", "two" }
            };
            Object[] added = (Object[]) Host.invoke("verb:assert", "Reader", new Object[] { facts });
            check("committed".equals(added[0]), "test population refused");
            observe(a, "MemoCard", "A");
            observe(b, "MemoCard", "B");
            observe(listing, "MemoCard");

            // A refresh replaces its own watch, even at the connection limit.
            try {
                for (int i = 3; i < HttpTransport.MAX_STREAMS; i++)
                    observe("extra-" + i, "MemoCard", "B");
                observe(b, "MemoCard", "B");
                check(ChangeFeed.current(a, ChangeFeed.sample()), "refresh evicted a sibling");
            } finally {
                for (int i = 3; i < HttpTransport.MAX_STREAMS; i++)
                    ChangeFeed.release("extra-" + i);
            }

            Object[] fields = { new Object[] { "MemoCardHasMemoText", "one" } };
            Object[] update = { new String[] { "MemoCard", "A" }, "update", fields,
                new Object[] { new Object[] { "MemoCardHasMemoText", "changed" } } };
            Map<String, Object> answer = HttpTransport.named(Host.invoke("verb:submit", "Reader", update));
            check("committed".equals(answer.get("outcome")), "update refused");
            var stamp = ChangeFeed.sample();
            check(!ChangeFeed.current(a, stamp), "changed role not revisited");
            check(!ChangeFeed.current(listing, stamp), "collection not revisited");
            check(ChangeFeed.current(b, stamp), "unrelated role re-read");

            // No Java commit notification is sent by this independent writer.
            try (Connection c = Registrations.open(Host.db, false);
                 PreparedStatement st = c.prepareStatement(
                    "UPDATE MemoCard SET MemoCardHasMemoText = 'external' WHERE MemoCard = 'B'")) {
                check(st.executeUpdate() == 1, "missing external row");
            }
            check(!ChangeFeed.current(b, ChangeFeed.sample()), "external change missed");
        } finally {
            for (String id : new String[] { a, b, listing }) {
                ChangeFeed.release(id);
                ChangeFeed.close(id);
            }
            Registrations.unwatch(Host.db);
        }
    }
}
