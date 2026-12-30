import java.sql.Connection;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.UUID;
import java.util.concurrent.ArrayBlockingQueue;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.TimeUnit;

// Only the listener owns sockets. An app process owns its generated
// watch plans. The router carries opaque subscription ids between them.
final class ChangeFeed {
    private static final Map<String, ArrayBlockingQueue<Boolean>> signals = new ConcurrentHashMap<>();

    static String open() {
        String id = UUID.randomUUID().toString();
        signals.put(id, new ArrayBlockingQueue<>(1));
        return id;
    }

    static void close(String id) { signals.remove(id); }

    static void wake(String id) {
        var queue = signals.get(id);
        if (queue != null) queue.offer(true);
    }

    static void await(String id, long nanos) throws InterruptedException {
        signals.get(id).poll(nanos, TimeUnit.NANOSECONDS);
    }

    // Host-side state is local to one app's serial evaluator. The watch
    // holds bound identifiers only, never a population or a change log.
    private record Watch(Registrations.Stamp stamp, Map<String, List<Object[]>> probes) {}
    private static final Map<String, Watch> subscriptions = new LinkedHashMap<>();
    private static final List<String> pending = new ArrayList<>();
    private static Map<String, String> statements;

    // The statement string is an opaque identity supplied by app:watchWrites.
    // Conflicting mappings cannot justify skipping a read.
    private static Map<String, String> index() {
        Map<String, String> result = new HashMap<>();
        if (!Arest.DEFS.containsKey("app:watchWrites") || !Arest.DEFS.containsKey("app:watchPlan"))
            return result;
        for (Object r : (Object[]) Arest.Ev("app:watchWrites", new Object[0])) {
            if (!(r instanceof Object[] row) || row.length != 4 || !(row[0] instanceof String name))
                return Map.of();
            for (int i = 2; i <= 3; i++) {
                if (!(row[i] instanceof String sql)) return Map.of();
                result.merge(sql, name, (a,b) -> a.equals(b) ? a : "");
            }
        }
        return result;
    }

    static Registrations.Stamp sample() {
        if (statements == null) {
            try { statements = index(); }
            catch (RuntimeException e) { statements = Map.of(); }
        }
        return Registrations.sample(Host.db, !statements.isEmpty());
    }

    static boolean current(String id, Registrations.Stamp stamp) {
        Watch w = subscriptions.get(id);
        return w != null && w.stamp.equals(stamp);
    }

    private static Map<String, List<Object[]>> probes(String[] path) {
        if (statements.isEmpty()) return Map.of();
        Object raw = Arest.Ev("app:watchPlan", path);
        Map<String, List<Object[]>> result = new HashMap<>();
        for (Object r : (Object[]) raw) {
            if (!(r instanceof Object[] row) || row.length != 2 || !(row[0] instanceof String name) ||
                name.isEmpty() || !(row[1] instanceof Object[] bindings)) return Map.of();
            for (Object b : bindings)
                if (!(b instanceof Object[] pair) || pair.length != 2 || !(pair[0] instanceof Long pos) ||
                    pos < 1 || pos > Integer.MAX_VALUE || !(pair[1] instanceof String)) return Map.of();
            result.computeIfAbsent(name, k -> new ArrayList<>()).add(bindings);
        }
        return result;
    }

    static void observe(String id, String[] path, Registrations.Stamp stamp) {
        Map<String, List<Object[]>> bound;
        try { bound = probes(path); }
        catch (RuntimeException e) { bound = Map.of(); }
        if (subscriptions.size() >= HttpTransport.MAX_STREAMS && !subscriptions.containsKey(id))
            subscriptions.remove(subscriptions.keySet().iterator().next());
        subscriptions.put(id, new Watch(stamp, bound));
        Registrations.observer = ChangeFeed::commit;
    }

    static void release(String id) {
        subscriptions.remove(id);
        if (subscriptions.isEmpty()) Registrations.observer = null;
    }

    private static boolean matches(Object[] bindings, Object[] values) {
        for (Object b : bindings) {
            Object[] pair = (Object[]) b;
            int index = ((Long) pair[0]).intValue() - 1;
            if (index >= values.length || !(values[index] instanceof String)) return true;
            if (!pair[1].equals(values[index])) return false;
        }
        return true;
    }

    // Unknown steps, schema changes and a different writer force a fresh
    // projection. Include all put and drop steps in the judged program,
    // including derived facts and machine changes outside the request.
    private static boolean affected(Watch w, Connection c, Object[] steps, Object[] results) {
        if (w.stamp.connection() != c || w.probes.isEmpty() || steps == null ||
            results == null || results.length != steps.length) return true;
        for (int i = 0; i < steps.length; i++) {
            if (!(steps[i] instanceof Object[] step) || step.length != 3 || !"put".equals(step[0]) ||
                !(step[2] instanceof Object[] values)) return true;
            if (Long.valueOf(0).equals(results[i])) continue;
            String key = statements.get(step[1]);
            if (key == null || key.isEmpty()) return true;
            List<Object[]> candidates = w.probes.get(key);
            if (candidates != null) for (Object[] row : candidates) if (matches(row, values)) return true;
        }
        return false;
    }

    private static void commit(Connection c, Object[] steps, Object[] results) {
        try {
            subscriptions.entrySet().removeIf(entry -> {
                if (!affected(entry.getValue(), c, steps, results)) return false;
                if (Host.fromRouter) synchronized (pending) { pending.add(entry.getKey()); }
                else wake(entry.getKey());
                return true;
            });
        } catch (RuntimeException e) {
            // A broken index or listener must only lose the optimization.
            subscriptions.clear();
        }
        if (subscriptions.isEmpty()) Registrations.observer = null;
    }

    // Outside the writer's lock, on the private router pipe.
    static void flush() {
        Object[] ids;
        synchronized (pending) {
            if (pending.isEmpty()) return;
            ids = pending.toArray();
            pending.clear();
        }
        Host.OUT.println(Gui.Json.write(Host.obj("jsonrpc", "2.0", "method", "http/changed", "params", ids)));
    }
}
