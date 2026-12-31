import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

// What an evaluation spends its time on (AREST_PROFILE). Each named application puts its name on a stack; a sampler counts,
// about every millisecond, the name on top (self) and each name on the stack once (inclusive), and the counts are printed
// to stderr at exit. It means nothing to an answer, and off it costs one branch.
final class Profile {
    static final boolean ON = System.getenv("AREST_PROFILE") != null;
    static String[] names = new String[1 << 16];
    static volatile int depth = 0;
    // the thread that evaluates, and, under AREST_PROFILE_ALLOC, the bytes it allocated charged to the names on its stack
    static volatile Thread thread = null;
    static final boolean ALLOC = System.getenv("AREST_PROFILE_ALLOC") != null;
    static final Map<String, long[]> ALLOCS = new HashMap<String, long[]>();
    // the name whose askers the profile also shows (AREST_PROFILE_OF), and the samples of it by the names above it
    static final String OF = System.getenv("AREST_PROFILE_OF");
    static final Map<String, Long> WAYS = new HashMap<String, Long>();
    static {
        if (ON) {
            final Map<String, long[]> counts = new HashMap<String, long[]>();
            final long[] total = new long[1];
            final long t0 = System.nanoTime();
            Thread sampler = new Thread(() -> {
                java.util.Set<String> seen = new java.util.HashSet<String>();
                com.sun.management.ThreadMXBean mx = ALLOC ? (com.sun.management.ThreadMXBean) java.lang.management.ManagementFactory.getThreadMXBean() : null;
                long lastBytes = -1; Thread lastThread = null;
                while (true) {
                    try { Thread.sleep(1); } catch (InterruptedException e) { return; }
                    String[] s = names;
                    int sp = Math.min(depth, s.length);
                    if (sp == 0) continue;
                    long delta = 0;
                    if (mx != null && thread != null) {
                        long b = mx.getThreadAllocatedBytes(thread.getId());
                        if (thread == lastThread && lastBytes >= 0 && b >= lastBytes) delta = b - lastBytes;
                        lastBytes = b; lastThread = thread;
                    }
                    synchronized (counts) {
                        total[0]++;
                        if (delta > 0) {
                            java.util.Set<String> aseen = new java.util.HashSet<String>();
                            for (int i = 0; i < sp; i++) { String n = s[i]; if (n != null && aseen.add(n)) addAlloc(n, 1, delta); }
                            if (s[sp - 1] != null) addAlloc(s[sp - 1], 0, delta);
                            addAlloc("(all)", 1, delta);
                        }
                        seen.clear();
                        for (int i = 0; i < sp; i++) {
                            String n = s[i];
                            if (n != null && seen.add(n)) count(counts, n, 1);
                        }
                        if (s[sp - 1] != null) count(counts, s[sp - 1], 0);
                        if (OF != null && OF.equals(s[sp - 1])) {
                            StringBuilder way = new StringBuilder();
                            for (int i = sp - 2, n = 0; i >= 0 && n < 6; i--)
                                if (s[i] != null && !s[i].equals(s[i + 1]) && !"CONS".equals(s[i])) { way.append(n++ == 0 ? "" : " < ").append(s[i]); }
                            WAYS.merge(way.toString(), 1L, Long::sum);
                        }
                    }
                }
            });
            sampler.setDaemon(true);
            sampler.start();
            // where AREST_PROFILE names a file, the profile is written there every 30 s too, so a long run can be read
            final String file = System.getenv("AREST_PROFILE");
            Runtime.getRuntime().addShutdownHook(new Thread(() -> System.err.print(text(counts, total, t0))));
            if (!"1".equals(file)) {
                Thread writer = new Thread(() -> {
                    while (true) {
                        try { Thread.sleep(30000); } catch (InterruptedException e) { return; }
                        try { java.nio.file.Files.write(java.nio.file.Paths.get(file), text(counts, total, t0).getBytes("UTF-8")); }
                        catch (Exception e) { }
                    }
                });
                writer.setDaemon(true);
                writer.start();
            }
        }
    }
    static String text(Map<String, long[]> counts, long[] total, long t0) {
        StringBuilder b = new StringBuilder();
        synchronized (counts) {
            b.append("profile: ").append(total[0]).append(" samples over ")
             .append((System.nanoTime() - t0) / 1000000000L).append(" s\n");
            for (int k = 0; k < 2; k++) {
                final int by = k;
                List<Map.Entry<String, long[]>> es = new ArrayList<Map.Entry<String, long[]>>(counts.entrySet());
                es.sort((p, q) -> Long.compare(q.getValue()[by], p.getValue()[by]));
                b.append(by == 0 ? "-- self\n" : "-- inclusive\n");
                for (int i = 0; i < Math.min(ROWS, es.size()); i++)
                    b.append(String.format("%6.2f%%  %s%n", 100.0 * es.get(i).getValue()[by] / Math.max(1, total[0]), es.get(i).getKey()));
            }
            if (OF != null) {
                List<Map.Entry<String, Long>> es = new ArrayList<Map.Entry<String, Long>>(WAYS.entrySet());
                es.sort((p, q) -> Long.compare(q.getValue(), p.getValue()));
                b.append("-- what asks for ").append(OF).append("\n");
                for (int i = 0; i < Math.min(ROWS, es.size()); i++)
                    b.append(String.format("%6.2f%%  %s%n", 100.0 * es.get(i).getValue() / Math.max(1, total[0]), es.get(i).getKey()));
            }
            if (ALLOC) for (int k = 0; k < 2; k++) {
                final int by = k;
                List<Map.Entry<String, long[]>> es = new ArrayList<Map.Entry<String, long[]>>(ALLOCS.entrySet());
                es.sort((p, q) -> Long.compare(q.getValue()[by], p.getValue()[by]));
                b.append(by == 0 ? "-- allocated self (MB)\n" : "-- allocated inclusive (MB)\n");
                for (int i = 0; i < Math.min(ROWS, es.size()); i++)
                    b.append(String.format("%9.1f  %s%n", es.get(i).getValue()[by] / 1048576.0, es.get(i).getKey()));
            }
        }
        return b.toString();
    }
    // how many names each list of the profile shows (AREST_PROFILE_ROWS, 80 where unset)
    static final int ROWS = System.getenv("AREST_PROFILE_ROWS") == null ? 80 : Integer.parseInt(System.getenv("AREST_PROFILE_ROWS"));

    static void addAlloc(String n, int at, long bytes) {
        long[] c = ALLOCS.get(n);
        if (c == null) { c = new long[2]; ALLOCS.put(n, c); }
        c[at] += bytes;
    }

    static void count(Map<String, long[]> counts, String n, int at) {
        long[] c = counts.get(n);
        if (c == null) { c = new long[2]; counts.put(n, c); }
        c[at]++;
    }

    static void enter(String name) {
        if (depth == names.length) names = java.util.Arrays.copyOf(names, depth * 2);
        if (depth == 0) thread = Thread.currentThread();
        names[depth] = name;
        depth = depth + 1;
    }
    static void leave() { depth = depth - 1; }
}
