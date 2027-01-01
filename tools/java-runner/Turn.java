import java.util.LinkedList;
import java.util.concurrent.Callable;

// WHOSE TURN IT IS. The evaluator shares its indexes, so one request is evaluated at a time, in the order in which the
// requests came in. A request that waits for an outside service evaluates nothing meanwhile: it gives its turn away, and
// takes the next one once the service has answered. What is asked in the meantime is answered as another host over the
// same store would answer it.
final class Turn {
    // the requests that have come in and wait for no service, first the one whose turn it is
    private static final LinkedList<Object> LINE = new LinkedList<>();
    private static final ThreadLocal<Object> MINE = new ThreadLocal<>();

    // a place at the end of the line, taken by whoever receives the request
    static Object place() {
        Object place = new Object();
        synchronized (LINE) { LINE.addLast(place); }
        return place;
    }

    // a request that arrives on its own thread, or one that a request with a turn makes in turn
    static <T> T take(Callable<T> work) throws Exception {
        return MINE.get() != null ? work.call() : take(place(), work);
    }

    static <T> T take(Object place, Callable<T> work) throws Exception {
        first(place);
        MINE.set(place);
        try { return work.call(); }
        finally {
            MINE.remove();
            leave(place);
        }
    }

    static void take(Object place, Runnable work) {
        try { take(place, () -> { work.run(); return null; }); }
        catch (Exception e) { throw new RuntimeException(e); }
    }

    // A wait for an outside service. It keeps the turn of nobody, where the thread has none.
    static <T> T aside(Callable<T> wait) throws Exception {
        Object place = MINE.get();
        if (place == null) return wait.call();
        leave(place);
        try { return wait.call(); }
        finally {
            // the next turn, before those that came in later
            synchronized (LINE) { LINE.add(Math.min(1, LINE.size()), place); }
            first(place);
        }
    }

    private static Object next() {
        synchronized (LINE) { return LINE.peek(); }
    }

    // Each request waits at its own place, so the one that leaves wakes the next and no other.
    private static void first(Object place) {
        boolean interrupted = false;
        synchronized (place) {
            while (next() != place)
                try { place.wait(); } catch (InterruptedException e) { interrupted = true; }
        }
        if (interrupted) Thread.currentThread().interrupt();
    }

    private static void leave(Object place) {
        synchronized (LINE) { LINE.remove(place); }
        Object next = next();
        if (next != null) synchronized (next) { next.notifyAll(); }
    }
}
