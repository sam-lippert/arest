import java.nio.file.*;
import javax.tools.ToolProvider;

/**
 * Compiles AREST in Java: java Make.java <this folder> <the shared file> <where to>. The shared file is compiled as it
 * stands, but a method holds 64 KB of code at most, so its lines are divided over several.
 */
class Make {
    public static void main(String[] a) throws Exception {
        Path here = Path.of(a[0]), out = Files.createDirectories(Path.of(a[2]));
        StringBuilder parts = new StringBuilder(), run = new StringBuilder();
        int size = 1 << 20, n = 0;
        // a class holds 65,535 constants at most, so each part is a class of its own
        for (String line : Files.readAllLines(Path.of(a[1]))) {
            if ((size += line.length()) > 40000) {
                parts.append(n > 0 ? "}}\n" : "").append("class Definitions").append(n).append(" extends Fp { static void run() {\n");
                run.append("Definitions").append(n++).append(".run(); ");
                size = line.length();
            }
            parts.append(line).append('\n');
        }
        Path definitions = out.resolve("Definitions.java");
        Files.writeString(definitions, parts + "}}\nclass Definitions { static void run() { " + run + "} }\n");
        var files = new java.util.ArrayList<>(java.util.List.of("-nowarn", "-encoding", "UTF-8", "-d", out.toString(), definitions.toString()));
        // calling a library of the system is a preview in Java 21
        if (Runtime.version().feature() == 21) files.addAll(0, java.util.List.of("--enable-preview", "--release", "21"));
        try (var all = Files.list(here)) { all.map(Path::toString).filter(f -> f.endsWith(".java") && !f.endsWith("Make.java")).forEach(files::add); }
        Thread t = new Thread(null, () -> System.exit(ToolProvider.getSystemJavaCompiler().run(null, null, null, files.toArray(String[]::new))), "make", 1L << 29);
        t.start();
        t.join();
    }
}
