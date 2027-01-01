# The thin-host check. A host holds no logic: what an app means is lambda, written by the census from the readings, and a
# host applies it. A host that does a definition's work itself names the definition, so every quoted name in a host's
# source that lambda/base DEFines is reported with where it stands, beyond the combining forms that the evaluators
# apply (CONS, CONST).
#
# A host may shadow a definition where the two are proved equal (AREST, Closure and the Enumerable Boundary). It does so in one file
# (OVERRIDES), and only for an Operation that the metamodel calls overridable (metamodel/resolution.md).
#
# What a protocol layer applies is the program the census writes for an app: app:, route: and verb: names, one for each
# thing a protocol asks. They are counted and allowed.
#
#   python -I tools/thin-hosts.py            exit 1 where a host names a definition in another place
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HOSTS = {
    "java": ("tools/java-runner", (".java",)),
    "js": ("tools/js-runner", (".js",)),
    "cs": ("tools/cs-runner", (".cs",)),
    "rust": ("tools/rust-host/src", (".rs",)),
    "wasm": ("tools/rust-host", ("host.js",)),
    "py": ("tools/py-runner", (".py",)),
    "workers": ("tools/workers-host", (".js",)),
    "uefi": ("engine/os/src", (".rs",)),
}
FORMS = {"CONS", "CONST"}
OVERRIDES = "tools/java-runner/Overrides.java"
CORE = ("app:", "route:", "verb:")
SKIP = re.compile(r"(/registry/|/node_modules/|/target|/bin/|/obj/)")
QUOTED = re.compile(r'"([A-Za-z_][\w]*:[\w:+*\-]+)"')


def read(path):
    with open(os.path.join(ROOT, path), encoding="utf-8", errors="replace") as f:
        return f.read()


def main():
    # Inside a text a quote is written \", so DEF(" matches only statements.
    names = set(re.findall(r'DEF\("([^"]+)"', read("lambda/base"))) - FORMS
    overridable = set(re.findall(r"^Operation '([^']+)' is overridable\.", read("metamodel/resolution.md"), re.M))
    bad = 0
    for host, (folder, ends) in HOSTS.items():
        found, core, shadowed = {}, set(), set()
        for at, _, files in os.walk(os.path.join(ROOT, folder)):
            for f in files:
                path = os.path.relpath(os.path.join(at, f), ROOT).replace("\\", "/")
                if not f.endswith(ends) or SKIP.search(path):
                    continue
                for i, line in enumerate(read(path).split("\n"), 1):
                    if line.strip().startswith(("//", "#", "*", "/*")):
                        continue
                    if path == OVERRIDES:
                        # what it overrides, and not the names in the objects it reads
                        put = set(re.findall(r'\bput\("([^"]+)"', line))
                        shadowed |= put & overridable
                        for n in put - overridable:
                            found.setdefault(n, []).append("%s:%d, not overridable" % (path, i))
                        continue
                    for n in QUOTED.findall(line):
                        if n in names:
                            found.setdefault(n, []).append("%s:%d" % (path, i))
                        elif n.startswith(CORE):
                            core.add(n)
        bad += len(found)
        print("%-7s %s; %d of the core's entries%s" % (host, "%d name(s) of lambda's" % len(found) if found else "thin",
              len(core), "; answers itself: " + ", ".join(sorted(shadowed)) if shadowed else ""))
        for n in sorted(found):
            print("   %-28s %s" % (n, ", ".join(found[n][:3]) + (" ..." if len(found[n]) > 3 else "")))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
