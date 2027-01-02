# The thin-host check. A host holds no logic: what an app means is lambda, written by the census from the readings, and a
# host applies it. A host that does a definition's work itself names the definition, so every quoted name in a host's
# source that lambda/base or the store's driver (lambda/sqlite) DEFines is reported with where it stands, beyond the
# combining forms that the evaluators apply (CONS, CONST).
#
# A host may shadow a definition where the two are proved equal (AREST, Closure and the Enumerable Boundary). It does so in one file
# (OVERRIDES), and only for an Operation that the metamodel calls overridable (metamodel/resolution.md).
#
# What a protocol layer applies is the program the census writes for an app: app:, route: and verb: names, one for each
# thing a protocol asks; and of lambda/base what an HTTP call asks and is answered (http:) and how a call is held (host:).
# They are counted and allowed.
#
# The functions that are a host's own are one list, in the metamodel: a Function or a Fetcher with Definition Origin
# 'registered'. Every host gives each of them and no other. Three kinds may be missing: a widget, which only a host with
# a screen gives; a Fetcher, without which a read answers its request for the driver; and an Operation that is
# registrable and not registered, which awaits a driver.
#
#   python -I tools/thin-hosts.py            exit 1 where a host names a definition in another place, or its functions
#                                            are not those declared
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
CORE = ("app:", "route:", "verb:", "http:", "host:")
# Where each host lists its functions, those of its evaluator and those of its platform, and how it says one.
GIVES = {
    "java": (("Arest.java", "Registrations.java"), r'(?:PRIMS\.put|Arest\.register)\("([^"]+)"'),
    "js": (("arest.js", "registrations.js"), r'(?:PRIMS\.set|\bworld|\breg)\("([^"]+)"'),
    "cs": (("Mu.cs", "Registrations.cs"), r'(?:PRIMS\[|Arest\.Register\()"([^"]+)"'),
    "rust": (("lib.rs", "platform.rs"), r'(?:^ {8}|\breg\(|\bregister\()"([^"]+)"(?!\)? => Form::)(?: =>|,)'),
    "py": (("arest.py", "registrations.py"), r'"([^"]+)": (?=lambda|[a-z_.]+[,(])'),
}
SKIP = re.compile(r"(/registry/|/node_modules/|/target|/bin/|/obj/)")
QUOTED = re.compile(r'"([A-Za-z_][\w]*:[\w:+*\-]+)"')


def read(path):
    with open(os.path.join(ROOT, path), encoding="utf-8", errors="replace") as f:
        return f.read()


def declared():
    """The functions that the metamodel calls a host's own, and those of them that a host need not give."""
    text = "\n".join(read("metamodel/" + f) for f in sorted(os.listdir(os.path.join(ROOT, "metamodel"))) if f.endswith(".md"))
    said = {kind: set(re.findall(r"^%s '([^']+)' has Definition Origin 'registered'\." % kind, text, re.M))
            for kind in ("Function", "Fetcher")}
    may = {kind: set(re.findall(r"^Operation '([^']+)' is %s\." % kind, text, re.M)) for kind in ("registrable", "registered")}
    every = said["Function"] | said["Fetcher"]
    return every, {n for n in every if n.startswith("render:")} | said["Fetcher"] | may["registrable"] - may["registered"]


def main():
    # Inside a text a quote is written \", so DEF(" matches only statements.
    names = set(re.findall(r'DEF\("([^"]+)"', read("lambda/base") + read("lambda/sqlite"))) - FORMS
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
                        if n.startswith(CORE):
                            core.add(n)
                        elif n in names:
                            found.setdefault(n, []).append("%s:%d" % (path, i))
        bad += len(found)
        print("%-7s %s; %d of the core's entries%s" % (host, "%d name(s) of lambda's" % len(found) if found else "thin",
              len(core), "; answers itself: " + ", ".join(sorted(shadowed)) if shadowed else ""))
        for n in sorted(found):
            print("   %-28s %s" % (n, ", ".join(found[n][:3]) + (" ..." if len(found[n]) > 3 else "")))
    every, free = declared()
    for host, (files, says) in GIVES.items():
        given = {n for f in files for n in re.findall(says, read(HOSTS[host][0] + "/" + f), re.M)}
        unknown, missing = given - every, every - given - free
        bad += len(unknown) + len(missing)
        print("%-7s gives %d functions of the %d declared%s%s" % (host, len(given & every), len(every),
              "; not declared: " + ", ".join(sorted(unknown)) if unknown else "",
              "; missing: " + ", ".join(sorted(missing)) if missing else ""))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
