"""WHETHER A PROOF HOLDS, CHECKED, AND THE FACT THAT SAYS SO. A Task closes on its Requirements, each discharged by a
Proof checked over the tree of the Commit that closes it (the punchlist's `Proof is checked at Commit`). This is that
checker for the two kinds of Proof there are:

  lean:<theorem>   a theorem written in the Lean proofs (tools/lean-host): Lean answers that it is a theorem of LambdaHost
                   resting on the standard axioms alone (lake exe proof-axioms <theorem>), so no sorry, admit or axiom of
                   its own, over the proofs built from this tree (lake build LambdaHost)
  test:<suite>.<Class>.<test>
                   a test of the core (tools/lean-host/tests/<suite>.py): the census and the Java host, built from this
                   tree, serve the package the suite writes and give the answers the test holds them to

    python -I tools/prove.py <proof>...

Nothing is taken from an earlier build. It refuses while a file a proof rests on, tracked or not, differs from the
commit it would record, and refuses again where the commit or the tree moved while the checks ran, since a check of
another tree proves nothing about the commit; the Lean proofs, the census and the Java host are rebuilt before they are
asked. Each proof that holds is printed as the facts a store
is told, as JSON rows for the assert verb (Proof is of Proof Kind; Proof is checked at Commit), and each that does not
is named on stderr. Exit 0: every proof held; 1: some proof did not hold; 2: refused, or the checker itself failed, its
output said. Nothing is written to any store here: the rows are the caller's to assert.
"""
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "tools", "lean-host")
JR = os.path.join(ROOT, "tools", "java-runner")
LIB = os.path.join(ROOT, "tools", "lib")
JARS = [os.path.join(LIB, "sqlite-jdbc.jar"), os.path.join(LIB, "slf4j-api.jar")]
SUITES = os.path.join(LEAN, "tests")
TEST = re.compile(r"([a-z_]+)\.([A-Z]\w*\.test_\w+)")
# the files a proof rests on: lambda's base, the kernel, the metamodel, the Java host's sources and jars, and the Lean
# proofs with the core's tests
RESTS_ON = ["lambda", "kernel", "kernel.forms", "kernel.measure", "kernel.tests", "metamodel", "tools/java-runner",
            "tools/lean-host", "tools/lib"]


class Failed(Exception):
    """The checker could not run: what failed and what it said."""


def run(args, check=True, **kw):
    try:
        out = subprocess.run(args, capture_output=True, text=True, encoding="utf-8", errors="replace", **kw)
    except OSError as e:
        raise Failed("%s could not be run: %s" % (args[0], e))
    if check and out.returncode != 0:
        raise Failed("%s failed (%d):\n%s%s" % (" ".join(args[:3]), out.returncode, out.stdout[-4000:], out.stderr[-4000:]))
    return out


def lean(names):
    """{name: (held, line)} for the theorems named, from one run of the axiom checker over the rebuilt proofs."""
    if not names:
        return {}
    run(["lake", "build", "LambdaHost", "proof-axioms"], cwd=LEAN)
    out = run(["lake", "exe", "proof-axioms", *names], check=False, cwd=LEAN)
    said = {}
    for line in out.stdout.splitlines():
        for n in names:
            if line == "held " + n:
                said[n] = (True, line)
            elif line.startswith("not held " + n + ":"):
                said[n] = (False, line)
    if out.returncode not in (0, 1) or any(n not in said for n in names):
        raise Failed("proof-axioms answered no verdict for every theorem (%d):\n%s%s"
                     % (out.returncode, out.stdout[-4000:], out.stderr[-4000:]))
    return said


def tests(names):
    """{name: (held, line)} for the core's tests named, over the census and the Java host built from this tree."""
    if not names:
        return {}
    run(["lake", "build", "readings-census"], cwd=LEAN)
    run(["javac", "-nowarn", "-encoding", "UTF-8", "-cp", os.pathsep.join(JARS), "-sourcepath", ".", "Host.java",
         "Router.java", "Compile.java", "HttpTransport.java", "GuiSnapshot.java", "TransportCheck.java"], cwd=JR)
    said = {}
    for name in names:
        suite, case = TEST.fullmatch(name).groups()
        out = run([sys.executable, "-B", os.path.join(SUITES, suite + ".py"), case], check=False, cwd=ROOT)
        # a test that was skipped or not found holds nothing
        held = out.returncode == 0 and re.search(r"^Ran 1 test in .*\n+OK$", out.stderr.strip(), re.M) is not None
        why = (out.stderr.strip().splitlines() or ["nothing"])[-1]
        said[name] = (held, "held " + name if held else "not held %s: %s" % (name, why[:300]))
    return said


def state():
    """<HEAD, what differs from it under what the proofs rest on, untracked files included>."""
    head = run(["git", "-C", ROOT, "rev-parse", "HEAD"]).stdout.strip()
    dirty = run(["git", "-C", ROOT, "status", "--porcelain", "--untracked-files=all", "--", *RESTS_ON]).stdout.strip()
    return head, dirty


def main():
    proofs = list(dict.fromkeys(p.strip() for p in sys.argv[1:]))
    if not proofs or any(not (p.startswith("lean:") and p[5:] and not any(c.isspace() for c in p)
                              or p.startswith("test:") and TEST.fullmatch(p[5:])) for p in proofs):
        sys.stderr.write("usage: prove.py lean:<theorem>|test:<suite>.<Class>.<test> ...\n")
        return 2
    try:
        commit, dirty = state()
        if dirty:
            sys.stderr.write("refused: the tree differs from the commit a proof would be recorded at:\n" + dirty + "\n")
            return 2
        held = {"lean:" + n: v for n, v in lean([p[5:] for p in proofs if p.startswith("lean:")]).items()}
        held.update({"test:" + n: v for n, v in tests([p[5:] for p in proofs if p.startswith("test:")]).items()})
        # the tree checked is the commit only if neither moved while the checks ran
        if state() != (commit, ""):
            sys.stderr.write("refused: the commit or the tree changed while the proofs were checked\n")
            return 2
    except Failed as e:
        sys.stderr.write("the checker failed: %s\n" % e)
        return 2
    rows, ok = [], True
    for p in proofs:
        good, line = held[p]
        if good:
            kind = "lean-theorem" if p.startswith("lean:") else "lambda-test"
            rows += [["ProofIsOfProofKind", p, kind], ["ProofIsCheckedAtCommit", p, commit]]
        else:
            ok = False
            sys.stderr.write(line + "\n")
    print(json.dumps(rows))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
