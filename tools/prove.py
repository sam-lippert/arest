"""WHETHER A PROOF HOLDS, CHECKED, AND THE FACT THAT SAYS SO. A Task closes on its Requirements, each discharged by a
Proof checked over the tree of the Commit that closes it (the punchlist's `Proof is checked at Commit`). This is that
checker for the two kinds of Proof there are:

  lean:<theorem>   a theorem written in the Lean proofs (tools/lean-host): Lean answers that it is a theorem of LambdaHost
                   resting on the standard axioms alone (lake exe proof-axioms <theorem>), so no sorry, admit or axiom of
                   its own, over the proofs built from this tree (lake build LambdaHost)
  test:<name>      a lambda test (arest.tests): the Java runner, compiled from this tree, answers T over a base it builds
                   from this tree's metamodel, as the suite runs it

    python -I tools/prove.py <proof>...

Nothing is taken from an earlier build. It refuses while a file a proof rests on, tracked or not, differs from the
commit it would record, and refuses again where the commit or the tree moved while the checks ran, since a check of
another tree proves nothing about the commit; the runner's classes and the base are built fresh into a scratch
directory, and the Lean proofs are rebuilt before they are asked. Each proof that holds is printed as the facts a store
is told, as JSON rows for the assert verb (Proof is of Proof Kind; Proof is checked at Commit), and each that does not
is named on stderr. Exit 0: every proof held; 1: some proof did not hold; 2: refused, or the checker itself failed, its
output said. Nothing is written to any store here: the rows are the caller's to assert.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "tools", "lean-host")
JR = os.path.join(ROOT, "tools", "java-runner")
LIB = os.path.join(ROOT, "tools", "lib")
JARS = [os.path.join(LIB, "sqlite-jdbc.jar"), os.path.join(LIB, "slf4j-api.jar")]
# the files a proof rests on: lambda, the kernel, the tests and scenarios, the metamodel the base is built from, the
# runner's sources and jars, and the Lean proofs (the base and the runner's classes are built fresh)
RESTS_ON = ["arest", "kernel", "kernel.forms", "kernel.tests", "lambda", "arest.tests", "engine/shared", "metamodel",
            "tools/java-runner", "tools/lean-host", "tools/lib"]
JAVA = ["java", "-Xss512m", "-Xmx6g", "-Dfile.encoding=UTF-8", "-Dstdout.encoding=UTF-8"]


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


def tests(names, scratch):
    """{name: (held, line)} for the lambda tests named, run by the runner and over the base built from this tree."""
    if not names:
        return {}
    classes, base = os.path.join(scratch, "classes"), os.path.join(scratch, "base")
    os.makedirs(classes)
    os.makedirs(base)
    javas = sorted(f for f in os.listdir(JR) if f.endswith(".java") and not f.endswith("Test.java"))
    run(["javac", "-nowarn", "-encoding", "UTF-8", "-d", classes, "-cp", os.pathsep.join(JARS), *javas], cwd=JR)
    cp = os.pathsep.join([classes, *JARS])
    env = dict(os.environ,
               AREST_LAMBDA=os.path.join(ROOT, "arest"), AREST_KERNEL=os.path.join(ROOT, "kernel"),
               AREST_TESTS=os.path.join(ROOT, "arest.tests"),
               AREST_SCENARIOS=os.path.join(ROOT, "engine", "shared", "scenarios.canon"), AREST_CARRIERS=base)
    built = run([*JAVA, "-cp", cp, "Program", "compile-store", base, os.path.join(ROOT, "metamodel")], env=env, cwd=scratch)
    if "alethic_clean: T" not in built.stdout:
        raise Failed("the base built from this tree's metamodel is not alethic clean:\n" + built.stdout[-4000:])
    said = {}
    for name in names:
        out = run([*JAVA, "-cp", cp, "Program", "test", name], check=False, env=env, cwd=scratch)
        lines = [l for l in out.stdout.splitlines() if l.strip()]
        answer = lines[-1].strip() if lines else ""
        if answer == "'T'":
            said[name] = (True, "held " + name)
        else:
            why = answer or ((out.stderr.strip().splitlines() or ["nothing"])[-1])
            said[name] = (False, "not held %s: answered %s" % (name, why[:300]))
    return said


def state():
    """<HEAD, what differs from it under what the proofs rest on, untracked files included>."""
    head = run(["git", "-C", ROOT, "rev-parse", "HEAD"]).stdout.strip()
    dirty = run(["git", "-C", ROOT, "status", "--porcelain", "--untracked-files=all", "--", *RESTS_ON]).stdout.strip()
    return head, dirty


def main():
    proofs = list(dict.fromkeys(p.strip() for p in sys.argv[1:]))
    if not proofs or any(not p.startswith(("lean:", "test:")) or not p[5:] or any(c.isspace() for c in p)
                         for p in proofs):
        sys.stderr.write("usage: prove.py lean:<theorem>|test:<name> ...\n")
        return 2
    scratch = tempfile.mkdtemp(prefix="prove-")
    try:
        commit, dirty = state()
        if dirty:
            sys.stderr.write("refused: the tree differs from the commit a proof would be recorded at:\n" + dirty + "\n")
            return 2
        held = {"lean:" + n: v for n, v in lean([p[5:] for p in proofs if p.startswith("lean:")]).items()}
        held.update(tests([p for p in proofs if p.startswith("test:")], scratch))
        # the tree checked is the commit only if neither moved while the checks ran
        if state() != (commit, ""):
            sys.stderr.write("refused: the commit or the tree changed while the proofs were checked\n")
            return 2
    except Failed as e:
        sys.stderr.write("the checker failed: %s\n" % e)
        return 2
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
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
