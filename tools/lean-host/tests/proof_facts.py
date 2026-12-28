"""Exercise the actual FORML text and the separate structural and kernel checks."""

import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import unittest
import uuid
from itertools import permutations


HOST = Path(__file__).resolve().parents[1]
BIN = HOST / ".lake/build/bin"
ENV = dict(os.environ, LEAN_PATH=str(HOST / ".lake/build/lib/lean"))


def run_tool(tool, *args, ok=True, env=None):
    path = BIN / (tool + (".exe" if os.name == "nt" else ""))
    proc = subprocess.run(
        [path, *args], env=env or ENV, cwd=HOST, text=True, encoding="utf-8",
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600,
    )
    if (proc.returncode == 0) != ok:
        raise AssertionError(f"{tool} returned {proc.returncode}: {proc.stdout[-1200:]}")
    return proc.stdout


class DomainMeaning(unittest.TestCase):
    def test_reviewed_metamodel(self):
        # Include the source index. A declaration can be perfectly grammatical
        # while a client uses a key the host contract forgot to require.
        path = BIN.parent / ("relations-" + uuid.uuid4().hex + ".json")
        self.addCleanup(path.unlink, missing_ok=True)
        result = subprocess.check_output(
            [sys.executable, "-B", HOST / "domain_readings.py", path],
            cwd=HOST, env=ENV, text=True, encoding="utf-8", timeout=120,
        )
        self.assertIn("0 unmatched signatures, 0 unmatched role constraints", result)
        self.assertIn("including inverse roles and reversed storage order", result)
        required = {row["key"]: row for row in json.loads(path.read_text(encoding="utf-8"))
                    if row["primary"] and row["required"]}
        self.assertIn("LambdaHost/Core/Publication.lean",
                      {u.split(":")[0] for u in required["DerivationRuleHasText"]["uses"]})
        for key in ("ObjectTypeHasConceptualDataType", "ObjectTypeHasFormat",
                    "FormatIsBuiltOnConceptualDataType", "ConceptualDataTypeHasJSONType",
                    "ConceptualDataTypeHasJSONFormat", "FormatHasJSONFormat", "FormatHasPattern"):
            with self.subTest(key=key):
                uses = {u.split(":")[0] for u in required[key]["uses"]}
                self.assertIn("LambdaHost/Core/FieldDesign.lean", uses)
                self.assertIn("LambdaHost/Core/SurfacePlan.lean", uses)

    def test_consistently_renamed_predicate(self):
        # Rename the declaration AND all uses. It is a perfectly readable
        # design, but the guard implementation still uses GuardGuardsTransition.
        paths = []
        for path in sorted((HOST.parents[1] / "metamodel").glob("*.md")):
            src = path.read_text(encoding="utf-8")
            renamed = src.replace("Guard guards ", "Guard governs ").replace(
                "' guards Transition", "' governs Transition")
            if src != renamed:
                path = BIN.parent / (uuid.uuid4().hex + ".md")
                path.write_text(renamed, encoding="utf-8")
                self.addCleanup(path.unlink, missing_ok=True)
            paths.append(path)
        grammatical = run_tool("readings-census", "--audit-readings", *paths)
        self.assertIn("0 refused, 0 outside the round trip, 0 unresolved facts", grammatical)
        rejected = run_tool("readings-census", "--meanings", *paths, ok=False)
        self.assertIn("UNBOUND\tGuardGuardsTransition", rejected)


class PresentationProofs(unittest.TestCase):
    def test_contract_fields(self):
        path = BIN.parent / ("contracts-" + uuid.uuid4().hex + ".json")
        self.addCleanup(path.unlink, missing_ok=True)
        names = ("Core.FieldDesign.Correct", "Core.PaneProgram.Correct", "Core.SurfacePlan.Plan")
        run_tool("proof-sources", path, *names)
        records = {r["name"]: r for r in json.loads(path.read_text(encoding="utf-8"))}
        self.assertEqual(set(records), set(names))
        self.assertFalse(records["Core.SurfacePlan.Plan"]["obligations"])
        for name in names[:2]:
            claims = records[name]["obligations"]
            self.assertTrue(claims)
            for claim in claims:
                self.assertTrue(claim["name"].startswith(name + "."))
                self.assertIn(name, claim["references"])
                self.assertIn(f"for each 'self' of type '{name}'", claim["statement"])
        unary = next(c for c in records[names[0]]["obligations"] if c["name"].endswith(".unary"))
        self.assertIn("Core.FieldDesign.design", unary["references"])
        self.assertIn("Core.FieldDesign.Widget.toggle", unary["statement"])

    def test_shuffled_facts(self):
        paths = []
        for module in ("FieldDesign", "PaneInteraction", "SurfacePlan"):
            with self.subTest(module=module):
                path = BIN.parent / (module + "-" + uuid.uuid4().hex + ".md")
                self.addCleanup(path.unlink, missing_ok=True)
                name = f"Core.{module}.correct"
                run_tool("proof-readings", "--export", name, path)
                lines = path.read_text(encoding="utf-8").splitlines()
                random.Random(17).shuffle(lines)
                path.write_text("\n".join(lines), encoding="utf-8")
                self.assertIn(f"{name} recovered exactly", run_tool("proof-readings", "--check", path))
                paths.append(path)
        self.assertEqual(len(paths), 3)
        result = run_tool("readings-census", "--audit-readings", *paths)
        self.assertIn("0 refused, 0 outside the round trip, 0 unresolved facts", result)


class Visibility(unittest.TestCase):
    def setUp(self):
        self.path = BIN.parent / ("visibility-" + uuid.uuid4().hex + ".md")
        self.addCleanup(self.path.unlink, missing_ok=True)
        doc = run_tool("readings-census", "--ui-proof")
        self.claim, *self.steps = [s for s in doc.splitlines() if s.endswith(".")]
        self.assertEqual(len(self.steps), 4)

    def run_doc(self, rows, *, check=False, ok=True):
        self.path.write_text("\n".join(rows), encoding="utf-8")
        mode = "--check-ui-proof" if check else "--derive-ui-law"
        return run_tool("readings-census", mode, self.path, ok=ok).strip()

    def test_authored_proof(self):
        self.assertEqual(run_tool("readings-census", "--check-ui-proof",
                                  HOST / "examples/visibility.md").strip(), self.claim)
        proc = subprocess.run(["lake", "env", "lean", "tests/Visibility.lean"], cwd=HOST,
                              text=True, encoding="utf-8", stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stdout)
        self.assertNotIn("sorryAx", proc.stdout)

    def test_infer_without_claim(self):
        for order in permutations(self.steps):
            self.assertEqual(self.run_doc(order), self.claim)
        self.assertEqual(self.run_doc(self.steps[:1]), self.steps[0])
        partial = self.run_doc(self.steps[:3])
        self.assertIn("is among the links", partial)
        self.assertNotIn("is admissible", partial)

    def test_fail_closed(self):
        rows = [self.claim, *self.steps]
        for i in range(len(rows)):
            self.run_doc(rows[:i] + rows[i+1:], check=True, ok=False)
            self.run_doc(rows + [rows[i]], check=True, ok=False)
        for changed in [self.claim.replace(" iff ", " if "),
                        self.claim.replace("generated for Request", "generated for Design"),
                        self.claim.replace("under Design", "", 1),
                        self.claim.replace("Request names a caller who may read Population and ", ""),
                        self.steps[0]]:
            self.assertNotEqual(changed, self.claim)
            self.run_doc([changed, *self.steps], check=True, ok=False)
        self.run_doc([self.claim, self.claim], check=True, ok=False)


class ProofFacts(unittest.TestCase):
    def setUp(self):
        folder = BIN.parent / ("proof-test-" + uuid.uuid4().hex)
        folder.mkdir()
        self.addCleanup(folder.rmdir)
        self.path = folder / "root.md"
        self.addCleanup(self.path.unlink, missing_ok=True)
        run_tool("proof-readings", "--export", "Core.app_from_facts", self.path)
        self.doc = self.path.read_text(encoding="utf-8")

    def change(self, doc):
        self.assertNotEqual(doc, self.doc)
        self.path.write_text(doc, encoding="utf-8")

    def test_combined_population(self):
        other = self.path.with_name("ordered.md")
        self.addCleanup(other.unlink, missing_ok=True)
        run_tool("proof-readings", "--export", "Core.AtomReadings.ordered", other)
        result = run_tool("readings-census", "--audit-readings", self.path, other)
        self.assertIn("0 refused, 0 outside the round trip, 0 unresolved facts", result)
        a, b = [
            {line.split("'")[1] for line in doc.splitlines() if line.startswith("Expression '")}
            for doc in (self.doc, other.read_text(encoding="utf-8"))
        ]
        self.assertTrue(a and b and a.isdisjoint(b))

    def test_scrambled(self):
        lines = self.doc.splitlines()
        random.Random(23).shuffle(lines)
        self.change("\n".join(lines))
        self.assertIn("recovered exactly", run_tool("proof-readings", "--check", self.path))

    def test_new_name(self):
        self.change(self.doc.replace("Core.app_from_facts", "Example.Synthesized"))
        self.assertIn("Kernel checked Example.Synthesized",
                      run_tool("proof-readings", "--synthesize", self.path))
        self.assertIn("unknown theorem", run_tool("proof-readings", "--check", self.path, ok=False))

    def test_malformed(self):
        row = next(line for line in self.doc.splitlines() if line.startswith("Expression '"))
        for fault in [self.doc.replace(row, ""), self.doc + row + "\n",
                      self.doc.replace("has statement", "mentions"),
                      self.doc.replace("and proof Expression", "and proof"),
                      self.doc.replace("Core.app_from_facts:0", "Another:0", 1)]:
            self.change(fault)
            self.assertIn("exception", run_tool("proof-readings", "--check", self.path, ok=False))

    def test_type_change(self):
        self.change(self.doc.replace("'Core.MappedByRMAP'", "'Core.TheoremReadings.Correct'"))
        self.assertIn("kernel rejected", run_tool("proof-readings", "--synthesize", self.path, ok=False))

    def test_binder_change(self):
        self.change(self.doc.replace("Binder Style 'explicit'", "Binder Style 'implicit'", 1))
        self.assertIn("statement differs", run_tool("proof-readings", "--check", self.path, ok=False))


class EnglishProofs(unittest.TestCase):
    def setUp(self):
        self.path = BIN.parent / ("english-" + uuid.uuid4().hex + ".md")
        self.addCleanup(self.path.unlink, missing_ok=True)
        run_tool("proof-readings", "--english", "Core.app_from_facts", self.path)
        self.file = self.path.read_text(encoding="utf-8")
        self.statement, self.proof = self.file.split("\n\n## Proof\n\n")
        self.statement = self.statement.removeprefix("## Statement\n\n")

    def run_content(self, mode, text, ok=True):
        self.path.write_text(text, encoding="utf-8")
        return run_tool("proof-readings", mode, self.path, ok=ok).strip()

    def test_proof_without_statement(self):
        # Neither a theorem lookup nor access to the claim is possible.
        rows = self.proof.replace("Core.app_from_facts", "New.Independent").splitlines()
        random.Random(8).shuffle(rows)
        self.assertEqual(self.run_content("--infer", "\n".join(rows)), self.statement)
        renamed = self.file.replace("Core.app_from_facts", "New.Independent")
        self.assertIn("Kernel checked New.Independent", self.run_content("--synthesize", renamed))
        self.assertIn("unknown theorem", self.run_content("--check", renamed, ok=False))

    def test_erased_conjunct(self):
        # Drop a complete conjunct while retaining a grammatical sentence.
        start = self.statement.index("('Core.MappedByRMAP' and ")
        shorter = (self.statement[:start] +
                   self.statement[start+len("('Core.MappedByRMAP' and "):-2] + ".")
        changed = self.file.replace(self.statement, shorter)
        self.assertIn("proof implies a different type",
                      self.run_content("--synthesize", changed, ok=False))
        self.assertEqual(self.run_content("--infer", changed), self.statement)

    def test_scope_and_style(self):
        implicit = self.file.replace("for each 'reg'", "for each implicit 'reg'", 1)
        self.assertIn("statement differs", self.run_content("--check", implicit, ok=False))
        escaped = self.file.replace("variable 'reg'", "variable 'missing'", 1)
        self.run_content("--synthesize", escaped, ok=False)
        self.run_content("--synthesize", self.file.replace("and ", "or ", 1), ok=False)

    def test_generated_helper(self):
        run_tool("proof-readings", "--english", "Core.Surface.visible._simp_1_9", self.path)
        self.assertIn("recovered exactly", run_tool("proof-readings", "--check", self.path))

    def test_syntax_in_generated_equation(self):
        run_tool("proof-readings", "--english", "Core.KernelReadings.interpret.eq_def", self.path)
        text = self.path.read_text(encoding="utf-8")
        self.assertIn("syntax:", text)
        self.assertIn("recovered exactly", run_tool("proof-readings", "--check", self.path))
        self.run_content("--check", text.replace("syntax:", "syntax:invalid", 1), ok=False)


class AnotherProjectsModule(unittest.TestCase):
    """A theorem of a module that is not this project's, named with --module."""

    SOURCE = """namespace Lending

structure Loan where
  days : Nat
  limit : Nat

def Loan.late (l : Loan) : Bool := decide (l.limit < l.days)

theorem within_limit (l : Loan) (h : l.days ≤ l.limit) : l.late = false := by
  have : ¬ l.limit < l.days := by omega
  simp [Loan.late, this]

end Lending
"""

    def setUp(self):
        self.dir = BIN.parent / ("module-" + uuid.uuid4().hex)
        self.addCleanup(shutil.rmtree, self.dir, ignore_errors=True)
        for part in ("src", "out"):
            (self.dir / part / "Lending").mkdir(parents=True)
        source = self.dir / "src/Lending/Loans.lean"
        source.write_text(self.SOURCE, encoding="utf-8")
        subprocess.run(["lake", "env", "lean", "-o", str(self.dir / "out/Lending/Loans.olean"), str(source)],
                       cwd=HOST, check=True, timeout=600)
        self.env = dict(ENV, LEAN_PATH=str(self.dir / "out") + os.pathsep + ENV["LEAN_PATH"])
        self.path = self.dir / "within-limit.md"

    def tool(self, *args, ok=True, module=True):
        named = ("--module", "Lending.Loans") if module else ()
        return run_tool("proof-readings", *named, *args, ok=ok, env=self.env)

    def test_its_theorem_is_recovered(self):
        self.assertIn("Lending.within_limit recovered exactly",
                      self.tool("--english", "Lending.within_limit", self.path))
        self.assertIn("for each 'l' of type 'Lending.Loan'", self.path.read_text(encoding="utf-8"))
        self.assertIn("recovered exactly", self.tool("--check", self.path))
        self.assertIn(" theorems, ", self.tool("--audit"))
        self.assertIn(", 0 failures", self.tool("--audit"))

    def test_a_changed_statement_is_said_beside_what_the_proof_proves(self):
        self.tool("--english", "Lending.within_limit", self.path)
        statement, proof = self.path.read_text(encoding="utf-8").split("\n\n## Proof\n\n")
        self.assertIn("is at most", statement)
        changed = statement.replace("is at most", "is less than", 1)
        self.path.write_text(changed + "\n\n## Proof\n\n" + proof, encoding="utf-8")
        said = self.tool("--check", self.path, ok=False)
        self.assertIn("the proof implies a different type. The proof proves: It holds that", said)
        proves, says = said.split("The statement says: ")
        self.assertIn("is at most", proves)
        self.assertNotIn("is less than", proves)
        self.assertIn("is less than", says)

    def test_a_module_that_is_not_read(self):
        self.tool("--english", "Lending.within_limit", self.path)
        self.assertIn("which no module read declares", self.tool("--check", self.path, ok=False, module=False))
        self.assertIn("not declared in the modules read", self.tool("--test", "Nat.le_refl", ok=False))


if __name__ == "__main__":
    unittest.main(verbosity=2)
