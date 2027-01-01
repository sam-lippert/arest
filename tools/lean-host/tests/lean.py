"""A package's readings written as a Lean module (CENSUS_LEAN), and what Lean proves from it. And that the census runs
every definition in the faster form that is proved equal to it.

Run with python -B tests/lean.py after lake build readings-census proof-axioms Sentences. It needs the Lean of this folder.
"""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
import unittest

HOST = Path(__file__).resolve().parents[1]
ROOT = HOST.parents[1]
EXE = HOST / ".lake" / "build" / "bin" / ("readings-census.exe" if os.name == "nt" else "readings-census")
ENV = {k: v for k, v in os.environ.items() if not k.startswith(("CENSUS_", "AREST_"))}

TAX = """# Tax
State(.State code) is an entity type.
Coastal State is a subtype of State.
Rate is a value type.
The data type of Rate is decimal.
Item Count is a value type.
The data type of Item Count is integer.
Sale(.id) is an entity type.
Buyer(.Name) is an entity type.
Price is a value type.
The data type of Price is decimal.
Item(.id) is an entity type.
State taxes sales at Rate.
  Each State taxes sales at at most one Rate.
State borders State.
State exempts Buyer.
State taxes no sale. *
* State taxes no sale iff that State is untaxed and it is not true that that State taxes sales at some Rate.
State is untaxed.
Sale is made in State.
  Each Sale is made in exactly one State.
Sale is made to Buyer.
Sale is taxed at Rate. *
* Sale is taxed at Rate iff that Sale is made in some State and that State taxes sales at that Rate and it is not true that that Sale is exempt.
Sale is exempt. *
* Sale is exempt iff that Sale is made to some Buyer and that Sale is made in some State and that State exempts that Buyer.
Sale is taxed heavily. *
* Sale is taxed heavily iff that Sale is taxed at some Rate and that Rate > 6.5.
Sale includes Item.
Item has Price.
  Each Item has at most one Price.
Sale has Item Count. *
* Sale has Item Count iff Item Count is the count of Item where that Sale includes that Item.
Sale totals Price. *
* Sale totals Price iff Price is the sum of Price1 where that Sale includes some Item and that Item has Price1.
State is reached from State. *
* State1 is reached from State2 if State1 borders State2.
* State1 is reached from State2 if State1 borders some State3 and State3 is reached from State2.
State 'MN' taxes sales at Rate '6.875'.
State 'TX' taxes sales at Rate '6.25'.
State 'OR' is untaxed.
State 'MN' borders State 'WI'.
State 'WI' borders State 'MI'.
Port(.id) is an entity type.
Coastal State runs Port.
Coastal State 'WA' runs Port 'seattle'.
State 'MN' exempts Buyer 'a "quoted" school'.
"""

PROOFS = """
open Tax

/-- A sale in Minnesota to somebody it does not exempt is taxed at 6.875, and so heavily. -/
example (c : Case) (s : Sale) (h : c (SaleIsMadeInState.fact s ⟨"MN"⟩)) (free : ¬ SaleIsExempt c s) :
    SaleIsTaxedHeavily c s :=
  .rule1 (rate := 6.875) (.rule1 (.given h) (.said (by simp [StateTaxesSalesAtRate.facts])) free) (by decide +kernel)

/-- With no fact stated, Oregon taxes no sale, and Minnesota is not among those that tax none. -/
example : StateTaxesNoSale (fun _ => False) ⟨"OR"⟩ := by
  refine .rule1 (.said (by simp [StateIsUntaxed.facts])) ?_
  rintro ⟨r, h⟩
  cases h with
  | said h => simp [StateTaxesSalesAtRate.facts] at h
  | given h => exact h

example (c : Case) : ¬ StateTaxesNoSale c ⟨"MN"⟩ := by
  intro h
  cases h with
  | rule1 _ no => exact no ⟨6.875, .said (by simp [StateTaxesSalesAtRate.facts])⟩

/-- A rule that reads itself. -/
example (c : Case) : StateIsReachedFromState c ⟨"MN"⟩ ⟨"MI"⟩ :=
  .rule2 (state3 := ⟨"WI"⟩) (.said (by simp [StateBordersState.facts])) (.rule1 (.said (by simp [StateBordersState.facts])))

/-- The items of a sale, counted and added up. -/
example : SaleTotalsPrice (fun f => f = SaleIncludesItem.fact ⟨"1"⟩ ⟨"a"⟩ ∨ f = ItemHasPrice.fact ⟨"a"⟩ 2.5) ⟨"1"⟩ 2.5 := by
  have := SaleTotalsPrice.rule1 (c := fun f => f = SaleIncludesItem.fact ⟨"1"⟩ ⟨"a"⟩ ∨ f = ItemHasPrice.fact ⟨"a"⟩ 2.5)
    (sale := ⟨"1"⟩) [(2.5, ⟨"a"⟩)] (by simp) (by simp) ?_
  · simpa [show (2.5 : Rat) + 0 = 2.5 by decide +kernel] using this
  · intro p i
    constructor
    · intro h; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.given (.inl rfl), .given (.inr rfl)⟩
    · rintro ⟨h, k⟩
      cases h with | given h => cases k with | given k => 
        cases i; simp_all [SaleIncludesItem.fact, ItemHasPrice.fact]

/-- What plays a subtype's role is of the subtype. -/
example (c : Case) : IsCoastalState c ⟨"WA"⟩ :=
  .inCoastalStateRunsPort1 (.said (List.mem_singleton.2 rfl))

/-- What a uniqueness says is there to prove of a case. -/
example : StateTaxesSalesAtRate.unique (fun _ => False) := by
  intro s r r' h h'
  cases h with
  | given h => exact h.elim
  | said h => cases h' with
    | given h' => exact h'.elim
    | said h' => simp [StateTaxesSalesAtRate.facts] at h h'; grind
"""


@unittest.skipUnless(shutil.which("lake"), "needs Lean")
class Module(unittest.TestCase):
    maxDiff = None

    @classmethod
    def setUpClass(cls):
        held = TemporaryDirectory()
        cls.addClassCleanup(held.cleanup)
        cls.folder = Path(held.name)

    def module(self, readings):
        tax = self.folder / "tax"
        shutil.rmtree(tax, ignore_errors=True)
        tax.mkdir()
        (tax / "package.json").write_text('{"name": "tax"}', encoding="utf-8")
        (tax / "tax.md").write_text(readings, encoding="utf-8")
        out = self.folder / "Tax.lean"
        out.unlink(missing_ok=True)
        ran = subprocess.run([EXE, tax], capture_output=True, encoding="utf-8", env={
            **ENV, "CENSUS_METAMODEL": str(ROOT / "metamodel"), "CENSUS_LEAN": str(out)})
        self.assertEqual(ran.returncode, 0, ran.stderr)
        return out.read_text(encoding="utf-8")

    def lean(self, text):
        path = self.folder / "Check.lean"
        path.write_text(text, encoding="utf-8")
        ran = subprocess.run(["lake", "env", "lean", str(path)], cwd=HOST, capture_output=True, encoding="utf-8")
        return ran.stdout + ran.stderr

    def test_lean_proves_what_the_readings_conclude(self):
        text = self.module(TAX)
        self.assertEqual(self.lean(text + PROOFS), "", text)

    def test_the_readings_stand_in_a_lean_file(self):
        said = "import Sentences\nforml Tax where\n{}end forml\n"
        self.assertEqual(self.lean(said.format(TAX) + PROOFS), "")
        # and what is no reading is said of the file
        self.assertIn("Sale is lost", self.lean(said.format(TAX + "Sale is lost to some.\n")))

    def test_what_it_leaves_out_is_said(self):
        text = self.module(TAX + "Sale has greatest Price. *\n* Sale has greatest Price iff Price is the greatest Price1 where that "
                           "Sale includes some Item and that Item has Price1.\nEach Sale is loved by some Buyer.\n")
        self.assertEqual(self.lean(text), "", text)
        left = text.split("### Left out")[1]
        self.assertIn("greatest", left)
        self.assertIn("is loved by", left)


class Checks(unittest.TestCase):
    """Checks written in Lean, each a file beside this one that says what it holds to."""

    # the readings of the ui library, a repository of its own
    UI = Path(os.environ.get("AREST_UI_READINGS", ROOT.parent / "apps" / "ui" / "readings"))

    def checked(self, *args, **env):
        ran = subprocess.run(["lake", "env", "lean", *args], cwd=HOST, env=dict(ENV, **env), capture_output=True,
                             encoding="utf-8")
        self.assertEqual(ran.returncode, 0, (ran.stdout + ran.stderr)[-2000:])

    def test_a_relative_clause_says_who_its_subject_is(self):
        self.checked("tests/IdentityJoins.lean")

    @unittest.skipUnless(UI.is_dir(), "the ui library is not here")
    def test_the_fields_and_pairs_of_the_ui_library(self):
        self.checked("tests/UIScope.lean", AREST_UI_READINGS=str(self.UI))

    def test_the_program_runs_over_four_definitions(self):
        self.checked("--run", "tests/KernelCompiler.lean")

    def test_the_same_words_with_another_key_are_another_fact_type(self):
        self.checked("tests/DomainMeaning.lean")

    def test_the_names_of_roles_mean_nothing(self):
        with TemporaryDirectory(dir=HOST / ".lake" / "build") as into:
            rows = Path(into, "rows.json")
            ran = subprocess.run([EXE, "--meanings", ROOT / "metamodel"], cwd=into, capture_output=True, encoding="utf-8",
                                 env=dict(ENV, CENSUS_BOOT=str(rows), CENSUS_POPULATION=str(Path(into, "population.json"))))
            self.assertEqual(ran.returncode, 0, (ran.stdout + ran.stderr)[-2000:])
            self.checked("--run", "tests/OpaqueRoles.lean", str(rows))


class FasterForms(unittest.TestCase):
    def test_each_stands_before_its_use(self):
        told = subprocess.run(["lake", "env", EXE.with_name(EXE.name.replace("readings-census", "proof-axioms")), "--late"],
                              cwd=HOST, env=ENV, capture_output=True, encoding="utf-8", timeout=300)
        self.assertEqual((told.returncode, told.stdout), (0, "faster forms that stand too late 0\n"), told.stderr[-600:])


if __name__ == "__main__":
    unittest.main()
