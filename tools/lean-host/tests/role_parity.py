"""Compare the two boots from authored text. Run after lake build readings-census.

    python -B tests/role_parity.py

Neither reader receives facts or role identifiers from the other.
"""
from collections import defaultdict
from itertools import groupby
import json
import os
from pathlib import Path
import re
import subprocess
import unittest
from uuid import uuid4


HOST = Path(__file__).resolve().parents[1]
BUILD = HOST / ".lake" / "build"
CENSUS = BUILD / "bin" / ("readings-census.exe" if os.name == "nt" else "readings-census")
METAMODEL = HOST.parents[1] / "metamodel"

# Exercise both independence readings, a subtype, a mandatory, a fully
# derived head and a compound reference. Courier has one alternative.
APP = """Campus(.id) is an entity type.
Campus is independent.
Visitor(.id) is an entity type.
Visitor is invited.
Visitor visits Campus.
Guest is a subtype of Visitor.
Guest is registered.
Badge is an entity type.
Badge has Visitor.
  Each Badge has exactly one Visitor.
Ward is an entity type.
Object Type 'Ward' is independent.
Ward hosts Visitor.
Courier is an entity type.
Courier is scheduled.
Courier is working. *
* Courier is working if that Courier is scheduled.
Student is a value type.
Subject is a value type.
Enrollment(.Student, .Subject) is an entity type.
Enrollment is current.
"""

# One admission per model. Use the same public query path as cold.js.
QUERY = """
const { reader, sources } = require('../js-runner/cold.js');
const run = reader();
const model = run('k:cold_model', sources(process.argv.slice(2)));
if (model === '#') throw new Error('admission refused');
const db = run('k:boot_model', model);
if (db === '#') throw new Error('cold boot refused');
// Inspect the published structural rows separately from the two
// derived populations. The bootstrap must supply both sides of each span.
const out = Object.fromEntries(model[0].map(([key, , , , rows]) => [key, rows]));
for (const name of [
  'FactTypeHasRole', 'ObjectTypePlaysRole', 'RoleHasPositionInReading',
  'FactTypeHasReading', 'ReadingIsPrimary', 'ObjectTypeIsSubtypeOfObjectType',
  'ConstraintSpan', 'ConstraintIsOfConstraintType', 'ConstraintHasModalityOfModalityType',
  'ConstraintSpanHasPosition', 'ConstraintSpanHasSequenceNumber',
  'ObjectTypeIsIndependent', 'ObjectTypeImpliesMandatoryConstraint',
  'RoleIsMandatory', 'RoleIsFunctional'
]) {
  const rows = run('k:rho', [[name], ['rows', db]]);
  if (!Array.isArray(rows)) throw new Error('cannot query ' + name);
  out[name] = rows;
}
console.log(JSON.stringify(out, (_, x) => typeof x === 'bigint' ? Number(x) : x));
"""


COMPARISON = re.compile(r"(?<![\w.])(\w+)\.comparison\.(\d+)")


def within(text):
    """The second reader numbers the comparisons of a model in one run. The core numbers them within the fact type each
    one constrains, and so does this for the names in the text."""
    numbers = defaultdict(set)
    for head, n in COMPARISON.findall(text):
        numbers[head].add(int(n))
    place = {(head, n): i for head, ns in numbers.items() for i, n in enumerate(sorted(ns), 1)}
    return COMPARISON.sub(lambda m: f"{m[1]}.comparison.{place[m[1], int(m[2])]}", text)


def read_both(app=None):
    # Keep the build directory's inherited permissions for both child processes.
    base = BUILD / f"role-parity-{uuid4().hex}"
    source, population = base.with_suffix(".md"), base.with_suffix(".json")
    try:
        paths = [METAMODEL]
        if app:
            source.write_text(app, encoding="utf-8")
            paths.append(source)
        env = {k: v for k, v in os.environ.items() if not k.startswith("CENSUS_")}
        subprocess.run([CENSUS, "--meanings", *paths], cwd=HOST, check=True,
                       env=dict(env, CENSUS_POPULATION=str(population)))
        lean = defaultdict(list)
        for name, row in json.loads(population.read_text(encoding="utf-8")):
            lean[name].append(tuple(row))
        result = subprocess.run(["node", "-", *paths], cwd=HOST, check=True, input=QUERY,
                                stdout=subprocess.PIPE, encoding="utf-8")
        kernel = {k: list(map(tuple, rows)) for k, rows in json.loads(within(result.stdout)).items()}
        return lean, kernel
    finally:
        source.unlink(missing_ok=True)
        population.unlink(missing_ok=True)


def value_comparisons(db):
    """The names of what a value comparison constraint gives a store. The core files each as one constraint, with the
    path its violations are read from. The second reader has no such constraint. It files two paths, one with the
    comparison and one without, and refuses the rows of the one that the other lacks, which are the same rows."""
    found = {c for c, t in db["ConstraintIsOfConstraintType"] if t == "VC"}
    kinds = dict(db["RolePathHasPathKind"])
    order = sorted(db["RolePathHasDeclarationOrder"], key=lambda row: int(row[1]))
    compare = {step for step, _ in db["PathStepComparesByValueComparisonOperator"]}
    pairs = {path for path, step, _ in db["RolePathVisitsPathStepAtPosition"]
             if kinds[path] == "superset" and step in compare}
    for (before, _), (path, _) in zip(order, order[1:]):
        if path in pairs:
            found |= {before, path}
    return found


def less_comparisons(db):
    """The rows of a store without those of its value comparisons."""
    names = value_comparisons(db)
    said = lambda x: isinstance(x, str) and any(x == name or x.startswith(name + ".") for name in names)
    return defaultdict(list, {k: [row for row in rows if not any(map(said, row))] for k, rows in db.items()})


def spans(db, kind):
    # Retain every constraint identity. A role may belong to several keys
    # and to a mandatory, even if it moves in an alternate reading.
    ids = {c for c, t in db["ConstraintIsOfConstraintType"] if t == kind}
    ids &= {c for c, m in db["ConstraintHasModalityOfModalityType"] if m == "Alethic"}
    return [(c, r) for c, r in db["ConstraintSpan"] if c in ids]


def simple_roles(db, kind):
    implied = {c for _, c in db["ObjectTypeImpliesMandatoryConstraint"]}
    grouped = defaultdict(list)
    for c, role in spans(db, kind):
        if c not in implied:
            grouped[c].append(role)
    return {tuple(roles) for roles in grouped.values() if len(roles) == 1}


def program(db):
    """Every scheduled action in its order, without the numbers its identifiers are made from: a rule with each of its
    steps, a value range with its bounds, or the constraint checked."""
    order = {i: int(n) for name in ("RolePathHasDeclarationOrder", "ValueRangeHasDeclarationOrder",
                                    "ConstraintOccursAtDeclarationOrder") for i, n in db[name]}
    said, visits = defaultdict(list), defaultdict(list)
    for name, rows in db.items():
        if name.startswith(("PathStep", "RolePath", "BoundHas")) and name != "RolePathHasDeclarationOrder":
            for row in rows:
                if name == "RolePathVisitsPathStepAtPosition":
                    visits[row[0]].append((int(row[2]), row[1]))
                else:
                    said[row[0]].append((name, *map(str, row[1:])))
    about = lambda i: tuple(sorted(said[i]))
    ranges = {r: ("range", t) for t, r in db["ObjectTypeHasValueRange"]}
    for name in ("ValueRangeHasLowerBound", "ValueRangeHasUpperBound"):
        for r, bound in db[name]:
            if r in ranges:
                ranges[r] += (name, about(bound))
    rules = {i: ("rule", about(i), *(about(step) for _, step in sorted(visits[i])))
             for i, _ in db["RolePathHasDeclarationOrder"]}
    return [rules.get(i) or ranges.get(i) or ("constraint", i) for i in sorted(order, key=order.get)]


def positive(step):
    names = {part[0] for part in step}
    return "PathStepReadsFactType" in names and "PathStepIsNegated" not in names


def less_population(rule):
    """The rule less each one of its positive steps in turn."""
    return [rule[:i] + rule[i + 1:] for i in range(2, len(rule)) if positive(rule[i])]


class RoleParity(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lean, cls.kernel = read_both()

    def test_mandatory(self):
        expected = simple_roles(self.lean, "MC")
        self.assertCountEqual(expected, self.kernel["RoleIsMandatory"])
        self.assertEqual(len(expected), 86)
        for role in ("RoleHasPositionInReading.1", "ObjectTypeInstanceIsInstanceOfObjectType.1"):
            self.assertIn((role,), expected)
        self.assertCountEqual(spans(self.lean, "MC"), spans(self.kernel, "MC"))

    def test_source_metadata(self):
        lean, second = less_comparisons(self.lean), less_comparisons(self.kernel)
        for name in ("FactTypeHasDeclarationOrder", "FactTypeIsAssertedAtDeclarationOrder",
                     "ReadingHasText", "EntityTypeHasReferenceMode", "SubtypeFactProvidesPreferredIdentifier",
                     "ObjectTypeIsOfObjectKind", "ConstraintHasDeclarationOrder"):
            with self.subTest(name=name):
                self.assertCountEqual(lean[name], second[name])
        for name in ("ConstraintSpanHasPosition", "ConstraintSpanHasSequenceNumber"):
            # A declared deontic instance can also have a span. Its id is
            # outside the structural UCs and MCs emitted by the census.
            self.assertCountEqual(lean[name], [r for r in second[name]
                                  if isinstance(r[0], str) and any(t in r[0] for t in
                                  (".uc.", ".mc.", ".implied.", ".comparison."))])

    def check_program(self, lean, kernel):
        # Every scheduled action has exactly one ordinal. Include the path
        # projection, repeated steps, negative tests and argument positions.
        for name in ("FactTypeIsAssertedAtDeclarationOrder", "FactTypeHasDeclarationOrder"):
            self.assertCountEqual(lean[name], kernel[name])
        # The range of a comparison has the name of its constraint and no ordinal.
        for name in ("ValueRangeHasLowerBound", "ValueRangeHasUpperBound", "BoundHasLexicalValue", "BoundHasClusivity"):
            with self.subTest(relation=name):
                self.assertCountEqual(*([row for row in db[name] if row[0].removesuffix(".bound") not in
                                         {r for r, _ in db["ValueRangeHasDeclarationOrder"]}]
                                        for db in (lean, kernel)))
        for db in (lean, kernel):
            schedule = [int(i) for name in ("RolePathHasDeclarationOrder", "ValueRangeHasDeclarationOrder",
                                            "ConstraintOccursAtDeclarationOrder") for _, i in db[name]]
            self.assertEqual(sorted(schedule), list(range(1, len(schedule) + 1)))
        # A variable nothing in a rule binds ranges over the instances of its object type. The core says so in one
        # step over instance-of, and lambda in a rule for each role that type plays. Less that step they are one rule.
        core, lam = program(less_comparisons(lean)), program(less_comparisons(kernel))
        instances = ("PathStepReadsFactType", "ObjectTypeInstanceIsInstanceOfObjectType")
        ranging = {r: [r[:i] + r[i + 1:] for i in range(2, len(r)) if positive(r[i]) and instances in r[i]]
                   for r in set(core) - set(lam)}
        self.assertEqual({r[0] for r in ranging}, {"rule"})
        self.assertTrue(all(len(rest) == 1 for rest in ranging.values()), ranging)
        rests = {rest for [rest] in ranging.values()}
        per_role = {r: [rest for rest in less_population(r) if rest in rests] for r in set(lam) - set(core)}
        self.assertTrue(all(len(set(rest)) == 1 for rest in per_role.values()), per_role)
        one = lambda actions, less: [a for a, _ in groupby(less[a][0] if a in less else a for a in actions)]
        self.assertEqual(one(core, ranging), one(lam, per_role))
        return len(ranging), len([a for a in lam if a in per_role])

    def test_program(self):
        self.assertEqual(self.check_program(self.lean, self.kernel), (1, 45))
        self.assertEqual(len(self.lean["RolePathHasDeclarationOrder"]), 102)
        self.assertEqual(len(self.kernel["RolePathHasDeclarationOrder"]), 148)
        self.assertEqual(len(self.kernel["ValueRangeHasDeclarationOrder"]), 172)
        self.assertEqual(len(self.kernel["PathStepTestsValuesOfObjectType"]), 39)

    def test_value_comparisons(self):
        self.assertEqual(value_comparisons(self.lean), {"FailureOccurredRightAfterViolation.value-comparison.1",
                                                        "ViolationOccurredRightBeforeTransition.value-comparison.1"})
        self.assertEqual(len(value_comparisons(self.kernel)), 4)
        rows = lambda db: {tuple(row) for name in value_comparisons(db) for row in db["PathStepReadsFactType"]
                           if row[0].startswith(name + ".")}
        self.assertEqual({ft for _, ft in rows(self.lean)}, {ft for _, ft in rows(self.kernel)})

    def test_comparisons(self):
        # A position may name a shared variable, a local witness or a
        # singleton literal. Compare all rows, including visit order,
        # ranges, negation and provenance, without collapsing duplicates.
        def facts(db):
            for name, rows in db.items():
                if name == "ConstraintOccursAtDeclarationOrder":
                    continue  # belongs to the complete role-path program
                for row in rows:
                    if any(isinstance(x, str) and COMPARISON.match(x) for x in row):
                        yield (name, *row)
        expected = list(facts(self.lean))
        self.assertEqual(len(expected), 2088)
        self.assertCountEqual(expected, facts(self.kernel))
        self.assertEqual([len(spans(self.kernel, k)) for k in ("SS", "EQ")],
                         [len(spans(self.lean, k)) for k in ("SS", "EQ")])
        self.assertIn(("FactTypeHasRole.comparison.1", "SS"), self.kernel["ConstraintIsOfConstraintType"])
        self.assertNotIn(("FactTypeHasRole.comparison.1.rule", "FactTypeHasRole.comparison.1"),
                         self.kernel["DerivationRuleIsProvidedByConstraint"])

    def test_keys(self):
        self.assertCountEqual(spans(self.lean, "UC"), spans(self.kernel, "UC"))
        self.assertEqual(len({c for c, _ in spans(self.lean, "UC")}), 342)
        self.assertCountEqual(simple_roles(self.lean, "UC"), self.kernel["RoleIsFunctional"])
        self.assertCountEqual([c for c, r in spans(self.lean, "UC")
                               if r == "RoleHasPositionInReading.3"],
                              ["RoleHasPositionInReading.uc.1", "RoleHasPositionInReading.uc.2"])

    def test_placement(self):
        for name in ("FactTypeHasRole", "FactTypeHasReading", "ReadingIsPrimary",
                     "RoleHasPositionInReading"):
            with self.subTest(name=name):
                self.assertCountEqual(self.lean[name], self.kernel[name])
        self.assertIn(("RoleHasPositionInReading.3", "1", "RoleHasPositionInReading.alt.1"),
                      self.lean["RoleHasPositionInReading"])

    def test_players(self):
        for name in ("ObjectTypePlaysRole", "ObjectTypeIsSubtypeOfObjectType"):
            with self.subTest(name=name):
                self.assertCountEqual(self.lean[name], self.kernel[name])
        self.assertIn(("Constraint Span", "ConstraintSpanHasPosition.1"),
                      self.kernel["ObjectTypePlaysRole"])

    def check_participation(self, lean, kernel):
        for name in ("ObjectTypeIsIndependent", "ObjectTypeImpliesMandatoryConstraint"):
            self.assertCountEqual(lean[name], kernel[name])
        implied = {c for _, c in lean["ObjectTypeImpliesMandatoryConstraint"]}
        witnesses = [(c, r) for c, r in spans(lean, "MC") if c in implied]
        self.assertCountEqual(witnesses, [(c, r) for c, r in spans(kernel, "MC") if c in implied])
        ids = {f"{c}.{role}" for c, role in witnesses}
        for name in ("ConstraintSpanHasSequenceNumber", "ConstraintSpanHasPosition"):
            self.assertCountEqual([row for row in lean[name] if row[0] in ids],
                                  [row for row in kernel[name] if row[0] in ids])

    def test_implied(self):
        self.check_participation(self.lean, self.kernel)
        self.assertIn(("Function", "Function.implied"), self.kernel["ObjectTypeImpliesMandatoryConstraint"])

    def test_app(self):
        lean, kernel = read_both(APP)
        self.check_participation(lean, kernel)
        self.check_program(lean, kernel)
        self.assertCountEqual(spans(lean, "MC"), spans(kernel, "MC"))
        self.assertCountEqual(simple_roles(lean, "MC"), kernel["RoleIsMandatory"])
        self.assertNotIn(("CourierIsScheduled.1",), kernel["RoleIsMandatory"])
        self.assertIn(("Courier.implied", "CourierIsScheduled.1"), spans(kernel, "MC"))
        self.assertIn(("Visitor.implied", "GuestIsASubtypeOfVisitor.2"), spans(kernel, "MC"))
        self.assertIn(("Enrollment.implied", "EnrollmentIsCurrent.1"), spans(kernel, "MC"))
        self.assertIn(("EnrollmentHasSubject.1",), kernel["RoleIsMandatory"])
        self.assertIn(("BadgeHasVisitor.1",), kernel["RoleIsMandatory"])
        self.assertNotIn("CampusIsIndependent", {k for k, _ in kernel["FactTypeHasRole"]})


if __name__ == "__main__":
    unittest.main(verbosity=2)
