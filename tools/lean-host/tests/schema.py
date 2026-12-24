"""The relational schema of a package's readings (CENSUS_SCHEMA), run in a database, and the server that answers it.

Run with python -B tests/schema.py after lake build readings-census. The server's tests need Node.
"""
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
from tempfile import TemporaryDirectory
import unittest
from urllib.error import HTTPError
from urllib.request import Request, urlopen

HOST = Path(__file__).resolve().parents[1]
ROOT = HOST.parents[1]
EXE = HOST / ".lake" / "build" / "bin" / ("readings-census.exe" if os.name == "nt" else "readings-census")
ENV = {k: v for k, v in os.environ.items() if not k.startswith(("CENSUS_", "AREST_"))}

DIALECTS = """# Dialects
SQL Dialect is a value type.
SQL Value Type is a value type.
SQL Type is a value type.
SQL Feature is a value type.
SQL Dialect maps SQL Value Type to SQL Type.
  Each SQL Dialect, SQL Value Type combination occurs at most once in the population of \
SQL Dialect maps SQL Value Type to SQL Type.
SQL Dialect takes SQL Feature.
  Each SQL Dialect, SQL Feature combination occurs at most once in the population of SQL Dialect takes SQL Feature.
""" + "".join(f"SQL Dialect '{d}' maps SQL Value Type '{a}' to SQL Type '{t}'.\n" for d, a, t in [
    ("lite", "TEXT", "TEXT"), ("lite", "BOOLEAN", "INTEGER"), ("lite", "INTEGER", "INTEGER"),
    ("strict", "TEXT", "varchar"), ("strict", "BOOLEAN", "boolean")]) + "".join(
    f"SQL Dialect '{d}' takes SQL Feature '{f}'.\n" for d, f in [
        ("lite", "unique"), ("lite", "unique with nulls"), ("lite", "check"), ("lite", "foreign key"),
        ("lite", "forward reference"), ("strict", "unique"), ("strict", "foreign key")])

SHOP = """# Shop
Customer(.Name) is an entity type.
VAT Number is a value type.
Order(.Number) is an entity type.
Order Number is a value type.
  The data type of Order Number is integer.
Web Order is a subtype of Order.
Payment Method is a value type.
  The possible values of Payment Method are 'card', 'invoice'.
Web Address is a value type.
Product(.Code) is an entity type.
Quantity is a value type.
Order is placed by Customer.
  Each Order is placed by exactly one Customer.
Order is paid by Payment Method.
  Each Order is paid by at most one Payment Method.
Order is shipped.
Web Order comes from Web Address.
  Each Web Order comes from exactly one Web Address.
Customer has VAT Number.
  Each Customer has at most one VAT Number.
  For each VAT Number, at most one Customer has that VAT Number.
Order includes Product in Quantity.
  For each Order and Product, that Order includes that Product in at most one Quantity.
If some Order is shipped then that Order is paid by some Payment Method.
Customer is active. *
* Customer is active iff some Order is placed by that Customer.
"""


class Schema(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        cls.folder = Path(folder.name)
        cls.dialects = cls.folder / "dialects"
        cls.dialects.mkdir()
        (cls.dialects / "package.json").write_text('{"name": "dialects"}', encoding="utf-8")
        (cls.dialects / "dialects.md").write_text(DIALECTS, encoding="utf-8")

    def schema(self, readings, dialect="lite", code=0):
        shop = self.folder / "shop"
        shutil.rmtree(shop, ignore_errors=True)
        shop.mkdir()
        (shop / "shop.md").write_text(readings, encoding="utf-8")
        out = self.folder / "schema.sql"
        out.unlink(missing_ok=True)
        ran = subprocess.run([EXE, self.dialects, shop], capture_output=True, encoding="utf-8", env={
            **ENV, "CENSUS_METAMODEL": str(ROOT / "metamodel"), "CENSUS_SCHEMA": str(out), "CENSUS_DIALECT": dialect})
        self.assertEqual(ran.returncode, code, ran.stderr)
        return out.read_text(encoding="utf-8") if code == 0 else ran.stderr

    def test_tables_hold_what_they_say(self):
        sql = self.schema(SHOP)
        db = sqlite3.connect(":memory:")
        db.execute("PRAGMA foreign_keys = ON")
        db.executescript(sql)
        tables = {name for name, in db.execute("SELECT name FROM sqlite_master WHERE type = 'table'")}
        self.assertEqual(tables, {"Customer", "Order", "OrderIncludesProductInQuantity"})
        self.assertIn(("Order", "INTEGER"), [r[1:3] for r in db.execute('PRAGMA table_info("Order")')])
        db.execute('INSERT INTO "Customer" ("Customer", "CustomerHasVATNumber") VALUES (\'ann\', \'1\'), (\'bob\', NULL)')
        db.execute('INSERT INTO "Order" ("Order", "OrderIsPlacedByCustomer") VALUES (1, \'ann\')')
        for wrong in [
                'INSERT INTO "Order" ("Order") VALUES (2)',
                'INSERT INTO "Order" ("Order", "OrderIsPlacedByCustomer") VALUES (2, \'nobody\')',
                'INSERT INTO "Order" ("Order", "OrderIsPlacedByCustomer") VALUES (1, \'bob\')',
                'UPDATE "Order" SET "OrderIsPaidByPaymentMethod" = \'cash\'',
                'UPDATE "Customer" SET "CustomerHasVATNumber" = \'1\'']:
            with self.assertRaises(sqlite3.IntegrityError, msg=wrong):
                db.execute(wrong)

    def test_what_the_tables_do_not_hold_is_said(self):
        told = self.schema(SHOP).split("-- The tables do not hold these constraints")[1]
        constraints, rules = told.split("-- The facts these rules derive")
        self.assertIn("Each Web Order comes from exactly one Web Address", constraints)
        self.assertIn("If some Order is shipped then", constraints)
        for held in ("placed by exactly one", "possible values", "at most one VAT Number", "at most one Quantity"):
            self.assertNotIn(held, told)
        self.assertIn("Customer is active", rules)

    def test_a_dialect_says_what_it_takes(self):
        sql = self.schema(SHOP, "strict")
        tables, told = sql.split("-- The tables do not hold these constraints")
        for absent in ("CHECK", '"CustomerHasVATNumber" varchar UNIQUE'):
            self.assertNotIn(absent, tables)
        self.assertIn('REFERENCES "Customer"', tables)
        self.assertIn("The possible values of Payment Method", told)
        self.assertIn("For each VAT Number", told)
        self.assertIn("lite, strict", self.schema(SHOP, "other", 1))

    def test_a_sentence_without_effect_comes_first(self):
        sql = self.schema(SHOP + "Each Customer is loved by some Product.\n")
        self.assertRegex(sql.splitlines()[0], "^-- This sentence .*: Each Customer is loved by some Product$")

    @unittest.skipUnless(shutil.which("node"), "needs Node")
    def test_server(self):
        # What is on the path can be a launcher, and stopping that leaves the server it started running.
        node = subprocess.check_output(["node", "-p", "process.execPath"], encoding="utf-8").strip()
        server = subprocess.Popen([node, ROOT / "tools" / "schema-server" / "server.js"], stdout=subprocess.PIPE,
                                  encoding="utf-8", env={**ENV, "AREST_CENSUS": str(EXE), "AREST_SCHEMA_PORT": "0",
                                  "CENSUS_METAMODEL": str(ROOT / "metamodel"), "AREST_DIALECTS": str(self.dialects)})
        self.addCleanup(lambda: (server.kill(), server.wait(), server.stdout.close()))
        url = server.stdout.readline().strip()

        def call(method, params=None, headers=None, body=None):
            data = body or json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params or {}}).encode()
            with urlopen(Request(url, data, {"Content-Type": "application/json", **(headers or {})}), timeout=120) as r:
                return json.load(r)["result"]

        self.assertEqual(call("initialize", {"protocolVersion": "2025-06-18"})["protocolVersion"], "2025-06-18")
        self.assertEqual([t["name"] for t in call("tools/list")["tools"]], ["schema"])
        answer = call("tools/call", {"name": "schema", "arguments": {"readings": SHOP, "dialect": "lite"}})
        self.assertEqual(answer["content"][0]["text"], self.schema(SHOP))
        self.assertTrue(call("tools/call", {"name": "schema", "arguments": {"readings": "", "dialect": "x"}})["isError"])
        for status, more in [(403, {"headers": {"Origin": "http://elsewhere.example"}}), (400, {"body": b"{"}),
                             (413, {"body": b"a" * 300000})]:
            with self.assertRaises(HTTPError) as refused:
                call("ping", **more)
            self.assertEqual(refused.exception.code, status)
            refused.exception.close()


if __name__ == "__main__":
    unittest.main(verbosity=2)
