"""Check reverse role queries against the DDL reconstructed from program facts."""

from contextlib import closing
import json
import sqlite3
import unittest
from uuid import uuid4

from program_readings import BUILD, HOST, run


LINKS = """
Depot is an entity type.
Depot is independent.
Consignment is an entity type.
Consignment is independent.
Consignment Note is a value type.
Consignment reaches Depot.
  Each Consignment reaches at most one Depot.
Consignment visits Depot.
Consignment has Consignment Note.
  Each Consignment has at most one Consignment Note.
"""


class ReverseRoles(unittest.TestCase):
    def test_reverse_role_indexes(self):
        # No machine or mandatory role requests these paths. Deletion of
        # a Depot still has to check for references in both relations.
        source = BUILD / f"reverse-roles-{uuid4().hex}.md"
        self.addCleanup(source.unlink, missing_ok=True)
        source.write_text(LINKS, encoding="utf-8")
        text = run("--program-readings", HOST.parents[1] / "metamodel", source).stdout
        app = json.loads(run("--from-forml", source=text).stdout)
        with closing(sqlite3.connect(":memory:")) as db:
            db.execute("PRAGMA automatic_index=OFF")
            for stmt in app["ddl"]:
                db.execute(stmt)
            for table, col, present in [
                    ("Consignment", "ConsignmentReachesDepot", True),
                    ("ConsignmentVisitsDepot", "Depot", False)]:
                with self.subTest(table=table):
                    where = f'"{col}" = ?1'
                    if present:
                        where += f' AND "{col}" IS NOT NULL'
                    # The same plan must answer an existence check and
                    # a request for all matching witnesses in role order.
                    for fields in ["1", f'"Consignment", "{col}"']:
                        query = f'SELECT {fields} FROM "{table}" WHERE {where}'
                        steps = [r[3] for r in db.execute("EXPLAIN QUERY PLAN " + query, ("unused",))]
                        self.assertTrue(any("SEARCH " in step for step in steps), steps)
                        self.assertFalse(any("SCAN " in step for step in steps), steps)
            # Neither the value column nor an already indexed key needs
            # another index for reverse lookup.
            names = {r[0] for r in db.execute("SELECT name FROM sqlite_master WHERE type='index'")}
            self.assertNotIn("arest.nav.probe.ConsignmentHasConsignmentNote.role.2", names)
            self.assertNotIn("arest.nav.probe.ConsignmentVisitsDepot.role.1", names)


if __name__ == "__main__":
    unittest.main(verbosity=2)
