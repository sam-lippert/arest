"""Check what orient answers for an App and for a Domain.

Run python -B tools/lean-host/tests/orient.py after building readings-census
and the Java host. The fixture has no connectors or registered effects.
"""

import unittest

import defaults


MODEL = """
Domain 'desk' has Description 'How the desk works.'.
Domain 'lists' has Description 'The lists people work from.'.
Domain 'cellar' has Description 'Another part of the house.'.

Note(.id) is an entity type.
Note has Text.
  Each Note has at most one Text.

App(.Name) is an entity type.
App has navigable Domain.

<!-- An App may have the name of a Domain it does not navigate. -->
App 'desk' has navigable Domain 'lists'.

<!-- One says the Domain it belongs to; the other is filed where its type is. -->
Object Type Instance 'read-this-first' belongs to Domain 'lists'.
Object Type Instance 'read-this-first' is required orientation.
Function 'read-this-first' has Description 'Answer from the store.'.
Object Type Instance 'read-this-elsewhere' belongs to Domain 'cellar'.
Object Type Instance 'read-this-elsewhere' is required orientation.
Note 'n1' has Text 'A note of the desk.'.
Object Type Instance 'n1' is required orientation.
Note 'n2' has Text 'A note nobody has to read.'.
"""

REQUIRED, SAYS = "ObjectTypeInstanceIsRequiredOrientation", "FunctionHasDescription"


class Orient(defaults.Defaults):
    @classmethod
    def setUpClass(cls):
        text, defaults.MODEL = defaults.MODEL, MODEL
        try:
            super().setUpClass()
        finally:
            defaults.MODEL = text

    def oriented(self, name):
        return sorted((d, ft, x) for d, ft, x, *_ in self.call("orient", name))

    def test_an_app_and_the_domain_of_its_name(self):
        self.assertEqual(self.oriented("desk"), sorted([
            ("desk", SAYS, "How the desk works."), ("lists", SAYS, "The lists people work from."),
            ("desk", REQUIRED, "n1"), ("lists", REQUIRED, "read-this-first")]))

    def test_a_domain(self):
        self.assertEqual(self.oriented("cellar"), sorted([
            ("cellar", SAYS, "Another part of the house."), ("cellar", REQUIRED, "read-this-elsewhere")]))

    def test_the_facts_of_an_instance(self):
        [facts] = [row[3] for row in self.call("orient", "lists") if row[2] == "read-this-first"]
        self.assertIn([SAYS, [["read-this-first", "Answer from the store."]]], facts[1])


for name in [n for n in vars(defaults.Defaults) if n.startswith("test_")]:
    setattr(Orient, name, None)


def load_tests(loader, tests, pattern):
    return loader.loadTestsFromTestCase(Orient)


if __name__ == "__main__":
    unittest.main(verbosity=2)
