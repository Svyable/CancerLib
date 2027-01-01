# SPDX-License-Identifier: 0BSD
import shutil
import tempfile
import unittest
from pathlib import Path

import registry as r


class RegistryTests(unittest.TestCase):
    def setUp(self):
        self.rows, _, self.events, self.index = r.load()

    def test_aliases(self):
        for row in self.rows:
            for field in row:
                query = "  " + row[field].upper().replace(" ", "  ")
                self.assertEqual(self.index[r.normalize(query)], row)

    def test_specificity(self):
        self.assertNotEqual(self.index["adriamycin"], self.index["doxil"])
        self.assertNotIn("doxorubicin", self.index)
        self.assertNotIn("doxil-extra", self.index)

    def test_score(self):
        def resolve(q):
            return {"Adriamycin": "CL82-001", "Doxil": "CL82-001"}.get(q)
        self.assertEqual(r.score(self.rows, resolve), dict(correct=1, wrong=1, abstained=80, total=82))

    def test_identity_constraints(self):
        with self.assertRaises(ValueError):
            r.validate(self.rows[:-1], [])
        for change in (dict(id="CL82-002"), dict(brand="dOxIl"), dict(structure="forbidden")):
            with self.assertRaises(ValueError):
                r.validate([dict(self.rows[0], **change)] + self.rows[1:], [])

    def test_study(self):
        self.assertEqual([(e["stage"], e["outcome"]) for e in self.events],
                         [("II", "inconclusive"), ("III", "positive")])
        self.assertEqual([r.Decimal(e["comparison_pct"]) - r.Decimal(e["control_pct"])
                          for e in self.events], [r.Decimal("-1.1"), r.Decimal("8.1")])
        for change in (dict(id="CL82-001"), dict(p="1.2"), dict(stage="IV"),
                       dict(control_pct="101.0"), dict(outcome="cure"), dict(kind="replicated")):
            with self.assertRaises(ValueError):
                r.validate(self.rows, [dict(self.events[0], **change)])
        with self.assertRaises(ValueError):
            r.validate(self.rows, self.events * 2)

    def test_integrity(self):
        for filename in (*r.FILES, "unexpected"):
            with tempfile.TemporaryDirectory() as tmp:
                folder = shutil.copytree(r.RELEASE, Path(tmp) / "release")
                (folder / filename).write_bytes(b"changed")
                with self.assertRaises(ValueError):
                    r.load(folder)


if __name__ == "__main__":
    unittest.main()
