"""Queue coverage, classification and evidence must be independent."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import mathlib_queue as queue


def row(name, **kwargs):
    return dict(name=name, module="Mathlib.Data.Example", kind="structure",
                uses=10, shape={}, **kwargs)


class QueueTest(unittest.TestCase):
    def setUp(self):
        self.raw = [row(n) for n in ["T", "S", "Alias", "instT", "Known"]]
        self.raw.append(row("T.recAux", inductiveHelper=True))
        self.ctors = [row("T.mk", parent="T")]
        self.decisions = {"S": dict(status="skip", curated="overview"),
                          "Known": dict(status="skip", note="underlying type")}
        self.args = (self.raw, self.ctors, {"T"}, self.decisions, {})

    def test_partition(self):
        records = queue.inventory(*self.args)
        self.assertEqual(len(records), 7)
        self.assertEqual({r["name"]: r["group"] for r in records}, {
            "S": "unexplained-skip", "Alias": "glossary", "T": "model",
            "instT": "instance-related", "Known": "skip", "T.mk": "constructor",
            "T.recAux": "generated"})
        self.assertEqual(queue.ranked(records), queue.ranked(reversed(records)))
        self.assertEqual(queue.ranked(records)[0]["name"], "S")

    def test_conflicts(self):
        with self.assertRaises(ValueError):
            queue.unique(self.raw * 2)
        for extra in ["T", "S", "absent"]:
            with self.assertRaises(ValueError):
                queue.inventory(*self.args[:-1], {extra: {"reason": "unsafe"}})

    def test_independent_statement_evidence(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            evidence = {"T.mk": dict(article="example.tex", claim="0")}
            queue.generate(*self.args, root, root / "summary.md", evidence)
            def rows(name):
                return queue.unique(queue.read_tsv(root / (name + ".tsv")))
            self.assertEqual(set(rows("witnesses")), {"T.mk"})
            self.assertEqual(set(rows("unwitnessed")), {r["name"] for r in self.raw})
            self.assertEqual(rows("constructions")["T.mk"]["claim"], "0")
            self.assertEqual(rows("constructors")["T.mk"]["parent_model"], "yes")
            self.assertEqual(rows("constructors")["T.mk"]["model"], "no")
            summary = (root / "summary.md").read_text(encoding="utf-8")
            self.assertIn("| No model reference | 1 | 0 |", summary)
            queue.generate(*self.args, root, root / "summary.md")
            self.assertNotIn("| Constructor status |", (root / "summary.md").read_text(encoding="utf-8"))
            self.assertEqual(rows("constructors")["T.mk"]["evidence"], "unchecked")

    def test_review_does_not_close_a_constructor(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            note = dict(module=self.ctors[0]["module"], reason="Implementation detail")
            def generate(name):
                queue.generate(*self.args, root, root / "summary.md", reviews={name: note})
            generate("T.mk")
            self.assertIn("T.mk", queue.unique(queue.read_tsv(root / "constructions.tsv")))
            item, = queue.read_tsv(root / "constructors.tsv")
            self.assertEqual((item["review"], item["model"]), (note["reason"], "no"))
            with self.assertRaises(ValueError):
                generate("T")
            note["module"] = "Mathlib.Other"
            with self.assertRaises(ValueError):
                generate("T.mk")


if __name__ == "__main__":
    unittest.main()
