"""What a pack may hold: `scripts/certify_packs.py` leaves every other article to Lake."""
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import certify_packs as packs

FILES = {
    "Compiled": "import Leanify.Meta\n#leanify_article GapA from \"article.tex\"\n",
    "Article": "import GapA.Compiled\nimport Leanify.Readable\nimport Leanify.Library.TypesModel\n#leanify_semantics GapA\n",
    "Proofs": "import GapA.Article\nnamespace GapA\ntheorem a : True := trivial\nend GapA\n",
    "Certified": "import GapA.Proofs\nimport Leanify.Certify\n#leanify_certify GapA\n",
}


class Packs(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.before = os.getcwd()
        os.chdir(self.temp.name)
        self.folder = Path("tests", "GapA")
        self.folder.mkdir(parents=True)
        for stage, text in FILES.items():
            (self.folder / f"{stage}.lean").write_text(text, encoding="utf-8")
        for report in packs.REPORTS:
            (self.folder / report).write_text('{"module": "GapA.Proofs"}\n', encoding="utf-8", newline="\n")

    def tearDown(self):
        os.chdir(self.before)
        self.temp.cleanup()

    def add(self, text, stage="Proofs"):
        path = self.folder / f"{stage}.lean"
        path.write_text(path.read_text(encoding="utf-8") + text, encoding="utf-8")

    def test_an_article_is_four_sections_with_its_file_names(self):
        models, text = packs.article("GapA")
        self.assertEqual(models, ("Leanify.Library.TypesModel",))
        self.assertEqual((text.count("\nsection\n"), text.count("\nend\n")), (4, 4))
        self.assertIn('#in_file "tests/GapA/Certified.lean" #leanify_certify GapA', text)
        self.assertNotIn("import", text)

    def test_what_reaches_beyond_its_file_is_left_to_lake(self):
        for text in ("@[simp] theorem b : True := trivial\n", "instance : Inhabited Nat := ⟨0⟩\n", "attribute [simp] a\n",
                     "local notation \"x\" => 1\n", "set_option leanify.kernel true\n", "theorem c : 1 = 1 := by native_decide\n",
                     "theorem c : 1 = 2 := sorry\n", "axiom c : 1 = 2\n", "open GapB\n"):
            with self.subTest(text):
                before = (self.folder / "Proofs.lean").read_text(encoding="utf-8")
                self.add(text)
                self.assertIsNone(packs.article("GapA"))
                (self.folder / "Proofs.lean").write_text(before, encoding="utf-8")

    def test_a_comment_and_a_limit_stay_in_the_pack(self):
        self.add("/- an instance of sorry -/\nset_option maxHeartbeats 400000 in\ntheorem d : True := trivial -- axiom\n")
        self.assertIsNotNone(packs.article("GapA"))

    def test_other_imports_files_and_names_are_left_to_lake(self):
        (self.folder / "More.lean").write_text("", encoding="utf-8")
        self.assertIsNone(packs.article("GapA"))
        (self.folder / "More.lean").unlink()
        path = self.folder / "Proofs.lean"
        path.write_text("import Mathlib.Tactic\n" + path.read_text(encoding="utf-8"), encoding="utf-8")
        self.assertIsNone(packs.article("GapA"))
        self.assertIsNone(packs.article("Graphs"))

    def test_a_report_has_to_be_the_committed_one(self):
        made = Path("made", "tests", "GapA")
        made.mkdir(parents=True)
        for report in packs.REPORTS:
            (made / report).write_text('{"module": ""}\n', encoding="utf-8", newline="\n")
        self.assertTrue(packs.matches("GapA", Path("made")))
        (made / packs.REPORTS[1]).write_text("other\n", encoding="utf-8")
        self.assertFalse(packs.matches("GapA", Path("made")))


if __name__ == "__main__":
    unittest.main()
