"""A certificate is skipped only if nothing that it reads has changed."""
import os
from pathlib import Path
import tempfile
import unittest

from scripts.certificate_cache import merge, record, select


class CertificateCacheTests(unittest.TestCase):
    def setUp(self):
        self.home = os.getcwd()
        self.tmp = tempfile.TemporaryDirectory()
        os.chdir(self.tmp.name)
        self.files = {
            "lean-toolchain": "v1", "lake-manifest.json": "{}", "Leanify.lean": "",
            "Leanify/Doc.lean": "def a := 1",
            "tests/GapA/Compiled.lean": "import Leanify.Meta\n", "tests/GapA/article.leanify.json": "{}",
            "tests/GapB/Compiled.lean": "import Leanify.Meta\nimport GapA.Proofs\n",
            "lakefile.toml": '[leanOptions]\nx = 1\n' + "".join(
                f'[[lean_lib]]\nname = "{n}"\nsrcDir = "tests"\nglobs = ["{n}.+"]\n' for n in ("GapA", "GapB"))}
        for name, text in self.files.items():
            Path(name).parent.mkdir(parents=True, exist_ok=True)
            Path(name).write_text(text, encoding="utf-8")
        self.cache = Path("cache")

    def tearDown(self):
        os.chdir(self.home)
        self.tmp.cleanup()

    def test_only_a_recorded_certificate_is_skipped(self):
        self.assertEqual(select(self.cache, ["GapA"]), ["GapA"])
        # the build failed: nothing is recorded
        self.assertEqual(select(self.cache, ["GapA"]), ["GapA"])
        self.assertEqual(record(self.cache), 1)
        self.assertEqual(select(self.cache, ["GapA"]), [])

    def test_every_input_counts(self):
        select(self.cache, ["GapA"])
        record(self.cache)
        for name, text in self.files.items():
            if name.startswith("tests/GapB"):
                continue
            Path(name).write_text(text.replace("x = 1", "x = 2") if name == "lakefile.toml" else text + " ")
            self.assertEqual(select(self.cache, ["GapA"]), ["GapA"], name)
            Path(name).write_text(text, encoding="utf-8")
            self.assertEqual(select(self.cache, ["GapA"]), [], name)
        Path("tests/GapA/New.lean").write_text("")
        self.assertEqual(select(self.cache, ["GapA"]), ["GapA"])

    def test_a_report_changed_by_the_build_is_not_recorded(self):
        select(self.cache, ["GapA"])
        Path("tests/GapA/article.leanify.json").write_text("changed")
        self.assertEqual(record(self.cache), 0)

    def test_an_article_that_imports_another_is_always_built(self):
        for _ in range(2):
            self.assertEqual(select(self.cache, ["GapB", "Unknown"]), ["GapB", "Unknown"])
            self.assertEqual(record(self.cache), 0)

    def test_the_records_of_several_jobs_are_put_together(self):
        for part, name in (("one", "GapA"), ("two", "GapC")):
            Path(part).mkdir()
            Path(part, "passed").write_text(f"key-of-{name} {name}\n", encoding="utf-8")
        select(self.cache, ["GapA"])
        record(self.cache)
        self.assertEqual(merge(self.cache, [Path("one"), Path("two"), Path("none")]), 3)
        self.assertEqual(merge(self.cache, [Path("two")]), 3)
        self.assertEqual(select(self.cache, ["GapA"]), [])


if __name__ == "__main__":
    unittest.main()
