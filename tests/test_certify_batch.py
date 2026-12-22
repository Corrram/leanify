"""Regression tests for the evidence index of completed Lean batches."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import certify_batch as batch


class BatchTests(unittest.TestCase):
    names = ["GapAbelianArrowOpOp", "GapAbelianArrowOpUnop"]

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)

    def write(self, stem, names):
        path = self.directory / stem
        path.with_suffix(".lean").write_text(batch.source(names), encoding="utf-8")
        path.with_suffix(".olean").touch()
        path.with_suffix(".ok").write_text("\n".join(names), encoding="utf-8")
        return path

    def test_names_and_paths(self):
        path = self.write("PackFirst", self.names)
        self.assertEqual(batch.index(self.directory),
                         dict.fromkeys(self.names, path.with_suffix(".olean")))
        text = path.with_suffix(".lean").read_text(encoding="utf-8")
        for name in self.names:
            for stage in ("Compiled", "Article", "Certified"):
                self.assertIn(f'#in_file "tests/{name}/{stage}.lean" #leanify_', text)
            self.assertIn(f"namespace {name}.Proofs", text)

    def test_batch_writes_only_in_scratch_directory(self):
        def compile_batch(command, *, cwd, env, check):
            for name in self.names:
                article = Path("tests", name, "article.tex")
                scratch = Path(cwd) / article
                self.assertFalse(scratch.samefile(article))
                self.assertEqual(scratch.read_bytes(), article.read_bytes())
                self.assertFalse(scratch.with_suffix(".leanify.json").exists())
            raise RuntimeError("interrupted batch")

        with patch.object(batch.subprocess, "run", side_effect=compile_batch) as run:
            with self.assertRaisesRegex(RuntimeError, "interrupted"):
                batch.run_batch(["lean"], self.names, {})
            self.assertFalse(Path(run.call_args.kwargs["cwd"]).exists())

    def test_stale_source(self):
        path = self.write("PackFirst", self.names)
        path.with_suffix(".lean").write_text("", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "source differs"):
            batch.index(self.directory)

    def test_missing_marker(self):
        (self.directory / "PackFailed.olean").touch()
        with self.assertRaisesRegex(ValueError, "no completed"):
            batch.index(self.directory)

    def test_duplicates(self):
        self.write("PackFirst", self.names)
        self.write("PackSecond", self.names[:1])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            batch.index(self.directory)

    def test_invalid_names(self):
        for names in ([], self.names * 2, ["Gap/../Other"]):
            with self.assertRaises(ValueError):
                batch.source(names)


if __name__ == "__main__":
    unittest.main()
