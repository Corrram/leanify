"""Regression tests for the development commands and pull request selection."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from scripts.check_certificates import build_proofs, compare, fixture, generate
from scripts.ci_scope import classify, selected


@unittest.skipUnless(sys.platform.startswith("linux"), "the workflow runs on Linux")
class PreparationTests(unittest.TestCase):
    def test_tables_finish_before_native_build_and_errors_stop_it(self):
        with tempfile.TemporaryDirectory() as tmp:
            lake = Path(tmp, "lake")
            calls = Path(tmp, "calls")
            lake.write_text('#!/bin/sh\necho "$LEAN_NUM_THREADS $*" >> "$CALLS"\n'
                            'if [ "$2" = Leanify.Library.Types ]; then exit "$TABLE_STATUS"; fi\n')
            lake.chmod(0o755)
            env = dict(os.environ, PATH=tmp + os.pathsep + os.environ["PATH"],
                       RUNNER_TEMP=tmp, PYTHON=sys.executable, LEANIFY_PR_BASE="",
                       LEAN_NUM_THREADS="8", CALLS=str(calls))
            for status in (0, 17):
                calls.write_text("")
                result = subprocess.run(["bash", "scripts/ci.sh", "prepare"],
                                        env=dict(env, TABLE_STATUS=str(status)), capture_output=True)
                self.assertEqual(result.returncode, status, result.stderr)
                expected = ["1 build Leanify.Library.Types"]
                if not status:
                    expected.append("2 build LeanifyNative:shared leanify glossary")
                self.assertEqual(calls.read_text().splitlines(), expected)


class SelectionTests(unittest.TestCase):
    def test_only_local_articles_narrow_scope(self):
        local, names = classify(["tests/GapA/article.tex", "tests/GapB/Proofs.lean"])
        self.assertTrue(local)
        self.assertTrue(selected("Graphs", local, names))
        self.assertTrue(selected("GapB", local, names))
        self.assertFalse(selected("GapC", local, names))

    def test_shared_or_unknown_changes_keep_broad_suite(self):
        for other in ("Leanify/Vocab.lean", "lakefile.toml", "tests/GapA/shared.tex",
                      "scripts/ci.sh", "tests/Graphs/article.tex"):
            local, names = classify(["tests/GapB/article.tex", other])
            self.assertFalse(local)
            self.assertIn("GapB", names)
            self.assertTrue(selected("GapC", local, names))
        self.assertFalse(classify([])[0])


class CertificateTests(unittest.TestCase):
    def test_independent_proof_modules_and_report_paths(self):
        dirs = [Path("tests/GapActionProducts"), Path("tests/GapActionProjections")]
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp)
            source = generate(dirs, out).read_text(encoding="utf-8")
            for d in dirs:
                self.assertIn(f"import {d.name}.Proofs\n", source)
                self.assertIn(f'/{d.name}/Certified.lean" {fixture(d)}', source)
                for ext in ("json", "md", "tex"):
                    f = f"article.leanify.{ext}"
                    (out / d.name / f).write_bytes((d / f).read_bytes())
            compare(dirs, out)
            (out / dirs[0].name / "article.leanify.json").write_bytes(b"{}")
            with self.assertRaises(ValueError):
                compare(dirs, out)

    def test_failed_build_restores_preliminary_reports(self):
        with tempfile.TemporaryDirectory() as temp:
            d = Path(temp)
            files = [d / f"article.leanify.{ext}" for ext in ("json", "md", "tex")]
            for path in files:
                path.write_bytes(b"saved")

            def fail(*args, **kwargs):
                for path in files:
                    path.write_bytes(b"partial")
                raise RuntimeError("proof failed")

            with patch("scripts.check_certificates.subprocess.run", side_effect=fail):
                with self.assertRaises(RuntimeError):
                    build_proofs([d])
            for path in files:
                self.assertEqual(path.read_bytes(), b"saved")

    def test_other_modules_are_rejected(self):
        with self.assertRaises(ValueError):
            fixture(Path("tests/Graphs"))
