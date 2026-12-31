"""Regression tests for the development commands and pull request selection."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from scripts.check_certificates import build_proofs, compare, fixture, generate
from scripts.ci_scope import classify, selected, version_only_reports, without_regenerated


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

    def test_certificate_plan_covers_the_selection_once(self):
        def run(mode, shard=""):
            env = dict(os.environ, LEANIFY_PR_BASE="", BUILD_SAMPLE="", BUILD_SHARD=shard)
            return subprocess.check_output(["bash", "scripts/ci.sh", mode], env=env, text=True)
        expected = run("build-list").splitlines()
        parts = json.loads(run("build-plan"))
        self.assertEqual(parts, list(range(1, len(parts) + 1)))
        seen = []
        for k in parts:
            names = run("build-list", f"{k}/{len(parts)}").splitlines()
            self.assertLessEqual(len(names), 256)
            seen.extend(names)
        self.assertCountEqual(seen, expected)

    def test_audited_vocabulary_is_separate_and_failure_is_fatal(self):
        with tempfile.TemporaryDirectory() as tmp:
            lake = Path(tmp, "lake")
            calls = Path(tmp, "calls")
            lake.write_text('#!/bin/sh\necho "$LEAN_NUM_THREADS $*" >> "$CALLS"\n'
                            'if [ "$2" = LeanifyAudited ]; then exit 17; fi\n')
            lake.chmod(0o755)
            env = dict(os.environ, PATH=tmp + os.pathsep + os.environ["PATH"],
                       RUNNER_TEMP=tmp, PYTHON=sys.executable, LEANIFY_PR_BASE="",
                       LEAN_NUM_THREADS="2", CALLS=str(calls), BUILD_SAMPLE="1000",
                       BUILD_SHARD="", AUDIT_SEPARATE="1")
            cmd = ["bash", "scripts/ci.sh"]
            subprocess.run([*cmd, "build"], env=env, check=True, capture_output=True)
            targets = calls.read_text().split()
            self.assertNotIn("LeanifyAudited", targets)
            self.assertEqual(targets.count("Leanify"), 1)
            self.assertIn("ModelsCheck", targets)
            for args, separate in (("audit-prepare", "1"), ("build", "")):
                calls.write_text("")
                result = subprocess.run([*cmd, args], env=dict(env, AUDIT_SEPARATE=separate),
                                        capture_output=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(calls.read_text().splitlines(), ["1 build LeanifyAudited"])


class SelectionTests(unittest.TestCase):
    def test_release_stamps_do_not_force_the_whole_ledger(self):
        for ext, line in (("md", "Written by Leanify 1.2.3 for the article with pin xyz"),
                          ("json", ' "leanify": "1.2.3",'), ("tex", r"\leanifyversion{1.2.3}")):
            path = f"tests/GapA/article.leanify.{ext}"
            patch = (f"diff --git a/{path} b/{path}\nindex abc..def 100644\n--- a/{path}\n"
                     f"+++ b/{path}\n@@ -3 +3 @@\n-{line}\n+{line.replace('1.2.3', '1.2.4')}\n").encode()
            self.assertEqual(version_only_reports(patch, b"1.2.3", b"1.2.4"), {path})
            for changed in (patch + b"@@ -7 +7 @@\n-no\n+yes\n",
                            patch[:-1] + b" changed\n", patch.replace(b"1.2.4", b"2.0.0"),
                            patch.replace(b"index", b"old mode 100644\nnew mode 100755\nindex")):
                self.assertFalse(version_only_reports(changed, b"1.2.3", b"1.2.4"))

    def test_only_local_articles_narrow_scope(self):
        local, names = classify(["tests/GapA/article.tex", "tests/GapB/Proofs.lean"])
        self.assertTrue(local)
        self.assertTrue(selected("Graphs", local, names))
        self.assertTrue(selected("GapB", local, names))
        self.assertFalse(selected("GapC", local, names))

    def test_a_regenerated_ledger_is_left_to_the_sample(self):
        reports = {f"tests/Gap{i}/{f}" for i in range(60) for f in ("check.txt", "article.leanify.json")}
        paths = reports | {"Leanify/Doc.lean", "tests/Gap3/Proofs.lean", "tests/GapNew/article.tex"}
        local, changed = classify(paths)
        self.assertEqual(without_regenerated(local, changed, paths), {"Gap3", "GapNew"})
        few = {"Leanify/Doc.lean", "tests/Gap1/check.txt"}
        self.assertEqual(without_regenerated(*classify(few), few), {"Gap1"})
        # (without a shared change the readings are narrowed to these fixtures, so all stay)
        self.assertEqual(len(without_regenerated(*classify(reports), reports)), 60)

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
