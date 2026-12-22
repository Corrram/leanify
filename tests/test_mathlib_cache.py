"""Regression tests for the CI Mathlib cache startup failure."""
import contextlib
import io
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from scripts.mathlib_cache import fetch


class CacheTests(unittest.TestCase):
    failure = "could not execute external process '/work/.lake/packages/mathlib/.lake/build/bin/cache'"

    def simulate(self, status, message, results=()):
        with patch("subprocess.Popen") as start, patch("subprocess.run") as run, \
                patch.object(Path, "iterdir", return_value=[]), contextlib.redirect_stdout(io.StringIO()):
            proc = start.return_value.__enter__.return_value
            proc.wait.return_value = status
            proc.stdout = [message]
            run.side_effect = [SimpleNamespace(returncode=rc) for rc in results]
            code = fetch()
            self.assertEqual(start.call_args.args[0], ["lake", "exe", "cache", "get"])
            return code, [call.args[0] for call in run.call_args_list]

    def test_only_cache_launch_errors_trigger_fallback(self):
        for status, message in [(0, ""), (1, "download failed"), (255, "network error"),
                                (255, "could not execute external process '/bin/git'")]:
            self.assertEqual(self.simulate(status, message), (status, []))

    def test_fallback_uses_pinned_client_and_preserves_errors(self):
        build = ["lake", "build", "Cache.Main"]
        get = ["lean", "--run", str(Path(".lake/packages/mathlib/Cache/Main.lean")), "get"]
        self.assertEqual(self.simulate(255, self.failure, [2]), (2, [build]))
        for code in (0, 3):
            self.assertEqual(self.simulate(255, self.failure, [0, code]), (code, [build, get]))
