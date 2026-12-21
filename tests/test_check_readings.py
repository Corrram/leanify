import json
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

from scripts.check_readings import batches, cases, reading_shard, run


class ReadingTests(unittest.TestCase):
    def test_shards_cover_every_comparison_once(self):
        for size in (0, 3, 10447):
            items = list(range(size))
            self.assertEqual(reading_shard(items, ""), items)
            parts = [reading_shard(items, f"{i}/6") for i in range(1, 7)]
            self.assertEqual(sorted(x for part in parts for x in part), items)
            self.assertLessEqual(max(map(len, parts)) - min(map(len, parts)), 1)
        for spec in ("0/6", "7/6", "1/0", "1", "x/y"):
            with self.assertRaises(ValueError):
                reading_shard([], spec)

    def test_paths(self):
        paths = [Path("examples/Demo/draft.tex"), Path("tests/Graphs")]
        self.assertEqual([tex for _, tex, _ in cases(paths)],
                         ["examples/Demo/draft.tex", "tests/Graphs/article.tex"])

    def test_group_only_matching_explicit_fields_and_options(self):
        opts = ("--vocab", "types")
        items = [(i, f"{i}.tex", args) for i, args in enumerate(
            [(), (), opts, opts, (*opts, "--defined"), ("--vocab", "graphs")])]
        self.assertEqual([len(group) for _, group in batches(items, 1)], [1, 1, 2, 1, 1])
        many = [(i, f"{i}.tex", opts) for i in range(500)]
        groups = list(batches(many, 3))
        self.assertTrue(all(len(group) <= 64 for _, group in groups))
        self.assertEqual(sorted(i for _, group in groups for i, _ in group), list(range(500)))

    @patch("scripts.check_readings.subprocess.run")
    def test_findings_and_protocol_errors(self, invoke):
        spec = (("--vocab", "types"), [(0, "a.tex"), (1, "b.tex")])
        def record(name, status):
            return json.dumps(dict(file=name, status=status, output="result\r\n")).encode() + b"\n"
        a, b = record("a.tex", 0), record("b.tex", 1)
        invoke.return_value = subprocess.CompletedProcess([], 0, a + b, b"")
        self.assertEqual(run(["leanify"], spec), [(0, "result\n"), (1, "result\n")])
        for data in (a, b + a, a + record("b.tex", 2)):
            invoke.return_value = subprocess.CompletedProcess([], 0, data, b"")
            with self.assertRaises(RuntimeError):
                run(["leanify"], spec)
