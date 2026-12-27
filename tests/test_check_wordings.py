import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_wordings
from wordings import checker, descriptions, readings, words


def report(outcome="compiled"):
    return json.dumps({"sentences": [{"outcome": outcome, "text": "Then $1=1$."}], "claims": [{"reading": "1=1"}]})


def record(name, output):
    return json.dumps({"file": name, "status": 0, "output": output}).encode() + b"\n"


class WordingTests(unittest.TestCase):
    def test_samples(self):
        self.assertEqual([check_wordings.sample(s)[0] for s in ("1", "25", "1/25", "3/25")], ["1", "25", "25", "3/25"])
        sentences = list(range(1000))
        parts = [sentences[check_wordings.sample(f"{k}/25")[1]] for k in range(1, 26)]
        self.assertEqual(sorted(x for part in parts for x in part), sentences)
        for spec in ("0", "7/6", "0/6", "x"):
            with self.assertRaises(ValueError):
                check_wordings.sample(spec)

    def test_a_report_that_is_none_is_broken(self):
        self.assertTrue(checker.digest(report())["read"])
        unread = checker.digest(report("prose"))
        self.assertEqual((unread["read"], unread["broken"]), (False, ""))
        for output in ("", "a trace\n" + report(), "[]", "{}"):
            digest = checker.digest(output)
            self.assertFalse(digest["read"])
            self.assertTrue(digest["broken"])

    @patch("wordings.checker.subprocess.run")
    def test_articles_after_one_without_a_report_are_read(self, invoke):
        def stops_at_the_second(command, input, **_):
            names = input.decode().split()
            read = names[: names.index("1.tex")] if "1.tex" in names else names
            return subprocess.CompletedProcess([], 1, b"a trace\n" + b"".join(record(n, report()) for n in read), b"stopped")

        invoke.side_effect = stops_at_the_second
        digests = checker.run("leanify", ["a", "b", "c"], jobs=1)
        self.assertEqual([d["read"] for d in digests], [True, False, True])
        self.assertIn("stopped", digests[1]["broken"])
        invoke.side_effect = subprocess.TimeoutExpired("leanify", 1, output=record("0.tex", report()))
        self.assertEqual([bool(d["broken"]) for d in checker.run("leanify", ["a", "b"], jobs=1)], [False, True])

    def test_a_set_behind_and_in_front_of_its_letters(self):
        number, sets = r"\forall y\in \mathbb{Z}\text{ with }0<y,\ ", r"\forall x\in \mathbb{R}\to \mathrm{Prop}\text{ with }"
        behind = number + sets + r"(\forall z\in \mathbb{R},\ x(z)\Leftrightarrow z\in \mathbb{Z}\land y<z),\ x(4)"
        front = sets + r"(\forall z\in \mathbb{R}\text{ with }x(z),\ z\in \mathbb{Z}),\ " + number
        front += r"(\forall z\in \mathbb{Z},\ x(z)\Leftrightarrow y<z)\Rightarrow x(4)"
        found = [descriptions.in_front([descriptions.parsed(text)], "S") for text in (behind, front, front.replace("y<z", "y<z+1"))]
        self.assertEqual(found[0], found[1])
        self.assertTrue(found[0][0])
        self.assertNotEqual(found[1], found[2])

    def test_words_without_an_effect(self):
        text = "Let $b$ be an integer, and let $c$ be a real number. Then every element $x$ of $A$ is positive and $c$ equals $3$."
        parts = words.TOKEN.findall(text)
        self.assertEqual([p for p in parts if words.once(text, p)], ["$b$", "$x$", "$A$"])
        claim = " Then every element $x$ of $A$ is positive and $c$ equals $3$."
        shorter = lambda text, word: list(words.shorter(text, words.TOKEN.findall(text).index(word)))
        self.assertEqual(shorter(text, "integer"), [claim.strip(), "Let $c$ be a real number." + claim])
        self.assertEqual(shorter(text, "real"), [claim.strip(), "Let $b$ be an integer." + claim])
        self.assertEqual(shorter(text, "positive"), ["Let $b$ be an integer, and let $c$ be a real number."])
        three = "Let $a$ be odd, let $b$ be even and let $c$ be a prime. For $n=1$, we have $c>a$."
        self.assertEqual(shorter(three, "prime")[1], "Let $a$ be odd, let $b$ be even. For $n=1$, we have $c>a$.")
        self.assertEqual(shorter("Let $x>0$. " + three, "odd")[1], "Let $x>0$. Let $b$ be even and let $c$ be a prime. For $n=1$, we have $c>a$.")
        self.assertEqual(shorter(three, "$n=1$")[1], "Let $a$ be odd, let $b$ be even and let $c$ be a prime. We have $c>a$.")

    def test_statements_that_are_always_true_are_skipped(self):
        less, always = r"\forall x\in \mathbb{R},\ x<1", r"\forall x\in \mathbb{R}\text{ with }0<x,\ 0<x\lor x<1"
        self.assertEqual(readings.compared([less], [less]), "right")
        self.assertEqual(readings.compared([less], [r"\forall x\in \mathbb{R},\ 1<x"]), "wrong")
        self.assertEqual(readings.compared([always], [r"\forall x\in \mathbb{R}\text{ with }0<x,\ 0<x\lor x<2"]), "skipped")

    def judge(self, digests, numbers, *options):
        """The status, the text and the recorded numbers of a run about a test `some` with these digests"""

        def test(read, part):
            for text, r in zip("abc"[part], read("abc"[part])):
                yield "right" if r["read"] else "unread", text, []

        with tempfile.TemporaryDirectory() as folder:
            counts, out = Path(folder, "counts.json"), io.StringIO()
            counts.write_text(json.dumps(numbers), encoding="utf-8")
            out.reconfigure = lambda **_: None
            with (
                patch.multiple(check_wordings, COUNTS=str(counts), TESTS=["some"], run=lambda *_: digests),
                patch.object(check_wordings.importlib, "import_module", lambda _: SimpleNamespace(test=test)),
                patch.object(sys, "argv", ["check_wordings.py", *options]),
                contextlib.redirect_stdout(out),
            ):
                return check_wordings.main(), out.getvalue(), json.loads(counts.read_text(encoding="utf-8"))

    def test_what_fails(self):
        right, unread, broken = checker.digest(report()), checker.digest(report("prose")), checker.no_report("no report")
        self.assertEqual(self.judge([right, right, unread], {"1": {"some": 2}})[0], 0)
        for digests, numbers, said in (
            ([right, unread, unread], {"1": {"some": 2}}, "only 1 sentences are right"),
            ([right, right, broken], {"1": {"some": 2}}, "2 right, 1 broken"),
            ([unread, unread, unread], {"1": {"some": 0}}, "no sentence is right"),
            ([right, right, right], {"25": {"some": 2}}, "has no number for some"),
        ):
            status, text, _ = self.judge(digests, numbers)
            self.assertEqual(status, 1)
            self.assertIn(said, text)

    def test_update_records_a_test_without_errors(self):
        right, broken = checker.digest(report()), checker.no_report("no report")
        self.assertEqual(self.judge([right], {}, "--update", "--sample", "2/3")[::2], (0, {"2/3": {"some": 1}}))
        self.assertEqual(self.judge([right, broken, right], {}, "--update")[::2], (1, {"1": {}}))


if __name__ == "__main__":
    unittest.main()
