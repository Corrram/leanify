"""Many small articles through `leanify check-batch`, side by side."""

import concurrent.futures
import json
import os
import re
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CHECKER = os.path.join(ROOT, ".lake", "build", "bin", "leanify" + (".exe" if os.name == "nt" else ""))
TIMEOUT = 1800  # seconds for the articles of one process
HEAD = (
    "\\documentclass{article}\n\\usepackage{amsmath,amssymb,amsthm}\n\\newtheorem{theorem}{Theorem}\n"
    "\\newtheorem{definition}{Definition}\n\\newtheorem{lemma}{Lemma}\n\\begin{document}\n"
)
PLACE = {"sentence", "file", "line", "column", "lean"}


def article(text):
    """An article whose only theorem is `text`; a text with environments of its own is the body of the article. A first line `%vocab FIELDS`
    names its fields."""
    head = HEAD
    if m := re.match(r"%vocab (\S+)\n", text):
        head = HEAD.replace("\\begin{document}", "\\usepackage[vocab={" + m.group(1) + "}]{leanify}\n\\begin{document}")
        text = text[m.end() :]
    body = text if "\\begin{" in text else "\\begin{theorem}\n" + text + "\n\\end{theorem}"
    return head + body + "\n\\end{document}\n"


def digest(output):
    """What a test needs of a report: is every sentence read, the readings, the reasons for what is not read, and the passages that no claim
    says (`passed`). `broken`: why there is no report that can be used."""
    try:
        report = json.loads(output)
        unread = [s for s in report["sentences"] if s["outcome"] != "compiled"]
        return {
            "read": bool(report["sentences"]) and not unread,
            "claims": [c["reading"] for c in report["claims"]],
            "definitions": [{k: v for k, v in d.items() if k not in PLACE} for d in report.get("definitions", [])],
            "why": [(s["text"], (s.get("message", "") + " " + s.get("reason", "")).strip() or "not read") for s in unread],
            "passed": [p for s in report["sentences"] for p in s.get("passedOver", [])],
            "broken": "",
        }
    except (ValueError, KeyError, TypeError):
        return no_report("this is no report: " + output[:300])


def no_report(why):
    return {"read": False, "claims": [], "definitions": [], "why": [("", why)], "passed": [], "broken": why}


def records(lines):
    """The outputs of the records of `check-batch`, by the names of the files."""
    found = {}
    for line in lines:
        try:
            record = json.loads(line)
            found[record["file"]] = record["output"]
        except (ValueError, KeyError, TypeError):
            continue  # (a line that is no record: the article that it belongs to has none)
    return found


def run(checker, texts, vocab=None, jobs=None, size=40):
    """The digest of the report about each text. Without `vocab` each article is read with the default fields."""
    checker = os.path.abspath(checker)
    out = [None] * len(texts)
    command = [
        checker,
        "check-batch",
        *(["--vocab", vocab] if vocab else []),
        "--claims",
        "--prose",
        "--defined",
        "--json",
    ]

    def some(ks):
        with tempfile.TemporaryDirectory(prefix="wordings-") as folder:
            for k in ks:
                with open(os.path.join(folder, f"{k}.tex"), "w", encoding="utf-8", newline="\n") as f:
                    f.write(article(texts[k]))
            while ks:
                names = "".join(f"{k}.tex\n" for k in ks)
                try:
                    p = subprocess.run(command, input=names.encode(), capture_output=True, cwd=folder, timeout=TIMEOUT)
                    lines, error = p.stdout.splitlines(), p.stderr.decode("utf-8", "replace")[-300:] or f"exit code {p.returncode}"
                except subprocess.TimeoutExpired as stopped:
                    lines, error = (stopped.stdout or b"").splitlines(), f"stopped after {TIMEOUT} s"
                found = records(lines)
                for k in ks:
                    if f"{k}.tex" in found:
                        out[k] = digest(found[f"{k}.tex"])
                # the checker stopped at an article: this one has no report, the others are read again
                ks = [k for k in ks if f"{k}.tex" not in found]
                if ks:
                    out[ks[0]] = no_report("the checker gave no report: " + error)
                    ks = ks[1:]

    with concurrent.futures.ThreadPoolExecutor(jobs or min(os.cpu_count() or 4, 26)) as pool:
        list(pool.map(some, [list(range(i, min(i + size, len(texts)))) for i in range(0, len(texts), size)]))
    return out
