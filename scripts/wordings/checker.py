"""Many small articles through `leanify check-batch`, side by side."""

import concurrent.futures
import json
import os
import re
import subprocess
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CHECKER = os.path.join(ROOT, ".lake", "build", "bin", "leanify" + (".exe" if os.name == "nt" else ""))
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
    """What a test needs of a report: is every sentence read, the readings, and the reasons for what is not read."""
    try:
        report = json.loads(output)
    except ValueError:
        return {"read": False, "claims": [], "definitions": [], "why": [("", output[-300:])]}
    unread = [s for s in report["sentences"] if s["outcome"] != "compiled"]
    return {
        "read": bool(report["sentences"]) and not unread,
        "claims": [c["reading"] for c in report["claims"]],
        "definitions": [{k: v for k, v in d.items() if k not in PLACE} for d in report.get("definitions", [])],
        "why": [(s["text"], (s.get("message", "") + " " + s.get("reason", "")).strip() or "not read") for s in unread],
    }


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
                p = subprocess.run(command, input=names.encode(), capture_output=True, cwd=folder)
                records = p.stdout.splitlines()
                for k, record in zip(ks, records):
                    out[k] = digest(json.loads(record)["output"])
                if len(records) >= len(ks):
                    return
                # the checker stopped at an article: this one has no report, the others are read again
                error = p.stderr.decode("utf-8", "replace")[-300:]
                out[ks[len(records)]] = {
                    "read": False,
                    "claims": [],
                    "definitions": [],
                    "why": [("", "no report " + error)],
                }
                ks = ks[len(records) + 1 :]

    with concurrent.futures.ThreadPoolExecutor(jobs or min(os.cpu_count() or 4, 26)) as pool:
        list(pool.map(some, [list(range(i, min(i + size, len(texts)))) for i in range(0, len(texts), size)]))
    return out
