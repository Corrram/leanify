"""Preview local implications with explicit dependencies. Never modify the source."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from leanify_suggest import checker

HEADER = r"""\documentclass{article}
\usepackage{leanify}
\newtheorem{lemma}{Lemma}
\begin{document}
"""


def digest(data):
    return hashlib.sha256(data).hexdigest()


def excerpt(lines, span):
    first, last = span
    if not 1 <= first <= last <= len(lines):
        raise ValueError(f"invalid source lines {span}")
    return "\n".join(lines[first - 1:last])


def render(plan, root):
    """The selected text and the proposed reading are deliberately separate."""
    records = []
    tex = HEADER
    for step in plan:
        path = (root / step["source"]).resolve()
        raw = path.read_bytes()
        lines = raw.decode("utf-8").splitlines()
        deps = []
        assumptions = step["assumptions"]
        conditions = step.get("conditions", [])
        for dep in assumptions + conditions:
            if not dep["text"].strip() or not dep["lines"]:
                raise ValueError("each assumption needs text and at least one source range")
            deps.append(dict(text=dep["text"], lines=dep["lines"],
                             excerpts=[excerpt(lines, span) for span in dep["lines"]]))
        claim = step["claim"]
        if conditions:
            claim = "If " + " and ".join(d["text"] for d in conditions) + ", then " + claim
        body = " ".join([d["text"] for d in assumptions] + [claim])
        if re.search(r"\\(?:begin|end|input|include|usepackage|def|newcommand)\b|%", body):
            raise ValueError("use plain sentences with inline math")
        records.append(dict(source=str(path), sha256=digest(raw), lines=step["lines"],
                            selected=excerpt(lines, step["lines"]), assumptions=deps,
                            proposed=claim))
        tex += "\\begin{lemma}\n" + body + "\n\\end{lemma}\n"
    if not records:
        raise ValueError("no selected steps")
    return tex + "\\end{document}\n", records


def preview(cmd, cwd, tex, records):
    with tempfile.TemporaryDirectory() as work:
        article = Path(work) / "article.tex"
        article.write_bytes(tex.encode())
        args = cmd + ["check", str(article), "--vocab", "core", "--claims", "--defined", "--prose"]
        result = subprocess.run(args + ["--json"], cwd=cwd, capture_output=True, check=True)
        report = json.loads(result.stdout)
        output = subprocess.check_output(args, cwd=cwd).decode("utf-8").replace("\r\n", "\n")
        output = output.replace(str(article), "article.tex").replace(article.as_posix(), "article.tex")
    ss = report["sentences"]
    claims = report["claims"]
    if (report["definitions"] or report["skipped"] or report["inputs"]
            or any(s["outcome"] != "compiled" for s in ss)
            or any(f["severity"] == "warning" for f in report["findings"])
            or len(claims) != len(records)):
        raise ValueError("each step must be fully read with one claim and no definitions\n" + output)
    for i, (record, claim) in enumerate(zip(records, claims)):
        s = ss[claim["sentence"]]
        if (claim["role"] != "statement" or claim["after"] or claim["premises"] or claim["cites"]
                or s["line"] != 6 + 3*i or s["text"].strip() != record["proposed"].strip()):
            raise ValueError("keep the claim last, with all dependencies explicit and no citations")
        record["reading"] = claim["reading"]
    data = dict(scope="Local implications only. Parent results remain unchecked.",
                version=report["leanify"], steps=records, article=tex, obligations=output)
    key = digest(json.dumps(data, sort_keys=True, ensure_ascii=False).encode())
    return data, key


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan", type=Path)
    parser.add_argument("--leanify")
    parser.add_argument("--confirm")
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    path = args.plan.resolve()
    cmd, cwd = checker(path, args.leanify)
    try:
        tex, records = render(json.loads(path.read_text(encoding="utf-8")), path.parent)
        data, key = preview(cmd, cwd, tex, records)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as err:
        parser.error(str(err))
    data["confirmation"] = key
    text = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    print(text)
    if args.confirm is None and args.out is None:
        return
    if args.confirm != key or not args.out:
        parser.error("review this preview and supply its confirmation and a new output directory")
    args.out.mkdir(exist_ok=False)
    (args.out / "article.tex").write_bytes(tex.encode())
    (args.out / "review.json").write_bytes(text.encode())


if __name__ == "__main__":
    main()
