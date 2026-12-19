"""Identify the ledger articles directly affected by a pull request.

Only edits confined to existing standalone ledger fixtures can narrow the
reading suite. A shared change keeps all readings and the usual PR samples.
"""
import os
from pathlib import Path
import re
import subprocess
import sys


def classify(paths):
    changed = set()
    local = bool(paths)
    for path in paths:
        match = re.fullmatch(r"tests/(Gap[A-Za-z0-9_]+)/(.+)", path)
        if not match:
            local = False
            continue
        name, file = match.groups()
        changed.add(name)
        if file not in {"article.tex", "Compiled.lean", "Article.lean", "Proofs.lean",
                        "Certified.lean", "article.leanify.json", "article.leanify.md",
                        "article.leanify.tex", "check.txt", "check.args"}:
            local = False
    return local, changed


def selected(name, local, changed):
    return not local or not name.startswith("Gap") or name in changed


def reading_filter():
    path = os.environ.get("LEANIFY_PR_SCOPE")
    if not path:
        return lambda _: True
    mode, *names = Path(path).read_text(encoding="utf-8").splitlines()
    changed = set(names)
    return lambda directory: selected(directory.name, mode == "local", changed)


def main():
    diff = subprocess.check_output(["git", "diff", "--no-renames", "--name-only", "-z",
                                    sys.argv[1], "HEAD", "--"])
    local, changed = classify([os.fsdecode(p) for p in diff.split(b"\0") if p])
    print("local" if local else "shared")
    for name in sorted(changed):
        print(name)


if __name__ == "__main__":
    main()
