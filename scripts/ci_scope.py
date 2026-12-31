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


# What Leanify writes itself. A change of the compiler can rewrite these files in thousands of
# fixtures whose sources stay as they are.
GENERATED = {"article.leanify.json", "article.leanify.md", "article.leanify.tex", "check.txt"}
REGENERATED_LIMIT = 50


def without_regenerated(local, changed, paths):
    """Leave a ledger that was written again to the ordinary sample.

    With a shared change every saved reading is compared anyway, so fixtures without an edited
    source need no build and audit of their own when there are more than REGENERATED_LIMIT.
    """
    if local:
        return changed
    edited = {p.split("/")[1] for p in paths
              if p.startswith("tests/Gap") and p.split("/", 2)[-1] not in GENERATED}
    return changed if len(changed - edited) <= REGENERATED_LIMIT else changed & edited


def selected(name, local, changed):
    return not local or not name.startswith("Gap") or name in changed


def reading_filter():
    path = os.environ.get("LEANIFY_PR_SCOPE")
    if not path:
        return lambda _: True
    mode, *names = Path(path).read_text(encoding="utf-8").splitlines()
    changed = set(names)
    return lambda directory: selected(directory.name, mode == "local", changed)


def version_only_reports(patch, old, new):
    """Recognize only a single generated version substitution per existing report."""
    if old == new or not all(re.fullmatch(rb"\d+\.\d+\.\d+", v) for v in (old, new)):
        return set()
    prefixes = {b"json": b' "leanify": "', b"tex": b"\\leanifyversion{",
                b"md": b"Written by Leanify "}
    found = set()
    for block in re.split(rb"^diff --git ", patch, flags=re.M)[1:]:
        lines = block.split(b"\n")
        header = re.fullmatch(rb"a/(tests/Gap[A-Za-z0-9_]+/article\.leanify\.(json|tex|md)) b/\1", lines[0])
        if not header or len(lines) != 8 or lines[-1] or not lines[1].startswith(b"index "):
            continue
        path, ext = header.groups()
        if lines[2:4] != [b"--- a/" + path, b"+++ b/" + path]:
            continue
        if not re.match(rb"@@ -(\d+) \+\1 @@", lines[4]):
            continue
        prefix = prefixes[ext]
        suffix = {b"json": b'",', b"tex": b"}", b"md": b" for the article with pin "}[ext]
        if (lines[5].startswith(b"-" + prefix + old + suffix) and
                lines[6] == b"+" + prefix + new + lines[5][1 + len(prefix) + len(old):]):
            found.add(os.fsdecode(path))
    return found


def affected_paths(base, head="HEAD"):
    diff = subprocess.check_output(["git", "diff", "--no-renames", "--name-only", "-z",
                                    base, head, "--"])
    paths = {os.fsdecode(p) for p in diff.split(b"\0") if p}
    if {"Leanify/Check.lean", "lakefile.toml"} <= paths:
        versions = []
        for rev in (base, head):
            source = subprocess.run(["git", "show", rev + ":Leanify/Check.lean"],
                                    capture_output=True).stdout
            match = re.search(rb'^def version : String := "([^"]+)"$', source, re.M)
            if not match:
                return paths
            versions.append(match[1])
        if versions[0] != versions[1]:
            patch = subprocess.check_output([
                "git", "diff", "--no-renames", "--no-color", "--no-ext-diff", "--no-textconv",
                "--diff-filter=M", "-U0", base, head, "--", "tests/Gap*/article.leanify.*"])
            paths -= version_only_reports(patch, *versions)
    return paths


def main():
    paths = affected_paths(sys.argv[1])
    local, changed = classify(paths)
    changed = without_regenerated(local, changed, paths)
    print("local" if local else "shared")
    for name in sorted(changed):
        print(name)


if __name__ == "__main__":
    main()
