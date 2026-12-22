"""Refresh the shared website figures from a committed lean-verifications checkout."""
import json
from pathlib import Path
import subprocess
import sys

PAPERS = [
    ("Rockel2026XiTau", "Kendall and Spearman bounds for Chatterjee’s rank correlation", "xi-tau-bounds"),
    ("Rockel2026ExactBlest", "Rank weighting and asymmetry in Blest’s rank correlation", "exact-blest-regions"),
    ("AnsariRockelSteinmassl2026RhoGamma", "Spearman’s rho and Gini’s gamma", "rho-gamma"),
]


def snapshot(root):
    def git(*args):
        return subprocess.check_output(["git", "-C", root, *args])
    revision = git("rev-parse", "HEAD").decode().strip()
    papers = []
    for name, title, slug in PAPERS:
        file = f"Papers/{name}/Source/article.leanify.json"
        report = json.loads(git("show", f"{revision}:{file}"))
        papers.append(dict(title=title, slug=slug, report=file, definitions=len(report["definitions"]),
                           claims=len(report["claims"]), verified=len(report["verified"])))
    return dict(revision=revision, papers=papers)


if __name__ == "__main__":
    data = snapshot(sys.argv[1])
    Path(__file__).with_suffix(".json").write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n",
                                                 encoding="utf-8", newline="\n")
