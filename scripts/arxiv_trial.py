"""Replay the six-paper field trial in docs/arxiv-field-trial.md.

Run from the repository root. Supply a directory of ID/main-file pairs.
The script checks file hashes before invoking Leanify. It never runs TeX.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


# SHA-256 of each original main file before newline normalization.
PAPERS = {
    "2505.01349": ("Caputo_AlgebraicProofBrauerFormula.tex",
                   "78acb2f7bfd4eaff020b3385d0bebc8193a36967883267f24c898d5da5f40fb7",
                   [(r"an $\rcring$-module.", r"a module over $\rcring$.", 1)]),
    "2505.01739": ("document.tex",
                   "4834f2d50ceb0c0b3027eb9373adb3fbce4d7ad90a37ae5432939b8d34fd1aee",
                   [(r"Let $F$ be a distribution function with $\essinf F=0$.",
                     r"Let $F$ be a distribution function. Suppose that $\essinf F=0$.", 1)]),
    "2505.02150": ("DPC_BCUBE.tex",
                   "9a96f8480572533803e7e725cc6b46d826d5b4cb130d8404d8d5c08a915d9973",
                   [(r"the complete graph with n nodes.", r"the complete graph on $n$ vertices.", 1)]),
    "2505.02768": ("main.tex",
                   "f1f694f63ada155ad42e4b96566e254f91cbfafe20446805a877bc00b2ad92ac",
                   [(r"Let $T$ be a tree of maximum degree $\Delta\geq 3$.",
                     r"Let $T$ be a tree. Let $\Delta$ be the maximum degree of $T$. Suppose that $\Delta\geq 3$.", 1)]),
    "2505.04213": ("paper.tex",
                   "fada613a5719efb39dcb9726069e50be144f7cd68505a0b0c0686b75aaa864bc",
                   [(r"in $\Fqt.$ Let $S$", r"in $\Fqt$. Let $S$", 1)]),
    "2505.04801": ("RWZ2_2025_05_08.tex",
                   "ab8cbdd13f002aee86420a748948e632a7c66b0f692d06d494245f9d70447c51",
                   [(r"\begin{\eq}", r"\begin{equation}", 21), (r"\end{\eq}", r"\end{equation}", 21)]),
}


def check(exe, path):
    run = subprocess.run([exe, "check", str(path), "--json", "--claims", "--prose"],
                         stdout=subprocess.PIPE, timeout=300)
    if run.returncode not in (0, 1):
        run.check_returncode()
    report = json.loads(run.stdout)
    coverage = report["coverage"]
    results = coverage["results"]
    return (sum(x["severity"] == "warning" for x in report["findings"]),
            results["compiled"], results["failed"], results["prose"],
            len(report["definitions"]), len(report["claims"]),
            coverage["proofsComplete"], coverage["proofsTotal"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path)
    parser.add_argument("--checker", default=".lake/build/bin/leanify" + (".exe" if os.name == "nt" else ""))
    args = parser.parse_args()
    subprocess.run([args.checker, "--version"], check=True)
    print("article pass warnings compiled failed prose definitions claims complete_proofs proofs")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "article.tex"
        for ident, (name, digest, edits) in PAPERS.items():
            raw = (args.sources / ident / name).read_bytes()
            if hashlib.sha256(raw).hexdigest() != digest:
                raise ValueError(f"{ident} differs from the original sample")
            original = raw.decode("utf-8").replace("\r\n", "\n")
            package = original.replace(r"\begin{document}", "\\usepackage{leanify}\n\\begin{document}", 1)
            edited = package
            for before, after, count in edits:
                if edited.count(before) < count:
                    raise ValueError(f"{ident} missing edit site")
                edited = edited.replace(before, after, count)
            for label, text in [("raw", original), ("package", package), ("edited", edited)]:
                path.write_bytes(raw if label == "raw" else text.encode("utf-8"))
                print(ident, label, *check(args.checker, path), flush=True)


if __name__ == "__main__":
    main()
