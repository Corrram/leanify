"""Replay the six-paper field trial in docs/arxiv-field-trial.md.

Run from the repository root. Supply a directory of ID/main-file pairs.
The script checks file hashes before invoking Leanify. It never runs TeX.
"""
import argparse
import hashlib
import json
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


HOLDOUT = {
    "2505.01550": ("main.tex", "2acc591616fe6feab4b35b21506c961af4e56bc4a6276f8f369e0fa943e8b3eb"),
    "2505.02822": ("Arborarxiv.tex", "f43a65ebf17ceeffb98c3372a1f41a22a070d121f6f160e97088bcc3d6c1bad5"),
    "2505.02973": ("note.tex", "39a009713a1e32909b92a67160e82084102f1dc049d4e8591dd295659bf3cce0"),
    "2505.03006": ("paper.tex", "a1cdd7e4da722d3360a94cdc692ff6e3839999184dc2073cf953cebdcc6f3d31"),
    "2505.04149": ("paper.tex", "33c513f531aca1c41e4448e365346ea80592fd45e34e86c305e2921dfdbc8765"),
    "2505.04395": ("q-E2F2.tex", "a6ca603903d54b8cb3c7a283514052ea4035df720c49bc142d3d464c0681b665"),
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


def scratch_plan(root):
    """The two independent arithmetic experiments and the proposed correction."""
    def source(ident):
        name, digest, _ = PAPERS[ident]
        path = (root / ident / name).resolve()
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"{ident} differs from the original sample")
        return str(path)

    graph = source("2505.02768")
    network = source("2505.02150")
    step = dict(source=graph, lines=[808, 808], assumptions=[
        dict(text="Let $m,n,k$ be integers.", lines=[[690, 690], [805, 805]])],
        conditions=[dict(text=r"$m\le n$", lines=[[690, 690]]),
                    dict(text=r"$n\ge 3$", lines=[[808, 808]]),
                    dict(text=r"$n\le k\le 3$", lines=[[805, 808]])],
        claim=r"$m\le n=k=3$.")
    faults = dict(source=network, lines=[400, 400], assumptions=[
        dict(text=r"Let $k$ be an integer with $k\ge2$.", lines=[[400, 400]]),
        dict(text=r"Let $f$ be a nonnegative integer with $f\le 4^k-5$.",
             lines=[[258, 273], [396, 396], [400, 400]])])
    lhs = "Then $(4^k-3)(4-2)-f"
    rhs = r"(4^k-3)(4-2)-(4^k-5)=4^k-1\ge1$."
    return [step, dict(faults, claim=lhs + "=" + rhs), dict(faults, claim=lhs + r"\ge" + rhs)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path)
    parser.add_argument("--checker", default=".lake/build/bin/leanify" + (".exe" if os.name == "nt" else ""))
    parser.add_argument("--holdout", action="store_true", help="check the six frozen comparison sources unchanged")
    parser.add_argument("--scratch-plan", action="store_true", help="print the local step plan as JSON")
    parser.add_argument("--colorings", action="store_true", help="also try the four graph notation edits")
    args = parser.parse_args()
    if args.scratch_plan:
        print(json.dumps(scratch_plan(args.sources), indent=2))
        return
    subprocess.run([args.checker, "--version"], check=True)
    print("article pass warnings compiled failed prose definitions claims complete_proofs proofs")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "article.tex"
        if args.holdout:
            for ident, (name, digest) in HOLDOUT.items():
                raw = (args.sources / ident / name).read_bytes()
                if hashlib.sha256(raw).hexdigest() != digest:
                    raise ValueError(f"{ident} differs from the frozen holdout")
                path.write_bytes(raw)
                print(ident, "raw", *check(args.checker, path), flush=True)
            return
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
            passes = [("raw", original), ("package", package), ("edited", edited)]
            if args.colorings and ident == "2505.02768":
                clarified = package
                for symbol in (r"\clin", r"\ccen"):
                    clarified = clarified.replace(r"\DeclareMathOperator{" + symbol,
                                                  r"\newcommand{" + symbol, 1)
                marker = "From the definition we have the following inequality."
                conventions = (r"We write $\clin(G)$ for the linear chromatic number of a graph $G$." "\n"
                               r"We write $\ccen(G)$ for the centered chromatic number of a graph $G$." "\n")
                passes.append(("clarified", clarified.replace(marker, conventions + marker, 1)))
            for label, text in passes:
                path.write_bytes(raw if label == "raw" else text.encode("utf-8"))
                print(ident, label, *check(args.checker, path), flush=True)


if __name__ == "__main__":
    main()
