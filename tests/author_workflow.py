"""Black-box checks on synthetic examples independent of the evaluation corpus."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def check(body, preamble="", vocab="core", *, may_fail=False):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "sample.tex"
        path.write_text("\\documentclass{article}\n" + preamble + "\n\\begin{document}\n"
                        + body + "\n\\end{document}\n", encoding="utf-8")
        run = subprocess.run([sys.argv[1], "check", str(path), "--vocab", vocab,
                              "--json", "--claims", "--prose"], capture_output=True)
        if may_fail and run.returncode and not run.stdout:
            assert run.stderr
            return None
        return json.loads(run.stdout)


def lemma(body):
    return r"\begin{lemma}" + body + r"\end{lemma}"


for condition in ("if $1=2$", "unless $v=3$", "for regular points"):
    data = check("We also set $c:=2$ " + condition + ".\n" + lemma("Then $c=2$."))
    assert not data["definitions"] and not data["claims"], condition

pair = check(lemma(r"Let $x$ be real. Then $x^2\ge0.$ Then $x^2+1>0$."))
assert len(pair["claims"]) == 2 and len(pair["sentences"]) == 3
assert pair["sentences"][1]["text"].endswith(".$")

display = lemma(r"""Let $x$ be real. Then
\begin{\formula}\label{positive}
x^2\ge 0
\end{\formula}.""")
for pre in (r"\def\formula{equation}", r"\newcommand{\formula}{align*}"):
    data = check(display, pre)
    assert len(data["claims"]) == 1 and not data["claims"][0]["after"], data
    assert data["sentences"][-1]["text"].endswith(r"\end{\formula}.")
    assert data["sentences"][-1]["endLine"] == 7

for pre in (r"\def\formula{align}\def\formula{equation}", r"\def\formula#1{equation}"):
    data = check(display, pre, may_fail=True)
    assert data is None or not data.get("claims"), data


def compare_attribute(vocab, owner, noun, attr, symbol):
    start = f"Let ${owner}$ be a {noun}"
    bound = f"${symbol}\\geq3$"
    conclusion = f" Then $3\\le {symbol}$."
    control = f"{start}. Let ${symbol}$ be the {attr} of ${owner}$. Suppose that {bound}."
    expected = None
    for binder, source in [(control, 2), (f"{start} of {attr} {bound}.", 0),
                           (f"{start} with {attr} {bound}.", 0),
                           (f"{start}, and let ${symbol}$ be its {attr}. Suppose that {bound}.", 1)]:
        report = check(lemma(binder + conclusion), vocab=vocab)
        claim, = report["claims"]
        assert not claim["after"] and claim["hypothesisSources"] == [source], report
        expected = expected or claim["reading"]
        assert expected == claim["reading"], binder


compare_attribute("core", "x", "real number", "absolute value", "b")
compare_attribute("graphs", "T", "tree", "maximum degree", r"\Delta")
for binder in ("Let $x,y$ be real numbers, and let $b$ be its absolute value.",
               "Let $x$ be a real number of maximum degree $b\\geq3$.",
               "Let $x$ be a real number of absolute value $b\\geq3$ unless $x=0$."):
    data = check(lemma(binder + " Then $3\\le b$."), vocab="graphs")
    assert not any(not c["after"] for c in data["claims"]), data


def run_tool(name, *args, ok=True):
    script = Path(__file__).resolve().parents[1] / "scripts" / ("leanify_" + name + ".py")
    run = subprocess.run([sys.executable, "-B", "-X", "utf8", script, "--leanify",
                          '"' + Path(sys.argv[1]).resolve().as_posix() + '"', *args],
                         capture_output=True)
    assert (run.returncode == 0) == ok, run.stderr
    if ok:
        return json.loads(run.stdout)


with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    article = root / "main.tex"
    old = "Let $x$ be real-valued number."
    original = "\\begin{document}\n" + lemma(old + "\nThen $x^2\\ge0$.") + "\n\\end{document}\n"
    article.write_text(original, encoding="utf-8")
    first = run_tool("first", article, "--json", "--try", old, "Let $x$ be a real number.")
    assert first["repair"].startswith("rechecked") and first["blockers"][0]["affected"]
    bad = run_tool("first", article, "--json", "--try", old, "Let $y$ be a real number.")
    assert bad["repair"].startswith("rejected")
    assert article.read_text(encoding="utf-8") == original
    plan, out = root / "plan.json", root / "scratch"
    plan.write_text(json.dumps([dict(source="main.tex", lines=[3, 3], claim=r"Then $x^2\ge0$.",
                                     assumptions=[dict(lines=[[2, 2]], text="Let $x$ be a real number.")])]))
    view = run_tool("scratch", plan)
    assert not out.exists() and view["steps"][0]["reading"]
    args = ("scratch", plan, "--confirm", view["confirmation"], "--out", out)
    article.write_text(original + "\n", encoding="utf-8")
    run_tool(*args, ok=False)
    assert not out.exists()
    article.write_text(original, encoding="utf-8")
    run_tool(*args)
    assert (out / "article.tex").read_text() == view["article"]
    assert article.read_text(encoding="utf-8") == original
