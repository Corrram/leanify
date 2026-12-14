---
hide:
  - navigation
  - toc
---

<div class="pr-hero" markdown>

# Leanify

<p class="pr-tag">Mathematical articles in LaTeX, compiled and checked by Lean</p>

<p class="pr-lead">Add one line to your LaTeX article. Leanify reads its definitions, theorems and
proofs as Lean statements, tells you where a sentence is ambiguous, and has Lean's kernel
check the rest.</p>

[Quick start](quickstart.md){ .md-button .md-button--primary }
[See the live demo](demo.md){ .md-button }

You need a LaTeX installation. One command installs the checker, and Lean is fetched only
when you build a certificate.
{ .pr-note }

</div>

A formalization usually lives next to a paper: someone translates the theorems to Lean by
hand, and a reader has to trust that the Lean statement is the theorem of the paper.
Leanify removes the second text. No language model translates your statements either: a
fixed grammar computes the formal statement from the sentence of the article. The same
sentence always gives the same Lean statement, you can read it, and the paper you submit
is the thing that is checked.

## From a sentence to a theorem

<div class="pr-pair" markdown>
<div markdown>

The article

```latex
Define $f:(0,\infty)\to\mathbb{R}$ by
$f(x)\coloneqq x+\frac1x$.

\begin{theorem}\label{thm:bound}
For every $x\in(0,\infty)$, $f(x)\ge2$.
\end{theorem}
```

</div>
<div markdown>

compiles to

```lean
def f : ℝ → ℝ := fun x => x + 1 / x

-- f is defined on (0,∞), where 1/x makes sense
def wellDefined0 : Prop := ∀ (x : ℝ), 0 < x → ¬x = 0

def claim2 : Prop := ∀ (x : ℝ), 0 < x → 2 ≤ f x
```

</div>
</div>

The theorem's proof compiles sentence by sentence, so Lean derives `claim2` from
exactly the steps of that proof and the lemma they cite, and each step from what
it rests on.

A draft that said `$f(x)>2$` is refuted at `x = 1`. The `.tex` file typesets as before,
and with `\usepackage[status]{leanify}` the margin of the PDF says so:

![The PDF of the draft: Lemma 2.1 is marked derived, Theorem 3.1 false, Corollary 3.2 compiled](images/demo-pdf-refuted.png){ .pr-shot width="640" }

Your readers get the same on a web page of the article, with the formal reading, the Lean
statement and the premises of every sentence. [Open the reader of this note](demo.md).

## Three steps

<div class="grid cards" markdown>

-   :material-numeric-1-circle:{ .lg .middle } **Compile the article as it is**

    ---

    `\usepackage{leanify}`, and compile. Every sentence of a result that has no
    single reading, and every symbol that nothing defines, is a LaTeX warning at
    its line.

-   :material-numeric-2-circle:{ .lg .middle } **Remove the ambiguities**

    ---

    Small edits: a missing domain, a quantifier, a typo. The article stays
    ordinary mathematical English, and you can read what each theorem now says
    formally.

-   :material-numeric-3-circle:{ .lg .middle } **Have the statements proved**

    ---

    Leanify writes one Lean obligation per definition and claim. You, or a
    model, prove them. Lean accepts a proof or it does not, and a false theorem
    is refuted.

</div>

The first two steps need no knowledge of Lean, and they already find mistakes: the
[tutorial](getting-started.md) draft has four, of the kind that reach referees.

On the command line, the same steps are

```sh
leanify check article.tex --claims   # what Leanify reads, in a second
leanify certify article.tex          # the Lean project, the obligations, the certificate
```

## Or point your agent at your article

<div class="pr-prompt">
<code>Read https://corrram.github.io/leanify/agents/ and follow it to make my article fully verified with Leanify.</code>
<button type="button">Copy for your agent</button>
</div>

Paste this line into your AI agent, in the folder of your article. The agent finds its
main file; with several, write its name (`paper.tex`) in place of "my article".
{ .pr-note }

The agent takes the article through the three steps. The [protocol for agents](agents.md)
says what to run, when each step is done, and what an agent may not do: change the
mathematics, repair a false theorem without you, or assume anything silently. You get the
diff of every edit and the reading of every result.

## Research articles

Three research articles are compiled from their LaTeX sources in
[lean-verifications](https://github.com/Corrram/lean-verifications). Each has a reader
page, and every claim that Leanify reads in them is proved in Lean.

| Article | Read and proved | |
| --- | --- | --- |
| *Kendall and Spearman bounds for Chatterjee's rank correlation under positive dependence* | 26 definitions, 43 claims | [Reader](https://corrram.github.io/lean-verifications/leanify/xi-tau-bounds/) · [Source](https://github.com/Corrram/lean-verifications/tree/main/Papers/Rockel2026XiTau/Source) |
| *Rank weighting and asymmetry in Blest's rank correlation* ([arXiv:2609.27634](https://arxiv.org/abs/2609.27634)) | 51 definitions, 71 claims | [Reader](https://corrram.github.io/lean-verifications/leanify/exact-blest-regions/) · [Source](https://github.com/Corrram/lean-verifications/tree/main/Papers/Rockel2026ExactBlest/Source) |
| *The exact region determined by Spearman's rho and Gini's gamma* ([arXiv:2609.19890](https://arxiv.org/abs/2609.19890)) | 12 definitions, 9 claims | [Reader](https://corrram.github.io/lean-verifications/leanify/rho-gamma/) · [Source](https://github.com/Corrram/lean-verifications/tree/main/Papers/AnsariRockelSteinmassl2026RhoGamma/Source) |

[A research article, before and after](case-study.md) shows for the first of them what
changed in the text of the preprint, and what did not.

## Where to go next

The [quick start](quickstart.md) is the short way in. The [tutorial](getting-started.md)
takes a one-page note from a draft with four mistakes to a certificate, with the real
output of every step. Leanify knows the words of your subject with their meaning in
Mathlib: the [libraries](libraries.md) list them. What the grammar reads today, and what
comes next, is in [Status and roadmap](roadmap.md).
