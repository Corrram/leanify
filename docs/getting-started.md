# Tutorial: one note, from a draft to a certificate

Follow three stages by hand. [Compile the draft](#compile-the-draft), [clarify the statements](#clarify-the-statements), then [verify and share](#verify-and-share). The draft,
[`examples/Demo/draft.tex`](../examples/Demo/draft.tex), has four mistakes of the kind
that reach referees, and each is caught at a different step:

| Mistake | Caught by |
| --- | --- |
| a typo in a proof | the check (step 3) |
| a statement written loosely | the check (step 3) |
| a definition that does not make sense everywhere it claims to | the build (step 5) |
| a theorem that is false as stated | its proof (step 6) |

The finished note is [`examples/Demo/article.tex`](../examples/Demo/article.tex). If you
only want the result for your own article, `leanify certify article.tex` does steps 1, 4
and 5 in one command: see the [quick start](quickstart.md).

## Compile the draft

### 1. Set up a project

Install Lean with [elan](https://github.com/leanprover/elan). Then create a
folder for the project with two files.

`lean-toolchain`:

```
leanprover/lean4:v4.34.0
```

`lakefile.toml`:

```toml
name = "mynote"

[[require]]
name = "leanify"
git = "https://github.com/Corrram/leanify.git"
rev = "main"   # or a tag (`v0.7.0`) or a commit, for a reproducible build
```

Then fetch Leanify and mathlib, with mathlib's compiled files:

```sh
lake update
```

The first `lake exe leanify` builds the checker (a few minutes, once).

### 2. Write the article

Put the article in a folder named after it, here `Note/article.tex`. The folder
name becomes the Lean namespace. Load the usual packages and `leanify.sty`
(copy it from `.lake/packages/leanify/tex/` next to the article):

```latex
\usepackage{amsmath,amssymb,amsthm,mathtools}
\usepackage{leanify}
```

Write as you always do, in the style of [Writing for Leanify](writing.md): define every
symbol before you use it, with `\coloneqq`, give every quantifier, and cite what a proof
step uses. To follow along, copy `examples/Demo/draft.tex` to `Note/article.tex`. Its
introduction, the remarks between the results and its last section are prose, which
Leanify leaves as it is. Here are the two sections with the mathematics:

```latex
\section{Introduction}\label{sec:intro}

How short can the perimeter of a rectangle of area one be?
% … the question, the result and the plan of the note, in words

\section{An identity}\label{sec:identity}

We study the sum of a positive number and its reciprocal as a function of the number.
Define $f:\mathbb{R}\to\mathbb{R}$ by $f(x)\coloneqq x+\frac1x$.
The domain matters: the reciprocal is not defined at zero, and negative numbers behave differently, as Section~\ref{sec:means} explains.

To compare the sum with two, we bring their difference to a common denominator, where a perfect square appears in the numerator.

\begin{lemma}\label{lem:identity}
For every $x\in(0,\infty)$, $f(x)-2=\frac{(x-1)^2}{x}$.
\end{lemma}

\begin{proof}
Let $x\in(0,\infty)$.
Then $f(x)-2=x+\frac1x-2=\frac{x^2-2x+1}{x}=\frac{(x-1)^2}{x}$.
\end{proof}

The identity turns the bound into a question about the sign of a quotient.

\section{The bound and its minimum}\label{sec:bound}

A square is never negative, and dividing it by a positive number keeps it so.
Together with Lemma~\ref{lem:identity}, this proves the bound.

\begin{theorem}\label{thm:bound}
For every $x\in(0,\infty)$, $f(x)>2$.
\end{theorem}

\begin{proof}
Let $x\in(0,\infty)$.
Then $\frac{(x-1)^2}{x}\ge0$.
By Lemma~\ref{lem:identity}, $g(x)-2=\frac{(x-1)^2}{x}\ge0$.
\end{proof}

The bound cannot be improved, because the number one attains it.
Its reciprocal is itself, so the sum there is exactly two, and the theorem shows that no other number does better.

\begin{corollary}\label{cor:min}
The function $f$ attains its minimum on $(0,\infty)$ at $1$.
\end{corollary}

\begin{proof}
By Theorem~\ref{thm:bound}, $f(1)=2\le f(x)$ for every $x\in(0,\infty)$.
\end{proof}

In the language of the introduction, among all rectangles of area one the square has the least perimeter.

\section{Arithmetic and geometric means}\label{sec:means}
% … the result among the inequalities between means, with references
```

## Clarify the statements

### 3. Check while you write

```sh
lake exe leanify check Note/article.tex
```

The check runs in about a second and certifies nothing. It reads the article
the way the certificate will:

```
Note/article.tex:70:1: warning: g is not defined: sentence not checked
Note/article.tex:77:1: warning: Corollary cor:min is not checked: Leanify cannot read its statement; a form reads it up to "The function $…$", and none reads it with "attains its minimum on" after that (docs/writing.md lists the forms that are read)
Note/article.tex: 1 definitions, 5 claims
  text: 1 compiled, 0 failed, 41 prose (of 42)
  results: 2 compiled, 0 failed, 1 prose (of 3)
  proofs: 5 compiled, 1 failed, 0 prose (of 6)
  all: 8 compiled, 1 failed, 42 prose (of 51)
  complete proofs: 2 of 3 (a result is derived from a proof that is read completely)
Note/article.tex: 1 of the 5 claims follows a sentence of its result or proof that is not read: its reading may lack a hypothesis, or keep one that has ended (--claims names it)
```

The check takes about a second and certifies nothing. It reads the article the way the
certificate will, and here it has two findings:

* **Line 70** uses `g`, which nothing defines. It is a typo for `f`.
* **Line 77** is the whole statement of the corollary, and the grammar has no
  reading of "attains its minimum on … at …". Unread, the corollary would assert
  nothing checked. Say it as an inequality:
  `For every $x\in(0,\infty)$, $f(1)\le f(x)$.`


The 41 prose sentences are the explanations around the results. They assert nothing that
Lean is asked to check, so the check only counts them. A sentence inside a result is
different: without a reading, part of the statement is unchecked, which is why line 77 is
a warning. A result is derived from its printed proof only if every sentence of the proof
is read, and the proof with the typo is not: hence `complete proofs: 2 of 3`.

With both fixed, `--claims` prints the reading of every claim. These readings are what
Lean will prove, so read them:

```
lake exe leanify check Note/article.tex --claims
Note/article.tex:42:1: info: defines f (f)
Note/article.tex:48:1: info: claim 0: \forall x\in \mathbb{R}\text{ with }0<x,\ f(x)-2=\frac{{(x-1)}^{2}}{x}
Note/article.tex:53:1: info: claim 1: \begin{array}{l}\forall x\in \mathbb{R}\text{ with }0<x,\\\quad f(x)-2=x+\frac{1}{x}-2\land\\\quad x+\frac{1}{x}-2=\frac{{x}^{2}-2\,x+1}{x}\land\\\quad \frac{{x}^{2}-2\,x+1}{x}=\frac{{(x-1)}^{2}}{x}\end{array}
Note/article.tex:64:1: info: claim 2: \forall x\in \mathbb{R}\text{ with }0<x,\ 2<f(x)
Note/article.tex:69:1: info: claim 3: \forall x\in \mathbb{R}\text{ with }0<x,\ 0\le \frac{{(x-1)}^{2}}{x}
Note/article.tex:70:1: info: claim 4: \forall x\in \mathbb{R}\text{ with }0<x,\ f(x)-2=\frac{{(x-1)}^{2}}{x}\land 0\le \frac{{(x-1)}^{2}}{x}
Note/article.tex:77:1: info: claim 5: \forall x\in \mathbb{R}\text{ with }0<x,\ f(1)\le f(x)
Note/article.tex:81:1: info: claim 6: \forall x\in \mathbb{R}\text{ with }0<x,\ f(1)=2\land 2\le f(x)
```

Every sentence of the results and proofs now has a reading.
[`leanify check`](reference.md#leanify-check) has the other options, and
[`leanify_suggest.py`](reports.md#leanify_suggestpy) lets a model propose a rewrite of a
sentence without a reading.

## Verify and share

### 4. Generate the Lean files

```sh
lake exe leanify init Note/article.tex
```

```
wrote Note/Compiled.lean
wrote Note/Article.lean
wrote Note/Proofs.lean
wrote Note/Certified.lean

1 definitions and 7 claims.
Added the library Note to /home/you/mynote/lakefile.toml. Build the certificate with `lake build Note.Certified`.
```

Of the four files, you only ever edit `Proofs.lean`:

| File | What it does |
| --- | --- |
| `Compiled.lean` | `article.tex` compiled to a Lean document, pinned by the hash of its contents. |
| `Article.lean` | Every definition and claim as ordinary Lean: `f`, `claimK`, `meaningfulK` (every term of claim `K` is defined) and `obligationK` (its premises imply it). |
| `Proofs.lean` | Your proofs. `init` writes a stub for each. |
| `Certified.lean` | The certificate. It also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`, the report to read. |

Each stub states the claim, where it comes from and what it rests on:

```lean
/-- Claim 2, statement (theorem at line 64; premises: claim 3, claim 4, claim 0):
`\forall x\in \mathbb{R}\text{ with }0<x,\ 2<f(x)` -/
theorem proof2 : obligation2 := by
  intro_premises
  refine ⟨by unfold meaningful2; definedness [], ?_⟩
  sorry
```

The theorem rests on the two steps of its proof (claims 3 and 4) and on the lemma that
the second step cites (claim 0). `intro_premises` makes them hypotheses `c3`, `c4` and
`c0`.

A claim with hypotheses has a second stub: that its hypotheses can hold together, so that
the claim is not true for an empty reason.

```lean
/-- The hypotheses of claim 0 can hold together:
`\exists x\in \mathbb{R},\ 0<x` -/
theorem satisfied0 : satisfiable0 := by
  unfold satisfiable0
  sorry
```

Here one positive number is enough: `leanify_values 1` in place of the two lines gives
the value `1` to `x` and proves `0<1`.

### 5. Build: the definitions must make sense

```sh
lake build Note.Certified
```

```
error: Note/Proofs.lean:23:35: unsolved goals
x✝ : ℝ
a✝ : x✝ = 0
⊢ False
```

Line 23 is the well-definedness of `f`. The draft defines `f` on all of
`\mathbb{R}`, so `\frac1x` has to make sense for every real `x`, including
`x = 0`, and Lean is asked to derive a contradiction from `x = 0`, which it
cannot. The article only ever uses `f` on positive numbers, so the definition
should say so:

```latex
Define $f:(0,\infty)\to\mathbb{R}$ by $f(x)\coloneqq x+\frac1x$.
```

After every edit of the article, update its pin and build again:

```sh
lake exe leanify prepare Note/article.tex --lean Note/Compiled.lean
lake build Note.Certified
```

```
info: Note/Certified.lean:12:0: claim 0 is not verified: its proof Note.Proofs.proof0 uses sorry
…
info: Note/Certified.lean:12:0: 7 claims: 0 derived in the text from their citations, 0 justified by companion proofs, 0 refuted, 7 unverified; 1 definitions well defined. Axioms: [propext, Classical.choice, Quot.sound]
```

The certificate is built, and it covers the definition only: a proof that
still uses `sorry` leaves its claim unverified. You can certify an article
while its proofs are being written.

### 6. Prove the claims

Replace each `sorry` by a proof. Most proof steps are routine, and
[`leanify_prove.py`](reports.md#leanify_provepy) proves those with standard tactics, and
the rest with a model if you give it one:

```sh
python .lake/packages/leanify/scripts/leanify_prove.py Note/article.tex
```

An obligation it cannot prove keeps its `sorry`. By hand, a proof step follows from what
it rests on:

```lean
theorem proof4 : obligation4 := by
  intro_premises
  exact ⟨by unfold meaningful4; definedness [], fun x hx => ⟨c0 x hx, c3 x hx⟩⟩
```

The certificate checks that a claim the text derives is proved from its premises, mathlib
and the article alone. A step that needs a lemma which its proof has not cited so far is
rejected, so cite it in the text.

The theorem resists:

```lean
theorem proof2 : obligation2 := by
  intro_premises
  refine ⟨by unfold meaningful2; definedness [], fun x hx => ?_⟩
  obtain ⟨h, h'⟩ := c4 x hx
  linarith
```

```
error: Note/Proofs.lean:49:2: linarith failed to find a contradiction
…
h : f x - 2 = (x - 1) ^ 2 / x
h' : 0 ≤ (x - 1) ^ 2 / x
a✝ : f x ≤ 2
⊢ False
```

The proof gives `f(x) - 2 ≥ 0`, and the theorem claims `f(x) > 2`. At `x = 1` the two
sides are equal, so the theorem is false as stated. Record that in Lean, with the value
at which it fails (`leanify_prove.py` finds such a value by itself):

```lean
theorem refute2 : meaningful2 ∧ ¬ claim2 := by
  -- false as it is read: at x = 1
  leanify_counter 1
```

```
info: Note/Certified.lean:12:0: claim 2 is false: Note.refuted2
info: Note/Certified.lean:12:0: claim 5 is not verified: it rests on claim 2, which is refuted
info: Note/Certified.lean:12:0: claim 6 is not verified: it rests on claim 2, which is refuted
info: Note/Certified.lean:12:0: 7 claims: 4 derived in the text from their citations, 0 justified by companion proofs, 1 refuted, 2 unverified; 1 definitions well defined. …
```

The corollary and its proof rest on the false theorem, so they are not verified either,
even though their own proofs are correct. The diagnostics show it at the lines of the
article:

```
python .lake/packages/leanify/scripts/leanify_diagnostics.py Note/article.leanify.json
Note/article.tex:64:1: error: statement (claim 2) is false as stated: refuted by Note.Proofs.refute2
Note/article.tex:77:1: warning: statement (claim 5) compiled but not verified: it rests on claim 2, which is refuted
Note/article.tex:81:1: warning: proof step (claim 6) compiled but not verified: it rests on claim 2, which is refuted
```

The web reader shows the same: the [live demo](demo.md) has the reader of this draft.

### 7. Fix the statement

The theorem should say `$f(x)\ge2$`. After the edit, `prepare` and the
original proof of the theorem (with `refute2` removed):

```
info: Note/Certified.lean:12:0: 7 claims: 7 derived in the text from their citations, 0 justified by companion proofs, 0 refuted, 0 unverified; 1 definitions well defined. Axioms: [propext, Classical.choice, Quot.sound]
```

Every claim of the note is now derived in the text: each sentence of every proof
follows from what it cites, and each result from its proof.
[`examples/Demo/Proofs.lean`](../examples/Demo/Proofs.lean) has all the proofs.

### 8. Read and share the result

* **The PDF.** Without an option, the typeset article is unchanged, which is what you
  submit. `\usepackage[status]{leanify}` puts the status of every labelled result in the
  margin, and `\leanifyreadings`, in an appendix, prints the formal reading of every
  definition and statement. Compiled with shell escape, the package runs the check of
  step 3 at every compile and reports its findings as LaTeX warnings
  ([`leanify.sty`](latex.md#the-pdf-leanifysty)).
* **The web reader.** `lake exe leanify reader Note/article.tex` writes
  `Note/article-reader/index.html`: the article with a marker at every sentence, and for
  each one its formal reading, Lean statement, premises and justification. It needs
  Node.js ([the options](web-reader.md#the-web-reader)). The [live demo](demo.md) has the
  reader of the finished note.
* **The diagnostics.** `leanify_diagnostics.py … --verified` exits with an error unless
  every compiled claim is verified, so it can gate CI.

### 9. Check in CI

```yaml
name: Leanify
on: [push, pull_request]
jobs:
  certify:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: leanprover/lean-action@v1
        with:
          build: 'false'
          use-mathlib-cache: 'true'
      - run: lake build Note.Certified
      - run: python .lake/packages/leanify/scripts/leanify_diagnostics.py Note/article.leanify.json --verified
```

The build fails if the article changed without `prepare`, or if a proof breaks. It names the
definitions that are assumed to be well defined, as they have no proof of it. The last step fails if
a claim is not verified or is refuted.

## What a certificate guarantees

When `lake build` accepts the certificate of an article,

* every symbol is defined in the article before it is used, and every compiled
  sentence has exactly one reading, which you can read (`--claims`, the web
  reader),
* the Lean statements are the readings of the very text in `article.tex` (its
  contents are pinned by a hash),
* every definition is well defined (no division by zero, no argument outside its domain), or
  the build names it as [assumed to be](certificates.md#definitions-that-are-assumed-to-be-well-defined),
* every verified claim is proved in Lean, using only the standard axioms,
* every claim the text derives (a proof step, or a result whose proof
  compiled) is proved from exactly what it rests on: the results it cites and
  the earlier steps of its proof, plus general mathematics from mathlib.

The report adds two things that a proof alone does not show: for a claim
with hypotheses, whether they are shown to hold together (a statement about
every `x` with `0<x<0` is true and says nothing, and so is a step of a proof
under a case that cannot occur), and for a step of a proof,
whether one fixed tactic closes it or it needed a longer Lean argument that the
article does not print. A result with neither reservation is marked *derived*
([What a verified claim does not say](certificates.md#what-a-verified-claim-does-not-say)).

The compiler that turns the article into Lean statements is run by Lean's
evaluator, in about a second. `lake exe leanify audit Note/article.tex` has the
kernel evaluate it as well, so that nothing but the kernel, mathlib and the
grammar is trusted: run it before you submit
([What is trusted, and the audit](pipeline.md#what-is-trusted-and-the-audit)).

It does not check sentences the grammar does not read. Those are prose and are
reported: a sentence of a theorem without a reading is a warning, because that
part of the statement is not checked. Words the article does not define (a
*probability measure*, the *Lebesgue measure*) mean what the vocabulary says
([Vocabularies and models](vocabularies.md)). The readings themselves are
fixed by the grammar, so read them once to make sure they say what you mean.

## When something does not work

[Troubleshooting](troubleshooting.md) lists the messages of the check and of the build,
each with what to do. [From the `.tex` file to the certificate](pipeline.md) says what
each stage does and what is trusted.
