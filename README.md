# Leanify

**[Documentation, tutorial and live demo](https://corrram.github.io/leanify/)**

**Leanify verifies the paper itself.** It reads the LaTeX source of a mathematical
article, sentence by sentence, as Lean statements, and Lean's kernel checks them and
their proofs. What is verified is the text a referee reads, not a formalization that
someone wrote beside it.

A formalization today is a second document: the theorems are stated again by hand in
Lean, and a reader has to trust that the Lean statement says what the paper says.
Leanify closes that gap.

* **The printed text fixes the meaning.** Every sentence that Leanify reads has exactly
  one reading, and you can look at it: `leanify check --claims` prints each claim as a
  formula, and the report has its Lean statement.
* **It never guesses.** A sentence with two readings, a symbol that is not defined, a
  condition that is missing: each is a LaTeX warning at its line, and nothing is asserted
  about that sentence.
* **Lean decides.** A proof is accepted by the kernel or it is not, a step may use only
  the steps before it and the results that its proof has cited so far, and a theorem that
  is false as stated is refuted.

The work is three steps, and the first two need no knowledge of Lean
([quick start](https://corrram.github.io/leanify/quickstart/)).

1. **Compile the article as it is**, with `\usepackage{leanify}`, and see which sentences
   are read.
2. **Remove the ambiguities** with small edits. The article stays ordinary mathematical
   English; notions that Leanify lacks can be defined in an appendix.
3. **Have the statements proved**, by you or by a model. The certificate comes with a
   report that says, result by result, what is verified and what is assumed.

The compilation of an article takes seconds, and `leanify audit` has the kernel check
the compiler's work on it too.

```latex
Define $f:(0,\infty)\to\mathbb{R}$ by $f(x)\coloneqq x+\frac1x$.
```

becomes the Lean definition `f := fun x => x + 1 / x`, with the obligation that
it is well defined, `∀ (x : ℝ), 0 < x → ¬x = 0`, and the theorem

```latex
\begin{theorem}\label{thm:bound}
For every $x\in(0,\infty)$, $f(x)\ge2$.
\end{theorem}
```

becomes `claim2 : ∀ (x : ℝ), 0 < x → 2 ≤ f x`, derived in Lean from exactly the
sentences of its proof and the lemma they cite.

## Exemplars

Three research articles are compiled in
[lean-verifications](https://github.com/Corrram/lean-verifications). All their claims
are certified, and all their definitions are shown to be well defined:

* *Kendall and Spearman bounds for Chatterjee's rank correlation under positive
  dependence*, `Papers/Rockel2026XiTau/Source`: 26 definitions and 43 claims.
* *Rank weighting and asymmetry in Blest's rank correlation*, the revised version of
  arXiv:2609.27634, `Papers/Rockel2026ExactBlest/Source`: 51 definitions and 71 claims.
  The steps in the proof of Corollary 3.3 are checked against what they cite.
* *The exact region determined by Spearman's rho and Gini's gamma*
  (arXiv:2609.19890), `Papers/AnsariRockelSteinmassl2026RhoGamma/Source`: 12
  definitions and 9 claims.

The other claims are proved through bridges to the formalization beside each article.
Each folder's README gives the coverage: which sentences are read, and which are prose.
The first and the third folder list every edit of the preprint in `article-edits.diff`.

## Use

[Getting started](docs/getting-started.md) takes a one-page note from a first
draft with four mistakes to a certificate, step by step:

```sh
lake exe leanify check Note/article.tex --claims   # undefined symbols, unread statements, the reading of every claim
lake exe leanify init Note/article.tex             # the Lean files, with a stub proof of every claim
lake build Note.Certified                            # the kernel checks the statements and your proofs
```

The project needs Leanify in its `lakefile.toml`:

```toml
[[require]]
name = "leanify"
git = "https://github.com/Corrram/leanify.git"
rev = "main"
```

Or start from the article alone: with the checker on the `PATH` (one command
installs it: `curl -fsSL https://corrram.github.io/leanify/install.sh | sh` on macOS
and Linux, `irm https://corrram.github.io/leanify/install.ps1 | iex` in PowerShell
on Windows),
`leanify certify article.tex` makes a Lean project for it, in the folder `lean`
next to the article, that requires the Leanify of the checker, writes the Lean
files, fetches mathlib and builds the certificate. Compiling the article with
`\usepackage{leanify}` and shell escape checks it and makes the same project.

`leanify init` writes four files next to the article, and adds the article's
library to `lakefile.toml`:

| File | Contents |
| --- | --- |
| `Compiled.lean` | `#leanify_article Note "article.tex" "fnv1a64:…"`: the article compiled to a Lean document, pinned by its hash (`leanify prepare` updates the pin after an edit; `leanify audit` has the kernel evaluate the compiler) |
| `Article.lean` | `#leanify_semantics`: every definition and claim as readable Lean (`claimK`, `meaningfulK`, `obligationK`) |
| `Proofs.lean` | your proofs `proofK : obligationK` and `definedI : wellDefinedI`, or `refuteK : meaningfulK ∧ ¬ claimK` for a claim that is false as stated, and `satisfiedK : satisfiableK`: the hypotheses of statement `K` can hold together |
| `Certified.lean` | `#leanify_certify`: the certificate `Note.certificate`, each verified claim `Note.verifiedK`, and the reports |

A proof that still uses `sorry` leaves its claim unverified, so an article can
be certified while its proofs are written. The certificate also reports what a
proof alone does not show: whether the hypotheses of every claim are shown to
hold together, and whether each step of a printed proof is closed by one fixed
tactic (`leanify_step`) or needed a longer Lean argument. A result is marked
*derived* only without either reservation. Two scripts take a command of yours
(a model, usually): `scripts/leanify_suggest.py` proposes rewrites of the
sentences Leanify cannot read, and keeps one only if the check then reads it;
`scripts/leanify_prove.py` proves the open obligations, and writes a proof only
if Lean accepts it. The check reads an article with the files it inputs
(`\input`, `\include`, the article's own `.sty` files). Articles about probability on the
unit square use `--vocab unitsquare` ([Vocabularies and models](docs/vocabularies.md)); other
subjects have fields of their own, grouped into a tree of bundles ([Libraries](docs/libraries.md)):
`vocab=math` loads every field except `types`, and seven realms load a branch of mathematics,
`analysis`, `algebra`, `topology`, `numerics`, `stochastic`, `discrete` and `numbertheory`.
An article that names no field is read with all of them (`vocab=core` is the core alone). An
article about copulas, couplings or the unit square gets `vocab=math`, where `[0,1]` is a type of
its own, and every other one `vocab=general`, where `[0,1]` is an interval like `[a,b]`.
`leanify fields article.tex` names the fields an article uses.

The same source gives the two readable outputs:

* the PDF, with `\usepackage{leanify}`, unchanged, or with
  `\usepackage[status]{leanify}` marking every result in the margin with its
  verification status (read from `article.leanify.tex`). Compiled with shell
  escape, the package also checks the article on every compile, with the
  findings as LaTeX warnings at their lines, and with `certify` it builds the
  certificate first. `\leanifyreadings` prints the formal reading of every
  definition and statement, so that a reader of the PDF sees what Lean was asked
  to prove;
* the web reader, `lake exe leanify reader article.tex`, which renders the
  article from its source with the status of every sentence and, for each
  claim, its formal reading, Lean statement, premises and justification, and
  writes beside it the Lean version of the article and a guide to checking the
  certificate oneself. Add `--original original.tex` to see edits and checker
  findings in the rendered paper, and `--reasons reasons.json` to include
  the editor's explanations. Before certification, use `--original original.tex --changes-only`
  to generate just the comparison in `article-reader/changes.html`.

The examples are short papers in the usual style, each certified by CI:

* [`examples/Demo`](examples/Demo), the note of the guide (`draft.tex` and the
  certified `article.tex`), and [`tests/Refuted`](tests/Refuted), the same note
  with its theorem refuted;
* [`examples/Means`](examples/Means), the harmonic, geometric and arithmetic
  mean of two numbers, with symbols defined inside a theorem, in a
  `where`-clause and in apposition. Five steps of its proofs use rules for
  square roots that the standard tactic does not know, so its results are
  marked *argued*, not *derived*;
* [`tests/Arguments`](tests/Arguments), proofs with assumptions, cases,
  contradictions and inductions, each step closed by the standard tactic;
* [`tests/TailDependence`](tests/TailDependence), two notions of positive
  dependence of copulas, with the field `unitsquare`; the independence copula shows
  that the hypotheses of its proofs can be met;
* [`examples/SemiCutting`](examples/SemiCutting), an arXiv article on graph theory by
  other authors (CC BY 4.0), with the 17 edits that let Leanify read its definitions and
  results, and a reason for each. Its results have Lean proofs of their own, so they are
  marked *checked*.

`bash scripts/ci.sh` runs every check of the repository, as CI does.

## Documentation

* [Getting started](docs/getting-started.md): set up a project, check an
  article while writing, prove its claims, read the certificate.
* [Writing for Leanify](docs/writing.md): the house style and the
  constructions of the grammar, with examples.
* [From the `.tex` file to the certificate](docs/pipeline.md): the stages,
  incremental compilation, definedness, the citation audit, the reports and
  the trust boundary.
* [Vocabularies and models](docs/vocabularies.md): where the meaning of words
  that the article does not define comes from.
* [Status and next constructions](docs/roadmap.md): what the exemplars cover
  and which constructions the remaining sentences need.

## Layout

| Path | Contents |
| --- | --- |
| `Leanify/Lex.lean`, `Segment.lean`, `Math.lean` | Lexing (macros, blocks), sentence segmentation, formulas |
| `Leanify/Grammar.lean`, `Elab.lean`, `Doc.lean` | Sentence constructions and their readings, compilation of an article (`compileArticle`) |
| `Leanify/Wording.lean`, `Natural.lean`, `Compose.lean`, `Marks.lean` | Other wordings of a sentence, turned into sentences that the grammar reads |
| `Leanify/Syntax.lean`, `Denote.lean` | The core language and its Lean denotation |
| `Leanify/Vocab.lean`, `Library/` | Vocabularies, `phrase!`, and the fields: each is data (phrases, types and the names of their Lean meanings) |
| `Leanify/Meta.lean`, `Readable.lean`, `Certify.lean` | The commands `#leanify_article`, `#leanify_semantics`, `#leanify_certify` |
| `Leanify/Check.lean`, `LeanifyCli.lean` | The command line `lake exe leanify`: `check` (the native checker, with the files the article inputs), `check-batch` (many articles in one process), `fields` (the fields of the vocabulary that an article needs), `certify` (from an article to its certificate), `audit` (the kernel evaluates the compiler), `init` (the Lean files of an article, and its project), `prepare` (the pin), `flatten` (the article and its inputs as one file), `tex` (what `leanify.sty` runs), `reader` (the web reader) |
| `examples/`, `tests/` | The example articles of the documentation, and the test articles (a refuted theorem, notions in the running text), certified in CI |
| `reader/` | The web reader: the article rendered from its source with the status of every sentence, its Lean version, and the guide to checking the certificate |
| `tex/leanify.sty` | The check on every compile (with shell escape), the certificate with `certify`, and margin marks with `status` |
| `docs/`, `mkdocs.yml` | The documentation site, https://corrram.github.io/leanify/ |
| `scripts/check_wordings.py`, `scripts/wordings/` | Generated sentences with a known meaning, the test of the grammar |
| `scripts/check_effects.py` | Conditions of an article that have no effect on its reading |
| `scripts/leanify_diagnostics.py` | Findings from the certificate report, for editors and CI |
| `scripts/leanify_suggest.py`, `scripts/leanify_prove.py` | A hook proposes rewrites of unread sentences, or proofs of open obligations; the checker and Lean decide. `leanify_prove.py` also finds values at which an open claim fails |
| `scripts/leanify_auto.py`, `scripts/leanify_hook.py`, `scripts/leanify_status.py` | From the article to its certificate in one command, with a model behind a ready hook; and where the article stands, in the words of its author |

## Build

For a quick check while editing, compare the readings of just the articles you
changed. The first command builds the checker. The second uses the existing
binary, so use it when only the article changed.

```sh
bash scripts/ci.sh focus tests/Graphs tests/GapCoveredGraphs1
python scripts/check_readings.py tests/Graphs
lake build Graphs   # also check the proofs of this article
```

The reading checks accept a directory, a source file or a saved reading such as
`examples/Demo/draft.check.txt`. They reuse the vocabulary when articles name
the same fields and options. Each article starts with fresh definitions.
Use `bash scripts/ci.sh quick` for all saved readings and changed certificates,
and `bash scripts/ci.sh` for the full suite including kernel audits.

To recheck several small ledger certificates together, run

```sh
python scripts/check_certificates.py tests/GapActionProducts tests/GapActionProjections
```

This command accepts standard generated certificates with up to eight standalone
claims proved by companion proofs. Lake builds each article and proof in its own
module. Up to eight final certification commands share a Lean process. The
command compares the JSON, Markdown and TeX reports with the saved files in
each test directory. It leaves them unchanged. Use `lake build NAME` to build
the individual certificate module or regenerate its reports.

To build the project from scratch, run

```sh
lake exe cache get
lake build
npm ci && npm test
```

The documentation site is `docs/` with `mkdocs.yml`:

```sh
npm run demos                          # the readers of the example articles, into docs/demo/
pip install -r requirements-docs.txt
mkdocs serve
```

`.github/workflows/pages.yml` publishes it from `main`.

Lean 4.34.0 with the mathlib revision in `lake-manifest.json`. The generic code
is licensed under Apache-2.0.
