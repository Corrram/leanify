# LaTeX package

[CLI commands](reference.md) · [Proofs and certificates](certificates.md) · [Reports and automation](reports.md) · [Web reader](web-reader.md) · [Editors and CI](editors.md)

## The PDF: `leanify.sty`

```latex
\usepackage{leanify}           % loads mathtools and amssymb; checks the article as it compiles
\usepackage[status]{leanify}   % and marks every labelled result in the margin
\usepackage[certify]{leanify}  % and builds the certificate first, so the marks are current
\leanifymodule{Note.Certified} % optional: the module that certifies the article
\leanifyreport                 % optional: a one-line summary, where it appears
\leanifyreadings               % optional: the formal reading of every definition and statement
```

`\leanifyreadings` prints what Lean was asked to prove: the reading of every
definition and of every statement, with its line, the version of Leanify, the
vocabulary and the conventions the grammar applies where the text states no
domain. Put it in an appendix: a reader of the PDF can then compare each
statement with its reading, without Lean. It prints from
`\jobname.leanify.tex`, like the margin marks.

A reading writes out what the statement quantifies over, in a few fixed forms
(`Leanify/Render.lean`; they change how a reading looks, never what Lean is asked
to prove):

* a hypothesis of a bound variable is part of its binder: `\forall x\in \mathcal{C},\ …`
  for `∀x, \mathcal{C}(x) ⇒ …` (a class with a symbol, also `\mathbb{Z}` and `\mathbb{N}`),
  `\forall x\in \mathbb{Z}\text{ with }0<x,\ …` for a class and more,
  `\forall x\in \mathbb{R}\text{ with }0<x,\ …` otherwise. A type of functions is left out where the hypothesis says which
  function the variable is: `\forall y\text{ with }y=\operatorname{coupling}(x),\ …`;
* an equality of functions at every point, `∀s, y(s)=f(s)`, is written `y=f`;
* a function on the whole of its type is written without the type, and one of
  several variables at once: `(z,s)\mapsto z\,s`. The arguments of a definition keep
  their types;
* a derivative is written with its point, `\tfrac{\mathrm{d}}{\mathrm{d}t}f(t)\big|_{t=x}`. One that is taken within a set
  has the condition of the set above the bar: `f'(0)` of a function on `[0,1]`, the derivative from the right, is
  `\tfrac{\mathrm{d}}{\mathrm{d}t}f(t)\big|_{t=0}^{0\le t\land t\le 1}`;
* `\iota x\in \mathbb{R}.\ P(x)` is the number `x` with `P(x)`, for a value that has no notation of its own;
* a conclusion that is a long conjunction of equations has one equation to a line,
  after the binders and hypotheses (`\begin{array}{l}`);
* `A\Rightarrow (B\Rightarrow C)` is written `A\land B\Rightarrow C`, since a row of arrows
  can also mean that `A` implies `B` and `B` implies `C`. Parentheses say how the rest is
  grouped: `A\lor (B\land C)`, `A\Leftrightarrow (B\Rightarrow C)`, `(\sum_{k=1}^{n}k)+1`;
* a notion of a type that its arguments do not show has the type as a subscript:
  `\dim_{K}(V)`, the dimension over the field `K`. A definition says after its value which
  structures it asks of its types: `(x\in G\mapsto …)\text{ with }\operatorname{Group}(G)`;
* one symbol stands for one thing: a notion of the vocabulary whose name is a symbol of
  the article has its Lean name, `\operatorname{Real.exp}`. Where the article defines
  `\mathbb{N}` itself, as the positive integers, the natural numbers with `0` are printed
  `\{0,1,2,\dots\}`; where it gives a word a meaning of its own, the usual notion is printed
  `\operatorname{core.continuous}`. Where two results define their own `m`, the first is
  printed `m` and the second `\operatorname{m1}`, the name of its Lean definition: the claims
  `0<m(x,y)` and `0<\operatorname{m1}(x,y)` are about different numbers. A bound variable has a
  letter that stands in no name of the statement and makes no other name of the article: where
  the article defines `x^*` and `s^2`, the conjugate `f^*` of a function is not printed with
  the letter `x`, nor a square with `s`. Where it defines `q` and `q^*` and later writes `f^*`
  for the conjugate of `f`, the conjugate of `q` is printed with the Lean name of this
  notation.

| Option | Effect |
| --- | --- |
| `status` | The margin of every labelled result shows *derived* (every sentence compiled and derived in the text, each step by the standard tactic, under hypotheses that are shown to hold together), *argued* (derived in the text, with a reservation: a step needs a longer Lean proof, or hypotheses are not shown to hold together), *checked* (every sentence compiled and verified), *partly checked*, *compiled* (not yet verified) or *false* (a claim is refuted), read from `\jobname.leanify.tex`. If the article is newer than that file, a warning says the marks may be out of date. |
| `check=false` | No quick check during the compile. |
| `certify` | Before the marks are read, the certificate is built, as by [`leanify certify`](reference.md#leanify-certify). The first time, when the article has no Lean files yet, `init` writes them. Implies `status`. |
| `vocab=unitsquare` | The vocabulary of the article, for `check` and `init`. |
| `notions={graph, finite graph}`, `quantities={degree}` | The nouns that the article uses without defining them, and the words that name numbers ([Writing for Leanify](writing.md#notions-that-the-article-does-not-define)). Leanify reads them from the source of the article. Nothing is printed where they are declared; `\leanifyreport` lists them, with the number of results quoted from the literature, and a quoted result has the margin mark *quoted*. |
| `lean=FILE` | The compiled Lean file of the article, by default `Compiled.lean` next to it, or `NAME/Compiled.lean` (`lean/NAME/Compiled.lean`) as `init` writes it in a folder of its own. The module to build is `\leanifymodule`, or else `NS.Certified` for the namespace `NS` that this file compiles. |
| `exe=COMMAND` | The checker to run, instead of the project's or of `leanify` on the `PATH`: a command or a path. |
| `project=false` | An article that lies in no Lean project gets none: it is checked, and nothing is written but the findings. Without this option the checker makes the project, once, in the folder `lean` next to the article ([`leanify tex`](reference.md#leanify-tex)). |

**Checking as you compile.** When the compiler may run programs (shell escape:
`pdflatex -shell-escape`, `latexmk -shell-escape`, or the setting of the
editor), every compile runs [`leanify tex`](reference.md#leanify-tex) on the article, once.
If the article lies in a Lean project (a `lakefile.toml` or `lakefile.lean` in
its folder or up to three folders above), the checker of that project runs.
Otherwise the executable `leanify` on the `PATH` runs: it needs neither Lean nor
mathlib, so that is enough to check an article while writing
(`.github/workflows/release.yml` builds it for Linux, macOS and Windows when a
version is tagged), and it gives the article its Lean project, the folder `lean`
next to it, where the certificate is built later. Its findings become LaTeX warnings
at their lines of the article,

```
Package leanify Warning: g is not defined: sentence not checked on input line
(leanify)                70.
```

so editors that read the LaTeX log list them with the other warnings, and the
summary goes to the terminal. A finding in a file the article inputs names its
file and line. If some proofs are not read completely, one more warning says how
many: their results can be checked, but are not derived from the printed proofs. With `certify`, the errors of the Lean build and
the refuted claims are warnings too. The full output of Leanify is in
`\jobname.leanify.log`. In a Lean project, `lake` must be on the `PATH` of the
compiler; the first check also builds the checker, which takes a few minutes once.

**Speed.** After the first build the check runs the checker directly, not through
`lake exe` (which first checks that every module of the project, mathlib's
included, is built): a compile then costs the check itself, about a second for a
short article and several seconds for a long one. (`examples/SemiCutting`, a long
article with the field `types`, takes about forty seconds.) The executable is used when
it is current (newer than the project's `lake-manifest.json`, or in the Leanify
repository newer than the compiler's sources); otherwise lake rebuilds and runs it.
The check writes the same
records for the same article, so the later passes of `latexmk` change nothing
and it stops. With `certify`, the article is compiled to Lean again after
an edit, then its proofs are checked, and nothing is rebuilt while
the status file is newer than the article and its Lean files.

The status file records which version of the article it is of (the MD5 sum of the
article). If the article has changed since and Leanify did not run in this compile (shell
escape is off, or the checker is not on the PATH), the package warns that the article
as it is now is not checked and that the status is that of the earlier version: an
edited statement is never typeset silently with the marks of the old one.

The package is never silent about an article that it did not check. Without shell
escape, as on arXiv or a journal's server, nothing runs, and a warning says so. With
shell escape on a machine where the checker does not run (no `leanify` on the PATH, for
an article in no Lean project), a warning says what to install: the executable of the
releases checks an article without Lean or mathlib, and sets up the Lean project of the
article (the folder `lean` with its lakefile) itself. An article whose project in `lean`
is built is checked by the checker of that project, the version it requires. Load the
package with `check=false` where the article need not be checked (a submission): no
warning then. Without `status` the typeset article is unchanged, which is what you
submit. `leanify.sty` has been on CTAN since 21 December 2026, so arXiv and a journal
have it only if their TeX distribution is newer. Otherwise upload it with the article, or
leave it out: Leanify reads the article without it.
