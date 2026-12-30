# Plan: fewer sentences of real articles read as prose

Written 2026-12-10. This plan says why most sentences of real articles are not read, and how to
read more of them with little work. It is meant to be continued from here: the measurements
can be repeated with the commands below.

## What was measured

Leanify was run on ten random arXiv articles, as they were written. Five came from
`scripts/arxiv_survey.py fetch` in an earlier trial:

* 2611.28041
* 2611.29234
* 2611.32655
* 2611.35865
* 2611.40129

Five were fetched on 2026-12-10:

* 2304.04957
* 2304.05347
* 2304.05628
* 2608.22000
* 2608.22047

Their results (theorem, lemma, proposition, corollary, definition, conjecture) have 1093
sentences:

| Outcome | Sentences |
| --- | ---: |
| read | 286 |
| not read, with a reason (a warning) | 196 |
| prose: no form even begins to read them | 611 |

*Prose* here means that no construction of the grammar starts to match. The sentence is then
not tried, and the warning names no word.

The prose sentences fall into three groups:

1. **Objects the vocabulary does not have**: bundle gerbes, Lagrangian submanifolds, fusion
   categories, Dirac operators, persistence modules. This is about half. Four of the ten
   articles are mostly about objects that Mathlib does not have either. This is the work of
   the ledger and of preliminaries that define the objects. It is not a quick win.
2. **A dozen general constructions** that occur in every field. These are the quick wins,
   listed below.
3. **Text that is not a sentence**: an `\iffalse … \fi` block, tikz and diagram code inside
   a display, and item headings (`\label{…}\emph{Title.`). These are counted as prose.

Short sentences of ordinary analysis read well. Of the probe theorems in
`scripts/prose_cases.txt`, 43 are read. Among those read are quantifiers, `if and only if`,
`that is`, `:=`, `Moreover`, displays, `\(…\)`, the article's own `\newcommand`s, limits and
sums.

## The general constructions, by frequency

The count is the number of sentences of results, of the ten articles, that are not read and
have the construction. A sentence can have several, so a count is an upper bound of what one
construction unblocks. The column *Wave* is the wave below that reads it.

| Construction | Example | Sentences | Articles | Wave |
| --- | --- | ---: | ---: | --- |
| a definition inside a statement | `Let $X$ denote the …`, `Here $X$ denotes …`, `We set \[X:=…\]`, `that we refer to as the …` | 133 | 10 | 4 |
| a citation inside a statement | `… \cite[Thm.~2]{Foo}.`, `by Proposition~\ref{…}` | 104 | 7 | 5 |
| text that is not a sentence | `\fi`, tikz code, item headings | 62 | 1 | 1 |
| a trailing where-clause | `Then $y\ge0$, where $y=x^2$.` | 55 | 7 | 2 |
| asymptotics | `$a_n=O(1/n)$ as $n\to\infty$`, `\qquad\text{as }n\to\infty` | 26 | 7 | 2 |
| dependence of a constant | `a real number $C>0$ depending on $p$` (`depending only on`, between commas, is read) | 18 | 6 | 2 |
| a family with its index range | `$(1/n)_{n\ge1}$`, `$\{q_k\}_{k\in\mathbb{N}}$` | 18 | 5 | 3 |
| lists of statements | `The following are equivalent: (i) … (ii) …`, `The following hold:` | 16 | 4 | 3 |
| a consequence in the same sentence | `Then $x^2\ge0$; in particular, $x^2+1>0$.` (two sentences are read) | 15 | 3 | 2 |
| a quantifier inside such that | `There is a real number $C>0$ such that for all real numbers $x$ with $0\le x\le1$ we have $x^2\le C$.` | 11 | 4 | 2 |
| a hypothesis that binds its variable | `Suppose that $f\colon\mathbb{R}\to\mathbb{R}$ is a continuous function with $f(0)=1$.` | 6 | 3 | 3 |
| smaller ones | `a sequence … that is either non-decreasing or non-increasing`, `$1/a_n\to\infty$` | 3 | 1 | 3 |

The warning for the such-that case blames the noun (`"real numbers" is read, but not the
words after it ("such that")`). The real problem is the clause, so this looks like a bug.

## Waves

The waves run one after another. Waves 2 to 5 all change `Leanify/Grammar.lean`,
`Leanify/Elab.lean` and `Leanify/Doc.lean`, so two of them at once would conflict. Wave 1
changes only `Leanify/Segment.lean` and `Leanify/Lex.lean` and can run beside the others.

Each wave is a change of the grammar with the usual requirements of `AGENTS.md`:

* a test article with examples from at least two areas;
* rows in `docs/writing.md`;
* the `check.txt` files regenerated, and their diff reviewed;
* `bash scripts/ci.sh` passes, with the kernel audit of the new article;
* one `Leanify.version` bump per wave that changes readings.

### Wave 0: the scoreboard (half a day)

* Fetch 20 more articles from areas Mathlib covers well:
  `python scripts/arxiv_survey.py fetch DIR --n 20 --categories math.CA,math.CO,math.NT,math.PR,math.FA,math.DS`.
  Keep half of them aside. The waves are measured on that half, so that they are not
  fitted to the ten articles above.
* Make `leanify check --prose --json` give each prose sentence its reason: where reading
  stops (`a form reads it up to …, and none reads it with … after that`). The checker
  already computes this for a whole result.
* Measure with `scripts/prose_gaps.py` (below). The sources stay outside the repository.

### Wave 1: text that is not a sentence (no reading changes)

Skip `\iffalse … \fi`, tikz and diagram code inside displays, and item headings. None of
this is printed mathematics, so no reading changes. The prose counts become honest.

### Wave 2: endings of sentences

These are the cheapest and the most frequent:

* **a trailing `where`.** `…, where $y=x^2$` and `…, where $N$ is the number of …`. The
  definition holds for that sentence only.
* **a consequence in the same sentence.** `; in particular, …`, `, so that …`, `, hence …`
  are read as a second claim.
* **asymptotics.** `as $n\to\infty$` after a formula with `\to`, `O`, `o` or `\sim`, also as
  `\text{as }` inside a display. `O` and `o` mean `Asymptotics.IsBigO` and `IsLittleO`,
  defined only where the quantities exist (rule 4).
* **dependence of a constant.** `depending on $p$` without `only` and without commas. This is
  rule 5: the dependence is part of the statement.
* **a quantifier inside such that.** Fix the such-that case above.

### Wave 3: shapes of statements

* **lists of statements.** `The following are equivalent:` and `The following hold:`, with
  `enumerate` or with inline `(i)`, `(ii)`. A list of equivalences reads as their chain, a
  list of claims as their conjunction.
* **a hypothesis that binds.** `Suppose that $f\colon X\to Y$ is a NOUN with …`.
* **a family with its index range.** `$(a_n)_{n\ge1}$` and `$\{q_k\}_{k\in\mathbb{N}}$`.
* **either … or.** In relative clauses.
* **`\to\infty`.** A sequence that tends to infinity.

### Wave 4: definitions inside statements

`Let $X$ denote the …`, `Here $X$ denotes …`, `We set \[X:=…\]`, `that we refer to as the
\emph{…}`. This builds on the work that makes an article's own definitions usable at a
concrete instance (below). Start it after that work is merged.

Done (test article `tests/StatementDefs`, rows in `docs/writing.md`): `Here $X$ denotes the …`
and `Here $X\coloneqq e$` are read before the first sentence of the statement that uses `X`;
`Let $X$ denote $e$`, `Let $X$ denote the WORDS $e$ [of …]` and `Let $X$ denote a NP`;
`Setting $y\coloneqq e$, we have …`; and names given to objects (`, which we call the
\emph{…},`, `, that we refer to as …`, `; we refer to $y$ as …`, `We call $y$ the …`), which
are not read. `We set \[X:=…\]`, `Set $X:=…$` and `Define $X:=…$` were read before. The probe
theorems: 43 of 62 read before, 58 of 77 after (the 15 added are of this wave; 13 of them were not read before). Not done:
`Here $m=e$` (`=` may be a claim), `let $Z$ denote its center`, a name of a notion
(`…, which we call \emph{good} if …`).

### State after waves 1 to 4 (2026-12-11)

Waves 1, 2, 3 and 4 are merged on `dependent-types`, each with its test article
(`tests/NotText`, `tests/SentenceEnds`, `tests/LimitsConstants`, `tests/StatementShapes`,
`tests/StatementDefs`). No reading of an earlier test article changed. In a result or a proof,
a sentence with a definition inside a claim is no longer read as the definition alone, which
dropped its claim without a warning: `Then the number $m\coloneqq e$ is positive.` is read as
the definition and the claim, and `… satisfies $y>1$` is a finding.

The probe theorems (`scripts/prose_cases.txt`, 102 now): 46 read before the waves, 97 after.
These cases were written with the waves, so the number is fitted to them. Not read: the two citations of Wave 5, `has a real
zero` and `has at most $n$ real zeros` of a polynomial, and `$(2^{-k})_{k\in\mathbb{N}}$`
(a family with an index range whose terms are a formula, not a letter). Wave 3 left `a
sequence of real numbers that is non-decreasing` read about every real number, not about the
sequence: fixing it changes readings.

On articles as they are written, the waves gain nothing yet. Wave 0 fetched 20 articles on
2026-12-11 (math.CA, CO, NT, PR, FA, DS; `--seed 20261211`) and kept these 10 aside:

* 2608.22423, 2608.22568, 2609.27433, 2609.27478, 2609.32538
* 2610.39281, 2611.30318, 2611.31322, 2611.33960, 2611.35037

| Sentences of results | Before the waves | After |
| --- | ---: | ---: |
| held out (10 articles), compiled | 7 of 397 | 7 of 397 |
| the other 10, compiled | 7 of 622 | 7 of 622 |

On the held-out half no sentence of a result changed its outcome except six of 2611.33960,
which went from prose to failed (a warning that names the cause). The constructions of the
waves are still counted in these sentences (78 with a definition inside, 60 with a citation, 39
with a trailing `where`), but none of them is the only obstacle. The reading of most prose
sentences stops at their first word (`Let` 55, `Then` 34, `The` 30, `If` 28): the sentence
uses notation or nouns of the article's own running text that are not read
(`Let $\mathbf p=(p_1,\ldots,p_m)$ be a probability vector …`, `the similarity dimension of the
IFS`, `Let $\chi(\mathbf q)$ denote the Lyapunov exponent of $\mathbf q$, namely, DISPLAY`),
and the failed ones name an undefined symbol (`M`, `\Sigma`, `g`) or an unknown noun. So the
waves shorten the rewrite of a statement, but an article as it is needs its notation and its
nouns first. The next measure of the plan is the number of edits per result, not the share of
sentences read as they are.

### What stops an article as it is (2026-12-11)

The 615 sentences of results of the other 10 articles that do not compile, sorted by what stops
them first. A failed sentence is sorted by its finding. A prose sentence is checked again with
each formula replaced by a simple one of the same role (a fresh letter for a term, `$b>0$` for
a relation, `$b=1$` for an equation, `$b\coloneqq1$` for a definition): if that is read, the
obstacle is the notation, else the wording, sorted by where the reading stops. Only 62 of the
490 prose sentences are read with simple formulas: the wording comes first.

| Sentences | Articles | First obstacle |
| ---: | ---: | --- |
| 180 | 8 | a word that no field has: 137 sentences a term of the subject that the article does not define (`étale`, `Gorenstein`, `Radon`, `dyadic`, `colorings`, `infected`), 63 a term the article defines itself (`overorder`, `antichain`, `mixing`, `identifiable`: in `\emph`, after `is called` or `we say`), 79 an English word of mathematical prose (`determine`, `prescribed`, `solve`, `explicitly`, `data`); a sentence can have several |
| 113 | 9 | another wording, no common pattern |
| 62 | 9 | notation: the wording is read, the formulas are not (19 use a macro of the article, 13 a display with several formulas, 10 `\ldots`) |
| 59 | 6 | hypotheses named, not stated: `Under Assumptions 1--6`, `Throughout this paper we fix …`, `Assume ECRH`, `Let Assumptions 1--3 hold` |
| 53 | 9 | a letter that the running text or an earlier result introduces, which is not read there (`g is not defined`) |
| 32 | 7 | a display between words: `If DISPLAY, then …`, `For DISPLAY one has DISPLAY` |
| 25 | 6 | notation that no field has (`\mathcal N`, `\bar h`, `\boxed`) |
| 22 | 7 | a noun or adjective that no field has (`non-dyadic`, `Bernoulli probability measure`) |
| 21 | 6 | a list header or a sentence about the result (`The following statements hold.`, `Thus:`) whose items are not read |
| 19 | 6 | other findings (type mismatch, an ambiguous word) |
| 12 | 3 | an item label or `\label` before the sentence (`(a)}`, `[(i)]`) |
| 8 | 5 | `there is` / `there exist` in a form not read |
| 6 | 3 | a macro of the article as a symbol (`\gap`, `\PW`) |
| 3 | 2 | objects of another result (`let $C$ be as in Lemma~\ref{…}`) |

The held-out half, sorted the same way only to compare, ranks them alike: words first (168 and
15 sentences), then another wording (89), notation (36), letters of the running text (21), a
display between words (20), list headers (19).

What this means for the next waves, by gain for an article as it is:

1. **The article's own terms.** 63 sentences in 7 articles use a word that the article defines
   with `\emph` or `is called`, where the definition is not read. Such a word could be a notion
   without meaning (as `notions` and `DefinedTerms` make one), so that the statements that use
   it are read, and the report lists it as not defined. This is general and needs no field.
2. **Hypotheses by name.** 59 sentences in 6 articles: `Under Assumptions 1--6`,
   `Throughout this paper`. An assumption environment of the article read as a named
   hypothesis, which a statement cites.
3. **Letters of the running text.** 53 sentences in 9 articles (21 in the held-out half): the
   symbol was introduced in a sentence of the running text that is not read. This needs the
   running text read, not a construction of statements.
4. **Terms of the subject** (137 sentences): fields of the vocabulary, one subject at a time.
   The cheapest are those of several articles; most of these words occur in one article only.
5. **Cheap fixes of form:** item labels before the sentence (12), a display between words (32),
   list headers such as `The following statements hold.` (21).

The scripts are not in the repository (a copy is kept outside it with the articles): they replace each formula of a prose sentence by role,
check the result, and sort the outcome by the reason. `scripts/prose_gaps.py` could have them
as a command (`obstacles`).

### What stops an article after rephrasing (2026-12-11)

What matters most is what no edit fixes. So the result sentences of the 9 development
articles were rewritten as a careful author would: the same hypotheses and conclusions, in
the documented forms, with conventions, definitions, fields and `notions` as preliminaries.
Each sentence that still did not compile, or compiled only through a notion without meaning,
was sorted by what Leanify would have to gain. (Five agents did the rewriting, three
attempts at most for a sentence. One of them replaced `\mathbb{Z}_q` by an opaque quantity
and complex variables by real ones; its 16 sentences that compile through notions say less
than the article.)

| | Sentences | Share |
| ---: | ---: | --- |
| compiled, with their meaning | 38 | 7% |
| compiled only through notions without meaning | 94 | 17% |
| failed: vocabulary that no field has | 285 | 51% |
| failed: a construction | 75 | 13% |
| failed: notation | 66 | 12% |
| failed: a defect of the checker | 6 | 1% |

Of 564 result sentences, 7 (1 percent) compiled before, and 38 (7 percent) compile with their meaning
after. Most of what is left is not wording:

1. **Misreadings: first, although few.** Rewritten sentences that compile with a reading the
   text does not have. Reproduced with the present checker (and with the one before wave 1):
   * the binder and condition of `For every $y\ge0$ with $h(y)=1$, …` stay hypotheses of the
     later sentences of the result (`Moreover, $h(2)>0$.` reads `∀y≥0, h(y)=1 ⇒ 0<h(2)`);
     with `such that` too, not without a condition (three articles);
   * a `Suppose that …` of the result is dropped before `Then for all $S\ge0$ and $I>0$ with
     $h(I)=0$, we have $S\ge0$.` and before `For every continuous function $g$ with
     $g(x)=f(x)$ for all $x$, …`;
   * `$f(0)=2$ and $f(i)=1$ for every integer $i$ with $2\le i\le n$` after `if and only if`:
     the `for every` covers both conjuncts, so the condition holds for an empty range;
   * `$a>0$ if and only if $b>0$, $c>0$, and $d>0$` reads `(0<a ⇔ 0<b)`, `∀x, 0<x`, `∀x, 0<x`;
   * with `$c$ denotes a positive constant that depends only on $\Delta$`, the statement
     `Let $x$ be real with $x\le\Delta$. Then $cx\le1$.` reads as one about every function
     bounded by `c`;
   * `$f:[A,B]\to\mathbb{R}$ twice continuously differentiable` is read as `C²` on all of
     `ℝ`.

   Fixed on 2026-12-11 (`tests/Scopes`): the binder that opens a claim is one of a later
   sentence only where that sentence names its variable; a hypothesis reaches a claim whose
   binder condition names its variables; a trailing phrase after the second side binds the
   last statements that name its object; a list with commas and `and` after `if and only if`
   is the second side; a generic constant between two binders no longer shifts what the later
   domain refers to, and `Let $x$ be real with …` binds a real number, not a `real function`;
   a word of a field about functions on the whole line, said of a function on an interval,
   is refused with a warning. The reports print `strictly decreasing` and `strictly
   increasing` in full.
2. **Vocabulary: half of all sentences, and most of the opaque ones.** Almost every term is of
   one article: p-adic orders and overorders, L-functions of elliptic curves, Glauber
   dynamics, point processes, Paley–Wiener spaces. Fields that several articles need:
   * calculus on `ℝⁿ`: maps of class `C^k`, partial derivatives, Jacobian blocks, coordinate
     blocks `(x_i)_{i\in I}`, integrals over a vector variable (three articles);
   * measures beyond probability on `[0,1]`: Radon measures, random measures, Haar measure,
     maps into `[0,\infty]` and their measurability (three articles);
   * autonomous ODE systems on `ℝⁿ`: solutions, invariance, equilibria, stability (one
     article, 39 sentences).
3. **Constructions.** 22 of the 75 are not claims: open questions, imperatives (`Determine
   …`), commentary inside a statement. They should be reported as such, not as gaps. The
   rest: hypotheses by reference (`Keep the notation of Proposition X`, `as in Lemma X`: 10
   in four articles), formal power series and their coefficients (12, one article), a list
   announced by a sentence (`There are three mutually exclusive cases:`, `The following
   statements hold.`: 5).
4. **Notation.** 46 of the 66 are the algebraic notation of one article (`\mathbb F_q`,
   reductions `\bar x`, `\mathbb{Z}_q/q^r`, spans, `\mathbb P^1`), which is vocabulary as
   well. The rest: sums over chains `n_1\ge\dots\ge n_r` of variable length, the extended
   line `[-\infty,\infty]\setminus\{0\}`, coordinate blocks.
5. **Defects met on the way** (each sent sentences to a detour, not to failure): a
   standing `d` that occurs only inside a notation is not defined; `We write $a_n$ for …`
   blocks later `a(n,m)`; `|\cC_n|` matches `|\cC_{n,K}|`; two `We write` with one head
   depend on their order; a second `\label` blocks `Let`; `Let $c\neq0$ be an integer.` is
   not read; `If $r>1$` after `Set $r\coloneqq…$` is refused; three conditions joined by
   `and` after `such that` fail where two work; `Gorenstein ring` is reported as
   `gorenstein group`.

So the next waves, for what remains after rephrasing: the misreadings first (each is a
wrong certificate waiting to happen), then the non-claims recognized as such, then the
fields of calculus on `ℝⁿ` and of measures. The rewritten articles and one
`<id>.residual.json` per article lie with the downloaded articles, outside the repository.

### Regression checks in 0.15.1

The probe reads 100 of the 102 cases in `scripts/prose_cases.txt` (97 in 0.15.0).
It checks the outcome of every sentence and requires a claim with no unread
predecessor. That measures reading only. A proof is a separate check.

The three new readings cover real zeros of polynomials, including a bound
on their number, and the geometric sequence written as a parenthesized
power with an index range. The remaining probes at that point were a bibliography
citation and a theorem reference with no matching label.

`tests/ProseForms` also checks a local definition in a conditional,
consecutive labels, and contrast words at the start of a sentence.
Repeated conventions with the same pattern and replacement agree up to
renaming the arguments. Conflicting replacements block uses in either order.
The negative examples reject a mismatched index and a finite range
on an infinite sequence. Questions and instructions of the form
“Determine whether …” get their own warnings and stay unchecked.

### Wave 5: citations inside statements (0.15.3)

A final `\cite{Smith}` credits Smith. Leanify shows the key and still
asks for a proof. A local `by Lemma~\ref{positive}` must resolve to a
label. The [writing guide](writing.md) gives examples of both forms.

The original probes went from 100 to 101 of 102 read. With two more
citation forms, 103 of 104 read. The remaining probe has a missing label.
The six unchanged papers stayed at 3 of 459 result sentences read and the
six holdouts at 5 of 258. Adding the package alone gave 3 of 459 and the
earlier edits gave 5 of 462. None yielded a theorem claim. In this sample
other parts of the statements still prevent a complete reading.

### Wave 6: other wordings of definitions and statements (0.15.4)

`Leanify/Wording.lean` turns a sentence that has no reading into sentences that have one. It
matches the whole sentence, so nothing in it is lost. It reads definitions of functions,
families, sequences and sets in words, solutions of equations, cases, conditions, strict
inequalities, and assumptions by name. The grammar itself now reads `A if and only if there
is …`, `A if and only if every …`, and lists of equivalent statements with a period, a number
(`three conditions`) or a range. `tests/Rephrased` has the examples, with proofs, and
`tests/Ambiguous` the negative ones.

One reading was wrong and is corrected. `There is a real number $x$ such that $x^2=a$ if and
only if $a\ge0$` was read as $\exists x\,(x^2=a\Leftrightarrow a\ge0)$, which says less than
the sentence. The existence is now one side of the equivalence.

| Measured on | Before | After |
| --- | ---: | ---: |
| 104 new probe theorems, in the words of textbooks | 72 | 90 |
| `scripts/prose_cases.txt` (89 cases added) | 103 of 193 | 192 of 193 |
| results of five real articles as written (592 sentences) | 11 | 13 |
| results of the held-out articles (110 sentences) | 0 | 0 |

So these forms help an author who writes or edits a statement in ordinary words. They hardly
change what is read of a research article as it stands. There, the sentences that are not read
name objects or notations that neither the article's definitions nor the vocabulary give
(`modular tensor category`, `$\partial G$`, `$\operatorname{Irr}(\mathcal{C})$`, the zeros of a
polynomial with multiplicity). The next gain is there: the definitions of an article read in
full, and a field for polynomials and their roots.

### Wave 7: natural wordings (0.16.0)

`Leanify/Natural.lean` turns a sentence that no form reads, step by step, into sentences that say
the same. It drops an opening such as `It is easy to see that`, puts a condition or a range in
front, takes a reason or a consequence as a claim of its own, and gives an unnamed object a letter.
`Leanify/Compose.lean` takes a sentence apart into its statements and puts the conditions, the
quantifiers and the links around them. [Natural wordings](writing.md#natural-wordings) and the
sections after it list the forms. The main decisions are:

* **Groupings.** The words that join statements bind in a fixed order, and a word behind a comma
  joins more than the same word without one. Where two groupings are left, as in `$a>1$ and $b>2$
  if $c>3$.`, the sentence gets a finding that names the edit.
* **Descriptions.** In `the smallest positive integer with $m^2>10$`, the condition belongs to the
  number that the words describe, and the letter that is being defined may stand for this number.
* **Letters.** A letter belongs to its result or to its section. A statement that uses a letter
  without introducing it is read with everything that the text says of it, or not at all. Where a
  phrase introduces a letter again, a comma parts it from the other statement. Without the comma,
  the sentence is refused. A formula alone (`Let $p>2$.`) introduces a letter again only if it says
  all that the text has said of it. In `for all real numbers $a<x<b$`, a known letter and the constants
  `\pi` and `e` keep their meaning, and only the new letters are bound.
* **Letters with an index.** `$x_1$`, `$x_2$`, `$\alpha$`, `$f_1$` and `$x'$` are letters as `$x$` is.
  A sentence with them is read as the same sentence with plain letters, and refused where that one
  is. An index has another meaning only where the text gives it one: the terms of a sequence, the
  values of a notation (`$F_{10}$`).
* **Displays.** The formulas and the words of a display say what they say in the line, whatever its
  environment and its punctuation are. For the words around it, a display is one statement. Where
  they divide it, the sentence is refused.
* **Conditions inside a sentence.** What stands behind `such that`, `with`, `If` or a range says what
  it says in a sentence of its own (`Suppose that …`). The compiler reads this sentence too and
  compares the two by their truth tables. Where they differ, the sentence is refused. The same check
  is made of a statement with a condition of its own behind a range at the end. `and that` behind a
  condition is compared with `and`, and `whenever` with `if`.
* **Several statements in one sentence.** What a comma or a semicolon divides (`$A$, and $B$`) is
  read as sentences of their own too, one behind the other. Where one of them has a finding there, or
  where the sentence says something else, the sentence is refused. A condition at the end is one of
  the last statement. What stands in front of `in particular`, `because`, `as well as` or `which
  gives` is claimed without it, or the sentence is refused.
* **Letters side by side.** They are factors only where they are letters. A word (`$x>1 and y>2$`),
  the name of a function (`$sin x$`), the sign of a derivative (`\frac{d}{dx}`) and an unknown
  command (`\foo`) are no factors, and the sentence is refused.
* **Words in front.** `Then`, `Hence`, `By continuity,`, `Since $a>0$,` and `For every $x\in A$ we
  have` do not change how the words behind them are grouped, and a statement is refused behind
  `Suppose that` where it is refused behind `Then`.
* **Reasons.** A reason, an opening such as `A direct computation shows that` and a citation change
  nothing in what a statement claims. The sentence is read without them too, and the two readings are
  compared. What a reason says is a claim of its own, in front of the statement. A few statements are
  read alone, but not behind a citation (see [below](#left-for-a-later-version)).
* **Equations with new letters.** `$n=2k$, where $k$ is an integer` does not say whether it is meant
  for every `k` or for some `k`. It gets a finding.
* **Fields.** An article that names no field is read with all fields but those about copulas. If
  it names a copula, a coupling or the unit square, it has these too.

The tests of this wave are generated sentences whose meaning is known from the way they are made
(`python scripts/check_wordings.py`). The readings are compared with this meaning in small models,
or with the reading of a plain form. This found many readings of version 0.15.4 that were wrong,
and they are corrected. Among them:

* `For some integer $n$ we have $n^2=4$.` was a statement about every `n`.
* In `If $x>0$, then … If $x<0$, then …`, the second statement had both conditions.
* In `Let $m$ be the smallest positive integer such that $m^2>10$.`, `m` was `1`, and `$m^2>10$`
  was an assumption about it.
* `Let $x\in\mathbb{R}^2$. Then $x\ne0$.` compared a vector with a number, and had a proof.
* `There is an element $e$ of $G$ satisfying $eg=g$ for every element $g$ of $G$.` said that every
  `g` has such an `e`.
* `There is no $x\in A$ with $x>0$, or $B$ is empty.` had the second statement under the negation.
* The letters of a theorem or of a section reached into later ones.
* Words that are not read were left out without a finding in front of a claim (`For continuous
  functions, we have …`) and before `, so`.

Generated sentences show only the errors that somebody thought of. So testers who had not worked on
the grammar looked for more, in several rounds: sentences made to mislead it, statements collected
before they had seen it, the repairs of the rounds before, texts that 0.15.4 reads and the new
grammar refused, and ordinary sentences of textbooks. Each kind of error that they found has its
pairs in `tests/wordings.txt`: a text, and another one that must be read in the same way, or in
another way, or a part of the finding that it must get. Many of these errors are in 0.15.4 too:

* `If $f$ is continuous, $f(0)<0$ and $f(1)>0$, $f(x)=0$ for some real number $x$.` claimed
  `$f(0)<0$` and `$f(1)>0$` for every continuous `f`.
* `Let $x$ and $y$ be real numbers, where $x>y$. Then $x-y>0$.` claimed `$x-y>0$` for all `x` and
  `y`.
* `Then $n$ is even, that is, $x\ge0$ if $x>0$, and $n^2$ is odd.` claimed the statement in the
  middle alone.
* `Then $n^2+n$ is even, since $n+1$ is even for $n>3$.` claimed it only for `$n>3$`.
* In `Let $I=[0,1]$. Let $f\colon I\to\mathbb{R}$ be continuous.`, `f` was continuous on the whole
  line.
* In `If $e^x>1$, then $x>0$.`, `e` was any real number.
* `$\pi(R-r)^2$` was the square of `$\pi(R-r)$`.
* `Let $x$ be fixed.` had no condition, also where the article defines the word `fixed`.
* `In particular, …` behind a sentence with a condition was claimed without the condition.
* `A prime $p$ is odd if $p>2$.` was a definition of the word `odd`.
* After `Throughout, $p$ denotes a prime.`, `$\sum_{p\le x}\frac1p$` was the sum over all integers up
  to `x`.
* `We have $p\ge2$ for every prime $p$. If $p>2$, then $p$ is odd.` claimed the second sentence for
  every real number `p`, and so did `Let $p>2$. Then $p$ is odd.` after `Throughout, $p$ denotes a
  prime.`
* `Then $a=bq+r$, where $q$ and $r$ are integers with $0\le r<b$.` was claimed for all `q` and `r`.
* `Then $xy>1$ if and only if $x>0$, $y>0$.` claimed `$y>0$`.
* `Then either there is no $x$ with $f(x)=0$ or $f(0)=1$.` had the second statement under the
  negation.
* `We have $x^2\ge1$ for $x\ge1$, and $x^2>1$ if $x\ne1$.` had the second condition on both statements.
* `Let $a$, $b$ and $c$ be real numbers with $a=0$, or $b>0$ and $c>0$.` was the assumption that
  `$c>0$` holds in both cases.
* `Let $f$ be a function with $f(x)>0$ for all real numbers $x$ such that $x>1$.` lost `$x>1$`.
* In `If $x>1\hfill$, …` and `If $\abs{x}<1$, …`, the command was one more number, about which nothing
  was said. `If $sin x>0$, …` was about a product of the numbers `s`, `i` and `n`.
* `Then $x+y=3$ for $x=1$ and $y=2$.` claimed `$x+y=3$` for all `x` and `y`, and `$y=2$` for every `y`.
* `$x_{01}$` and `$x_1$` were one number: `Let $x_{01}>1$ be a real number. Then $x_1>1$.` had a proof.
* After `Then there is an integer $N$ such that $N>5$.`, the sentence `If $n\ge N$, then $n>5$.` was about
  every `N`.
* In `Throughout, $m$ denotes a positive integer. Let $n$ be an integer with $n\ge m$.`, the word
  `positive` was lost for the results.
* `Every divisor $d$ of an odd integer $n>1$ is odd.` was claimed for every `$n>1$`. In `Let $H$ be a
  subgroup of a group $G$ and let $N$ be a subgroup of an abelian group $G$.`, the word `abelian`
  was lost.

`python scripts/check_effects.py` changes each relation of a text, one at a time, its number and its
sign, and names those that do not change the reading. So it finds conditions that are lost, and it
needs no meaning to compare with.

An article that has been certified with an earlier version can therefore get another statement or
a new finding where it has one of these forms. Compare its readings before and after the update.

| Measured on | Before | After |
| --- | ---: | ---: |
| 1,307,801 generated sentences: right / wrong | 645,383 / 33,152 | 1,155,049 / 2 |
| 100 statements in the words of textbooks, written after the grammar was finished | 29 | 52 |
| 14,454 ordinary sentences and short texts of the last testers: read | 7,546 | 10,418 |
| results of 48 new articles from arXiv as they are: sentences read | 68 of 4,796 | 45 of 4,691 |

(The texts of the last testers were also used to correct and extend the grammar, so that number does
not say how much is read of other texts. The two totals of the last row differ because 0.15.4 counts
a `Let` of the running text once more in each result that uses it.)

So the new wordings help an author who writes or edits a statement. Of a research article as it
stands, no more is read than before: its sentences name notions and notations that neither its own
definitions nor the vocabulary give. Of the 34 sentences that only 0.15.4 reads, 33 are
introductions, such as `Let $a>-1$.` and `Let $X$ be a quandle.`, whose letter or noun a sentence
that is not read may have explained. The other one, a statement about `$E_2(\rho+r)$`, was misread:
0.15.4 had taken `Let $E_2(\rho)=0$.` for the definition of a function that is zero.
`examples/SemiCutting` shows what this means for one article of other authors. With seventeen edits,
ten of them in its preliminaries, all of its ten results are read, and all have proofs.

### Left for a later version

Five misreadings that the tests have found are left:

* A sentence of the running text that is not read introduces a letter (`Here, $p$ is a fixed
  exponent.`), a lemma gives this letter a value (`Let $p=2$.`), and a later theorem uses the letter
  without introducing it. The theorem is then read with the value of the lemma. It should be refused,
  as it is without the lemma.
* `By continuity, $f(x)$ is positive, since there is a real number $v$ with $f(v)>1$, provided that
  $x>2$.` is read as the reason under the condition. The main statement is left out, and the check
  names its words as words that no claim says.
* `Let $\mathbb{N}=\{1,2,4,\dots\}$.` is read as the positive integers. Only the first two numbers of
  the list are compared. For other letters than `\mathbb{N}`, such a list is refused.
* `For every real number $x$ we have $x^2\ge0$. Let $f\colon\mathbb{R}\to\mathbb{R}$ be a function.
  Suppose that $f(x)>0$ whenever $x>0$.` in one result: the assumption is read about the one `$x$` of
  the claim before it, as in 0.15.4. With `for all $x>0$` it is about every number.
* `Let $x$ and $y$ be real numbers. Suppose that $x>0$ whenever $y>0$. Let $y$ be a real number with
  $y^2>1$.`: the letter of the assumption is introduced before it and once more behind it. The
  assumption is then read as `$x>0$` for every number `$y>0$`.

The guide lists the [known gaps](writing.md#known-gaps), with the wording to write instead. These
come first, because they are usual wordings with a clear meaning:

* a definition whose conditions stand in a list: `… is called tame if the following conditions hold:
  \begin{enumerate} … \end{enumerate}`. Of 639 definitions in papers from arXiv, 50 have such a list.
  The same with `with the following properties:` in a hypothesis, and semicolons between conditions;
* `By Lemma~\ref{l}, for every real number $y$ we have $y^2+1\ge1$.`: a range between a citation and
  the claim. With the range behind the claim the sentence is read;
* `Using Lemma~\ref{l}, we get $A$.` and `Lemma~\ref{l} implies that $A$.`: more verbs around a
  citation. `By Lemma~\ref{l}, we get $A$.` and `Lemma~\ref{l} yields $A$.` are read;
* `Then there is a real number $t$ such that $t>x$, and $t>0$.` behind an earlier result with
  `Let $t=2$.`: the statement behind the comma is refused there. It is read where no earlier result
  or proof gives `$t$` a value, and where the comma is missing. Version 0.15.4 read it with the `2`;
* `$\lim_{\varepsilon\to0}\varepsilon^2=0$`: a Greek letter below `\lim`;
* `$x^2=0$ if, and only if, $x=0$`: the commas;
* `$0.5$`, `$\operatorname{gcd}(m,n)$` and `$x_{\min}$`;
* `Let $(u_n)_{n\ge0}$ be the sequence defined by $u_0=1$ and $u_{n+1}=2u_n$.`: the range of the step
  stands at the sequence alone;
* `for $n\ge1$ and $p$ prime`, `for even $n$`;
* two conditions of a definition in one sentence: `… is called tame if $f(x)\ge0$ for all $x$, and
  $f(x)=0$ if and only if $x=0$.`;
* three or more objects without letters: `the product of any three consecutive integers`;
* an addition in words to a formula: `with equality exactly when all the $x_i$ are equal`, `and
  conversely`;
* a series whose terms nothing introduces: `Assume that $\sum a_n$ converges.`;
* the claim that a number is the smallest one: `$4$ is the smallest positive integer $k$ with
  $k^2>10$.`

Some findings give a reason that does not help the author:

| Sentence | The finding says | It should ask for |
| --- | --- | --- |
| `Let $-1<\beta<1$.` in a result, behind a sentence of the running text about `$\beta$` that is not read | `\beta is not defined` | `Let $\beta$ be a real number with $-1<\beta<1$.` |
| `Then $xy>0$ if $x>0$, $y>0$, $x+y=1$.` | `its form is read, and what it says is not` | `and` between the last two conditions |
| `There are $m<n$ with $m^2=n^2$.` | `n is not defined` | `There are integers $m$ and $n$ with …` |
| `Then $s\ge1$, where $s$ is the supremum of $A$.` | `the text does not say what $A$ is`, though it does | `where $s=\sup A$` |
| `Suppose that $f(x)\to0$ as $x\to\infty$. Then $f(x)<1$ if $x$ is sufficiently large.` | `variable shadows a definition: x` | `for all sufficiently large $x$` |

The check has become slower, because the compiler reads a sentence of several statements more than
once and compares the readings: a short note takes 0.9 s instead of 0.5 s, the author's long articles
3 to 8 s instead of 1 to 2 s, and `examples/SemiCutting` with the field `types` 37 s instead of
3.6 s.

Two readings are the maintainer's to decide:

* `natural number` gets a finding in every article that does not say whether `0` is one, while
  `$\mathbb{N}$` contains `0`. A default would spare the finding.
* After `Let $f\colon\mathbb{R}^2\to\mathbb{R}$ be a function.`, the claim `$f(1)\ge0$` is read as
  `$f(1,y)\ge0$` for every `y`. A finding may help more.

## Related work

* **Definitions that are used at a concrete instance.** This is on the branch
  `claude/hopeful-wescoff-ebdea9`, as of 2026-12-10. It covers four cases:
  * a notion defined for a general $n$ or $X$, used at $\mathbb{R}^9$ or $\mathbb{R}$
    (`$n$ is not bound here`);
  * `there is $r$ with … such that … for all …` inside a definition;
  * subsets of $\mathbb{R}^n$ under the field `vectors`;
  * a definition that joins a formula and a `for all … we have …` clause (finding 61).

  This is what a rewrite with a preliminaries section needs. Without it, the general
  definitions are read, but a theorem about a concrete case cannot use them.
* **Warnings.** They say "docs/writing.md lists the forms it reads" too often. Improving
  them comes later; Wave 0 makes a start.

## Commands

```
python scripts/arxiv_survey.py fetch DIR --n 20 --categories math.CA,math.CO
python scripts/prose_gaps.py collect DIR                 # one JSON of sentences per article
python scripts/prose_gaps.py stats DIR                   # outcomes and the table above
python scripts/prose_gaps.py collect DIR2                # a copy of DIR, after a change of the checker
python scripts/prose_gaps.py diff DIR DIR2 --show        # what moved: prose -> failed -> compiled
python scripts/prose_gaps.py probe scripts/prose_cases.txt   # the probe theorems
```

After a wave, add the probe sentences that it reads to `scripts/prose_cases.txt`, and record
the counts of `stats` and `diff` for the held-out articles in this file.
