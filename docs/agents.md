# For AI agents

This page is the protocol for an agent that is asked to make a LaTeX article fully
verified with Leanify. Follow the steps in order. Each step ends with a check that says
when it is done.

Give your agent one line, in the folder of your article:

```text
Read https://corrram.github.io/leanify/agents/ and follow it to make my article fully verified with Leanify.
```

The agent finds the article's main file. To choose it, write its name in place of
"my article" (`… to make paper.tex fully verified …`).

## The article

Below, `ARTICLE.tex` stands for the main file of the article, whatever its name: in the
commands, write its name (`paper.tex`, `main.tex`). The reports are named after it
(`paper.leanify.json`, `paper.leanify.md`); the Lean project is always the folder `lean`
next to it.

* If the request names the file, use it.
* Otherwise look in the folder you were given: the main file is the `.tex` file with
  `\documentclass` and `\begin{document}`. Files it includes (`\input`, `\include`) are
  part of it; Leanify reads them with it, so do not check them on their own.
* If there are several main files, or none, ask the author which one to verify.

Run every command in the folder of the main file.

**Done when** you know the main file, and every command below has its name in place of
`ARTICLE.tex`.


## The rules

These hold in every step. A verified article is worth something only because of them.

1. **Keep the mathematics.** Change wording, never content. Keep every hypothesis and
   every conclusion. Do not weaken, strengthen or simplify a statement so that it reads
   or so that it can be proved.
2. **Leanify decides what a sentence means, not you.** The reading of a sentence is
   fixed by the grammar. After every edit, compare the printed reading with what the
   author means (`leanify check --claims`). If they differ, the edit is wrong.
3. **A false claim goes to the author.** If a claim is refuted, report it with the values
   at which it fails. Do not repair it without the author's consent: the fix may be a
   hypothesis, a strict inequality or a typo, and only the author knows which.
4. **Nothing is assumed silently.** No `sorry`, no `native_decide`, no `axiom`, no
   `implemented_by`. A word without a meaning (`notions=…`) and a quoted result are
   listed in the reports; tell the author about each.
5. **Do not edit Leanify.** Edit the article and `Proofs.lean`, nothing else: not the
   grammar, not the vocabulary, not the generated files `Compiled.lean`, `Article.lean`
   and `Certified.lean`.
6. **Report every edit.** The author signs the article. Hand back a diff and the reading
   of every result.

## 0. Install

Put the checker `leanify` on the `PATH`, with elan, the installer of Lean:

```sh
curl -fsSL https://corrram.github.io/leanify/install.sh | sh     # macOS, Linux
irm https://corrram.github.io/leanify/install.ps1 | iex          # Windows (PowerShell)
```

The [releases](https://github.com/Corrram/leanify/releases) have the checker for Linux,
macOS and Windows ([by hand](quickstart.md#installing-the-checker)). It needs neither Lean
nor mathlib. Steps 4 to 7 need Lean, which elan fetches when it is first used.

**Done when** `leanify check ARTICLE.tex` prints findings and a summary.

## 1. Read the findings

```sh
leanify check ARTICLE.tex --claims --prose
```

Every warning is at a line of the article: a sentence without a reading, a symbol that
nothing defines, a word with several meanings. `--json` gives the same for a program:
every sentence with its outcome and reason. Only results and definitions have to be
read completely; a proof has to be read completely for its result to be *derived* from
it.

**Done when** you have the list of warnings, by line.

## 2. Remove the ambiguities

Work through the warnings. [Writing for Leanify](writing.md) lists every form that is
read, with examples. Prefer, in this order:

1. **A convention once, not edits everywhere.** One sentence in the preliminaries
   (`We write $A\subset B$ if $A\subseteq B$.`, `Throughout, $C$ denotes a positive
   constant.`) holds for the rest of the article.
2. **A definition the grammar reads**, for a word or symbol the article defines in
   words that are not read.
3. **A sentence in a documented form**, for a statement that is not read. Split a long
   sentence. State a hypothesis that is only named (`Under Assumption 2`).
4. **A word of a field.** Most subjects have one ([Libraries](libraries.md)). Only if no
   field has the word, declare it: `\usepackage[notions={…}]{leanify}`. It then has no
   meaning, and a step that needs what it means cannot be proved
   ([Notions that the article does not define](writing.md#notions-that-the-article-does-not-define)).

`leanify_suggest.py` can propose rewrites with a model and keeps only those that read
([reference](reference.md#leanify_suggestpy)). Check each one against rule 2.

Then fix the vocabulary, so that the reading stays the same as Leanify grows:

```sh
leanify fields ARTICLE.tex
```

prints the line for the preamble (`\usepackage[vocab={…}]{leanify}`).

**Done when** `leanify check ARTICLE.tex --prose` has no warning in a result or a
definition, every proof is read completely (`complete proofs: n of n`), and you have
compared every reading of `--claims` with its sentence.

## 3. Make the Lean project

```sh
leanify certify ARTICLE.tex
```

writes the folder `lean` next to the article: the Lean files of the article, and
`Proofs.lean` with one stub for every definition (`definedI`), every claim (`proofK`)
and every set of hypotheses (`satisfiedK`). Run it again after every edit of the article.

**Done when** the build ends with the summary of the certificate (claims may still be
unverified).

## 4. Prove

```sh
python lean/.lake/packages/leanify/scripts/leanify_auto.py ARTICLE.tex --model "claude -p"
```

proves the routine steps by tactics, looks for counterexamples, gives the rest to the
model, and has the kernel check every proof. A second run continues where the first
stopped. To prove by hand, edit `Proofs.lean`:

* `proofK` proves claim `K` from its premises alone: the results and steps it cites, as
  hypotheses `cJ`. Try `leanify_step` first.
* `definedI` and the definedness part of a proof: `definedness [facts]`.
* `satisfiedK` shows that the hypotheses can hold: `leanify_values v₁ v₂ …`.
* A claim that fails at some values: `leanify_counter v₁ v₂ …` proves `refuteK`. Then
  rule 3.

[Tactics](reference.md#tactics) lists them all.

**Done when** no stub ends in `sorry`.

## 5. Make every step standard

A step is *standard* if `leanify_step` closes it, and an *argument* if it needed a longer
Lean proof that the article does not print. A result is *derived* only if all its steps
are standard and its hypotheses are shown to hold together.

```sh
python lean/.lake/packages/leanify/scripts/leanify_diagnostics.py ARTICLE.leanify.json --standard --satisfiable
```

lists the arguments and the open hypotheses. For an argument, propose to the author the
intermediate sentence that the printed proof skips, then go back to step 3.

**Done when** the list is empty, or the author accepts each argument that is left.

## 6. Check the status

```sh
python lean/.lake/packages/leanify/scripts/leanify_status.py ARTICLE.tex
```

says, in the author's words, what is proved, what is false as read, and what is left,
each with its line and sentence.

**Done when** it exits with 0 and `ARTICLE.leanify.md` marks every result *derived*.

## 7. Audit

```sh
leanify audit ARTICLE.tex
```

has Lean's kernel evaluate the compiler on the article, so that Lean's evaluator is not
trusted either. It takes minutes and several GB of memory.

**Done when** the audit passes.

## 8. Hand back

Give the author:

* the diff of the article, edit by edit, with the reason for each;
* the reading of every result (`leanify check ARTICLE.tex --claims`);
* what the certificate assumes: the words without a meaning (`not defined here`) and the
  quoted results, from `ARTICLE.leanify.md`;
* every claim that is false as read, with its values;
* every step that is an argument and that the author accepted.

With `\usepackage[status]{leanify}`, the margin of the PDF marks each result.

## What "fully verified" means

Every result of the article is *derived*: each of its sentences and of its proof is read,
every claim is proved by the kernel from exactly what it cites, every step is standard,
and the hypotheses of every claim hold together. The certificate uses the axioms
`propext`, `Classical.choice` and `Quot.sound`, and the audit passes. What this
guarantees, and what it does not, is in
[What a certificate guarantees](getting-started.md#what-a-certificate-guarantees).
