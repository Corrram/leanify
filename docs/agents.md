# For AI agents

This page is the protocol for an agent that is asked to make a LaTeX article fully
verified with Leanify. Follow the steps in order. Each step ends with a check that says
when it is done.

The work has two levels, and the first comes first:

1. **Verified results.** Every result and definition of the article is read completely,
   and every claim of a result is proved in Lean. This is what a reader of the article
   needs: what it states is true as stated.
2. **Derived proofs.** In addition every printed proof is read, and every result is
   proved from the steps of its proof, sentence by sentence.

Reach the first level for the whole article before you start the second. Hand back an
article of the first level rather than one whose proofs were rewritten until they are
read: the second level is worth what it costs only where the proofs stay the author's
(rule 7). [What "fully verified" means](#what-fully-verified-means) defines both.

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
   author means (`leanify check --claims --definitions`). If they differ, the edit is wrong.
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
7. **Keep the author's voice.** The edited article is still the author's article: a
   reader who never runs Leanify must find every statement as natural as before. Make the
   smallest edit that is read, and try the natural wordings first
   ([Natural wording](#natural-wording)). A theorem cut into a list of bare
   `Suppose that …` sentences, notation replaced by expanded formulas, or a natural
   statement moved into a remark behind a formal one is a worse article, even if it is
   verified. If only an unnatural wording is read, do not settle for it silently: keep the
   author's wording next to it where you can, and report the form that was not read
   (step 8), so that the grammar can learn it.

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

Before editing, save the author's source in a private working folder. Keep
this first copy throughout all three steps. In the commands below,
`ORIGINAL.tex` means that copy. For a multi-file article, keep the complete
tree and use `leanify flatten` on both versions for the visual comparison.

```sh
leanify check ARTICLE.tex --claims --definitions --prose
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

### Natural wording

Before you accept an edit of a result, read the result aloud. Then try, in this order:

* **The author's sentence, unchanged.** Leanify may read it as it is. Check the reading
  (`--claims`): a hypothesis of the sentence before can stay in force, so that
  `If $C$ is increasing, then … . Similarly, if $C$ is decreasing, then …` is read with
  both hypotheses in the second claim. Then the fix is a subject of its own
  (`Similarly, every decreasing $C$ satisfies …`), not a new theorem.
* **Connectives, not repetition.** A second and third hypothesis read as
  `Suppose further that …`, `Suppose moreover that …`, `Suppose in addition that …`
  ([Hypotheses](writing.md#hypotheses-assumptions-cases-contradictions)). Several values in one sentence stay separate claims
  (`Hence $a=1$, $b=2$ and $c=3$.`). A word that starts a new case (`Finally, suppose …`,
  `Assume now …`, `instead`, `on the other hand`) replaces the last assumption: do not
  use it for one more hypothesis.
* **The natural statement first, then the form that is read.** `…, that is, …` keeps the
  author's words and adds the precise ones after them:
  `Let $X\sim F$ and $Z\sim G$ be independent, that is, let $H$ be a distribution function
  with $H(x,z)=F(x)G(z)$ for all $x,z$.` The same holds for a displayed formula followed
  by `that is,` and the display that is read. Compare the reading before and after: it
  must be that of the formal part alone.
* **Only then a rewrite**, and the shortest one. Keep the notation of the article
  (`for a.e. $u$`, `$g_+$`, `$X\sim F$`) wherever a sentence around it is still read.

After a wording edit of an article that is already proved, the readings must not change:
compare `leanify check ARTICLE.tex --json` before and after (the readings, premises and
definitions, not the line numbers). One hypothesis `$A$ and $B$` is not two hypotheses
`$A$`, `$B$` for the proofs, even though it says the same.

`leanify_suggest.py` can propose rewrites with a model and keeps only those that read
([reference](reports.md#leanify_suggestpy)). Check each one against rule 2.

Then fix the vocabulary, so that the reading stays the same as Leanify grows:

```sh
leanify fields ARTICLE.tex
```

prints the line for the preamble (`\usepackage[vocab={…}]{leanify}`).

**Done when**, for the first level, `leanify check ARTICLE.tex --prose` has no warning
in a result or a definition, you have compared every reading of `--claims` and
`--definitions` with its sentence, and you have read every edited result once more as its reader will (rule 7).
For the second level, every proof is read completely as well (`complete proofs: n of n`).
A sentence of a proof that is read only in a wording the author would not write stays as
it is: its result then stays at the first level, and the sentence goes on the list of
step 8.

### Show the author the edits

Generate a local review page once the results parse, even if proofs are still open.

```sh
leanify reader ARTICLE.tex --original ORIGINAL.tex --changes-only
```

Open `article-reader/changes.html`. Review the original and revised passages
in the rendered paper. Follow **Source** to see the exact words changed.
Use the same flattened sources on both sides for an article with included files.

Write `reasons.json` in the private working folder. Copy the two source pins
from the footer and supply **one reason per numbered edit**, in order.

```json
{
  "original": "fnv1a64:…",
  "edited": "fnv1a64:…",
  "reasons": [
    "The checker could not read ‘Whenever’. ‘For every’ binds x over the same positive reals.",
    "Editorial only. This line break keeps the display on the page."
  ]
}
```

Name the exact ambiguity or unread phrase and explain how the new wording
resolves it. For a convention, identify the later uses it covers. Distinguish
optional edits from necessary ones. A warning on the same line alone does
not establish necessity. If the reason is uncertain, say so. If the meaning
changed, ask the author to resolve it. Recheck the reasons after every
source change, including changes to the order of the edits.

```sh
leanify reader ARTICLE.tex --original ORIGINAL.tex --changes-only --reasons reasons.json
```

Check that every edit has its explanation. Link directly to
`changes.html#review-2` for the rendered passage or `changes.html#edit-2`
for its LaTeX. Keep the raw diff too.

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
python lean/.lake/packages/leanify/scripts/leanify_auto.py ARTICLE.tex --original ORIGINAL.tex --reasons reasons.json --model "claude -p"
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

[Tactics](certificates.md#tactics) lists them all.

A result whose proof is not read has no steps to be proved from: its `proofK` proves the
statement on its own, by any Lean proof. The report then says *proved in Lean, as read
from the text*, and the result is verified at the first level.

**Done when** no stub ends in `sorry`. With this the first level is reached: every
result is verified. Check it with step 6 before you go on.

## 5. Make every step standard

This step is for the second level, and for the results whose proof is read.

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

**Done when** it exits with 0: no claim is false as read, and none is left without a
proof (the first level). For the second level, `ARTICLE.leanify.md` marks every result
*derived*. Say in step 8 which level each result has.

## 7. Audit

```sh
leanify audit ARTICLE.tex
```

has Lean's kernel evaluate the compiler on the article, so that Lean's evaluator is not
trusted either. It takes minutes and several GB of memory.

**Done when** the audit passes.

## 8. Hand back

After building the certificate, generate the local reader with the comparison.
`leanify_auto.py --original ORIGINAL.tex --reasons reasons.json` already does this for you. If you
proved by hand or edited the article since then, run

```sh
leanify reader ARTICLE.tex --original ORIGINAL.tex --reasons reasons.json
```

Hand back `article-reader/index.html` with its whole folder. The **Changes**
link opens the comparison. It contains deleted text, including comments.
Keep it private unless the author wants those changes published. Build a
separate public reader without `--original` in a fresh output directory.

Give the author:

* the level that is reached: how many results are verified, and how many of their
  proofs are derived;
* the visual comparison and the diff of the article, edit by edit, with the reason for each;
* the reading of every result (`leanify check ARTICLE.tex --claims`);
* what the certificate assumes: the words without a meaning (`not defined here`) and the
  quoted results, from `ARTICLE.leanify.md`;
* every claim that is false as read, with its values;
* every natural wording that was not read and that you replaced, with the sentence as the
  author wrote it (these are gaps of the grammar, and worth an issue);
* every step that is an argument and that the author accepted.

With `\usepackage[status]{leanify}`, the margin of the PDF marks each result.

## What "fully verified" means

An article has **verified results** (the first level) when every result and every
definition is read completely, every claim of a result is proved by the kernel, and the
hypotheses of every claim hold together. A claim may be proved from the steps of its
printed proof or by a Lean proof of its own; the report says which. Sentences of proofs,
examples and the running text may be unread: they are listed, and no result rests on
them.

An article is **fully verified** (the second level) when, in addition, every result is
*derived*: each sentence of its proof is read, every claim is proved from exactly what
it cites, and every step is standard.

At both levels the certificate uses the axioms `propext`, `Classical.choice` and
`Quot.sound`, and the audit passes. The reader of an article shows both: how many
results are verified, and how many proofs are derived
([an article of the first level](case-study.md)). What this
guarantees, and what it does not, is in
[What a certificate guarantees](getting-started.md#what-a-certificate-guarantees).
