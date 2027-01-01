# Reports and automation

[CLI commands](reference.md) · [Proofs and certificates](certificates.md) · [LaTeX package](latex.md) · [Web reader](web-reader.md) · [Editors and CI](editors.md)

## The reports

An inline bibliography citation at the end of a result credits a source.
The claim still needs a proof. The optional JSON field `attribution`
lists the bibliography keys separately from `cites` and `premises`.
A citation in a result heading follows the [rule for quoted results](writing.md).

`#leanify_certify` writes three files next to the article.

`article.leanify.md` is the report to read: how many claims the article makes and how they
are verified, what the certificate assumes and which claims rest on it, and a table of the
results (sentences read, claims, how they are verified, the same for the proof). It is
rewritten each time the article is compiled or certified, so it is never out of date with
the JSON file.

`article.leanify.json` records every sentence (position, environment, outcome
and, if it failed, why), every definition (name, symbol, Lean value,
well-definedness condition, justification) and every claim (reading, Lean
statement, definedness condition, premises, status, justification, and for an
unverified claim why it is not verified). The status of a claim is `text`
(derived from its citations), `companion` (proved without a compiled proof in
the text), `quoted` (a statement that the article quotes from the literature and
does not prove: an assumption, the axiom `Foo.Quoted.claimK`), `unverified` or
`refuted`. `rests` lists the quoted claims that a verified claim rests on.
`after` lists the sentences before the claim, in its result or proof, that are
not read: its reading may lack a hypothesis of one of them, or keep one that it
ends.
A sentence with `passedOver` has words that no claim says, and `passedOverHeadings` are the
headings before it with a condition in them
([Writing for Leanify](writing.md#words-that-no-claim-says)).
A sentence with `standing` belongs to the running text (`Throughout, let $G$ be a
group.`) and is stated again in front of a result, or of a definition, that uses its
letters. For counting, skip these: the sentence itself is in the list too.
`notDefined` lists what the article uses without defining it
([Writing for Leanify](writing.md#notions-that-the-article-does-not-define)),
`takenAsGiven` the notions that it defines in sentences that are not read
([Writing for Leanify](writing.md#notions-that-the-article-defines-in-words-that-are-not-read)),
`readFromVocabulary` those of them that are read with the meaning of the vocabulary,
and a definition that is such a quantity has `undefined`. `axioms` are the standard
three and the quoted claims. A claim of status `text` has a `step`,
`standard` or `argument`, and a claim with hypotheses has `hypotheses`,
`shown` or `open`, and `hypothesesOf`, the claim that stands for them and has the
Lean statement `satisfiable`; `refuted` marks a claim under a hypothesis that its
proof refutes
([What a verified claim does not say](certificates.md#what-a-verified-claim-does-not-say)).
`sourceHash` pins the article, and `leanify` is the version that read it.

`article.leanify.tex` holds, for `leanify.sty`, the status of every labelled
result, a summary, the version, and the formal reading of every definition and
of every statement (`\leanifyreadings` prints them).

### `leanify_diagnostics.py`

```sh
python .lake/packages/leanify/scripts/leanify_diagnostics.py article.leanify.json \
    [--verified] [--strict] [--prose] [--standard] [--satisfiable] [--pin Compiled.lean] [--relative-to DIR]
```

Prints the findings of a report in editor format: a refuted claim is an error,
an unverified claim and a sentence that did not compile are warnings, and so is
a verified claim that follows a sentence which is not read (`verified as read`). With
`--standard`, a verified step that the standard tactic does not close is a
warning, and with `--satisfiable` a claim whose hypotheses are not shown to
hold together (once for each set of hypotheses). The exit status is 1 if the article changed after it was
certified, if a claim is refuted, with `--verified` if a compiled claim is not
verified, and with `--strict` on any warning. `--pin` updates the pin in the
Lean file instead.

### `leanify_suggest.py`

```sh
python .lake/packages/leanify/scripts/leanify_suggest.py ARTICLE.tex --hook CMD \
    [--vocab FIELDS] [--proofs] [--jobs 4] [--rounds 2] [--apply] [--leanify EXE] [--guide FILE]
```

Suggests an edit for each sentence that Leanify cannot read. `CMD` (a model
behind a small wrapper, usually) gets one sentence at a time as JSON on its
standard input: the sentence, the finding, its environment, the sentences before
and after it, the guide `docs/writing.md`, and the instructions. It prints the
LaTeX that replaces the sentence, or nothing.

A suggestion is kept only if the check then reads every sentence of it, and
still reads every sentence it read before. A suggestion that is not kept goes
back to `CMD` with the reason, `--rounds` times. So the hook never tells Leanify
what a sentence means: the grammar reads the rewritten sentence as it reads any
other, and the script prints its formal reading next to the edit:

```
draft.tex:77: corollary
  - The function $f$ attains its minimum on $(0,\infty)$ at $1$.
  + For every $x\in(0,\infty)$, $f(1)\le f(x)$.
    reads as: \forall x\in \mathbb{R}\text{ with }0<x,\ f(1)\le f(x)
```

Whether the new sentence still says what you meant is yours to judge. The script
writes the kept suggestions as a diff, `ARTICLE.leanify.diff`, and changes the
article only with `--apply`. The targets are the sentences of results without a
reading and the sentences that failed, in the article and the files it inputs
(not an undefined symbol: its fix is where the symbol should be defined);
`--proofs` adds the sentences of proofs. The exit status is 1 if a target is left
without a suggestion.

### `leanify_prove.py`

```sh
python .lake/packages/leanify/scripts/leanify_prove.py ARTICLE.tex [--proofs Proofs.lean] \
    [--hook CMD] [--jobs 4] [--rounds 1] [--timeout 900] [--dry-run]
```

Fills in the stubs of `Proofs.lean` that still end in `sorry`. It builds the
article first, and adds a stub for every claim and every set of hypotheses that
`Proofs.lean` does not mention yet (after an edit of the article; `--no-stubs`
leaves the file as it is).

* **Tactics, no model.** For every open claim it tries `leanify_step` first, the
  tactic by which the certificate measures a step: a proof by it is a `standard`
  step. Then it tries a fixed portfolio: it
  introduces the premises and the claim's variables and hypotheses, applies each
  premise to them, splits conjunctions, and closes the goal with `assumption`,
  `linarith`, `positivity`, `ring`, `field_simp; ring`, `norm_num` (unfolding the
  article's definitions), or each conjunct in turn; then, for what is left,
  `nlinarith`, `aesop`, `grind` and `tauto`. All candidates go into one Lean
  file under `.lake/leanify-prove/`, which Lean elaborates once, and the first
  candidate of each claim that elaborates without an error replaces its `sorry`.
* **A hook, optional.** `--hook CMD` gives every claim still open to `CMD`, one
  at a time and `--jobs` in parallel, as JSON on its standard input: the claim, its
  formal reading, its Lean statement and definedness condition, its premises
  (available as `cJ`), the sentence and the sentences of the proof around it, the
  article's definitions, the stub, and the errors of the last attempt. `CMD`
  prints the tactic block of a proof (the lines after `:= by`; the stub's first
  two lines are added if missing). Each block is checked the same way, and
  `--rounds 2` gives `CMD` the errors of a failed block for a second try. A
  model behind `CMD` proves single steps with their premises in context, not
  whole theorems.

* **Counterexamples.** A claim that no tactic proves may be false. The script
  tries `leanify_counter` on it with simple values and with the numbers of its
  statement (the ends of its ranges), and for a claim that fails there it writes
  `refuteK` in place of the stub, with the values in a comment:
  `claim 2 (line 64) is false as it is read: at x = 1`. Lean checks the
  refutation like a proof (`--no-refute` skips this). A claim that fails as it is
  read is either false or read with a hypothesis missing: both are for the author
  to see.

The last line counts what was proved by the standard tactic, by other tactics and
by the hook, what is false as read, and what is still open.

The stubs `satisfiedK` are filled in the same way: the script tries a few values
for the variables of the statement (`leanify_values 1`, `0`, `2`, `1 2`, …) and,
with a hook, asks it for values (`"kind": "witness"` in the JSON).

A candidate counts only if Lean says that its theorem is proved without `sorry`
(`#print axioms`), so a run that stops early accepts nothing. Nothing is written that Lean has not accepted, and `lake build` checks every
proof again, with the citation audit. Proofs are cached by the statement they
prove (`.lake/leanify-prove/cache.json`), so after an edit only what changed is
proved again. The exit status is 1 if a claim is still open or false as read.

### `leanify_hook.py`

```sh
python .lake/packages/leanify/scripts/leanify_prove.py ARTICLE.tex \
    --hook "python .lake/packages/leanify/scripts/leanify_hook.py --model 'claude -p'"
```

A ready hook for `leanify_prove.py` and `leanify_suggest.py`. It writes the task
that the script gives it as a prompt and passes it to `--model CMD` (or
`$LEANIFY_MODEL`): any command that reads a prompt on its standard input and
prints the answer of a model, such as `claude -p`, `llm -m MODEL`,
`ollama run MODEL`, or a script around the API you use. `--show` prints the
prompt instead. What the model answers is not trusted: Lean checks every proof,
and the check reads every suggested sentence.

### `leanify_auto.py`

```sh
python .lake/packages/leanify/scripts/leanify_auto.py ARTICLE.tex [--model CMD | --hook CMD] \
    [--vocab FIELDS] [--name NAME] [--leanify EXE] [--jobs 4] [--rounds 2] \
    [--original ORIGINAL.tex [--reasons FILE.json]]
```

From the article to its certificate in one command, as far as that goes without
you: `leanify certify` (the project and the statements of the present text),
`leanify_prove.py` (tactics, counterexamples and, with `--model` or `--hook`, a
model), `leanify certify` again (the kernel checks every proof that was written),
and `leanify_status.py`. A second run continues where the first stopped. The exit
status is 0 if nothing is left to do.

### `leanify_status.py`

```sh
python .lake/packages/leanify/scripts/leanify_status.py ARTICLE.tex [--all] [--leanify EXE] [--vocab FIELDS]
```

Where the article stands, in the words of its author, not of Lean:

```
article.tex: read by Leanify 0.16.0

What Leanify reads
  50 sentences: 10 read as mathematics, 0 with a finding, 40 running text
  1 definition, 7 claims (3 statements of results, 4 steps of proofs)

Where the claims stand
     3 proved from exactly the sentences and results they cite (3 by routine steps, 0 by a longer Lean argument)
     1 proved by a Lean proof that the text does not spell out
     1 false as read
     2 without a proof
     1 of 1 definition shown to be well defined

What is left to do
  line 64    Theorem thm:bound: the statement is false as Leanify reads it: it fails at x = 1.
             “For every $x\in(0,\infty)$, $f(x)>2$.”
             → Correct the statement (a strict inequality, the end of a range, a missing
             hypothesis). If you meant something else, compare the reading: `leanify check --claims`
             shows claim 2.
  line 77    Corollary cor:min: the statement has no proof yet (claim 5).
             “For every $x\in(0,\infty)$, $f(1)\le f(x)$.”
             → Nothing to do here: it uses claim 2, which is false as read. Correct that one first.
```

Every item names its line, quotes its sentence and says what the author can do.
The steps that are verified but not routine are listed last: nothing is wrong
with them, and an intermediate sentence in the printed proof would make each
routine. For an article without a certificate of its present text, the script
runs the quick check instead (no Lean needed) and says what a certificate would
have to prove: how many claims and definitions, and which sentences are not read
yet. The exit status is 0 if nothing is left to do.
