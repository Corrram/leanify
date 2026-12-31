# Leanify: notes for agents and contributors

This file says what Leanify is for and which requirements every change must keep.
Read it before changing the grammar, the elaborator, the vocabulary or the LaTeX
package.

## Purpose

A Lean formalization of a mathematics paper is offered as evidence that the paper
is correct. Two questions decide whether it is:

1. **Is the Lean statement the paper's statement?** Today a reader compares two
   texts in two languages by hand. The Navier–Stokes blowup paper shows how this
   fails: its Lemma 8.6 needs four derivatives, the Lean theorem behind it five,
   and both texts look right.
2. **Is the printed proof the proof that was checked?** A correct Lean proof says
   nothing about the argument the paper prints.

Leanify removes the second text. It reads the article's own LaTeX, in ordinary
mathematical English, and compiles every definition and claim into a Lean
statement over Mathlib. The statements are the compilation of exactly that source,
by one fixed Lean function, and the source is pinned by its hash. A printed proof
is compiled sentence by sentence: each step is a claim that may use only the
steps before it and the results that its proof has cited so far.

For an author, Leanify is three steps:

1. **Compile the article as it is**, with `\usepackage{leanify}`. Leanify
   translates the mathematics by fixed grammar rules and reports, as LaTeX
   warnings at their lines, every sentence it cannot read and every word or
   symbol whose meaning the text leaves open.
2. **Edit minimally** until the warnings are gone: usually one convention
   sentence (`We write $A\subset B$ if $A\subseteq B$.`, `Throughout, $C$ and
   $C_m$ denote positive constants.`) rather than changes to the results.
3. **Prove the compiled statements**, by hand or with AI, against the obligations
   Leanify generates. The certificate then marks every result as checked.

What the certificate establishes: every certified claim holds in Lean, and it is
the reading of the printed sentence under the documented grammar and the
vocabulary the article names. A proof whose sentences are all read is checked
step by step, so a wrong or mistyped step does not go through. Sentences Leanify
cannot read are reported, never certified; a result is only as checked as its
mark in the margin says.

The goal is certainty about the paper: its results are correct, and its printed
proofs prove them, with no mathematical typo left. Certainty has four parts, and
a change may not weaken one of them:

* **The claims are true.** Every certified claim is proved in Lean and checked by
  the kernel, from the axioms `propext`, `Classical.choice` and `Quot.sound` alone.
* **The claims are the paper's.** The reading of a sentence is fixed by the
  grammar and the vocabulary, it is printed (`\leanifyreadings`, the reports), and
  it is the reading of the pinned source. The compiler is run by Lean's evaluator;
  `leanify audit` has the kernel evaluate it too.
* **The proofs are the paper's.** A step may use only the steps before it and the
  results that its proof has cited so far, and the report says whether one fixed
  tactic closes it (`leanify_step`) or a longer Lean argument was needed that the
  paper does not print.
* **Nothing is true for an empty reason.** The hypotheses of every claim are asked
  to hold together (`satisfiableK`), except those a proof makes in order to refute
  them. A result is marked *derived* only if all of this holds for it.

The trusted base is Lean's kernel, Mathlib, the grammar (what a sentence means),
and the Mathlib meanings of the core language (`Leanify/Denote.lean`) and of the
vocabulary's constants. For a claim about a type that the article binds (`Let $G$ be a
group`, the field `types`) it is also the translator (`Leanify/Translate.lean`), which
writes the Lean statement of such a claim: the kernel does not tie that statement to
`denote`, as it does for every other claim. `tests/Types/Statements.lean` (and `tests/TypeMaps`, `tests/TypeDefs`, `tests/TypeModules`, `tests/TypeSeqs`, `tests/TypeComplex`, `tests/TypeKinds`, `tests/Verbs`) compares its
statements with the ones written by hand, and a change of the translator has to keep
that file building.

## Requirements

These hold for every change. A feature that cannot meet them is not added.

### Meaning

1. **The printed text fixes the meaning.** There are no hidden annotations,
   invisible macros or side files that change what a sentence means. A meaning
   comes, in this order, from the article's own definitions and convention
   sentences, the longest matching phrase, the declared type, and the fields of
   the vocabulary the article names (printed by `\leanifyreport`). Otherwise
   Leanify refuses. See `docs/vocabulary.md`. The option `notions` of the package
   is no exception: it gives a noun *no* meaning (a type of which Lean knows
   nothing), every report lists these nouns as not defined, and the article reads
   as before.
2. **Never guess.** Every construction has exactly one documented reading. A
   sentence is read completely or it is prose; a partial match is never
   accepted. A word with several meanings, or a symbol such as `\subset`, is
   refused with a warning that names the edit that resolves it.
3. **A definition is read completely or not at all.** Leanify does not certify
   a definition with an unread condition, not even one marked as unread.
4. **No junk values.** Partial operations carry their definedness: division,
   logarithms, derivatives, limits, suprema, norms and integrals are defined only
   where they exist (`Tm.defined`, descriptions `.the`). A bound on a norm or an
   integral asserts that it is finite, wherever the bound stands. A claim asserts
   that it is meaningful and that it holds. Never denote a quantity by a Mathlib
   expression whose value is 0 when it does not exist (the Bochner integral of a
   non-integrable function, the supremum of an unbounded set). An integrand has to
   be integrable and defined at almost every point (`Prim.ae`), not at every
   point: the integral does not depend on a set of measure zero, so no value that
   is not defined enters it. A function that is written out and applied (a
   derivative at a point, a combination of functions at a point) has to be defined
   at its argument, not everywhere. A class that an article describes by a condition (`the
   class of functions $f$ with $\int_0^1 f(x)\,dx=0$`) has the objects for which
   the condition is meaningful and holds; it does not ask that the condition be
   meaningful for every object.
5. **Quantifiers as mathematicians mean them.** Implicit quantifiers (generic
   constants, `\ll`, "uniform in", "for every … with …") are read from the
   article's convention sentences, and their order is the one those sentences
   state. The dependence of a constant is part of the statement.

### Generality and minimal edits

6. **General language, not one paper.** Every construction is ordinary
   mathematical English or notation that occurs across fields. A feature is
   motivated by a paper but designed and tested for many: give it examples from
   other areas in its test article, and document it in `docs/writing.md`.
7. **Prefer extending the grammar to asking for edits.** If careful authors
   write it, Leanify should read it. An edit is asked for only where the text
   leaves a meaning open; then the warning says what to write.
8. **Conventions once, not edits everywhere.** A convention stated in one
   sentence (notation, generic constants, words that stand for other words, a
   relation symbol for another) holds for the rest of the article.

**Natural phrasing is part of 7.** An article that was edited for Leanify must read
as its author wrote it. When you verify an article (`docs/agents.md`, rule 7), compare
each edited result with the original as prose, not only as a reading: no lists of bare
`Suppose that …` sentences, no notation expanded into formulas, no natural statement
moved behind a formal one. Wordings that worked in the xi-tau article of
`lean-verifications` (Leanify 0.10): `Suppose further / moreover / in addition that …`
for further hypotheses, and `NATURAL, that is, FORMAL` for a sentence or a display.
Forms of careful authors that were *not* read there, and that the grammar should learn
rather than the author unlearn:

* `…, and hence $C$ is SI.` after a clause that is not read: the claim is lost with it.
* `for a.e. $u\in(0,1)$` after a condition (now written `$\lambda(\{…\})=1$`).
* `Let $X\sim F$ and $Z\sim G$ be independent.` with `\mathbb{P}(X>Z)` and
  `\mathbb{E}[…]` in the field `unitsquare` (now a joint distribution function `H`
  with `P_H`, `\mathbb{E}_H`).
* `Both inequalities are sharp:` before the statement of what sharp means.

Two forms of this list are read since 0.16: `If $C$ is A, then … . Similarly, if $C$ is B,
then …` (the second condition takes the place of the first one, `docs/writing.md`, "Letters
that several sentences share"), and sentences that begin with `However,`, `But` or
`In contrast,` ("Natural wordings").

### Certification

9. **The compiler is a Lean function that the kernel can evaluate.**
   `compileArticle` is a total Lean function. `#leanify_article` runs it with
   Lean's evaluator (as native code, `LeanifyNative` and the libraries below it: seconds per article)
   and records the source and the result;
   everything that is proved is proved from that result by the kernel. `leanify
   audit ARTICLE.tex` (`set_option leanify.kernel true`) has the kernel evaluate
   the compiler itself, stage by stage by `Eq.refl`, and confirm the document the
   project was built with: Lean's evaluator is then not trusted either. CI runs the
   audit on the test articles. So that it keeps working, everything on the compile
   path must reduce in the kernel:
   * recursion is structural, or bounded by a fuel argument;
   * no `termination_by`/well-founded recursion, `partial`, `implemented_by` or
     `extern` on the compile path;
   * recursion through a nested list (a `List Clause` inside a `Clause`) uses a
     mutual structural function, never `xs.mapM f` with `f` the function being
     defined: that silently turns the definition into well-founded recursion,
     and the audit then fails with
     `(kernel) declaration type mismatch, 'Foo.run0'`.
   After a change on the compile path, run the audit on the test articles, not
   only the checker.
10. **Nothing that is proved rests on evaluation.** The certificate, every
    verified claim, every refutation and every `satisfiedK` depend on the kernel
    and the three standard axioms alone: no `native_decide`, no `sorry`, no other
    axiom. Only the compilation of the article is evaluated, and the audit removes
    that.
11. **A reading may not make a step empty.** A hypothesis of a proof (an
    assumption, a case, the hypothesis of an induction) is a hypothesis of the
    claims made under it, by a documented rule that says where it ends. Such a rule
    can be applied to a text that meant something else, and a step under hypotheses
    that contradict each other is then true whatever it says. So every claim with
    hypotheses gets the obligation that they hold together, unless the proof
    refutes them, and a result with an open one is not *derived*.
12. **A field is data.** A vocabulary field is a list of phrases, symbols and
    adjectives with their types and the names of their Lean meanings (declarations
    of Mathlib, or definitions in a module the field names). The model of an
    article's vocabulary is built from these names; the kernel checks their types.
    A notion of one subject belongs to its field, not to the core language
    (`Prim`): the core is real analysis that every article may use. A type of one
    subject is a base type of its field too: `[0,1]` as a type of its own, with its
    integral and its Lebesgue measure, is data of the field `unitsquare`
    (`Vocab.intervals`), and without that field `[0,1]` is a set of real numbers
    like any interval. A change of the core or of a field may not change the Lean
    statements of the articles that do not use what changed: compare them
    (`tests/Square` states an article of that field; its `check.txt` has the
    readings and what each needs in order to be meaningful).

### The LaTeX package

13. **The typeset article does not change.** Without options, `leanify.sty`
    changes nothing on the page. It runs an external program only with
    unrestricted shell escape: the checker of the Lean project the article lies
    in (`lake`, or its executable), the checker that the option `exe` names, or
    else `leanify` on the `PATH`; otherwise it runs nothing. An article in no Lean
    project gets one from the checker, the folder `lean` next to it (not with
    `project=false`): three small files, and a compile fetches and builds nothing
    for it. Where there is no checker, such an article compiles without a
    warning, as it does on a server. The
    package runs one command, `leanify tex`, and reads its records
    (`\jobname.leanify.out`): what to check, build, make or report is decided in
    `LeanifyCli.lean`, not in TeX. Typesetting needs only `mathtools` and `amssymb`. The package is on
    CTAN; `scripts/ctan.sh` builds the upload, and `scripts/ctan.sh validate` and
    `upload` submit it. CTAN takes an update only under a new version, which
    it wants as number and date (`0.7 2026-11-10`, as the script sends it), so a change
    of the package that is to be released changes the version in `\ProvidesPackage`,
    `tex/README.md` and `tex/leanify-doc.tex`, and these documents describe every
    option of the package.
14. **Findings are LaTeX warnings at their lines**, in plain words, with the
    likely fix: the undefined symbol, the unknown noun, the ambiguous word, and
    the sentence that would define it. A finding names a cause only if it is one:
    a noun is named only if Leanify does not read it where it stands (the checker
    compiles `Let $x$ be a NOUN.` to find out), never because it follows `be a`.

15. **Nothing is assumed silently.** What an article uses without defining it is an
    `opaque` constant, and what it quotes without proving it is an axiom
    `Foo.Quoted.claimK` that the certificate prints and the reports count. A claim
    that rests on a quoted result says so. There is no other way for an
    unproved statement to count. A claim that follows a sentence of its result or
    proof which is not read is read without what that sentence says: the reports
    name it (`after`) and count it apart from the verified claims
    (`Doc.unreadBefore`).

## Working on the code

| Path | Contents |
| --- | --- |
| `Leanify/Lex.lean`, `Segment.lean`, `Math.lean` | lexing, sentences, formulas |
| `Leanify/Grammar.lean` | the sentence constructions (each with one reading) |
| `Leanify/Wording.lean` | other wordings of a definition or a statement (`definitionForms`, `statementForms`): a function from a sentence to sentences that are read, tried only where the sentence has no reading. Each matches the whole sentence. It compiles in seconds, so add a wording here rather than in `Doc.lean` |
| `Leanify/Natural.lean`, `Compose.lean`, `Marks.lean` | natural wordings. `Natural` turns a sentence without a reading into sentences with the same meaning, one small step at a time; `Compose` reads statements made of statements (`and`, `or`, `if`, `unless`, ranges at the end) and refuses those with two groupings; `Marks` tells a name such as `x'` from an operation. A new step needs a row in `docs/writing.md`, an example in `tests/NaturalWordings` (a refusal in `tests/NaturalRefused`) and a pair in `tests/wordings.txt` |
| `Leanify/Elab.lean`, `Doc.lean` | the readings: formulas and clauses to core terms, the article to a document |
| `Leanify/Syntax.lean`, `Denote.lean` | the core language and its Mathlib meaning |
| `Leanify/Vocab.lean`, `Library/` | vocabulary fields (data), the core vocabulary (`Library/Core.lean`), the Lean meanings of the fields' constants, the field registry. A notion's argument domains go both in `doms` and in its value's `lamT` (`Build.dom1/2/3`), so that a definition made from it is well defined and each use asks for them. `Fields.bundles` is a tree: `math`, its realms (the bundles that it names) and their areas; every field is in a realm, and a bundle may not contain two fields that give a phrase different meanings, except a notion whose meanings take arguments of different types (`Fields.resolvedByType`; `theMeaningBy` picks by the arguments, a `We write` definition by a noun before its letter), a modifier whose meanings take variables of different types (`dense in $v$` of a set and of a topology), and a noun whose meanings have different complements, one of them none (`vector space over $K$` and `vector space`, `vector in $V$` and `vector`: `Fields.collisions`) (`lake exe glossary --bundles`, `tests/bundles.py`). `Build.dom4` for a domain about three arguments before |
| `Leanify/Meta.lean`, `Readable.lean`, `Certify.lean` | the commands `#leanify_article` (with the kernel audit), `#leanify_semantics`, `#leanify_certify` |
| `lakefile.toml`, `scripts/lake_libs.py` | the checker is four libraries. Three have the modules that import no Mathlib: `LeanifyBase` (what the vocabulary is written in), `LeanifyVocabulary`, and `LeanifyNative` (the compiler, the reports). Lake compiles them to native code, and Lean loads it to build an article; they are three because Windows allows 65,535 symbols in one library. `Leanify` has the modules that import Mathlib. Lake tells the modules of a library by their names, so all list theirs: after a new module, or a new import of Mathlib, run `python scripts/lake_libs.py --write` (`ci.sh` checks the lists). Keep Mathlib out of the compile path: a module that imports it is interpreted again |
| `LeanifyAudited/Types.lean` | the vocabulary of the field `types` as a literal that the kernel has checked (`#leanify_vocabulary`); `leanify audit` imports it for an article with this vocabulary alone, and `ci.sh audit` builds it first |
| `Leanify/Check.lean`, `LeanifyCli.lean` | `lake exe leanify check/certify/audit/init/prepare/flatten/tex`; `Leanify.version` |
| `Leanify/Tactic.lean`, `Integers.lean` | `intro_premises`, `definedness`, `leanify_values`, `leanify_counter`, and `leanify_step`, the measure of a standard step (a change of it changes the reports) |
| `scripts/` | `ci.sh` (the checks of the repository, which CI runs), `check_wordings.py` (generated sentences with a known meaning, `scripts/wordings/`: run it after every change of the grammar), `check_effects.py` (changes each relation of the formulas and reads the text again: a relation without an effect on the reading may be a lost condition; read its list after a change of the grammar), `leanify_suggest.py`, `leanify_prove.py` (a hook proposes, the checker or Lean decides; counterexamples by `leanify_counter`), `leanify_hook.py` (a model behind a hook), `leanify_auto.py` (certify, prove, certify, status), `leanify_status.py` (what is left, for the author), `leanify_diagnostics.py` |
| `tex/leanify.sty` | the LaTeX package |
| `tests/`, `examples/` | test articles, each compiled and audited by the kernel in CI |

A change is finished when `bash scripts/ci.sh` passes. It is what CI runs
(`.github/workflows/lean.yml`). The checker builds once. The certificate jobs share the
Mathlib build. `bash scripts/ci.sh build-plan` chooses the number of jobs from the selected
libraries, aiming for at most 256 per job (`BUILD_SHARD=K/N`, up to eight jobs at once).
Six jobs compare the saved readings and bundles (`READING_SHARD=K/6`), each with another
sample of the generated sentences (`check_wordings.py --sample K/25`), and one job
checks the glossary and author workflow. The kernel checks the shared vocabulary
in a separate job (`bash scripts/ci.sh audit-prepare`). Nine audit jobs reuse it after
Lake checks its dependencies (`SHARD=K/9 bash scripts/ci.sh audit`). They need only
the native compiler and the compiled articles. Pull requests sample the ledger
(`BUILD_SAMPLE=10`, `AUDIT_SAMPLE=100`) and include directly edited articles, subject
to the audit memory budget. A change confined to ledger fixtures skips unrelated
ledger fixtures. Main and on-demand runs use the full lists, and the nightly run
covers the audit. CI keeps the build of the checker across runs, and two small records: the
certificates that passed (`CERT_CACHE`, `scripts/certificate_cache.py`) and the audits that
passed. Each has a key of everything it reads, so what has not changed is not done again, and
the job `remember` puts the records of the parallel jobs together. A run on demand builds
every certificate. Most of the time of a small certificate is the import of Mathlib, so the
build certifies the articles of the ledger sixteen in one Lean process
(`scripts/certify_packs.py`, `CERT_PACKS` processes at a time, 0 for none): the same commands,
each file in a section of its own, and each report has to be the committed one. An article
whose files reach beyond themselves (an instance, an attribute, a notation), or whose pack
fails, is built by Lake. The certificates' own builds are not kept: they filled the ten gigabytes
of the repository's caches and pushed the records of the audits out.
On a standard hosted runner each shard audits one article at a time. A larger
`AUDIT_RUNNER` uses the memory-based concurrency in `scripts/ci.sh`.

The script reads what to check from the repository:

* every `[[lean_lib]]` of `lakefile.toml` builds (the checker, and the certificates
  of the test articles);
* every `check.txt` is the output of `leanify check` on the article next to it, with
  the options in `check.args` (`bash scripts/ci.sh update` regenerates them and
  `docs/glossary.md`: review the diff);
* the proofs of the test articles are as their steps say (verified, standard, no
  empty hypotheses), and the kernel audit passes on every article with a
  `Compiled.lean`: after a change on the compile path, look at this part;
* the build leaves the committed reports (`article.leanify.json`) and pins as they
  are.

And when:

* an edited test article has its pin updated
  (`lake exe leanify prepare ARTICLE.tex --lean Compiled.lean`);
* a new test article has a `lean_lib` in `lakefile.toml`, and a `check.txt` with its
  `check.args` (nothing else names it);
* `docs/writing.md` documents each new construction with an example;
* a change of a reading or of the reports has a new `Leanify.version` (the same in
  `lakefile.toml` and `leanify.sty`): a reading is the reading of a version. A
  version is released by its tag `v` + version (`v0.7.0`), which the maintainer
  creates: the project of a released checker requires that tag, and the release
  workflow refuses a tag with another name;
* the Lean statements of the articles that do not use what changed are the same as
  before (rule 12).

### What the build costs

Measured in December 2026 on 32 threads (Windows), all 330 articles after a change of the
compiler:

* When Lean interpreted the compiler, the build took 51 hours of processor time (4 h 20 min
  with 12 processes). Of the 200 s of a `Compiled.lean` of the field `types`, 194 s were
  interpretation, 80 s of them the vocabulary, which every file of an article builds again.
  Elaboration and the kernel took less than a second. The checker read the same article in 9 s.
* With the compile path as native code (then one library), the same build takes 11 hours of
  processor time, 23 minutes with 32 processes. `GapCatOY1`, the slowest article, went from
  1320 s to 137 s. Every report came out as it was.
* What is left is spread evenly: `Article.lean`, `Proofs.lean` and `Certified.lean` take
  about 30 s each, much of it the import of Mathlib and the elaboration of the statements.
* A Lean process that imports Mathlib holds 3 GB. On Windows more than about twenty at a time
  fail to read their imports; `ci.sh` limits the threads there (`LEAN_NUM_THREADS`).
* Work with `bash scripts/ci.sh quick` (the checker, the readings, the changed articles) and
  run the whole build once, at the end. `bash scripts/ci.sh update` builds the checker first.

### What the audit costs

Measured in December 2026 (`leanify audit`, one article, with `leanify.timing`):

* The kernel runs the compiler about a thousand times slower than Lean's evaluator: one
  to two seconds for a sentence of a plain article (`tests/Graphs`: 76 sentences, 95 s),
  three to five for one of the field `types`. Almost all of it is the steps
  `sentences chunk i`; lexing and the rest take seconds.
* Memory: 1.6 GB are the imported libraries (shared between audits). The rest is what the
  kernel holds while it checks one step, and it is freed after the step. It grows with the
  sentences of a step and with the vocabulary: `tests/Graphs` peaks at 3.7 GB with eight
  sentences in a step and at 2.5 GB with two, in nearly the same time, so `leanify audit`
  sets `leanify.chunk 1`, one sentence in a step (and `Elab.async false`, so that the steps are checked one after
  the other). An article of the field `types` peaked at 4.5 to 6 GB before round 5, and
  `tests/Default` (every field) at 5.4 GB; CI plans 7 GB for each audit.
* A type that a sentence binds reads every entry written for every type at it
  (`Vocab.instancesFor`), and the kernel holds what it reduces until the step is checked:
  memory follows the kernel's time, about 150 MB a second. With some 3000 such entries
  (round 3 of the field `types`), looking up the classes that each constant needs in the
  list `constNeeds` cost 270 s and about 40 GB for one bound type; `NeedsTree` looks them up
  by the binary digits of the constant, and one bound type costs about 30 s.
* Each step evaluates the vocabulary again: the kernel keeps nothing from one step to the
  next. A list with a value for every constant that is written as a function of each number
  (`(List.range n).map fun i => if i == … else if l.contains i …`) costs that function for
  every constant in every step: `constIncl` of the field `types` cost about 60 s a sentence.
  Such a list is built from a `NatTree` of its rules (`NatTree.toList`); a sentence then costs
  10 to 30 s. `tests/GapScalars` peaks at 18.7 GB and `tests/GapCatU7` at 12 GB (they were
  stopped at 40 GB before both changes), most of it in the step that binds the types.
  Look for such linear lookups on the compile path first.
* Within a step the kernel reduces an expression once (it caches what it reduces, by the
  expression). The step that binds the types calls `instancesFor` about a dozen times (each
  type, each map, `pairsAt`), and each call looked at every generic entry read at its types,
  about 8 s a call. `instancesFor` now checks an entry on its own terms (its parameters,
  `Tm.constsAt`, `Tm.globsAt`, which are the same in every call) and reads at the types only
  the entries that pass: a call after the first costs less than a second. So compute what does
  not depend on the call apart from what does.
  The first call costs more than before (each term is traversed whole): `tests/GapScalars`
  (three types, five maps) now takes 180 s for its steps and peaks at 14.4 GB (chunk 0: 87 s,
  from 117 s and 18.7 GB); `tests/GapCatU7` (fewer calls) is as before, 66 s and 12.6 GB.
  The rest of chunk 0 is the first call, the literal of the entries read, and the sentences.
* So an article of the field `types` stays small (see `mathlib-gap/README.md`), and the key
  of an audit (`audit_keys` of `scripts/ci.sh`) has the vocabulary as a value: a change of
  one field audits the articles that read it again, and no others.

Tried and not kept:

* Leaving out, of the entries written for every bound type, those with a word that the
  article does not have: 30% less time and 20% less memory for an article of the field
  `types`, but one reading of 1464 changed (a word that begins an entry is told from a
  word that begins none, also where the rest of the entry is not there). Keeping an entry
  with any of its words changes no reading and saves nothing.
* The vocabulary as a literal that the kernel evaluates once: nothing for a small
  vocabulary, and the kernel runs out of memory on the whole one, which the steps
  evaluate only in part. (Measured again in December 2026 with the vocabulary of round 5,
  and kept: see below.)

Measured again in December 2026, after round 5 (`tests/GapOrder`, 70 sentences, 18 bound
types; `set_option Elab.async false`, else `leanify.timing` measures only the elaboration
and the kernel's work is done later):

* 52 minutes and 31 GB. A step that binds a type takes 80 to 225 s (14 to 31 GB), one that
  binds none 11 to 45 s. A single bound topological space costs the kernel 30 s
  (`instancesAt`): it reads all 4567 entries written for every type, and about one in ten is
  kept.
* The vocabulary of the state grows from 248 entries to 14465, more than half of them about
  two of the bound types (`pairsAt` reads the entries about pairs of types at the new type
  and every type bound before it, also the types of earlier results). Every later step scans
  these lists. The cost of an article of the field `types` grows with the square of its
  bound types.
* The kernel rebuilds the vocabulary in every step (`Fields.select`, the lists of its
  constants: about 10 s in a step of the field `types`) and the tree of the classes that the
  constants need (`needsTree`, another 10 s). The audit now checks the vocabulary once as a
  literal (`Foo.vocabValue`, `Foo.vocabEq`: 30 s for the field `types`), and the steps start
  from that literal: a step that binds no type takes about half the time.
* Still to do: the entries about pairs read only for types that a sentence can use together.

Measured in December 2026 on `tests/GapDeviceX2` (18 results, 48 sentences, 18 bound types):

* A step that binds a type computed, for each of the 3641 entries written for every type, its
  parameters (`Tm.parsInto`: 9 s with the vocabulary as a literal), the constants it uses
  (6 s), and the tree of `constNeeds` (5 s), in every such step again. The vocabulary now
  has them computed once (`Vocab.prepare`, at the end of `Fields.select`: `Generic.info`, the
  `EntryInfo` of each entry, and `Vocab.needsT`), and the kernel computes them where it
  checks the vocabulary literal: that check takes 57 s instead of 40, and the steps take 43% less
  time (the first 19 steps 1395 s instead of 2454 s; the whole audit 37 minutes). No reading
  changed.
* Memory did not go down with the time: the peak is 62.7 GB (64 GB before), in the step of
  the eleventh result (`linearcharpoly`, a field, a vector space and a map). That step adds
  4353 entries to the 16556 of the state, 2513 of them about pairs and maps with types that
  earlier results bound and this one does not use. Such an article needs the entries about
  pairs read only for the types a sentence can use together (above), and until then its
  cost is in `tests/audit-costs.txt`.

Measured after the lookups, the parts and the stages below (December 2026; peak working set
on Windows, one sentence in a step, before and after):

| Article | | Before | After |
| --- | --- | --- | --- |
| `tests/GapCatU8` | 8 sentences, 1 type | 166 s, 8.1 GB | 238 s, 2.4 GB |
| `tests/GapMonMO1` | 24 sentences, 4 types | 2188 s, 99.2 GB | 337 s, 3.4 GB |
| `tests/GapSortKN1` | 36 sentences, 7 types | 508 s, 14.9 GB | 365 s, 3.9 GB |
| `tests/GapOrder` | 70 sentences, 18 types | 3023 s, 28.4 GB | 703 s, 5.6 GB |
| `tests/GapDeviceX2` | 48 sentences, 18 types | 2211 s, 64.2 GB | 1113 s, 16.9 GB |
| `tests/Default` | every field | 84 s, 14.9 GB | 454 s, 4.6 GB |

* Memory follows the number of definitions that the kernel unfolds, about 1 KB for each.
  `set_option diagnostics true` and `Kernel.getDiagnostics env |>.unfoldCounter` count them.
* One sentence of `tests/GapMonMO1` (`Let $C$ be a monoidal category, let $F$ be a functor`)
  took 87 GB and more: it asked for the classes of every entry written for every type, each time
  with a walk through `constNeeds` (3121 long). The lists of the vocabulary that are read at a
  number are read through trees now (`Vocab.index`: `tycon?`, `const?`, `needs`). Do not write
  `V.consts[i]?` or `V.constNeeds.lookup c` on the compile path.
* A set of classes is a number, a bit for each class (`Bits`, `EntryInfo.cons`, `EntryInfo.sig`):
  the kernel computes `Nat.land` on literals natively. `EntryInfo.sig` rejects most entries with
  one such operation. An entry with `sig` 0 is not known and is looked at in full.
* The entries written for every type are also in parts, by the number of their types and by the
  constructor they are about (`Generic.parts`). A reading at two types looks at those for two.
* Entries that several steps of one sentence add are collected apart and put after the others
  once (`Vocab.addedFor`, `Vocab.withAdded`). `V.mods ++ …` in a loop walks `V.mods` each time.
* A phrase is told from most others by its first letters before it is matched
  (`Notation.startsApart` in `Leanify/Doc.lean`).
* The kernel keeps what it has reduced by the term. So `A.filter f ++ B.filter f` over two lists
  of the vocabulary is computed once in a step and `(A ++ B).filter f` again in every call, since
  the appended list is another term each time. A `for` loop of a monad costs about three times a
  plain walk. Both mattered in `withoutSlotArgs`, which asks every modifier at every place of every
  noun phrase: 9.2 GB for a sentence of `tests/GapSortKS1`, 5.2 GB now.
* The vocabulary literal is checked field by field, lists of more than 1000 entries in parts of
  700, and in the stages of `Vocab.prepare` (`kernelFields`, `kernelList` in `Leanify/Meta.lean`).
  The terms of the literals are shared in memory (`share`). This takes longer than one step, since
  every part evaluates `Fields.select` again: about 130 s for the field `types` (50 s before).
* What is left grows with the types that an article binds under different letters, since each new
  type is read in pairs with every one before it. The eleven articles measured with at most 20 results
  and at most 6 such types need 2.4 to 5.3 GB. With more types some still fit (`tests/GapOrder`, 18
  types, 5.6 GB) and some do not: `tests/GapRingTheory3` (12 types, 8.5 GB), `tests/GapTheories1`
  (18, 10.0 GB), `tests/GapDeviceX2` (16.9 GB). Use the same letters in every result of a test
  article.
* The same audits with some 800 more entries of the field `types` (the first batches of the branch
  `unblock`, measured on it) need about a quarter to a third more memory: `tests/GapCatU8` 3.0 GB,
  `tests/GapMonMO1` 4.2 GB, `tests/GapSortKS1` 7.0 GB. Four of the eight articles measured there are
  over 6 GB, each with at most 20 results and 6 types: `tests/GapSortKS1` (3 types),
  `tests/GapDeviceVA5` (6 types and 4 results, 9.1 GB), `tests/GapCuratedQT2` (6 types, 6.4 GB) and
  `tests/GapUnblockQA8` (6 types, 6.2 GB).

Measured with the compile path as native code (December 2026): the audit of `tests/Scopes`
takes 36 s (200 s when the compiler was interpreted: the literals of every stage are computed
by the evaluator, and only the comparisons are the kernel's).

Measured after the vocabulary in pieces (December 2026, Windows, one audit at a time, peak
working set):

| Article | | Before | After |
| --- | --- | --- | --- |
| `tests/GapCatU8` | 8 sentences, 1 type | 716 s, 3.1 GB | 43 s, 2.2 GB |
| `tests/GapCatJD17` | 17 sentences | 814 s, 7.0 GB | 164 s, 4.8 GB |
| `tests/GapMonMO1` | 24 sentences, 4 types | 458 s, 4.3 GB | 113 s, 3.4 GB |
| `tests/GapUnblockQA8` | 6 types | 436 s, 6.4 GB | 118 s, 4.1 GB |
| `tests/GapDeviceVA5` | 6 types | 464 s, 9.3 GB | 153 s, 6.5 GB |

With the vocabulary of the third checkpoints (at the merge): `tests/GapCatU8` 49 s, 2.3 GB; `tests/GapCatJD17` 191 s, 5.2 GB;
`tests/GapDeviceVA5` 180 s, 7.3 GB; `tests/GapDeviceJE43` 390 s, 7.1 GB (1370 s, 11.8 GB before); `tests/GapCatJD36`, `tests/GapSortJF37`,
`tests/GapSortJF37B` 7.2 to 7.3 GB; `tests/GapOrder` (18 types) 974 s, 7.6 GB. These are still above 6 GB.

* Of the 716 s of `tests/GapCatU8`, 495 s were the check of the lists of `Fields.select`. The
  kernel walked 70 to 90 nested `++` again for every part of 700 entries, so a list that is
  nearly empty cost as much as a long one (`constIncl`, 77 s). The check grew with the square of
  the vocabulary. Each list is now checked in the pieces it is put together from (`kernelPieces`
  in `Leanify/Meta.lean`), each piece once.
* The vocabulary of the field `types` is the same for every article of that field alone. It is
  checked once, in the module `LeanifyAudited/Types.lean` (34 minutes and 18.6 GB of private
  memory with two threads), and the audits import the theorem. An article that names a further field still checks its own
  vocabulary (`tests/GapCuratedQT8`: 382 s, 3.6 GB).
* A selection of more than eight fields (`math`, and `general`, the default) has its lists checked whole, as before (`Literals.pieces`). It has
  some hundred pieces in each list, the kernel finds the place of each field from all the fields before it, and a piece costs
  up to 15 s: `tests/Default` took 2730 s with the pieces and takes 434 s without them (403 s before, 4.6 GB each time).
* A reading of the entries at a type gives only what it adds (`Vocab.addedFor`); the state is
  put together once for a sentence (`Vocab.withAdded`). The phrases written for every type are
  looked up by the first two letters of their first word (`PhraseTree`): this lookup
  passes over a new entry unless it begins with such a word.
* What still grows: a bound type adds 550 entries or more to the state (1050 for a commutative
  ring), and every entry written for every type costs the kernel 12 to 19 unfoldings at each
  such reading, also when it is rejected. Each claim of a result reads the hypotheses of the
  result again, against the state with all of these entries. In `tests/GapDeviceJE43` the steps
  of the claims cost three times what the step of the hypotheses does. Keep the results of such
  an article short, or bind fewer types in one.
* Tried and not kept: the same lookup by words for the entries of the state (`Vocab.nouns`,
  `mods`, `notions`), extended whenever a type is bound. The steps of claims took up to 28% less
  memory, but the steps that bind types, which are the peaks, took more: `tests/GapCatU8` 2.7 GB
  for 2.2, `tests/GapCatJD17` 5.3 GB for 4.8. It may pay if the keys of the added entries are
  computed with the vocabulary, as `EntryInfo` is (not measured).

CI plans the audits by their measured costs (`tests/audit-costs.txt`, the artifact
`audit-costs-K` of each audit job), stops an audit that needs more than its share of the
runner's memory with a message (`audit_one` of `scripts/ci.sh`), and leaves out of the sample
of a pull request the audits that need more. A stopped audit is not a failure of the
article: on the default hosted runner the job names it, warns in the summary of the run,
and does not start it again while its sources stay the same, so a green audit there covers
only the articles that fit. The repository variable `AUDIT_RUNNER` names a larger runner for
the audit job; there every audit has to fit (`AUDIT_ALL=1`).

Write documentation and messages in plain, short sentences. Commit locally; the
maintainer pushes.
