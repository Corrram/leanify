# CLI commands

[Proofs and certificates](certificates.md) · [Reports and automation](reports.md) · [LaTeX package](latex.md) · [Web reader](web-reader.md) · [Editors and CI](editors.md)

## The command line

`lake exe leanify` runs natively. Its first run builds the executable.

### `leanify check`

```sh
lake exe leanify check ARTICLE.tex [--vocab FIELDS] [--notions NOUNS] [--quantities WORDS] [--claims] [--definitions] [--defined] [--entries] [--prose] [--json]
```

Compiles the article natively, in seconds (a long article with the field `types`
can take a minute), and prints findings in the
`file:line:column: severity: message` format of editors. It certifies nothing.
The article is read with the `.tex` files it inputs (`\input`, `\include`,
`\subfile`) and with its own packages (a `.sty` file next to the article that it
loads): a finding in such a file is reported at that file and line.

| Finding | Severity |
| --- | --- |
| a sentence that did not compile: `G is not defined`, `unknown notation \sum`, a type mismatch, an unsupported construction, … | warning |
| a theorem, lemma, proposition, corollary or definition with sentences without a reading: `Lemma l:bound is not checked: Leanify cannot read any of its 3 sentences`, or `is only partly checked: Leanify cannot read 2 of its 5 sentences (lines …)`, once per result (named by its label, or by the beginning of its statement), with the likely reason: the notation in it that neither the grammar nor the article defines, or a noun phrase it introduces an object by that Leanify does not read as a noun where it stands (`not read as a noun: "Markov jump process"`; a phrase that is read there, such as `an integer` or `there is a constant`, is not named) | warning |
| a definition without a reading whose symbols later sentences use | warning |
| a proof with sentences that are not read (prose, or a construction of proofs the grammar does not have), of a result whose statement is read: `the proof of thm:bound is not read completely (Leanify cannot read 1 of its 4 sentences): thm:bound can be checked, but it is not derived from this proof` | info |
| with `--claims`: every definition and the formal reading of every claim, and for a claim that follows a sentence of its result or proof which is not read: `claim 4 follows a sentence that Leanify does not read (line 33): its reading has the hypotheses of the sentences that are read, and may lack one or keep one that has ended`. The summary counts these claims | info |
| with `--definitions`: the formal reading of every definition, `definition of tame: x\in \mathbb{R}\mapsto x\le 1`. Compare it with the text, as the readings of the claims: a claim about a defined word shows only the word | info |
| with `--defined`: also what each claim and definition needs in order to be meaningful (`claim 4 is meaningful if: …`, `y is well defined if: \forall x\in\mathbb{R}\text{ with }\neg(x=0),\ \neg(x=0)`): nonzero denominators, arguments inside the domains of the functions they are given to, integrable integrands. These are the statements `meaningfulK` and `wellDefinedI` of the Lean files | info |
| what a result says of an object that none of its claims uses: `no claim of the result uses $z$: the condition on $z$ is in no claim, and the claims are made without it`. `Let $z\in\mathbb{R}$ with $z^2<0$. Then $1=1$.` is the claim `1=1`: it is stronger than the sentence, and may have no proof. Not reported: a result with sentences that are not read, and a condition that some object always meets (`an integer $n\ge2$`), unless the article defines a symbol with the same letter: after `Let $k$ be an integer. Let $M\coloneqq2k+1$.` in the running text, a result `Let $M>5$. Then $k\ge3$.` introduces a new `M`, and its claim is `k\ge3` alone (write `Suppose that $M>5$.`). The report `article.leanify.md` lists them too (`Hypotheses that are in no claim`) | warning |
| the words of a sentence that no claim says: `passed over, no claim says it: "Since $x$ is small"`. See [Words that no claim says](writing.md#words-that-no-claim-says). In a LaTeX compile they are one warning for each result, and a number for the proofs | info |
| with `--prose`: every sentence of a proof, a remark, an example or a conjecture without a reading, a proof sentence whose construction is not supported, and every definition of the running text without a reading | info |

An undefined symbol is reported once. If the sentence that defines it was not
read, the finding is at that sentence: `… are $\beta(C)\coloneqq…$,
$\xi(C)\coloneqq…$` fails on `\partial`, and `\beta and \xi are then undefined at
lines …`. The defining sentence is the one with the symbol
before `\coloneqq`, a `Let` that binds it, or, in a proof, the statement it
proves. Otherwise the finding is at the first sentence that uses the symbol, with
the lines of the later sentences that fail for it: they follow from the first,
and defining the symbol fixes them all. Remarks, examples and conjectures
discuss rather than state, so their prose is not a gap in a statement.

The last lines count the compiled, failed and prose sentences of the text, the
results and the proofs, and the proofs that are read completely (`complete
proofs: 2 of 3`): only those derive their result from the printed proof. Then
come, if there are any: what the article uses without defining it (`not defined
here: graph, finite graph, \chi (chromatic number)`), the results it quotes from
the literature without a proof (`quoted from the literature and not proved here
(assumed): lemma clique`), and the nouns that stopped the reading and that the
article could declare (`nouns without a reading: quiver, …`;
[Writing for Leanify](writing.md#notions-that-the-article-does-not-define)).
`--notions "quiver, finite quiver"` and `--quantities "degree"` read the article as
if its preamble declared these, to try a list. Then
come the files the article inputs, and the inputs that were not read (a drawing,
a missing file). `--entries` lists the entries of the vocabulary that the definitions and
the claims use, with their Lean names: these are the ones to review.
The exit status is 1 if a sentence failed to compile.
`--vocab unitsquare` adds the vocabulary of probability on the unit
square ([Vocabularies and models](vocabularies.md)). Without `--vocab` the article is read
with the fields of its certificate, if it has Lean files; else with the fields that its
preamble names (`\usepackage[vocab={types}]{leanify}`). If it names none, it is read with the
bundle `general`, and with `math` if its text names a copula, a coupling or the unit square
([Loading `math`](library-guide.md#loading-math)). The separate `types` field must be named
explicitly.

`--json` prints one JSON object instead, for tools: the findings, every sentence
with its file, place, text and outcome, the definitions and the claims with their
readings, the proofs, and the version of Leanify.

### `leanify check-batch`

```sh
lake exe leanify check-batch [--vocab FIELDS] [OPTIONS]
```

Checks many articles in one process: one path in each line of the standard input. The options are
those of `check`. For each article it prints one line, a JSON object with the path (`file`), the exit status
(`status`) and what `check` prints (`output`). Without `--vocab` each article is read with its own fields.
For a path without a file the line has the status 1 and the error, for an article that names an unknown
field the status 2 and the error, and the run goes on. The exit status of the command is 0, and 2 if
`--vocab` names an unknown field.

### `leanify fields`

```sh
lake exe leanify fields ARTICLE.tex [--vocab FIELDS] [--notions NOUNS] [--quantities WORDS]
```

Says which fields of the vocabulary the article needs. Nothing is guessed from
its words: every field is tried on the article, and the fields that make Leanify
read more of its sentences are named, the one that adds the most first, then the
one that adds the most to it, up to four.

```
note.tex: 1 of 19 sentences are read as mathematics with the core vocabulary alone
(the article names no field, so it is read with every field, vocab=general; naming the fields below instead keeps its reading the same when the vocabulary grows)
  graphs: 18 more sentences
note.tex: 19 of 19 with \usepackage[vocab={graphs}]{leanify}
(a field changes how words are read: compare the readings with `leanify check note.tex --vocab graphs --claims`; docs/libraries.md lists the fields)
```

It starts from the fields that the article names in its preamble (or from
`--vocab`; `--vocab core` starts from none). When the fields it finds belong to one
[bundle](library-guide.md#the-tree-of-libraries), it names the bundle too (`vocab={probability}` for
`distributions` and `information`). A field changes how words are read,
so compare the readings before you keep it: `leanify check ARTICLE.tex --vocab
FIELDS --claims`. If no field reads more, what is not read is a wording or a
notion that no field has, and `leanify check` names each. A single finding of the
check also names the field that has its noun or its notation.

### `leanify flatten`

```sh
lake exe leanify flatten ARTICLE.tex [OUT.tex]
```

Writes the article with the files it inputs in their places, as the check reads
it, to `OUT.tex` (or prints it). A certificate pins one file, so an article in
several files is certified from its flattened form.

`leanify --version` prints the version. A reading is the reading of a version of
the grammar: the reports and the PDF name it.

### `leanify certify`

```sh
leanify certify ARTICLE.tex [--vocab FIELDS] [--name NAME] [--leanify REV|PATH]
```

Everything from an article to its certificate, in one command: the Lean files of
the article if it has none yet ([`init`](#leanify-init)), mathlib if the project
has none yet (`lake update`, which downloads its compiled files), the pin
([`prepare`](#leanify-prepare)), and `lake build NAME.Certified`, whose output
it shows. Run it again after an edit of the article or of `Proofs.lean`.

An article that lies in no Lean project gets one, in the folder `lean` next to it
([`init`](#leanify-init)). The new project requires **the Leanify that
this checker was built from**, so that the Lean files and the library that reads them
are one version:

* the checker runs from a checkout of Leanify (`…/leanify/.lake/build/bin/leanify`)
  whose commit is on the remote and that has no local changes: the project requires
  that commit (`rev = "…"`), a lakefile that others can build;
* otherwise it requires the checkout by its path, and uses its packages
  (`packagesDir`): mathlib is neither fetched nor built again, and the first
  certificate takes seconds. For a project that others build, name a revision;
* a released checker (not in a checkout) requires the tag of its version (`v0.7.0`).
  The release workflow builds a checker only for the tag of its own version, so the
  tag exists for every released checker; if it is not on the remote (a checker built
  by hand outside a checkout), the message says so and names `--leanify REV`;
* `--leanify REV` or `--leanify PATH` names the revision or the folder.

### `leanify init`

```sh
lake exe leanify init ARTICLE.tex [--name NAME] [--vocab FIELDS] [--leanify REV|PATH]
```

Writes the four Lean files of the article. `NAME`, the Lean namespace, is by
default the name of the article's folder. An existing file is never
overwritten.

* **In a Lean project** (a `lakefile.toml` or `lakefile.lean` in the article's
  folder or up to three folders above), the files go next to the article (into
  a folder `NAME/` if the article lies in the folder of the project itself),
  and the `[[lean_lib]]` entry of the article is added to `lakefile.toml`. With
  a `lakefile.lean`, the entry is printed for you to add.
* **Anywhere else**, the article gets a Lean project of its own, in the folder
  `lean` next to it: `init` writes `lean/lean-toolchain` (the Lean version of the
  checker), `lean/lakefile.toml`, which requires the Leanify of the checker
  ([`certify`](#leanify-certify) says which), `lean/.gitignore` (for `.lake/`,
  what Lake builds) and the Lean files in the folder `lean/NAME/`. Everything of
  Lean and Lake is in that one folder, and it is found again from the article
  (after the folder of the article and the three above it). So an author needs
  no knowledge of Lake to start: a folder with `article.tex` is enough. The
  package makes the same project when it first checks such an article, without
  the Lean files ([`leanify tex`](#leanify-tex)); `init` then adds them.

For an article that inputs other files, `init`, `prepare` and
`#leanify_article` say that the certificate covers the one file alone
([`leanify flatten`](#leanify-flatten)).

| File | Contents |
| --- | --- |
| `Compiled.lean` | `#leanify_article NAME "article.tex" "fnv1a64:…"` |
| `Article.lean` | `#leanify_semantics NAME "article.tex"` |
| `Proofs.lean` | `namespace NAME.Proofs` with `definedI` for every definition, a stub `proofK` for every claim, each with the claim's reading, place and premises, and a stub `satisfiedK` for every set of hypotheses under which claims are made |
| `Certified.lean` | `#leanify_certify NAME "article.tex" using NAME.Proofs` |

### `leanify prepare`

```sh
lake exe leanify prepare ARTICLE.tex --lean COMPILED.lean
```

Updates the pin, the hash of the article in `COMPILED.lean`, so that Lake
compiles the article again after an edit. `leanify certify` and the package
option `certify` do this themselves.

### `leanify audit`

```sh
lake exe leanify audit ARTICLE.tex [--lean COMPILED.lean] [--module MODULE]
```

Has Lean's kernel evaluate the compiler on the article, and confirm the document
the project was built with (theorem `NS.Audit.built`). It changes nothing in the
project. It is much faster for an article that names its fields than with the default
vocabulary, which has every field
([What is trusted, and the audit](pipeline.md#what-is-trusted-and-the-audit)).

### `leanify tex`

```sh
leanify tex ARTICLE.tex [--vocab FIELDS] [--no-check] [--certify] [--status] [--no-project] [--lean FILE] [--module MODULE]
```

What `leanify.sty` runs, once per compile. It does the quick check, with
`--certify` the steps of `leanify certify`. If the article lies in no Lean
project, it makes one in the folder `lean` next to the article, as
[`init`](#leanify-init) does, but without the Lean files of the article: `lean-toolchain`,
`lakefile.toml` and `.gitignore`, three small files, and nothing is fetched or
built. The Lean files are written when the certificate is first built, from the
article as it is then, because their stub proofs follow its claims and an
existing file is never overwritten. `--no-project` (the option `project=false`
of the package) leaves the article without a project. The command writes two files next to the
article: `ARTICLE.leanify.out`, the findings as records that TeX reads without
parsing (a line `leanify VERSION`, then for each record a line with its kind and
one line for each of its fields), and, on its standard output, the full text
that the package keeps as `ARTICLE.leanify.log`. The records of an unchanged
article are the same on every run, so `latexmk` sees no change and stops.
