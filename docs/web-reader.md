# Web reader

[CLI commands](reference.md) · [Proofs and certificates](certificates.md) · [Reports and automation](reports.md) · [LaTeX package](latex.md) · [Editors and CI](editors.md)

## The web reader

```sh
lake exe leanify reader ARTICLE.tex \
    [--original ORIGINAL.tex [--changes-only] [--reasons FILE.json] [--vocab FIELDS]] \
    [--out DIR] [--title TITLE] [--bbl FILE.bbl] [--date YYYY-MM-DD] [--home URL] \
    [--proofs FILE.lean,FILE.lean | --no-proofs] \
    [--repository URL] [--commit SHA] [--no-guide] [--strict]
```

The pages are written with Node.js by `reader/build.mjs` of Leanify, which the
command runs (it installs KaTeX and the diff library the first
time). Without Lean at hand, as on a server that only publishes the pages, run
the script itself with the same options:

```sh
npm ci --prefix .lake/packages/leanify
node .lake/packages/leanify/reader/build.mjs ARTICLE.tex
```

**Review the edits before proving anything.** Save a copy before the first
edit. Run `leanify reader ARTICLE.tex --original ORIGINAL.tex --changes-only`
to write `changes.html` and its styles and fonts without a certificate.
Read the paper with original passages in red and edits in green. Each edit
links to the exact word changes in the LaTeX comparison. Preamble changes
and other edits without a visible passage have a source link. If either
draft cannot be rendered, the source comparison remains available.
CRLF and LF are treated alike. For included files, compare two outputs
of `leanify flatten`.

The Leanify command runs `check --json` on both files and shows warnings
on the affected lines and claims or definitions read there. Pass
`--vocab FIELDS` to check both drafts with the same explicit vocabulary.
Running the Node script directly skips the checker. A warning may cover
more than one edit and a convention can resolve warnings elsewhere.
Neither the diff nor the warnings establish necessity or equivalence.

Use `--reasons reasons.json` for the editor's explanation beside each edit.
The [agent guide](agents.md#show-the-author-the-edits) gives the format.
The reader checks both source pins and the number of explanations. The
explanations are commentary and never enter the compiler or certificate.

After certification, use `--original ORIGINAL.tex` without `--changes-only`
to link **Changes** from the reader. Removed text and comments are visible
to anyone with the page. Omit both options to leave the comparison out.
Neither typesetting nor certification runs the reader automatically.

By default three pages are written into `DIR` (default `article-reader/` next to the
article), with their stylesheets, script and fonts, a copy of the article, of
its report and of the figures it includes:

| Page | What it shows |
| --- | --- |
| `index.html` | Read the article, select a sentence to inspect its evidence or open **Verification** for the counts and filters. The bar links to **Lean**, **Changes** when included, and the verification files. |
| `lean/index.html` | The Lean version: one Lean text with every definition and claim of the article as Lean states it, shown as the file it is, with line numbers and links to the sentences and to the proofs. `lean/ARTICLE.lean` is the same file to download. |
| `verify/index.html` | The files of the article (its source, the Lean version, the Lean files of the repository, the reports), and the guide to checking the certificate on one's own machine: the commands to clone the repository at the commit, build the certificate and compare its report with the published one. |

The reader refuses a report whose pin does not match the article. `--home`
makes the name in the bar of the pages a link back to a page of yours.

The guide, and the links from a proof to its lines, need to know where the
article is published. That is the Git repository the article lies in (its
remote `origin` on GitHub, and its commit if the folder of the article has no
change that is not committed), or `--repository` and `--commit`. Without an
address `verify/` lists the files and has no commands; `--no-guide` leaves them
out.

Settings that stay with the article are read from `reader.json` beside it:

```json
{
  "title": "On the squares of real numbers",
  "sourceURL": "https://arxiv.org/abs/0000.00000",
  "sourceDate": "2026-01-01",
  "development": ["../Bounds"]
}
```

`title` is the title of the pages (default: the `\title` of the article),
`sourceURL` the address where the article is published (it stands in the list
of the files), `sourceDate` the day that
`\today` stands for, and `development` the folders of further Lean files, from
the folder of the article, that the proofs of the article hand over to: their
declarations are shown where a proof uses them. `marks` names marking macros of
the article's own, which the reader does not show: `wrappers` keep their
argument (`\rev{…}`, the colour of a revision), `dropped` go with their argument
(a margin note), and `switches` go (`\revon`); for example
`{"wrappers": ["rev"]}`.

A site that publishes several articles calls `writeReaderPages` of
`reader/pages.mjs` with its own addresses for the pages and the assets, and
serves one copy of the stylesheets and the script (`copyReaderAssets`); each
page then links them with the digest of their contents, so that a browser never
shows a new page with an old stylesheet.

The inspector of a sentence shows, for each of its claims, the formal reading,
the Lean statement and the Lean proof, one under the other: the declaration that
justifies the claim, with the file and the line, and each lemma of the article's
Lean files that it uses, which opens in place with the lemmas it uses in turn.
So a reader gets from a sentence of the article to the proof that Lean checked
without a search. The condition under which the statement is defined is folded
under the proof. A long reading is set in lines: the binders, each hypothesis,
each statement of a conjunction, a part inside another further in; the lines one
after the other are the reading, nothing is added. The button at the head of the
inspector fills the page with it (Esc brings the article back).
The proofs are read from `Proofs.lean` of the article's project and the Lean
files beside it (or from `--proofs`). For a refuted claim the inspector says at
which values it fails, if its refutation is by `leanify_counter`.

A command or an environment that the reader does not render is shown as its
source, and named on the terminal; `\today` is the day of the last change of the
file. With `--strict` the reader refuses both instead, as the documentation
site does for its demos.
