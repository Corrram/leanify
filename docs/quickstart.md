# Quick start: your article in five minutes

You need an article in LaTeX. You do not need to know Lean for the first two steps.

## 1. Add one line and compile

Install the checker `leanify` with one command. On macOS or Linux, in a terminal:

```sh
curl -fsSL https://corrram.github.io/leanify/install.sh | sh
```

On Windows, in PowerShell:

```powershell
irm https://corrram.github.io/leanify/install.ps1 | iex
```

The command installs [elan](https://github.com/leanprover/elan), the installer of Lean,
if it is missing, and puts `leanify` from the latest
[release](https://github.com/Corrram/leanify/releases) next to it, on the `PATH`. Open a
new terminal afterwards (and restart the editor), so that it finds `leanify`. The check
needs neither Lean nor mathlib; Lean is fetched only when you build a certificate. See
[Installing the checker](#installing-the-checker) below for what the command does and how
to do it by hand.

Then load the package:

```latex
\usepackage{leanify}
```

`leanify.sty` is on CTAN; you can also copy
[`tex/leanify.sty`](https://github.com/Corrram/leanify/blob/main/tex/leanify.sty) next to
the article. Compile with shell escape (`pdflatex -shell-escape`, or the setting of your
editor: see [Shell escape in your editor](#shell-escape-in-your-editor)). The PDF is the same as before. The log has something new: what Leanify could not
read, at the lines of your article.

```
Package leanify Warning: g is not defined: sentence not checked on input line
(leanify)                70.
Package leanify Warning: Corollary cor:min is not checked: Leanify cannot read
(leanify)                its statement; docs/writing.md lists the forms it
(leanify)                reads on input line 77.
```

These are the findings for the draft of the [tutorial](getting-started.md): a typo in a
proof (`g` for `f`), and a corollary whose wording has no fixed reading. Nothing is
guessed. A sentence either has one reading, or it is reported.

Without shell escape nothing runs, and the package says so. The command line gives the
same findings: `leanify check article.tex`.

## 2. Remove the ambiguities

Fix what the warnings name. Most fixes are small and make the article clearer for human
readers too:

| The draft says | Leanify asks | The article then says |
| --- | --- | --- |
| `$g(x)-2=\frac{(x-1)^2}{x}$` | what is `g`? | `$f(x)-2=\frac{(x-1)^2}{x}$` |
| `$f$ attains its minimum on $(0,\infty)$ at $1$.` | which statement is this? | `For every $x\in(0,\infty)$, $f(1)\le f(x)$.` |
| `Define $f:\mathbb{R}\to\mathbb{R}$ by $f(x)\coloneqq x+\frac1x$.` | what is `f(0)`? | `Define $f:(0,\infty)\to\mathbb{R}$ by …` |

Then look at what your theorems say, in the notation of the article:

```
leanify check article.tex --claims
article.tex:64:1: info: claim 2: \forall x\in \mathbb{R},\ 0<x\Rightarrow 2<f(x)
```

This line is the formal statement of the theorem at line 64. It is computed from your
sentence, so it cannot drift away from the paper, and it is short enough to read.
[Writing for Leanify](writing.md) lists the wordings that are read.

The words of a subject (a copula, a graph, a Markov chain) come from the
[fields of the vocabulary](vocabularies.md). `\usepackage{leanify}` loads all of them
(`vocab=math`), so you do not have to choose. When the article is settled, name the fields it
uses, so that its reading stays the same as the vocabulary grows:

```sh
leanify fields article.tex
```

tries every field on the article and names those that read more of its sentences, with
the line for your preamble (`\usepackage[vocab={graphs}]{leanify}`). [Libraries](libraries.md)
lists them all, and the bundles that name a branch of mathematics (`vocab=analysis`,
`vocab=stochastic`) or all of it (`vocab=math`).

## 3. Have the statements proved

```sh
leanify certify article.tex
```

makes a Lean project for the article (the folder `lean` next to it), writes one proof
obligation for every definition and claim, and builds the certificate. For this step you
need Lean ([elan](https://github.com/leanprover/elan) installs it). The obligations can
be proved by you, or by a model. One command does what goes without you:

```sh
python lean/.lake/packages/leanify/scripts/leanify_auto.py article.tex --model "claude -p"
```

It proves the routine steps by tactics, looks for values at which an open claim fails,
gives what is left to the model (any command that reads a prompt and prints an answer;
without `--model`, only tactics are tried), has Lean's kernel check every proof, and
ends with the status of the article in plain words: what is proved, what is false as
read and at which values, and what is left for you, each with its line and its sentence.
Expect the model to matter: in a research article certified this way, the standard
tactic closed 12 of the 130 steps that are derived from the text.

A proof that is missing leaves its claim *unverified*, and a claim that is false as
stated can be *refuted*. The draft's theorem says `$f(x)>2$`, which fails at `x = 1`.
With `\usepackage[status]{leanify}` the margin of the PDF then says so, next to the
theorem:

![The margin of the PDF marks a refuted theorem](images/demo-pdf-refuted.png)

## Where to go next

* [The tutorial](getting-started.md) takes the same note through every step, with the
  real output of each.
* [The live demo](demo.md) shows the web reader of a certified article: every sentence
  with its status, its formal reading, its Lean statement and its Lean proof.
* No Lean on your computer, or writing on Overleaf: [a GitHub workflow certifies the
  article](reference.md#editors-and-ci) and hands the marks of the PDF back.
* [What a certificate guarantees](getting-started.md#what-a-certificate-guarantees), and
  [what it does not say](reference.md#what-a-verified-claim-does-not-say).

## Installing the checker

The one-line installers are [`install.sh`](https://corrram.github.io/leanify/install.sh)
(macOS, Linux) and [`install.ps1`](https://corrram.github.io/leanify/install.ps1)
(Windows); read them before you run them if you like. They

* install elan without a default Lean version, unless `elan` is already there (the Lean
  project of an article names its Lean version, and elan fetches it when it is first
  needed);
* download the checker for your system from the latest release (`leanify-linux-x86_64`,
  `leanify-macos-arm64`, `leanify-macos-x86_64` or `leanify-windows-x86_64.exe`), check
  that it runs, and install it as `leanify` in elan's folder (`~/.elan/bin`), which elan
  puts on the `PATH`;
* on macOS, remove the quarantine mark that the browser or `curl` leaves on a downloaded
  program, so that Gatekeeper does not block it.

Environment variables change what they do:

| Variable | Effect |
| --- | --- |
| `LEANIFY_VERSION=0.12.0` | install that release instead of the latest |
| `LEANIFY_INSTALL_DIR=DIR` | install `leanify` into `DIR` |
| `LEANIFY_NO_ELAN=1` | do not install elan (then `leanify` goes to `~/.local/bin`, or on Windows to `%LOCALAPPDATA%\Programs\leanify`, if there is no `~/.elan/bin`) |
| `LEANIFY_NO_MODIFY_PATH=1` | Windows: do not add the folder to the user's `PATH` |

By hand: download the file for your system from the
[releases](https://github.com/Corrram/leanify/releases), rename it to `leanify`
(`leanify.exe` on Windows), make it executable (`chmod +x leanify`) and put it in a
folder on the `PATH`. On macOS, `xattr -d com.apple.quarantine leanify` removes the mark
that makes Gatekeeper refuse a downloaded program ("cannot be opened because the developer
cannot be verified"). `leanify --version` says which version you have; running the
installer again updates it.

## Shell escape in your editor

The package runs the checker only when the compiler may run programs. Each editor has its
own place for this:

| Editor | Where |
| --- | --- |
| Command line | `pdflatex -shell-escape article.tex`, or `latexmk -pdf -shell-escape article.tex` |
| latexmk | a file `.latexmkrc` next to the article with `$pdflatex = 'pdflatex -shell-escape %O %S';` |
| VS Code (LaTeX Workshop) | in `settings.json`, add `"-shell-escape"` to the `args` of the tool `latexmk` in `latex-workshop.latex.tools` |
| TeXstudio | Options → Configure TeXstudio → Commands: add `-shell-escape` to the PdfLaTeX command |
| TeXShop | Preferences → Engine: add `--shell-escape` to the pdfTeX command, or the line `% !TEX parameter = --shell-escape` at the top of the article |
| TeXworks | Edit → Preferences → Typesetting: add `-shell-escape` to the arguments of pdfLaTeX |
| Overleaf, arXiv | the checker does not run there: the article compiles as before, with no findings |

An editor started from the Dock, the Start menu or a desktop icon may not see the `PATH`
of your terminal, and then the package warns that the checker did not run. Restart the
editor after installing; if it still does not find the checker, name it with its full
path, which `command -v leanify` (on Windows `where.exe leanify`) prints in a terminal:

```latex
\usepackage[exe=/Users/me/.elan/bin/leanify]{leanify}
```

Remove the option before you send the article to others.
