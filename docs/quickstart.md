# Check your first article

Start with a LaTeX file. You can try the first two steps without knowing Lean.
[Prefer a live example?](demo.md)

## 1. Add one line and compile

Choose your system and run the installer in a terminal.
[Review the installation options](#installing-the-checker) if you prefer a manual download.

=== "macOS"

    ```sh
    curl -fsSL https://corrram.github.io/leanify/install.sh | sh
    ```

=== "Linux"

    ```sh
    curl -fsSL https://corrram.github.io/leanify/install.sh | sh
    ```

=== "Windows"

    ```powershell
    irm https://corrram.github.io/leanify/install.ps1 | iex
    ```

Open a new terminal, restart your editor and run `leanify --version`.
Add this line to the preamble of your paper.

```latex
\usepackage{leanify}
```

Install the LaTeX package from CTAN or put [leanify.sty](../tex/leanify.sty)
next to your file. For a trusted article, compile with
`pdflatex -shell-escape article.tex` to see warnings in the LaTeX log.
Shell escape allows the document to run programs. You can also keep it
off and run the checker directly.

```sh
leanify check article.tex --claims
```

## 2. Remove the ambiguities

Replace `article.tex` with your filename. Start at the first warning.
If a proof mentions `g(x)` but the article defined `f`, check which function
the author intended. If a symbol has two meanings, state the convention once.

Run the check again. Read the formal statement of each result. A sentence
can parse correctly and still say something you didn't intend.

[See common warnings](troubleshooting.md) · [Find a mathematical phrase](glossary.md)

## 3. Have the statements proved

```sh
leanify certify article.tex
```

The first run downloads Lean and dependencies as needed and creates a project
in `lean/`. Leanify generates proof obligations. Work through them by hand
or [use an AI agent](ai.md). Repeat the command to update the certificate.

## Where to go next

[Follow the worked tutorial](getting-started.md){ .md-button .md-button--primary }
[Read the report](reports.md){ .md-button }

## Installing the checker

??? info "Manual installation, versions and environment variables"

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
    | `LEANIFY_VERSION=v0.12.0` | install that release instead of the latest |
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

??? info "VS Code, TeXstudio, TeXShop, Overleaf and other editors"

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
