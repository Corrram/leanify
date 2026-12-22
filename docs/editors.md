# Editors and CI

[CLI commands](reference.md) · [Proofs and certificates](certificates.md) · [Reports and automation](reports.md) · [LaTeX package](latex.md) · [Web reader](web-reader.md)

## Editors and CI

A repository of an article can be certified on GitHub, without Lean on your own
computer, by the workflow that this repository provides:

```yaml
name: Leanify
on: [push, pull_request]
jobs:
  certify:
    uses: Corrram/leanify/.github/workflows/certify.yml@main
    with:
      article: paper/article.tex
      module: Note.Certified
      project: paper/lean        # the folder with lakefile.toml (default: the root)
```

It builds the certificate, prints the status of the article on the summary page
of the run, fails if a claim is refuted or (unless `require-verified: false`)
not verified, and keeps the report, the status file and the web reader (with
the Lean version and the guide) as the artifact `leanify`. With `commit-status: true` (and `permissions: contents:
write` for the job) it commits the report and the status file back to the
branch.

**Overleaf.** Overleaf runs neither Lean nor the checker. The margin marks and `\leanifyreadings` need
neither: `leanify.sty` reads them from `ARTICLE.leanify.tex`. So keep the
article in a GitHub repository, let the workflow above commit the status file
(`commit-status: true`), and synchronize the Overleaf project with the
repository: after a pull in Overleaf, `\usepackage[status,check=false]{leanify}`
shows the marks of the last certified text, and warns if the article has changed
since.

`editors/vscode/tasks.json` has two VS Code tasks, *quick check* (the native
check of the open file) and *certify* (update the pin, build, report), whose
findings appear as squiggles in the `.tex` file. A GitHub Actions workflow that
certifies an article on every push is in
[step 9 of the tutorial](getting-started.md#9-check-in-ci).
