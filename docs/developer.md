# Developer documentation

[Contribute on GitHub](https://github.com/Corrram/leanify/blob/main/AGENTS.md) ·
[Report a problem](https://github.com/Corrram/leanify/issues)

## Extend the language

- [Vocabulary internals](vocabularies.md) explains how phrases acquire meanings.
- [Structured types](structures-design.md) and [types built from types](types-from-types.md) describe the design and earlier proposals.
- [Reading more prose](prose-plan.md) records experiments and proposed grammar changes.

## Measure coverage

- [Mathlib coverage plan](mathlib-coverage.md) explains the original inventory.
- [Ledger](mathlib-gap.md) and [constructor queue](mathlib-queue.md) track different kinds of evidence. A reference to a Mathlib declaration alone does not establish that Leanify can read a paper using it.
- [arXiv trial](arxiv-field-trial.md) measures the experience on unedited papers.

## Maintain the site

Run `npm ci --ignore-scripts`, `npm run demos` and `mkdocs build --strict`.
Run `python scripts/check_site.py _site` to check links, catalogue counts and size limits.
Refresh the research table with `python scripts/paper_reports.py ../lean-verifications`
from a checkout containing the published reports. Review the pinned revision before committing.
