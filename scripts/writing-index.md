# Writing mathematics

Write the statement as you would for a colleague. Check the reading, then
clarify just the words or symbols that leave room for doubt.

| What you want to do | Example |
| --- | --- |
| [Name an object](notation.md) | `Let $G$ be a group.` |
| [Set a convention](conventions.md) | `Throughout, increasing means non-decreasing.` |
| [Define a function](definitions.md) | `Define $f:(0,\infty)\to\mathbb{R}$ by $f(x)\coloneqq x+\frac1x$.` |
| [State a claim](claims.md) | `For every $x\in(0,\infty)$, $f(x)\ge2$.` |
| [Write a proof](proofs.md) | Cite the result that justifies each step. |
| [Find other words](gaps.md) for a sentence that is not read | `Every prime $p\ne2$ is odd.` for `Every prime other than $2$ is odd.` |
| [Check a revision](checking.md) | `leanify check article.tex --claims --prose` |

[Look up a mathematical phrase](glossary.md) · [Search subject-specific examples](glossary.md#examples)

## When a sentence stays prose

Motivation and questions can stay prose. A sentence the checker cannot
read contributes no checked claim. Look for an unread hypothesis before
trusting a later conclusion. State a proposed answer as a claim.
