# What can Leanify check?

| Your question | What to look for |
| --- | --- |
| Did Leanify understand my theorem? | Compare the reading from `leanify check article.tex --claims` with your intended statement. |
| Is the result true as read? | **Verified** means Lean checked proofs of all its claims. Inspect assumptions and quoted results in the report. |
| Did Lean check my printed argument? | **Derived** means Lean checked the steps from what they cite, including the required checks on hypotheses. |
| What if a sentence is unclear? | A warning points to missing information. Unread text carries no proof. |

## How much editing should I expect?

The [three research articles](research.md) show what authors have achieved
after editing and proof work. In the [six-paper arXiv trial](arxiv-field-trial.md)
with version 0.15.2, none of the six unchanged papers yielded a theorem claim.
The sample is small. Try a representative result from your own paper first.

A field may supply the meaning of a term while the grammar still cannot read
the sentence around it. [Search the dictionary](glossary.md) and check the
[writing guide](writing.md) for examples.

## What remains up to me?

Confirm the interpretation, approve any change to the mathematics and review
the assumptions. A failed proof attempt can mean a missing argument or a
false claim. Only a checked counterexample establishes a refutation.

[Try the tutorial](getting-started.md) · [Inspect the trust boundary](pipeline.md#trust-boundary)
