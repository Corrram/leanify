# Try the reader

A positive number plus its reciprocal is **at least** two. What happens
if the paper accidentally says **greater than** two?

[Open the draft](demo/refuted/index.html){ .md-button .md-button--primary }
[Compare the correction](demo/note/changes.html#review-6){ .md-button }
[Read the verified note](demo/note/index.html){ .md-button }

1. In the draft, select **False as stated** to see why *x = 1* refutes the claim.
2. In **Changes**, compare the two formulas. Five other edits shorten the introduction. Only edit 6 corrects the mathematics.
3. In the verified note, select a sentence marker to see its reading, premises and proof. Open **Lean** for the complete formal text.

[Work through the example](getting-started.md) · [Explore research articles](research.md)

## The markers

| Marker | Status of the sentence |
| --- | --- |
| <span class="pr-dot derived"></span> | Proved in Lean, step by step as in the article: a proof step, or a result whose proof compiled, derived in Lean from exactly the earlier statements it cites |
| <span class="pr-dot companion"></span> | Proved in Lean, as read from the text: a result stated without a compiled proof, proved by a Lean proof of its own |
| <span class="pr-dot definition"></span> | A definition, well defined |
| <span class="pr-dot unverified"></span> | Compiled, not yet verified: no proof yet, or it rests on a claim that is not verified |
| <span class="pr-dot refuted"></span> | False as stated: refuted in Lean |
| <span class="pr-dot failed"></span> | Not compiled: an undefined symbol or a construction the grammar does not read |
| <span class="pr-dot prose"></span> | Prose: it asserts nothing checked |

On a phone, expand **Verification** for the filters and proof counts.
Use the arrows beside a status to step through matching sentences.

## The files behind the pages

| Page | Folder | Files |
| --- | --- | --- |
| The certified note | [`examples/Demo`](../examples/Demo) | [article](../examples/Demo/article.tex) · [proofs](../examples/Demo/Proofs.lean) · [report](../examples/Demo/article.leanify.json) · [draft](../examples/Demo/draft.tex) |
| The draft with a false theorem | [`tests/Refuted`](../tests/Refuted) | [article](../tests/Refuted/article.tex) · [proofs](../tests/Refuted/Proofs.lean) · [report](../tests/Refuted/article.leanify.json) |
| A research article | [`Papers/Rockel2026XiTau/Source`](https://github.com/Corrram/lean-verifications/tree/main/Papers/Rockel2026XiTau/Source) of `lean-verifications` | [article](https://github.com/Corrram/lean-verifications/blob/main/Papers/Rockel2026XiTau/Source/article.tex) · [proofs](https://github.com/Corrram/lean-verifications/blob/main/Papers/Rockel2026XiTau/Source/Proofs.lean) · [report](https://github.com/Corrram/lean-verifications/blob/main/Papers/Rockel2026XiTau/Source/article.leanify.md) · [diff to the preprint](https://github.com/Corrram/lean-verifications/blob/main/Papers/Rockel2026XiTau/Source/article-edits.diff) |

[Build a reader for your own paper](web-reader.md).
