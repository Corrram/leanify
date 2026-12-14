# Live demo

These pages are the web reader of two articles, built from the reports their
certificates wrote: the short note of the tutorial, as a draft with a false
theorem and as the certified note, and a research article. Each renders from its
LaTeX source with a marker at the start of every sentence. Select a marker to
see what Lean checked for that sentence: its formal reading, its Lean
statement, its definedness condition, the premises it rests on and the
declaration that justifies it.

<div class="grid cards pr-two" markdown>

-   :material-check-decagram:{ .lg .middle } **The note of the tutorial**

    ---

    *A number and its reciprocal*, the note of the [tutorial](getting-started.md),
    at two moments. As a draft, its theorem says `f(x) > 2`: Lean refutes it at
    `x = 1`, and the corollary that rests on it is not verified. In the certified
    note every one of the 7 claims is derived in the text from what it cites, so
    the printed proofs are the proofs that Lean checked.

    [:octicons-arrow-right-24: The draft with a false theorem](demo/refuted/index.html)

    [:octicons-arrow-right-24: The certified note](demo/note/index.html)

-   :material-school-outline:{ .lg .middle } **A research article**

    ---

    *Kendall and Spearman bounds for Chatterjee's rank correlation under positive
    dependence*: a preprint with two main theorems, their sharpness and equality
    cases, and five examples. All 13 results are verified, 43 claims in all, each
    by a Lean proof of its own; the printed proofs are not derived sentence by
    sentence.

    [:octicons-arrow-right-24: Open the reader](https://corrram.github.io/lean-verifications/leanify/xi-tau-bounds/)

    [:octicons-arrow-right-24: What changed from the preprint](case-study.md)

</div>

![The reader of the draft: Theorem 3.1 is selected, its reading is shown with the three premises it rests on and the refutation](images/demo-reader-refuted.png){ .pr-shot }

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

The article fills the reading column from its first line. Beside it an
overview says how many claims are proved and lists the kinds of markers, each
with its number, arrows to its sentences and a box that hides its markers. What
is still open is at hand everywhere: the bar says how many results are verified,
and has a button for the sentences that are false as stated, not verified or not
read, which goes to the next one. A sentence that is not read in a proof, an
example or the running text leaves the results as they are, so its button is a
note; inside a statement or a definition it is an alert.
A selected sentence or result takes the place of the overview, with its reading,
its Lean statement and its Lean proof one under the other; the button at its
head fills the page with it. The bar has one link, to the page with the files
of the article and the guide to checking the certificate oneself.

## The files behind the pages

| Page | Folder | Files |
| --- | --- | --- |
| The certified note | [`examples/Demo`](../examples/Demo) | [article](../examples/Demo/article.tex) · [proofs](../examples/Demo/Proofs.lean) · [report](../examples/Demo/article.leanify.json) · [draft](../examples/Demo/draft.tex) |
| The draft with a false theorem | [`tests/Refuted`](../tests/Refuted) | [article](../tests/Refuted/article.tex) · [proofs](../tests/Refuted/Proofs.lean) · [report](../tests/Refuted/article.leanify.json) |
| A research article | [`Papers/Rockel2026XiTau/Source`](https://github.com/Corrram/lean-verifications/tree/main/Papers/Rockel2026XiTau/Source) of `lean-verifications` | [article](https://github.com/Corrram/lean-verifications/blob/main/Papers/Rockel2026XiTau/Source/article.tex) · [proofs](https://github.com/Corrram/lean-verifications/blob/main/Papers/Rockel2026XiTau/Source/Proofs.lean) · [report](https://github.com/Corrram/lean-verifications/blob/main/Papers/Rockel2026XiTau/Source/article.leanify.md) · [diff to the preprint](https://github.com/Corrram/lean-verifications/blob/main/Papers/Rockel2026XiTau/Source/article-edits.diff) |

CI certifies the note on every push of this repository, and the research article
on every push of its own, so the reports cannot go stale. A third example,
[`examples/Means`](../examples/Means) (symbols defined inside a theorem, in a
`where`-clause and in apposition), is certified with them and has no page here. To build
the reader of your own article, see
[step 8 of the tutorial](getting-started.md#8-read-and-share-the-result).
