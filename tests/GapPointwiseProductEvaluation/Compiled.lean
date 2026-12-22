import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a pointwise product.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseProductEvaluation/article.tex --lean tests/GapPointwiseProductEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseProductEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseProductEvaluation "article.tex" "fnv1a64:da3a390288a17f0e" with GapPointwiseProductEvaluation.vocabulary
