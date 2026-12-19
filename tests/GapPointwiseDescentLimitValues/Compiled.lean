import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The limit property for descent of a pointwise extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointwiseDescentLimitValues/article.tex --lean tests/GapPointwiseDescentLimitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointwiseDescentLimitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointwiseDescentLimitValues "article.tex" "fnv1a64:0a5aea2dc5bb6562" with GapPointwiseDescentLimitValues.vocabulary
