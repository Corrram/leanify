import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the graded tensor associator.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedTensorAssociators/article.tex --lean tests/GapGradedTensorAssociators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedTensorAssociators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedTensorAssociators "article.tex" "fnv1a64:caeebd3edccda9fa" with GapGradedTensorAssociators.vocabulary
