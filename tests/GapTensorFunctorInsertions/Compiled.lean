import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inserting a functor in a tensor product.
Regenerate the pin with

    lake exe leanify prepare tests/GapTensorFunctorInsertions/article.tex --lean tests/GapTensorFunctorInsertions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTensorFunctorInsertions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTensorFunctorInsertions "article.tex" "fnv1a64:7df8f27e427d5771" with GapTensorFunctorInsertions.vocabulary
