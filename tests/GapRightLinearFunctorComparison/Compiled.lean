import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The action comparison of a right linear functor is invertible.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLinearFunctorComparison/article.tex --lean tests/GapRightLinearFunctorComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLinearFunctorComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLinearFunctorComparison "article.tex" "fnv1a64:9d43c5c7b8263b57" with GapRightLinearFunctorComparison.vocabulary
