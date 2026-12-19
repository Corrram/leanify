import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The functor from the category induced by a bijection.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedCategoryIsoFunctorArrows/article.tex --lean tests/GapInducedCategoryIsoFunctorArrows/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedCategoryIsoFunctorArrows.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedCategoryIsoFunctorArrows "article.tex" "fnv1a64:e42adadef219bd5a" with GapInducedCategoryIsoFunctorArrows.vocabulary
