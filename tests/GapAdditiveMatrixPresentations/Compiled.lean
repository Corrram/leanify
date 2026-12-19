import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A matrix object decomposes after applying an additive functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapAdditiveMatrixPresentations/article.tex --lean tests/GapAdditiveMatrixPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAdditiveMatrixPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAdditiveMatrixPresentations "article.tex" "fnv1a64:425fdc5211029c44" with GapAdditiveMatrixPresentations.vocabulary
