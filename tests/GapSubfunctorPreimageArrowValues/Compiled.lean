import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The map from the inverse image of a subfunctor.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubfunctorPreimageArrowValues/article.tex --lean tests/GapSubfunctorPreimageArrowValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubfunctorPreimageArrowValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubfunctorPreimageArrowValues "article.tex" "fnv1a64:63ea07b0b3a910a7" with GapSubfunctorPreimageArrowValues.vocabulary
