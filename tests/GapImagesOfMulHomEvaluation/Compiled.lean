import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfMulHomEvaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfMulHomEvaluation/article.tex --lean tests/GapImagesOfMulHomEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfMulHomEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfMulHomEvaluation "article.tex" "fnv1a64:904b057af1049ebc" with GapImagesOfMulHomEvaluation.vocabulary
