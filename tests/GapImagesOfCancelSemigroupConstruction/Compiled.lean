import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCancelSemigroupConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCancelSemigroupConstruction/article.tex --lean tests/GapImagesOfCancelSemigroupConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCancelSemigroupConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCancelSemigroupConstruction "article.tex" "fnv1a64:6fb1f94b0f7d04b4" with GapImagesOfCancelSemigroupConstruction.vocabulary
