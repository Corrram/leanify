import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAddCancelSemigroupConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAddCancelSemigroupConstruction/article.tex --lean tests/GapImagesOfAddCancelSemigroupConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAddCancelSemigroupConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAddCancelSemigroupConstruction "article.tex" "fnv1a64:c27db1b8e255eb64" with GapImagesOfAddCancelSemigroupConstruction.vocabulary
