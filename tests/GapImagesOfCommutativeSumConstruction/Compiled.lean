import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommutativeSumConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommutativeSumConstruction/article.tex --lean tests/GapImagesOfCommutativeSumConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommutativeSumConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommutativeSumConstruction "article.tex" "fnv1a64:67247c9cf79de8a2" with GapImagesOfCommutativeSumConstruction.vocabulary
