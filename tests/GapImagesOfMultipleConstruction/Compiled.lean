import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfMultipleConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfMultipleConstruction/article.tex --lean tests/GapImagesOfMultipleConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfMultipleConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfMultipleConstruction "article.tex" "fnv1a64:bdbf5efa01c52386" with GapImagesOfMultipleConstruction.vocabulary
