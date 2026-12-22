import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfClosedInverseConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfClosedInverseConstruction/article.tex --lean tests/GapImagesOfClosedInverseConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfClosedInverseConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfClosedInverseConstruction "article.tex" "fnv1a64:00933284784a3c25" with GapImagesOfClosedInverseConstruction.vocabulary
