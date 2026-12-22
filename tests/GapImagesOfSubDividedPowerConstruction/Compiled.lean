import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSubDividedPowerConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSubDividedPowerConstruction/article.tex --lean tests/GapImagesOfSubDividedPowerConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSubDividedPowerConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSubDividedPowerConstruction "article.tex" "fnv1a64:4073ed69a5e76949" with GapImagesOfSubDividedPowerConstruction.vocabulary
