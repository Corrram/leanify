import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPowerCoordinate.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPowerCoordinate/article.tex --lean tests/GapImagesOfPowerCoordinate/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPowerCoordinate.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPowerCoordinate "article.tex" "fnv1a64:12b4032b4370bee0" with GapImagesOfPowerCoordinate.vocabulary
