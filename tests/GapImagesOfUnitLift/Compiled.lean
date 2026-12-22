import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfUnitLift.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfUnitLift/article.tex --lean tests/GapImagesOfUnitLift/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfUnitLift.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfUnitLift "article.tex" "fnv1a64:67b9e8a68402d9f9" with GapImagesOfUnitLift.vocabulary
