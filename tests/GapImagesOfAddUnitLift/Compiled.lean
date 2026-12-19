import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAddUnitLift.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAddUnitLift/article.tex --lean tests/GapImagesOfAddUnitLift/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAddUnitLift.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAddUnitLift "article.tex" "fnv1a64:b7582913e8c7167f" with GapImagesOfAddUnitLift.vocabulary
