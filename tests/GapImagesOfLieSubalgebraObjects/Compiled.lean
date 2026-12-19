import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLieSubalgebraObjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLieSubalgebraObjects/article.tex --lean tests/GapImagesOfLieSubalgebraObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLieSubalgebraObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLieSubalgebraObjects "article.tex" "fnv1a64:3a2fc18d8131e1d5" with GapImagesOfLieSubalgebraObjects.vocabulary
