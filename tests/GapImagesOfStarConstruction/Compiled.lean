import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfStarConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfStarConstruction/article.tex --lean tests/GapImagesOfStarConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfStarConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfStarConstruction "article.tex" "fnv1a64:b0fa4cf71c9e9583" with GapImagesOfStarConstruction.vocabulary
