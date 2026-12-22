import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSumExtensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSumExtensions/article.tex --lean tests/GapImagesOfSumExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSumExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSumExtensions "article.tex" "fnv1a64:d4ce818280ccd90b" with GapImagesOfSumExtensions.vocabulary
