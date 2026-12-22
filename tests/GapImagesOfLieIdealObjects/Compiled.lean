import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLieIdealObjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLieIdealObjects/article.tex --lean tests/GapImagesOfLieIdealObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLieIdealObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLieIdealObjects "article.tex" "fnv1a64:90e2d9e4147ed40a" with GapImagesOfLieIdealObjects.vocabulary
