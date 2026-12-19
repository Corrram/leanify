import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLieIdealImage.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLieIdealImage/article.tex --lean tests/GapImagesOfLieIdealImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLieIdealImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLieIdealImage "article.tex" "fnv1a64:f3bff538857e3a9c" with GapImagesOfLieIdealImage.vocabulary
