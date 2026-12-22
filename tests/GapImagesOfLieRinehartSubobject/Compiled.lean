import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLieRinehartSubobject.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLieRinehartSubobject/article.tex --lean tests/GapImagesOfLieRinehartSubobject/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLieRinehartSubobject.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLieRinehartSubobject "article.tex" "fnv1a64:b6afd19874f3ea9b" with GapImagesOfLieRinehartSubobject.vocabulary
