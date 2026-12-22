import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLieRinehartMorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLieRinehartMorphism/article.tex --lean tests/GapImagesOfLieRinehartMorphism/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLieRinehartMorphism.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLieRinehartMorphism "article.tex" "fnv1a64:b43c3c7e79f43b36" with GapImagesOfLieRinehartMorphism.vocabulary
