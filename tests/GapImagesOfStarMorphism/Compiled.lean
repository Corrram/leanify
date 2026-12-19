import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfStarMorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfStarMorphism/article.tex --lean tests/GapImagesOfStarMorphism/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfStarMorphism.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfStarMorphism "article.tex" "fnv1a64:f1f3a3a45b623f41" with GapImagesOfStarMorphism.vocabulary
