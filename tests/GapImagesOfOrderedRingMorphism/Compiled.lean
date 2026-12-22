import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfOrderedRingMorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfOrderedRingMorphism/article.tex --lean tests/GapImagesOfOrderedRingMorphism/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfOrderedRingMorphism.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfOrderedRingMorphism "article.tex" "fnv1a64:9650c778aa78afa1" with GapImagesOfOrderedRingMorphism.vocabulary
