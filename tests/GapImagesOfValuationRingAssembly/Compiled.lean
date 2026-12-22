import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfValuationRingAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfValuationRingAssembly/article.tex --lean tests/GapImagesOfValuationRingAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfValuationRingAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfValuationRingAssembly "article.tex" "fnv1a64:3d2d10d771e5db68" with GapImagesOfValuationRingAssembly.vocabulary
