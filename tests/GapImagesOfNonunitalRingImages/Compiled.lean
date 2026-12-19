import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNonunitalRingImages.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNonunitalRingImages/article.tex --lean tests/GapImagesOfNonunitalRingImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNonunitalRingImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNonunitalRingImages "article.tex" "fnv1a64:b1546296c4c5bbae" with GapImagesOfNonunitalRingImages.vocabulary
