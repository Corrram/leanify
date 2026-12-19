import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNonunitalImages.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNonunitalImages/article.tex --lean tests/GapImagesOfNonunitalImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNonunitalImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNonunitalImages "article.tex" "fnv1a64:ade733b9fe99ed42" with GapImagesOfNonunitalImages.vocabulary
