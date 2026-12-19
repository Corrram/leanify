import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommutingImages.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommutingImages/article.tex --lean tests/GapImagesOfCommutingImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommutingImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommutingImages "article.tex" "fnv1a64:6246c4f799f92876" with GapImagesOfCommutingImages.vocabulary
