import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfBilinearImage.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfBilinearImage/article.tex --lean tests/GapImagesOfBilinearImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfBilinearImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfBilinearImage "article.tex" "fnv1a64:21e991ef8da3050c" with GapImagesOfBilinearImage.vocabulary
