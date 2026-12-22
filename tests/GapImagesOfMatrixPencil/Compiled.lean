import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfMatrixPencil.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfMatrixPencil/article.tex --lean tests/GapImagesOfMatrixPencil/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfMatrixPencil.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfMatrixPencil "article.tex" "fnv1a64:536a06d98f23b04a" with GapImagesOfMatrixPencil.vocabulary
