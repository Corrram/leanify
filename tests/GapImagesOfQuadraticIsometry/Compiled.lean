import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfQuadraticIsometry.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfQuadraticIsometry/article.tex --lean tests/GapImagesOfQuadraticIsometry/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfQuadraticIsometry.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfQuadraticIsometry "article.tex" "fnv1a64:54acbfc1491576e8" with GapImagesOfQuadraticIsometry.vocabulary
