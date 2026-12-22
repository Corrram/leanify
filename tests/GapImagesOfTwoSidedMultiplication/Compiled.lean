import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfTwoSidedMultiplication.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfTwoSidedMultiplication/article.tex --lean tests/GapImagesOfTwoSidedMultiplication/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfTwoSidedMultiplication.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfTwoSidedMultiplication "article.tex" "fnv1a64:3604aabf3c28707b" with GapImagesOfTwoSidedMultiplication.vocabulary
