import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfOrderedZeroProduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfOrderedZeroProduct/article.tex --lean tests/GapImagesOfOrderedZeroProduct/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfOrderedZeroProduct.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfOrderedZeroProduct "article.tex" "fnv1a64:206bf75c5032d874" with GapImagesOfOrderedZeroProduct.vocabulary
