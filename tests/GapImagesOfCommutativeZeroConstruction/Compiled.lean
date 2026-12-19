import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommutativeZeroConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommutativeZeroConstruction/article.tex --lean tests/GapImagesOfCommutativeZeroConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommutativeZeroConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommutativeZeroConstruction "article.tex" "fnv1a64:9a53d24b29c57bd4" with GapImagesOfCommutativeZeroConstruction.vocabulary
