import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommutativeProductConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommutativeProductConstruction/article.tex --lean tests/GapImagesOfCommutativeProductConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommutativeProductConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommutativeProductConstruction "article.tex" "fnv1a64:11039766c56ef35b" with GapImagesOfCommutativeProductConstruction.vocabulary
