import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCancelCommutativeConstruction.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCancelCommutativeConstruction/article.tex --lean tests/GapImagesOfCancelCommutativeConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCancelCommutativeConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCancelCommutativeConstruction "article.tex" "fnv1a64:6b73fb4fc3d42305" with GapImagesOfCancelCommutativeConstruction.vocabulary
