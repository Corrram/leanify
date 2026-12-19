import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommutativeAssociationGroup.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommutativeAssociationGroup/article.tex --lean tests/GapImagesOfCommutativeAssociationGroup/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommutativeAssociationGroup.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommutativeAssociationGroup "article.tex" "fnv1a64:02a1959e50fb6f30" with GapImagesOfCommutativeAssociationGroup.vocabulary
