import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommutativeAssociationMonoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommutativeAssociationMonoid/article.tex --lean tests/GapImagesOfCommutativeAssociationMonoid/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommutativeAssociationMonoid.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommutativeAssociationMonoid "article.tex" "fnv1a64:8dd79aee39d89e2e" with GapImagesOfCommutativeAssociationMonoid.vocabulary
