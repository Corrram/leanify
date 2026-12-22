import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommutativeGroups.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommutativeGroups/article.tex --lean tests/GapImagesOfCommutativeGroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommutativeGroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommutativeGroups "article.tex" "fnv1a64:59a50a2ef9ff8336" with GapImagesOfCommutativeGroups.vocabulary
