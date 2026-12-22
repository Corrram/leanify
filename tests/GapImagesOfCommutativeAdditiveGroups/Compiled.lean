import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommutativeAdditiveGroups.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommutativeAdditiveGroups/article.tex --lean tests/GapImagesOfCommutativeAdditiveGroups/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommutativeAdditiveGroups.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommutativeAdditiveGroups "article.tex" "fnv1a64:99e09cc6ed24afd1" with GapImagesOfCommutativeAdditiveGroups.vocabulary
