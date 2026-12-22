import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommutativeDistributionMonoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommutativeDistributionMonoid/article.tex --lean tests/GapImagesOfCommutativeDistributionMonoid/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommutativeDistributionMonoid.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommutativeDistributionMonoid "article.tex" "fnv1a64:79647a94186042e5" with GapImagesOfCommutativeDistributionMonoid.vocabulary
