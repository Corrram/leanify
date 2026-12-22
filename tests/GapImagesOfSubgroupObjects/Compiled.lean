import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSubgroupObjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSubgroupObjects/article.tex --lean tests/GapImagesOfSubgroupObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSubgroupObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSubgroupObjects "article.tex" "fnv1a64:7ee06aa2740b83da" with GapImagesOfSubgroupObjects.vocabulary
