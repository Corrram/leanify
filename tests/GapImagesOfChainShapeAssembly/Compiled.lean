import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfChainShapeAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfChainShapeAssembly/article.tex --lean tests/GapImagesOfChainShapeAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfChainShapeAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfChainShapeAssembly "article.tex" "fnv1a64:0b89a37156a6bc5d" with GapImagesOfChainShapeAssembly.vocabulary
