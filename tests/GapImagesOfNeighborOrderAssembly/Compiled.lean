import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfNeighborOrderAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfNeighborOrderAssembly/article.tex --lean tests/GapImagesOfNeighborOrderAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfNeighborOrderAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfNeighborOrderAssembly "article.tex" "fnv1a64:5a8f49b7afbd85ac" with GapImagesOfNeighborOrderAssembly.vocabulary
