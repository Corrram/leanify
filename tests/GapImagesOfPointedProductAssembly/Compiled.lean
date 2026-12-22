import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPointedProductAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPointedProductAssembly/article.tex --lean tests/GapImagesOfPointedProductAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPointedProductAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPointedProductAssembly "article.tex" "fnv1a64:a3d0d3d7028bc881" with GapImagesOfPointedProductAssembly.vocabulary
