import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCentroidAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCentroidAssembly/article.tex --lean tests/GapImagesOfCentroidAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCentroidAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCentroidAssembly "article.tex" "fnv1a64:3c928a64c602584b" with GapImagesOfCentroidAssembly.vocabulary
