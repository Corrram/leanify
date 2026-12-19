import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCommutativeDivisionAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCommutativeDivisionAssembly/article.tex --lean tests/GapImagesOfCommutativeDivisionAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCommutativeDivisionAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCommutativeDivisionAssembly "article.tex" "fnv1a64:2bd201a5a8646ee9" with GapImagesOfCommutativeDivisionAssembly.vocabulary
