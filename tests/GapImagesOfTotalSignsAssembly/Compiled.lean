import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfTotalSignsAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfTotalSignsAssembly/article.tex --lean tests/GapImagesOfTotalSignsAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfTotalSignsAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfTotalSignsAssembly "article.tex" "fnv1a64:fb52a84b6a904544" with GapImagesOfTotalSignsAssembly.vocabulary
