import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfTotalSwapAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfTotalSwapAssembly/article.tex --lean tests/GapImagesOfTotalSwapAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfTotalSwapAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfTotalSwapAssembly "article.tex" "fnv1a64:5a6ba3b344c9d081" with GapImagesOfTotalSwapAssembly.vocabulary
