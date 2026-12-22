import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfIntegralMultipleAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfIntegralMultipleAssembly/article.tex --lean tests/GapImagesOfIntegralMultipleAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfIntegralMultipleAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfIntegralMultipleAssembly "article.tex" "fnv1a64:7ad5992d5fe9b2d9" with GapImagesOfIntegralMultipleAssembly.vocabulary
