import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPresheafUniversalAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPresheafUniversalAssembly/article.tex --lean tests/GapImagesOfPresheafUniversalAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPresheafUniversalAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPresheafUniversalAssembly "article.tex" "fnv1a64:4df82dca7c50fc10" with GapImagesOfPresheafUniversalAssembly.vocabulary
