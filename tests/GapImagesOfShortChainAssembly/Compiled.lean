import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfShortChainAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfShortChainAssembly/article.tex --lean tests/GapImagesOfShortChainAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfShortChainAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfShortChainAssembly "article.tex" "fnv1a64:4a980428ee1feb45" with GapImagesOfShortChainAssembly.vocabulary
