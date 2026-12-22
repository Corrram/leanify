import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfChainSignsAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfChainSignsAssembly/article.tex --lean tests/GapImagesOfChainSignsAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfChainSignsAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfChainSignsAssembly "article.tex" "fnv1a64:d29c79ab36427621" with GapImagesOfChainSignsAssembly.vocabulary
