import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfMultiplicativePartsAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfMultiplicativePartsAssembly/article.tex --lean tests/GapImagesOfMultiplicativePartsAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfMultiplicativePartsAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfMultiplicativePartsAssembly "article.tex" "fnv1a64:82cdc97523484af6" with GapImagesOfMultiplicativePartsAssembly.vocabulary
