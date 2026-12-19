import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAdditivePartsAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAdditivePartsAssembly/article.tex --lean tests/GapImagesOfAdditivePartsAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAdditivePartsAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAdditivePartsAssembly "article.tex" "fnv1a64:d25a76a119a088da" with GapImagesOfAdditivePartsAssembly.vocabulary
