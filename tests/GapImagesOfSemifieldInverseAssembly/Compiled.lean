import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSemifieldInverseAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSemifieldInverseAssembly/article.tex --lean tests/GapImagesOfSemifieldInverseAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSemifieldInverseAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSemifieldInverseAssembly "article.tex" "fnv1a64:959c45a1771ebdaf" with GapImagesOfSemifieldInverseAssembly.vocabulary
