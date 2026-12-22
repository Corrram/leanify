import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfDivisionRingInverseAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfDivisionRingInverseAssembly/article.tex --lean tests/GapImagesOfDivisionRingInverseAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfDivisionRingInverseAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfDivisionRingInverseAssembly "article.tex" "fnv1a64:8a716dcf29cd955c" with GapImagesOfDivisionRingInverseAssembly.vocabulary
