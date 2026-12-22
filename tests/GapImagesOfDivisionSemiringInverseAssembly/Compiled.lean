import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfDivisionSemiringInverseAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfDivisionSemiringInverseAssembly/article.tex --lean tests/GapImagesOfDivisionSemiringInverseAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfDivisionSemiringInverseAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfDivisionSemiringInverseAssembly "article.tex" "fnv1a64:15424450d4da2262" with GapImagesOfDivisionSemiringInverseAssembly.vocabulary
