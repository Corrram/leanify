import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfDegreeShiftAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfDegreeShiftAssembly/article.tex --lean tests/GapImagesOfDegreeShiftAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfDegreeShiftAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfDegreeShiftAssembly "article.tex" "fnv1a64:51dbdbdff53a42df" with GapImagesOfDegreeShiftAssembly.vocabulary
