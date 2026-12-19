import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGradedUnitAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGradedUnitAssembly/article.tex --lean tests/GapImagesOfGradedUnitAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGradedUnitAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGradedUnitAssembly "article.tex" "fnv1a64:42eb3fd6965e7306" with GapImagesOfGradedUnitAssembly.vocabulary
