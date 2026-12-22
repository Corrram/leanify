import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGradedIntegerAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGradedIntegerAssembly/article.tex --lean tests/GapImagesOfGradedIntegerAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGradedIntegerAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGradedIntegerAssembly "article.tex" "fnv1a64:103a4e6fe1987d87" with GapImagesOfGradedIntegerAssembly.vocabulary
