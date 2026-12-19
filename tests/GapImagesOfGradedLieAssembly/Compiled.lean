import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGradedLieAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGradedLieAssembly/article.tex --lean tests/GapImagesOfGradedLieAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGradedLieAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGradedLieAssembly "article.tex" "fnv1a64:984b9d923a1219ae" with GapImagesOfGradedLieAssembly.vocabulary
