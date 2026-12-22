import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGradedScalarProductAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGradedScalarProductAssembly/article.tex --lean tests/GapImagesOfGradedScalarProductAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGradedScalarProductAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGradedScalarProductAssembly "article.tex" "fnv1a64:30532877799b4235" with GapImagesOfGradedScalarProductAssembly.vocabulary
