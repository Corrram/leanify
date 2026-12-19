import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfGradedScalarAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfGradedScalarAssembly/article.tex --lean tests/GapImagesOfGradedScalarAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfGradedScalarAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfGradedScalarAssembly "article.tex" "fnv1a64:ffcd8083c3acf4fb" with GapImagesOfGradedScalarAssembly.vocabulary
