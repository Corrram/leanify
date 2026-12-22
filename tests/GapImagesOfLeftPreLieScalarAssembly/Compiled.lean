import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLeftPreLieScalarAssembly.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLeftPreLieScalarAssembly/article.tex --lean tests/GapImagesOfLeftPreLieScalarAssembly/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLeftPreLieScalarAssembly.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLeftPreLieScalarAssembly "article.tex" "fnv1a64:44bb6e8ee1313486" with GapImagesOfLeftPreLieScalarAssembly.vocabulary
