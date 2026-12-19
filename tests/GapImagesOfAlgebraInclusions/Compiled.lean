import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAlgebraInclusions.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAlgebraInclusions/article.tex --lean tests/GapImagesOfAlgebraInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAlgebraInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAlgebraInclusions "article.tex" "fnv1a64:b4d2d92dbf6241a4" with GapImagesOfAlgebraInclusions.vocabulary
