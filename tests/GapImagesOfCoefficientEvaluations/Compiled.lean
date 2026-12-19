import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfCoefficientEvaluations.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfCoefficientEvaluations/article.tex --lean tests/GapImagesOfCoefficientEvaluations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfCoefficientEvaluations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfCoefficientEvaluations "article.tex" "fnv1a64:d1b2c7feb2777e1b" with GapImagesOfCoefficientEvaluations.vocabulary
