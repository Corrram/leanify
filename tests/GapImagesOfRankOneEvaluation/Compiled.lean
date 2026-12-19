import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfRankOneEvaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfRankOneEvaluation/article.tex --lean tests/GapImagesOfRankOneEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfRankOneEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfRankOneEvaluation "article.tex" "fnv1a64:c6a7b800444abbee" with GapImagesOfRankOneEvaluation.vocabulary
