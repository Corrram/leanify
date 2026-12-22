import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfMonomialEvaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfMonomialEvaluation/article.tex --lean tests/GapImagesOfMonomialEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfMonomialEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfMonomialEvaluation "article.tex" "fnv1a64:7dfdc813aa7effc1" with GapImagesOfMonomialEvaluation.vocabulary
