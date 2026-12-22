import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfIndexedMapEvaluation.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfIndexedMapEvaluation/article.tex --lean tests/GapImagesOfIndexedMapEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfIndexedMapEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfIndexedMapEvaluation "article.tex" "fnv1a64:56ac31a53e3b6c29" with GapImagesOfIndexedMapEvaluation.vocabulary
