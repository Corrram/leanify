import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfQuotientVariables.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfQuotientVariables/article.tex --lean tests/GapImagesOfQuotientVariables/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfQuotientVariables.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfQuotientVariables "article.tex" "fnv1a64:df79e5cfc957dced" with GapImagesOfQuotientVariables.vocabulary
