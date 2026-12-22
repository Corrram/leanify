import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfPointwiseDual.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfPointwiseDual/article.tex --lean tests/GapImagesOfPointwiseDual/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfPointwiseDual.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfPointwiseDual "article.tex" "fnv1a64:9676a9184ba74558" with GapImagesOfPointwiseDual.vocabulary
