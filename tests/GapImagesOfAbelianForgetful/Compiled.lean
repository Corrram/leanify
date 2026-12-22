import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAbelianForgetful.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAbelianForgetful/article.tex --lean tests/GapImagesOfAbelianForgetful/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAbelianForgetful.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAbelianForgetful "article.tex" "fnv1a64:78f8465405448d66" with GapImagesOfAbelianForgetful.vocabulary
