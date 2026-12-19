import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAddAbelianForgetful.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAddAbelianForgetful/article.tex --lean tests/GapImagesOfAddAbelianForgetful/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAddAbelianForgetful.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAddAbelianForgetful "article.tex" "fnv1a64:6ebf269d94b873b2" with GapImagesOfAddAbelianForgetful.vocabulary
