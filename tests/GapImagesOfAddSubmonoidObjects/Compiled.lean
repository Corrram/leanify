import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfAddSubmonoidObjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfAddSubmonoidObjects/article.tex --lean tests/GapImagesOfAddSubmonoidObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfAddSubmonoidObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfAddSubmonoidObjects "article.tex" "fnv1a64:b8405f87d189a755" with GapImagesOfAddSubmonoidObjects.vocabulary
