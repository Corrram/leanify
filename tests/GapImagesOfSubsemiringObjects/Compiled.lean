import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSubsemiringObjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSubsemiringObjects/article.tex --lean tests/GapImagesOfSubsemiringObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSubsemiringObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSubsemiringObjects "article.tex" "fnv1a64:403fde7888f7f7e1" with GapImagesOfSubsemiringObjects.vocabulary
