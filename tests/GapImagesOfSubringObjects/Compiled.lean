import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSubringObjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSubringObjects/article.tex --lean tests/GapImagesOfSubringObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSubringObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSubringObjects "article.tex" "fnv1a64:d12a4ac032b12427" with GapImagesOfSubringObjects.vocabulary
