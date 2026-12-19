import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSubmonoidObjects.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSubmonoidObjects/article.tex --lean tests/GapImagesOfSubmonoidObjects/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSubmonoidObjects.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSubmonoidObjects "article.tex" "fnv1a64:f77c53418e6c7463" with GapImagesOfSubmonoidObjects.vocabulary
