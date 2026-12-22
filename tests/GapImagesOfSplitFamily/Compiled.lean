import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSplitFamily.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSplitFamily/article.tex --lean tests/GapImagesOfSplitFamily/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSplitFamily.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSplitFamily "article.tex" "fnv1a64:d2c823362269cde0" with GapImagesOfSplitFamily.vocabulary
