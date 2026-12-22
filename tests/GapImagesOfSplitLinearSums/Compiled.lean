import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfSplitLinearSums.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfSplitLinearSums/article.tex --lean tests/GapImagesOfSplitLinearSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfSplitLinearSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfSplitLinearSums "article.tex" "fnv1a64:f12c4e48535921b6" with GapImagesOfSplitLinearSums.vocabulary
