import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfVariableSplittings.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfVariableSplittings/article.tex --lean tests/GapImagesOfVariableSplittings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfVariableSplittings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfVariableSplittings "article.tex" "fnv1a64:f10571e067a773e0" with GapImagesOfVariableSplittings.vocabulary
