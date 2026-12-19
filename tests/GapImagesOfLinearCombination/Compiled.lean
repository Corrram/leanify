import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): ImagesOfLinearCombination.
Regenerate the pin with

    lake exe leanify prepare tests/GapImagesOfLinearCombination/article.tex --lean tests/GapImagesOfLinearCombination/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapImagesOfLinearCombination.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapImagesOfLinearCombination "article.tex" "fnv1a64:103e57704877e004" with GapImagesOfLinearCombination.vocabulary
