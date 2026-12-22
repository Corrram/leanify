import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Eliminating an invertible block.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductEliminationComparisons/article.tex --lean tests/GapBiproductEliminationComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductEliminationComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductEliminationComparisons "article.tex" "fnv1a64:4d378f865e4e6c00" with GapBiproductEliminationComparisons.vocabulary
