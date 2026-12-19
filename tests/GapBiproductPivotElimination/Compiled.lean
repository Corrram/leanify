import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Eliminating off-diagonal entries.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductPivotElimination/article.tex --lean tests/GapBiproductPivotElimination/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductPivotElimination.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductPivotElimination "article.tex" "fnv1a64:56cd28cd8522fc27" with GapBiproductPivotElimination.vocabulary
