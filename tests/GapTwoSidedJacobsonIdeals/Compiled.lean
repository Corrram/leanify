import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Jacobson radicals of two-sided ideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoSidedJacobsonIdeals/article.tex --lean tests/GapTwoSidedJacobsonIdeals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoSidedJacobsonIdeals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoSidedJacobsonIdeals "article.tex" "fnv1a64:e837ae2d3b584e8e" with GapTwoSidedJacobsonIdeals.vocabulary
