import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Filtered colimits of commutative monoids and rings.
Regenerate the pin with

    lake exe leanify prepare tests/GapFilteredCommutativeComparisons/article.tex --lean tests/GapFilteredCommutativeComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFilteredCommutativeComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFilteredCommutativeComparisons "article.tex" "fnv1a64:fa6955e70efd9d55" with GapFilteredCommutativeComparisons.vocabulary
