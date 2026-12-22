import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparison of cones over a slice.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceConeComparisons/article.tex --lean tests/GapSliceConeComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceConeComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceConeComparisons "article.tex" "fnv1a64:6627c60f097609e5" with GapSliceConeComparisons.vocabulary
