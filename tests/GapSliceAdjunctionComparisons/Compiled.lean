import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Units of adjunctions between slices.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceAdjunctionComparisons/article.tex --lean tests/GapSliceAdjunctionComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceAdjunctionComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceAdjunctionComparisons "article.tex" "fnv1a64:e3121a271d311ee6" with GapSliceAdjunctionComparisons.vocabulary
