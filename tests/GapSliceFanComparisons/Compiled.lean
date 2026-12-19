import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Legs of a cospan cone.
Regenerate the pin with

    lake exe leanify prepare tests/GapSliceFanComparisons/article.tex --lean tests/GapSliceFanComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSliceFanComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSliceFanComparisons "article.tex" "fnv1a64:be4a9baf48c503a9" with GapSliceFanComparisons.vocabulary
