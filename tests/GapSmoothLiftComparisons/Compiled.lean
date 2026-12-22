import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting maps from formally smooth algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapSmoothLiftComparisons/article.tex --lean tests/GapSmoothLiftComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSmoothLiftComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSmoothLiftComparisons "article.tex" "fnv1a64:d00effa5ddd143d4" with GapSmoothLiftComparisons.vocabulary
