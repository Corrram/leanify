import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cartesian closed categories with zero objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapClosedZeroComparisons/article.tex --lean tests/GapClosedZeroComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClosedZeroComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClosedZeroComparisons "article.tex" "fnv1a64:64f1a2a9f69db1ac" with GapClosedZeroComparisons.vocabulary
