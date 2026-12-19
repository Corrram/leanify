import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions as diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapSingleObjectLimitComparisons/article.tex --lean tests/GapSingleObjectLimitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSingleObjectLimitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSingleObjectLimitComparisons "article.tex" "fnv1a64:e2da4747df32d2c7" with GapSingleObjectLimitComparisons.vocabulary
