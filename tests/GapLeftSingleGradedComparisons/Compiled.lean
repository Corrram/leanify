import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A single degree in the left argument.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftSingleGradedComparisons/article.tex --lean tests/GapLeftSingleGradedComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftSingleGradedComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftSingleGradedComparisons "article.tex" "fnv1a64:3d2fa9c9af755d69" with GapLeftSingleGradedComparisons.vocabulary
