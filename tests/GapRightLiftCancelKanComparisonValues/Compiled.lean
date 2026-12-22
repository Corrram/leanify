import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancelling an identity in a universal right lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightLiftCancelKanComparisonValues/article.tex --lean tests/GapRightLiftCancelKanComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightLiftCancelKanComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightLiftCancelKanComparisonValues "article.tex" "fnv1a64:16c561b140ed9e3a" with GapRightLiftCancelKanComparisonValues.vocabulary
