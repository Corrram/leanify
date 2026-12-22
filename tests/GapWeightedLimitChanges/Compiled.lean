import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the weight of a limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeightedLimitChanges/article.tex --lean tests/GapWeightedLimitChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeightedLimitChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeightedLimitChanges "article.tex" "fnv1a64:cb81e38f5311353d" with GapWeightedLimitChanges.vocabulary
