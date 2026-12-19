import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cancelling an identity in a universal left lift.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftLiftCancelKanComparisonValues/article.tex --lean tests/GapLeftLiftCancelKanComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftLiftCancelKanComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftLiftCancelKanComparisonValues "article.tex" "fnv1a64:63d46cb30ab93969" with GapLeftLiftCancelKanComparisonValues.vocabulary
