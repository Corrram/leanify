import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the pointwise right Kan extension comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanLimitLegs/article.tex --lean tests/GapRightKanLimitLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanLimitLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanLimitLegs "article.tex" "fnv1a64:f9a3794e46045fb1" with GapRightKanLimitLegs.vocabulary
