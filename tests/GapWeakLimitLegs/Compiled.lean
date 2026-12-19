import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Weak limit lifts.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakLimitLegs/article.tex --lean tests/GapWeakLimitLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakLimitLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakLimitLegs "article.tex" "fnv1a64:e14012ca0fbb5151" with GapWeakLimitLegs.vocabulary
