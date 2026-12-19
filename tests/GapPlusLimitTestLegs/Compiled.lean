import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projections from lifts to plus objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapPlusLimitTestLegs/article.tex --lean tests/GapPlusLimitTestLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPlusLimitTestLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPlusLimitTestLegs "article.tex" "fnv1a64:638ae1d0631f00a5" with GapPlusLimitTestLegs.vocabulary
