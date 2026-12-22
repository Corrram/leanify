import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first pullback comparison leg.
Regenerate the pin with

    lake exe leanify prepare tests/GapPullbackComparisonLegs/article.tex --lean tests/GapPullbackComparisonLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPullbackComparisonLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPullbackComparisonLegs "article.tex" "fnv1a64:b2038330a3ff2a84" with GapPullbackComparisonLegs.vocabulary
