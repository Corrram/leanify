import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The first weak pullback comparison leg.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakPullbackComparisonLegs/article.tex --lean tests/GapWeakPullbackComparisonLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakPullbackComparisonLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakPullbackComparisonLegs "article.tex" "fnv1a64:fd03328db01fa4a2" with GapWeakPullbackComparisonLegs.vocabulary
