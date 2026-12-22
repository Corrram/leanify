import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting to a weak pullback.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeakPullbackLegs/article.tex --lean tests/GapWeakPullbackLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeakPullbackLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeakPullbackLegs "article.tex" "fnv1a64:53d093b3eec456d0" with GapWeakPullbackLegs.vocabulary
