import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The legs of a reindexed wide pullback cone.
Regenerate the pin with

    lake exe leanify prepare tests/GapWidePullbackReindexedLegs/article.tex --lean tests/GapWidePullbackReindexedLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWidePullbackReindexedLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWidePullbackReindexedLegs "article.tex" "fnv1a64:f2e4aceaa2d21940" with GapWidePullbackReindexedLegs.vocabulary
