import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a right resolution by opposite duality.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightResolutionOppositeRecovery/article.tex --lean tests/GapRightResolutionOppositeRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightResolutionOppositeRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightResolutionOppositeRecovery "article.tex" "fnv1a64:9d6cf5537572c334" with GapRightResolutionOppositeRecovery.vocabulary
