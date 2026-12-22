import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right restriction of a pair of functors on joins.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinMapPairRightComponentValues/article.tex --lean tests/GapJoinMapPairRightComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinMapPairRightComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinMapPairRightComponentValues "article.tex" "fnv1a64:f44ddd57424e1447" with GapJoinMapPairRightComponentValues.vocabulary
