import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left comparison for the opposite equivalence of a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinLeftOppositeComponentValues/article.tex --lean tests/GapJoinLeftOppositeComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinLeftOppositeComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinLeftOppositeComponentValues "article.tex" "fnv1a64:fc9718d6602efb74" with GapJoinLeftOppositeComponentValues.vocabulary
