import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left comparison for the inverse opposite equivalence of a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinLeftInverseOppositeComponentValues/article.tex --lean tests/GapJoinLeftInverseOppositeComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinLeftInverseOppositeComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinLeftInverseOppositeComponentValues "article.tex" "fnv1a64:39c76d907455d808" with GapJoinLeftInverseOppositeComponentValues.vocabulary
