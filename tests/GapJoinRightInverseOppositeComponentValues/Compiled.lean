import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right comparison for the inverse opposite equivalence of a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapJoinRightInverseOppositeComponentValues/article.tex --lean tests/GapJoinRightInverseOppositeComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapJoinRightInverseOppositeComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapJoinRightInverseOppositeComponentValues "article.tex" "fnv1a64:78216bac904cfe79" with GapJoinRightInverseOppositeComponentValues.vocabulary
