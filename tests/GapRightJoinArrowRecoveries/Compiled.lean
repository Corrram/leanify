import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of an arrow under the right inclusion into a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightJoinArrowRecoveries/article.tex --lean tests/GapRightJoinArrowRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightJoinArrowRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightJoinArrowRecoveries "article.tex" "fnv1a64:063e9699fc6a0f9e" with GapRightJoinArrowRecoveries.vocabulary
