import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of an arrow under the left inclusion into a join.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftJoinArrowRecoveries/article.tex --lean tests/GapLeftJoinArrowRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftJoinArrowRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftJoinArrowRecoveries "article.tex" "fnv1a64:8a03d3293dac1c97" with GapLeftJoinArrowRecoveries.vocabulary
