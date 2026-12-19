import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Faithful recovery of an arrow from descent data for a covering family.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoveringDescentArrowRecoveryValues/article.tex --lean tests/GapCoveringDescentArrowRecoveryValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoveringDescentArrowRecoveryValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoveringDescentArrowRecoveryValues "article.tex" "fnv1a64:810031439d8f0e80" with GapCoveringDescentArrowRecoveryValues.vocabulary
