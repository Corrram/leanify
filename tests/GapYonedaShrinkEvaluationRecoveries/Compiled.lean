import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the shrunk Yoneda evaluation comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapYonedaShrinkEvaluationRecoveries/article.tex --lean tests/GapYonedaShrinkEvaluationRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapYonedaShrinkEvaluationRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapYonedaShrinkEvaluationRecoveries "article.tex" "fnv1a64:2840bc9911a43e63" with GapYonedaShrinkEvaluationRecoveries.vocabulary
