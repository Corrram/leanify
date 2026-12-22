import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the shrunk coyoneda evaluation comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaShrinkEvaluationRecoveries/article.tex --lean tests/GapCoyonedaShrinkEvaluationRecoveries/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaShrinkEvaluationRecoveries.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaShrinkEvaluationRecoveries "article.tex" "fnv1a64:1ad087bc36a95c3d" with GapCoyonedaShrinkEvaluationRecoveries.vocabulary
