import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation as a right adjoint.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightEvaluationAdjunctionValues/article.tex --lean tests/GapRightEvaluationAdjunctionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightEvaluationAdjunctionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightEvaluationAdjunctionValues "article.tex" "fnv1a64:7f5fb0e15600b3a2" with GapRightEvaluationAdjunctionValues.vocabulary
