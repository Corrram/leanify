import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projection of the coevaluation for Day convolution.
Regenerate the pin with

    lake exe leanify prepare tests/GapDayInternalCoevaluationComponents/article.tex --lean tests/GapDayInternalCoevaluationComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDayInternalCoevaluationComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDayInternalCoevaluationComponents "article.tex" "fnv1a64:367ed41b6510f25c" with GapDayInternalCoevaluationComponents.vocabulary
