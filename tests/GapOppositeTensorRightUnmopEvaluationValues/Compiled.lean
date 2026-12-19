import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the right underlying object tensor comparison for the monoidal opposite.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeTensorRightUnmopEvaluationValues/article.tex --lean tests/GapOppositeTensorRightUnmopEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeTensorRightUnmopEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeTensorRightUnmopEvaluationValues "article.tex" "fnv1a64:cf3bcd4768a8f344" with GapOppositeTensorRightUnmopEvaluationValues.vocabulary
