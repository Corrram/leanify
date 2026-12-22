import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the left underlying object tensor comparison for the monoidal opposite.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeTensorLeftUnmopEvaluationValues/article.tex --lean tests/GapOppositeTensorLeftUnmopEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeTensorLeftUnmopEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeTensorLeftUnmopEvaluationValues "article.tex" "fnv1a64:ec3a0f0db0df4da5" with GapOppositeTensorLeftUnmopEvaluationValues.vocabulary
