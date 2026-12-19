import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the left tensor comparison for the monoidal opposite.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeTensorLeftEvaluationValues/article.tex --lean tests/GapOppositeTensorLeftEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeTensorLeftEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeTensorLeftEvaluationValues "article.tex" "fnv1a64:978a63e1e2bd9ff7" with GapOppositeTensorLeftEvaluationValues.vocabulary
