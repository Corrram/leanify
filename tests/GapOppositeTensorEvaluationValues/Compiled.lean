import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of the binary tensor comparison for the monoidal opposite.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeTensorEvaluationValues/article.tex --lean tests/GapOppositeTensorEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeTensorEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeTensorEvaluationValues "article.tex" "fnv1a64:24169473904b6803" with GapOppositeTensorEvaluationValues.vocabulary
