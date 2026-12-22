import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of the functor corresponding to a monoid action.
Regenerate the pin with

    lake exe leanify prepare tests/GapActionEvaluationValues/article.tex --lean tests/GapActionEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapActionEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapActionEvaluationValues "article.tex" "fnv1a64:d95a3e19562942b7" with GapActionEvaluationValues.vocabulary
