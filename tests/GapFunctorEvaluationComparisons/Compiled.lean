import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of limits and colimits.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorEvaluationComparisons/article.tex --lean tests/GapFunctorEvaluationComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorEvaluationComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorEvaluationComparisons "article.tex" "fnv1a64:1ad81593022d8b61" with GapFunctorEvaluationComparisons.vocabulary
