import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation in the unique supported degree.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedSingleEvaluationValues/article.tex --lean tests/GapGradedSingleEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedSingleEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedSingleEvaluationValues "article.tex" "fnv1a64:4eea695c3fb0e503" with GapGradedSingleEvaluationValues.vocabulary
