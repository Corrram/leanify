import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The product functor at a pair of objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapCartesianPairEvaluationValues/article.tex --lean tests/GapCartesianPairEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCartesianPairEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCartesianPairEvaluationValues "article.tex" "fnv1a64:8c4bef5e28040e4c" with GapCartesianPairEvaluationValues.vocabulary
