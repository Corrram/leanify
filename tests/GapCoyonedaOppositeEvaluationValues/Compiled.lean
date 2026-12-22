import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The opposite co-Yoneda comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoyonedaOppositeEvaluationValues/article.tex --lean tests/GapCoyonedaOppositeEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoyonedaOppositeEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoyonedaOppositeEvaluationValues "article.tex" "fnv1a64:4960b6a628003273" with GapCoyonedaOppositeEvaluationValues.vocabulary
