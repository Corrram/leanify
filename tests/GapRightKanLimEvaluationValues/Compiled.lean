import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The limit comparison for right Kan extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanLimEvaluationValues/article.tex --lean tests/GapRightKanLimEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanLimEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanLimEvaluationValues "article.tex" "fnv1a64:0c2a618281f2a654" with GapRightKanLimEvaluationValues.vocabulary
