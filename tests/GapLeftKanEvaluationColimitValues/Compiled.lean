import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The comparison for evaluating a left Kan extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftKanEvaluationColimitValues/article.tex --lean tests/GapLeftKanEvaluationColimitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftKanEvaluationColimitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftKanEvaluationColimitValues "article.tex" "fnv1a64:0f41e5e71370188b" with GapLeftKanEvaluationColimitValues.vocabulary
