import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The colimit comparison for left Kan extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftKanColimEvaluationValues/article.tex --lean tests/GapLeftKanColimEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftKanColimEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftKanColimEvaluationValues "article.tex" "fnv1a64:f1192dd865197788" with GapLeftKanColimEvaluationValues.vocabulary
