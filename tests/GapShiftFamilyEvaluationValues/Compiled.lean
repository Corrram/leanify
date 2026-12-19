import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of a morphism between shift compatible families.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftFamilyEvaluationValues/article.tex --lean tests/GapShiftFamilyEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftFamilyEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftFamilyEvaluationValues "article.tex" "fnv1a64:a7545de8144554e1" with GapShiftFamilyEvaluationValues.vocabulary
