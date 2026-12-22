import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation of composition in shift compatible functor families.
Regenerate the pin with

    lake exe leanify prepare tests/GapShiftFamilyCompositionEvaluationValues/article.tex --lean tests/GapShiftFamilyCompositionEvaluationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapShiftFamilyCompositionEvaluationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapShiftFamilyCompositionEvaluationValues "article.tex" "fnv1a64:e46c5e87fc68fc1f" with GapShiftFamilyCompositionEvaluationValues.vocabulary
