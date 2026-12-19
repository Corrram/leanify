import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a class on a plane curve.
Regenerate the pin with

    lake exe leanify prepare tests/GapPlaneCurveEvaluation/article.tex --lean tests/GapPlaneCurveEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPlaneCurveEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPlaneCurveEvaluation "article.tex" "fnv1a64:dbd56611e5268a10" with GapPlaneCurveEvaluation.vocabulary
