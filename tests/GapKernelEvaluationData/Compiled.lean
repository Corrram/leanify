import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating a kernel at a marked point.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelEvaluationData/article.tex --lean tests/GapKernelEvaluationData/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelEvaluationData.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelEvaluationData "article.tex" "fnv1a64:cefe8c7fe759b300" with GapKernelEvaluationData.vocabulary
