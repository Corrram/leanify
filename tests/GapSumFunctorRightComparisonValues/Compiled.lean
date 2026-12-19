import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The right component of the equivalence for functors on a sum.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumFunctorRightComparisonValues/article.tex --lean tests/GapSumFunctorRightComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumFunctorRightComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumFunctorRightComparisonValues "article.tex" "fnv1a64:b728e04f69678796" with GapSumFunctorRightComparisonValues.vocabulary
