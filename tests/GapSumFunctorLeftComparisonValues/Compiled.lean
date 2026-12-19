import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left component of the equivalence for functors on a sum.
Regenerate the pin with

    lake exe leanify prepare tests/GapSumFunctorLeftComparisonValues/article.tex --lean tests/GapSumFunctorLeftComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSumFunctorLeftComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSumFunctorLeftComparisonValues "article.tex" "fnv1a64:15d3c7a33cde7947" with GapSumFunctorLeftComparisonValues.vocabulary
