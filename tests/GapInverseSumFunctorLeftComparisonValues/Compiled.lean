import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left component of the inverse equivalence for functors on a sum.
Regenerate the pin with

    lake exe leanify prepare tests/GapInverseSumFunctorLeftComparisonValues/article.tex --lean tests/GapInverseSumFunctorLeftComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInverseSumFunctorLeftComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInverseSumFunctorLeftComparisonValues "article.tex" "fnv1a64:020e8b3066753afe" with GapInverseSumFunctorLeftComparisonValues.vocabulary
