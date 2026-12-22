import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of the cokernel comparison by passage back from the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCokernelOpComparisonValues/article.tex --lean tests/GapCokernelOpComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCokernelOpComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCokernelOpComparisonValues "article.tex" "fnv1a64:911d30e77abdddf9" with GapCokernelOpComparisonValues.vocabulary
