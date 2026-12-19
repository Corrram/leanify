import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of the cokernel comparison by passage to the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapCokernelUnopComparisonValues/article.tex --lean tests/GapCokernelUnopComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCokernelUnopComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCokernelUnopComparisonValues "article.tex" "fnv1a64:a87833c35d4c0fd4" with GapCokernelUnopComparisonValues.vocabulary
