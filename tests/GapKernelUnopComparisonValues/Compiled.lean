import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of the kernel comparison by passage back from the opposite category.
Regenerate the pin with

    lake exe leanify prepare tests/GapKernelUnopComparisonValues/article.tex --lean tests/GapKernelUnopComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKernelUnopComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKernelUnopComparisonValues "article.tex" "fnv1a64:923322fff9778c19" with GapKernelUnopComparisonValues.vocabulary
