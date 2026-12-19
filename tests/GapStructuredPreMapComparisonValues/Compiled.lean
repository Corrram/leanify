import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the structured precomposition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredPreMapComparisonValues/article.tex --lean tests/GapStructuredPreMapComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredPreMapComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredPreMapComparisonValues "article.tex" "fnv1a64:b6ffd6e3607d10b0" with GapStructuredPreMapComparisonValues.vocabulary
