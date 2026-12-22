import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inverse of the structured postcomposition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructuredPostMapComparisonValues/article.tex --lean tests/GapStructuredPostMapComparisonValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructuredPostMapComparisonValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructuredPostMapComparisonValues "article.tex" "fnv1a64:cabb1d2ce544ea99" with GapStructuredPostMapComparisonValues.vocabulary
