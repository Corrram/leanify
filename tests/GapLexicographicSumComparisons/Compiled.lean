import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing tagged sums.
Regenerate the pin with

    lake exe leanify prepare tests/GapLexicographicSumComparisons/article.tex --lean tests/GapLexicographicSumComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLexicographicSumComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLexicographicSumComparisons "article.tex" "fnv1a64:8ba3704c756de8a8" with GapLexicographicSumComparisons.vocabulary
