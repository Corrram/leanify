import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of pointwise comparisons.
Regenerate the pin with

    lake exe leanify prepare tests/GapWhiskeredLimitComparisons/article.tex --lean tests/GapWhiskeredLimitComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWhiskeredLimitComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWhiskeredLimitComparisons "article.tex" "fnv1a64:6051c7c8888e78f0" with GapWhiskeredLimitComparisons.vocabulary
